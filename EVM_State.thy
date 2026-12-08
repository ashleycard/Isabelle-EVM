theory EVM_State

imports Main
        "HOL-Library.Word"
        "HOL.Bit_Operations"
        EVM_Mnemonic
        Word_Lib.Rsplit
        Datatype_Order_Generator.Order_Generator
        "HOL-Library.IArray"
        "HOL-Library.FSet"
        "HOL-Library.Finite_Map"
begin

type_synonym evm_word = "256 word"
type_synonym stack = "evm_word list" (* has a maximum limit of 1024 values *)
type_synonym address = "160 word" (* 20 bytes *)
type_synonym memory =  "(nat, 8 word) fmap"
type_synonym storage = "(256 word, 256 word) fmap" (* Storage is a map of 32-byte slots to 32-byte values. *)
type_synonym transient_storage = storage
type_synonym code = "8 word iarray"
type_synonym gas = nat
type_synonym call_data = "8 word list"
type_synonym return_data = "8 word list" (*every call overwrites the last calls returndata*)
type_synonym log_entry = "address \<times> evm_word list \<times> 8 word list"
type_synonym accessed_addresses = "address set"
type_synonym accessed_storage_keys = "(address \<times> 256 word) fset"


record account =
  Balance :: evm_word
  Storage :: storage
  Transient_storage :: transient_storage (* clear after a transaction *)
  Code :: "code option"
  Nonce :: evm_word

type_synonym accounts = "(address, account) fmap"

record evm_state =
  Stack :: stack
  Memory :: memory
  Memory_size :: nat
  Accounts :: accounts
  Accessed_addresses :: accessed_addresses
  Accessed_storage_keys :: accessed_storage_keys
  Pc :: nat
  Gas :: gas
  Logs :: "log_entry list"
  Return_data :: return_data
  Call_depth :: nat
  Gas_refund :: nat                   (* gas refund given at end of transaction *)
  New_accounts :: "address fset"      (* Accounts created in this tx, needed for selfdestruct_op *)
  Selfdestruct_set :: "address fset"  (* Accounts marked for deletion at end of transaction *)

type_synonym exec_state = evm_state


(* left < right *)
datatype schedule = LONDON | SHANGHAI | CANCUN
derive linorder schedule
value "SHANGHAI < CANCUN"

\<comment> \<open>london is added because of EIP-3541 where create deployed code starting with 0xEF is invalid, although only SHANGHAI and CANCUN are formalised\<close>

record evm_env =
  Origin_address :: address
  Caller_address :: address
  Current_address :: address
  Code_address :: address \<comment> \<open> pointing to a code address rather than the current address, needed for callcode that use other accounts code\<close>
  Call_value :: evm_word
  Call_data :: call_data
  Static_call :: bool
  Gas_price :: evm_word
  Gas_limit :: evm_word
  Schedule :: schedule
  Coinbase :: address
  Timestamp :: evm_word
  Number :: evm_word
  Prevrandao :: evm_word
  Chain_id :: evm_word
  Base_fee :: evm_word
  Original_storage :: "address \<Rightarrow> storage"
  Block_hashes :: "nat \<Rightarrow> evm_word option"
  Blob_hashes :: "256 word list"   (* MAX_BLOBS_PER_BLOCK constant in evm *)
  Blob_base_fee :: "256 word"
  Initial_gas :: gas (* Initial_gas = Gas \<sigma> to track the 50% cap for gas refunds *)
  Valid_jumpdests :: "nat set" (* compute valid jumpdests at beginning *)
  Tx_creates_contract :: bool
  Executing_code :: code
(*
Normal calls execute directly
CALLCODE and DELEGATECALL instead take their target code from another address
CREATE needs the address of the account to be created
static call needs a separate tag since static is in env
*)
datatype call_type = CallOp | StaticCallOp | CallCodeOp address | DelegateCallOp address | CreateOp address

record call_frame =
  Saved_state :: exec_state
  Saved_env :: evm_env
  Return_offset :: nat
  Return_size :: nat
  Call_type :: call_type

datatype final_state =
    FReturns nat "8 word list"    (* gas, return data *)
  | FReverts nat "8 word list"    (* gas, revert data *)
  | FInvalid                       (* error/invalid *)
  | FHalted                        (* STOP *)

datatype exec_result =
    Continue exec_state
  | Call evm_env exec_state call_frame
  | Done exec_state final_state

type_synonym instr = "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_result"



definition invalid_result :: "exec_state \<Rightarrow> exec_result" where [simp]:
  "invalid_result \<sigma> = Done \<sigma> FInvalid"

(* Helper functions for interacting with the state *)

(*for opcodes that push more than they pop *)
definition max_stack_height :: nat where "max_stack_height \<equiv> 1024"
fun safe_stack_update :: "stack \<Rightarrow> exec_state \<Rightarrow> exec_result" where
  "safe_stack_update stk \<sigma> =
    (if length stk \<le> max_stack_height then
       Continue (\<sigma>\<lparr>Stack := stk\<rparr>)
     else
       invalid_result \<sigma>)"

(* Read a byte, returns 0 if not in map (uninitialized) *)
fun mem_read_byte :: "nat \<Rightarrow> memory \<Rightarrow> 8 word" where
  "mem_read_byte i mem = (case fmlookup mem i of
                            Some byte \<Rightarrow> byte
                          | None \<Rightarrow> 0)"

(* Read a range of bytes *)
fun memory_read :: "nat \<Rightarrow> nat \<Rightarrow> memory \<Rightarrow> 8 word list" where
  "memory_read offset ret_size mem =
     map (\<lambda>i. mem_read_byte i mem) [offset..<offset + ret_size]"

fun required_memory_size :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "required_memory_size offset len =
    (if len = 0 then 0
     else ((offset + len + 31) div 32) * 32)"

fun mem_expand :: "nat \<Rightarrow> nat \<Rightarrow> exec_state \<Rightarrow> exec_state" where
  "mem_expand offset len state =
     state \<lparr> Memory_size := max (Memory_size state)
                               (required_memory_size offset len) \<rparr>"


fun mem_read :: "nat \<Rightarrow> nat \<Rightarrow> exec_state \<Rightarrow> exec_state \<times> (8 word list)" where
  "mem_read offset len state =
     (let state' = mem_expand offset len state;
          bytes = memory_read offset len (Memory state')
      in (state', bytes))"

(* dont need to expand memory for fmap
   but need to update memory_size in the state *)


(* Write bytes at offset *)
fun memory_write :: "nat \<Rightarrow> 8 word list \<Rightarrow> memory \<Rightarrow> memory" where
  "memory_write offset data mem =
     foldl (\<lambda>m (i, byte). fmupd (offset + i) byte m)
           mem
           (zip [0..<length data] data)"

fun mem_write :: "nat \<Rightarrow> 8 word list \<Rightarrow> exec_state \<Rightarrow> exec_state" where
  "mem_write offset data state =
     (let new_mem = memory_write offset data (Memory state);
          new_size = max (Memory_size state)
                        (required_memory_size offset (length data))
      in state \<lparr> Memory := new_mem, Memory_size := new_size \<rparr>)"


definition empty_account :: account  where
  "empty_account = \<lparr>Balance = 0, Storage = fmempty, Transient_storage = fmempty,
                   Code = None, Nonce = 0\<rparr>"

fun get_account :: "exec_state \<Rightarrow> address \<Rightarrow> account" where
  "get_account \<sigma> addr = (
     case fmlookup (Accounts \<sigma>) addr of
       None \<Rightarrow> empty_account
     | Some acc \<Rightarrow> acc
  )"

fun get_current_account :: "evm_env \<Rightarrow> exec_state \<Rightarrow> account" where
  "get_current_account env \<sigma> = get_account \<sigma> (Current_address env)"

fun set_account :: "exec_state \<Rightarrow> address \<Rightarrow> account \<Rightarrow> exec_state" where
  "set_account \<sigma> addr acc = \<sigma> \<lparr> Accounts := fmupd addr acc (Accounts \<sigma>) \<rparr>"

fun get_current_code :: "evm_env \<Rightarrow> exec_state \<Rightarrow> code" where
  "get_current_code env \<sigma> = Executing_code env"


fun is_empty_account :: "account \<Rightarrow> bool" where
  "is_empty_account acc \<longleftrightarrow>
     Balance acc = 0 \<and>
     Nonce acc = 0 \<and>
     (case Code acc of None \<Rightarrow> True | Some c \<Rightarrow> IArray.length c = 0)"

fun get_storage :: "exec_state \<Rightarrow> address \<Rightarrow> storage" where
  "get_storage \<sigma> addr = Storage (get_account \<sigma> addr)"

fun get_storage_slot :: "exec_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> 256 word" where
  "get_storage_slot \<sigma> addr slot = (
    case fmlookup (get_storage \<sigma> addr) slot of
      None \<Rightarrow> 0
    | Some val \<Rightarrow> val
  )"

fun set_storage_slot :: "exec_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> 256 word \<Rightarrow> exec_state" where
  "set_storage_slot \<sigma> addr slot val =
    (let
      acc = get_account \<sigma> addr;
      new_storage = fmupd slot val (Storage acc)
    in
    set_account \<sigma> addr (acc \<lparr> Storage := new_storage \<rparr>))"

fun get_Tstorage :: "exec_state \<Rightarrow> address \<Rightarrow> transient_storage" where
  "get_Tstorage \<sigma> addr = Transient_storage (get_account \<sigma> addr)"

fun get_Tstorage_slot :: "exec_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> 256 word" where
  "get_Tstorage_slot \<sigma> addr slot = (
    case fmlookup (get_Tstorage \<sigma> addr) slot of
      None \<Rightarrow> 0
    | Some val \<Rightarrow> val
  )"

fun set_Tstorage_slot :: "exec_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> 256 word \<Rightarrow> exec_state" where
  "set_Tstorage_slot \<sigma> addr slot val =
    (let
      acc = get_account \<sigma> addr;
      new_storage = fmupd slot val (Transient_storage acc)
    in
    set_account \<sigma> addr (acc \<lparr> Transient_storage := new_storage \<rparr>))"

definition get_original_storage_slot :: "evm_env \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> 256 word" where
  "get_original_storage_slot env addr key =
     (case fmlookup (Original_storage env addr) key of
        Some v \<Rightarrow> v
      | None \<Rightarrow> 0)"

fun set_nonce :: "exec_state \<Rightarrow> address \<Rightarrow> evm_word \<Rightarrow> exec_state" where
  "set_nonce \<sigma> addr n =
    (let acc = get_account \<sigma> addr in
    set_account \<sigma> addr (acc \<lparr> Nonce := n \<rparr>))"

fun get_balance :: "exec_state \<Rightarrow> address \<Rightarrow> evm_word" where
  "get_balance \<sigma> addr = Balance (get_account \<sigma> addr)"

fun set_balance :: "exec_state \<Rightarrow> address \<Rightarrow> evm_word \<Rightarrow> exec_state" where
  "set_balance \<sigma> addr bal =
    (let acc = get_account \<sigma> addr in
    set_account \<sigma> addr (acc \<lparr> Balance := bal \<rparr>))"

(* Compute valid JUMPDEST positions by scanning code and skipping PUSH data
 necessary in the case of JUMPDEST code being part of PUSH data
*)
fun compute_valid_jumpdests_list :: "8 word list \<Rightarrow> nat \<Rightarrow> nat set" where
  "compute_valid_jumpdests_list [] _ = {}" |
  "compute_valid_jumpdests_list (b # bs) pc = (
    if b = 0x5b then
      insert pc (compute_valid_jumpdests_list bs (pc + 1))
    else if 0x60 \<le> b \<and> b \<le> 0x7f then
      let push_size = unat (b - 0x5f) in
      compute_valid_jumpdests_list (drop push_size bs) (pc + 1 + push_size)
    else
      compute_valid_jumpdests_list bs (pc + 1)
  )"

definition compute_valid_jumpdests :: "code \<Rightarrow> nat set" where
  "compute_valid_jumpdests code = compute_valid_jumpdests_list (IArray.list_of code) 0"

definition jumpdests_correct :: "evm_env \<Rightarrow> exec_state \<Rightarrow> bool" where
  "jumpdests_correct env \<sigma> = (
    Valid_jumpdests env = compute_valid_jumpdests_list
                           (IArray.list_of (get_current_code env \<sigma>)) 0
  )"

(* Helper functions to check and update access lists *)
definition is_storage_warm :: "exec_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> bool" where
  "is_storage_warm \<sigma> addr key = ((addr, key) |\<in>| Accessed_storage_keys \<sigma>)"

definition is_address_warm :: "exec_state \<Rightarrow> address \<Rightarrow> bool" where
  "is_address_warm \<sigma> addr = (addr \<in> Accessed_addresses \<sigma>)"

fun mark_storage_warm :: "exec_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> exec_state" where
  "mark_storage_warm \<sigma> addr key = \<sigma>\<lparr>Accessed_storage_keys := finsert (addr, key) (Accessed_storage_keys \<sigma>)\<rparr>"

fun mark_address_warm :: "exec_state \<Rightarrow> address \<Rightarrow> exec_state" where
  "mark_address_warm \<sigma> addr = \<sigma>\<lparr>Accessed_addresses := insert addr (Accessed_addresses \<sigma>)\<rparr>"

(* Mark an address warm and look up its account in one step *)
fun warm_get_account :: "exec_state \<Rightarrow> address \<Rightarrow> exec_state \<times> account" where
  "warm_get_account \<sigma> addr = (let \<sigma>' = mark_address_warm \<sigma> addr in (\<sigma>', get_account \<sigma>' addr))"

definition empty_state :: exec_state where
  "empty_state \<equiv> \<lparr>
     Stack = [],
     Memory = fmempty,
     Memory_size = 0,
     Accounts = fmempty,
     Accessed_addresses = {},
     Accessed_storage_keys = {||},
     Pc = 0,
     Gas = 0,
     Logs = [],
     Return_data = [],
     Call_depth = 0,
     Gas_refund = 0,
     New_accounts = {||},
     Selfdestruct_set = {||}
   \<rparr>"

definition empty_env :: evm_env where
  "empty_env \<equiv> \<lparr>
     Origin_address = 0,
     Caller_address = 0,
     Current_address = 0,
     Code_address = 0,
     Call_value = 0,
     Call_data = [],
     Static_call = False,
     Gas_price = 0,
     Gas_limit = 0,
     Schedule = CANCUN,
     Coinbase = 0,
     Timestamp = 0,
     Number = 0,
     Prevrandao = 0,
     Chain_id = 0,
     Base_fee = 0,
     Original_storage = (\<lambda>addr. fmempty),
     Block_hashes = (\<lambda>_. None),
     Blob_hashes = [],
     Blob_base_fee = 0,
     Initial_gas = Gas empty_state,
     Valid_jumpdests = {},
     Tx_creates_contract = False,
     Executing_code = IArray []
   \<rparr>"

end
