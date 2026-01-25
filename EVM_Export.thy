theory EVM_Export
  imports EVM_Execution Execution_Proof "HOL-Library.Code_Target_Numeral" 
"HOL-Library.Code_Abstract_Char" "HOL-Library.RBT_Mapping"
begin


definition test_compute_create_address :: "address \<Rightarrow> 256 word \<Rightarrow> address" where
  "test_compute_create_address caller nonce = caller + (ucast nonce + 1)"
definition test_compute_create2_address :: "address \<Rightarrow> 256 word \<Rightarrow> 8 word list \<Rightarrow> address" where
  "test_compute_create2_address caller salt init_code = caller + (ucast salt + of_nat (length init_code) + 1)"
definition test_used_addrs :: "address \<Rightarrow> 256 word \<Rightarrow> address set" where
  "test_used_addrs caller nonce = {}"

lemma test_fresh: "\<forall>caller nonce. test_create_address caller nonce \<notin> test_used_addrs caller nonce"
  by (simp add: test_compute_create_address_def test_used_addrs_def)
lemma test_fresh_create2: "\<forall>caller salt init_code. test_compute_create2_address caller salt init_code \<notin> test_used_addrs caller salt"
  by (simp add: test_compute_create2_address_def test_used_addrs_def)

(* use keccak256 and rlp function defined in haskell for code gen*)
consts
  keccak256_haskell :: "8 word list \<Rightarrow> 256 word"
rlp_encode_haskell :: "8 word list list \<Rightarrow> 8 word list"

(* code_module generates dummy file, no way to generate an import without creating a file i think 
   however, you can embed the haskell code within isabelle as a code module, see IArray.thy
   subsection on code generation for haskell
*)

code_printing
  code_module EvmHash \<rightharpoonup> (Haskell) "import qualified EvmHash"

code_printing
  constant keccak256_haskell \<rightharpoonup> (Haskell) 
    "(\\xs -> int'_to'_word256 (Int'_of'_integer (EvmHash.keccak256 (map (integer'_of'_int . word8'_to'_int) xs))))"

code_printing
  constant rlp_encode_haskell \<rightharpoonup> (Haskell)
    "(\\xss -> map int'_to'_word8 (map Int'_of'_integer (EvmHash.rlpEncodeBytesList (map (map (integer'_of'_int . word8'_to'_int)) xss))))"
(*have to coerce the types to match*)


global_interpretation test_evm: evm
  keccak256_haskell
  rlp_encode_haskell
  test_used_addrs
  defines test_exec_loop = test_evm.exec_loop
    and test_step = test_evm.step
    and test_exec_loop_with_calls = test_evm.exec_loop_stepwise
    and test_CREATE_op = test_evm.CREATE_op
    and test_CREATE2_op = test_evm.CREATE2_op
    and test_KECCAK256_op = test_evm.KECCAK256_op
    and test_EXTCODEHASH_op = test_evm.EXTCODEHASH_op
    and test_restore_caller_state = test_evm.restore_caller_state
    and test_execute_mnemonic = test_evm.execute_mnemonic
    and test_mnemonic_to_opcode_entry = test_evm.mnemonic_to_opcode_entry
    and test_address_generator_all_opcodes = test_evm.all_opcodes
    and bytes_to_mnemonics = test_evm.bytes_to_mnemonics
    and test_address_generator_byte_to_opcode = test_evm.byte_to_opcode
    and test_evm_get_current_instruction = test_evm.get_current_instruction
    and test_address_generator_mnemonics_to_bytes = test_evm.mnemonics_to_bytes
and test_str_to_mnemonics = test_evm.str_to_mnemonics
and test_exec_loop_old = test_evm.exec_loop_old
and test_compute_create_addr = test_evm.compute_create_addr
and test_compute_create2_addr = test_evm.compute_create2_addr
  by (unfold_locales, rule test_fresh)


definition compile where
  "compile ms = IArray(test_address_generator_mnemonics_to_bytes ms)"


definition get_stack_list where
  "get_stack_list \<sigma> = map (nat \<circ> uint) (Stack \<sigma>)"

fun get_balance_int :: "evm_state \<Rightarrow> address \<Rightarrow> int" where
  "get_balance_int \<sigma> addr = uint (Balance (get_account \<sigma> addr))"

fun get_nonce_int :: "evm_state \<Rightarrow> address \<Rightarrow> int" where
  "get_nonce_int \<sigma> addr = uint (Nonce (get_account \<sigma> addr))"

definition get_gas where  
  "get_gas \<sigma> = Gas \<sigma>"

definition is_halted where
  "is_halted \<sigma> = Halted \<sigma>"

definition has_error where
  "has_error \<sigma> = Error \<sigma>"

definition get_pc where
  "get_pc \<sigma> = Pc \<sigma>"

definition get_call_depth where
  "get_call_depth \<sigma> = Call_depth \<sigma>"

definition get_gas_refund where
  "get_gas_refund \<sigma> = Gas_refund \<sigma>"

definition get_logs_count where
  "get_logs_count \<sigma> = length (Logs \<sigma>)"

definition get_return_data_size where
  "get_return_data_size \<sigma> = length (Return_data \<sigma>)"
fun word256_to_nat :: "256 word \<Rightarrow> nat" where
  "word256_to_nat w = unat w"

fun word160_to_nat :: "160 word \<Rightarrow> nat" where
  "word160_to_nat w = unat w"

fun word256_to_int :: "256 word \<Rightarrow> int" where
  "word256_to_int w = uint w"

fun word160_to_int :: "160 word \<Rightarrow> int" where
  "word160_to_int w = uint w"

fun int_to_word160 :: "int \<Rightarrow> 160 word" where
  "int_to_word160 w = of_int w"

fun int_to_word256 :: "int \<Rightarrow> 256 word" where
  "int_to_word256 w = of_int w"

fun word8_to_int :: "8 word \<Rightarrow> int" where
  "word8_to_int w = uint w"

fun int_to_word8 :: "int \<Rightarrow> 8 word" where
  "int_to_word8 w = of_int w"

fun stack_to_int_list :: "evm_state \<Rightarrow> int list" where
  "stack_to_int_list \<sigma> = (map word256_to_int (Stack \<sigma>))"

fun mk_address :: "nat \<Rightarrow> 160 word" where
  "mk_address n = of_nat n"

fun make_accounts :: "evm_state \<Rightarrow> address list \<Rightarrow> evm_word list \<Rightarrow> code option list \<Rightarrow> ((256 word \<times> 256 word) list) list \<Rightarrow> evm_word list \<Rightarrow> evm_state" where
  "make_accounts \<sigma> [] [] [] [] [] = \<sigma>"
| "make_accounts \<sigma> (a#as) (b#bs) (c#cs) (s#ss) (n#ns) =
     (let 
       \<sigma>1 = set_account \<sigma> a (empty_account\<lparr>Balance := b, Code := c, Nonce := n\<rparr>);
       \<sigma>2 = fold (\<lambda>(slot, val) \<sigma>_acc. set_storage_slot \<sigma>_acc a slot val) s \<sigma>1
     in make_accounts \<sigma>2 as bs cs ss ns)"
| "make_accounts \<sigma> _ _ _ _ _ = \<sigma>"

definition copy_storage :: "storage \<Rightarrow> storage" where
  "copy_storage s \<equiv>
     fold (\<lambda>k s'. Mapping.update k (the (Mapping.lookup s k)) s')
          (sorted_list_of_set (Mapping.keys s))
          Mapping.empty"

definition init_original_storage ::
  "evm_state \<Rightarrow> address \<Rightarrow> storage" where
  "init_original_storage \<sigma> \<equiv>
     \<lambda>addr. copy_storage (get_storage \<sigma> addr)"


definition process_access_list :: "(160 word \<times> 256 word list) list \<Rightarrow> 160 word set \<times> (160 word \<times> 256 word) fset" where
  "process_access_list access_list = 
    (let 
       addrs = set (map fst access_list);
       keys = fold (\<lambda>(addr, keys) acc. 
                      fold (\<lambda>key s. finsert (addr, key) s) keys acc
                   ) access_list {||}
     in (addrs, keys))"

definition access_list_cost :: "(160 word \<times> 256 word list) list \<Rightarrow> nat" where
  "access_list_cost access_list = 
    (let
       ACCESS_LIST_ADDRESS_COST = 2400;
       ACCESS_LIST_STORAGE_KEY_COST = 1900;
       addr_cost = (length access_list) * ACCESS_LIST_ADDRESS_COST;
       key_cost = (sum_list (map (\<lambda>(_, keys). length keys) access_list)) * ACCESS_LIST_STORAGE_KEY_COST
     in addr_cost + key_cost)"

definition make_run where
  "make_run
     addrs bals codes storages nonces
     sender_addr contract_addr_opt gas_allocated
     coinbase_addr timestamp_val number_val gas_limit_val
     base_fee_val prevrandao_val gas_price_val call_value_val
     call_data access_list
   =
   (
     let
       is_creation = (contract_addr_opt = None);

       al_cost = access_list_cost access_list;

       intrinsic   = intrinsic_gas call_data is_creation + al_cost;
       available_gas = gas_allocated - intrinsic;

       \<sigma>0 = empty_state\<lparr>Gas := available_gas\<rparr>;
       \<sigma>A = make_accounts \<sigma>0 addrs bals codes storages nonces;
       sender = sender_addr;

       \<comment> \<open> SNAPSHOT ALL ORIGINAL STORAGE for all accounts \<close>
       original_storage_fn = init_original_storage \<sigma>A;

       \<comment> \<open> Precompiled contracts that should be warm \<close>
       precompiled = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10};

       \<comment> \<open> Process Access List \<close>
       (al_addrs, al_keys) = process_access_list access_list;

       \<comment> \<open> Pre-charge the sender's balance for max gas cost and call value \<close>
       max_gas_cost    = gas_price_val * word_of_nat gas_allocated;
       total_deduction = max_gas_cost + call_value_val;

       sender_account       = get_account \<sigma>A sender;
       sender_balance       = Balance sender_account;
       sender_balance_after = sender_balance - total_deduction;
       \<sigma>A' = set_balance \<sigma>A sender sender_balance_after;

       \<comment> \<open> Execute transaction \<close>
       result =
         (if is_creation then
            \<comment> \<open> Contract creation transaction \<close>
            let
              sender_nonce     = Nonce (get_account \<sigma>A' sender);
              new_contract_addr =
                test_compute_create_addr sender sender_nonce;

              \<comment> \<open> Increment sender nonce \<close>
              sender_account = get_account \<sigma>A' sender;
              \<sigma>B =
                set_account \<sigma>A' sender
                  (sender_account\<lparr>Nonce := Nonce sender_account + 1\<rparr>);

              \<comment> \<open> Create new contract account \<close>
              new_contract_account =
                empty_account\<lparr>
                  Nonce   := 1,
                  Balance := call_value_val
                \<rparr>;
              \<sigma>C = set_account \<sigma>B new_contract_addr new_contract_account;

              \<comment> \<open> Execute init code \<close>
              jumpdests =
                compute_valid_jumpdests (IArray call_data);

              env =
                empty_env\<lparr>
                  Coinbase            := coinbase_addr,
                  Timestamp           := timestamp_val,
                  Number              := number_val,
                  Gas_limit           := gas_limit_val,
                  Base_fee            := base_fee_val,
                  Prevrandao          := prevrandao_val,
                  Origin_address      := sender,
                  Caller_address      := sender,
                  Current_address     := new_contract_addr,
                  Code_address        := new_contract_addr,
                  Gas_price           := gas_price_val,
                  Call_value          := call_value_val,
                  Call_data           := [],
                  Initial_gas         := gas_allocated,
                  Valid_jumpdests     := jumpdests,
                  Tx_creates_contract := True,
                  Original_storage    := original_storage_fn,
                  Executing_code      := IArray call_data
                \<rparr>;


              \<sigma>D = \<sigma>C;

              \<comment> \<open> Pre-warm addresses including precompiled contracts and access list \<close>
              \<sigma>D_warm =
                \<sigma>D\<lparr>
                  Accessed_addresses := {sender, new_contract_addr, coinbase_addr} \<union> precompiled \<union> al_addrs,
                  Accessed_storage_keys := al_keys
                \<rparr>;

              \<comment> \<open> Execute init code \<close>
              exec_result_raw = test_exec_loop env \<sigma>D_warm [];
              exec_result =
                (if Error exec_result_raw
                 then exec_result_raw\<lparr>Gas := 0\<rparr>
                 else exec_result_raw);

              \<comment> \<open> EIP-3541: Check if code starts with 0xEF for London+ \<close>
              return_data_bytes = Return_data exec_result;
              is_london_or_later = LONDON \<le> Schedule env;
              starts_with_ef = (return_data_bytes \<noteq> [] \<and> hd return_data_bytes = 0xEF);
              rejected_by_eip3541 = is_london_or_later \<and> starts_with_ef;
              
              success = \<not> Error exec_result \<and> \<not> rejected_by_eip3541;
              
              \<comment> \<open> Revert to state before execution if creation failed \<close>
              \<sigma>E =
                (if success then
                   let
                     final_account = get_account exec_result new_contract_addr;
                     deployed_account =
                       final_account\<lparr>
                         Code := Some (IArray (Return_data exec_result))
                       \<rparr>;
                     \<sigma>_with_code = set_account exec_result new_contract_addr deployed_account
                   in \<sigma>_with_code
                 else
                   \<comment> \<open> On failure, revert accounts to state before execution (but keep nonce increment) \<close>
                   let
                     \<comment> \<open> Keep the incremented nonce and empty contract account \<close>
                     failed_contract = empty_account\<lparr>Nonce := 1, Balance := 0\<rparr>;
                     \<sigma>_reverted = exec_result\<lparr>Accounts := Accounts \<sigma>C\<rparr>;
                    
                    \<comment> \<open> Restore balance to sender \<close>
                     sender_account = get_account \<sigma>_reverted sender;
                     restored_sender =sender_account\<lparr>Balance := Balance sender_account + call_value_val\<rparr>;
                     \<sigma>_sender_restored = set_account \<sigma>_reverted sender restored_sender;
                     \<sigma>_with_failed = set_account \<sigma>_sender_restored new_contract_addr failed_contract
                   in \<sigma>_with_failed)
            in
              \<sigma>E

          else
            \<comment> \<open> Regular call transaction \<close>
            let
              contract = the contract_addr_opt;

              \<comment> \<open> Increment sender nonce \<close>
              sender_account = get_account \<sigma>A' sender;
              \<sigma>B =
                set_account \<sigma>A' sender
                  (sender_account\<lparr>Nonce := Nonce sender_account + 1\<rparr>);

              \<comment> \<open> Credit call value \<close>
              recipient_balance =
                Balance (get_account \<sigma>B contract);
              \<sigma>B_with_value =
                set_balance \<sigma>B contract
                  (recipient_balance + call_value_val);

              \<comment> \<open> Pre-warm addresses including precompiled contracts and access list \<close>
              \<sigma>B_warm =
                \<sigma>B_with_value\<lparr>
                  Accessed_addresses := {sender, contract, coinbase_addr} \<union> precompiled \<union> al_addrs,
                  Accessed_storage_keys := al_keys
                \<rparr>;

              contract_account = get_account \<sigma>B_warm contract;
              contract_code =
                (case Code contract_account of
                   Some code \<Rightarrow> code
                 | None \<Rightarrow> IArray []);

              jumpdests = compute_valid_jumpdests contract_code;

              env =
                empty_env\<lparr>
                  Coinbase            := coinbase_addr,
                  Timestamp           := timestamp_val,
                  Number              := number_val,
                  Gas_limit           := gas_limit_val,
                  Base_fee            := base_fee_val,
                  Prevrandao          := prevrandao_val,
                  Origin_address      := sender,
                  Caller_address      := sender,
                  Current_address     := contract,
                  Code_address        := contract,
                  Gas_price           := gas_price_val,
                  Call_value          := call_value_val,
                  Call_data           := call_data,
                  Initial_gas         := gas_allocated,
                  Valid_jumpdests     := jumpdests,
                  Tx_creates_contract := False,
                  Original_storage    := original_storage_fn,
                  Executing_code      := contract_code
                \<rparr>;

              exec_result = test_exec_loop env \<sigma>B_warm []
            in
              \<comment> \<open> Revert on failure \<close>
              if Error exec_result then
                let
                  \<sigma>_reverted =
                    exec_result\<lparr>Accounts := Accounts \<sigma>B\<rparr>;

                  sender_account = get_account \<sigma>_reverted sender;
                  restored_sender =
                    sender_account\<lparr>
                      Balance :=
                        Balance sender_account + call_value_val
                    \<rparr>;

                  \<sigma>_final =
                    set_account \<sigma>_reverted sender restored_sender
                in
                  \<sigma>_final
              else
                exec_result
         )
     in
       (result, intrinsic)
   )"




definition finalize_balances ::
  "address \<Rightarrow> address \<Rightarrow> evm_word \<Rightarrow> evm_word \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> evm_state \<Rightarrow> evm_state"
where
"finalize_balances sender coinbase_addr gas_price_val base_fee_val gas_allocated intrinsic result =
  (let
     \<comment> \<open>Gas left after execution (intrinsic already burned)\<close>
     gas_left = Gas result;

     \<comment> \<open>Compute refund (EIP-3529: cap = gas used / 5)\<close>
     gas_used_so_far = gas_allocated - gas_left;
     refund_cap = gas_used_so_far div 5;
     actual_refund = min (Gas_refund result) refund_cap;

     \<comment> \<open>Final remaining execution gas\<close>
     remaining_gas = gas_left + actual_refund;

     \<comment> \<open>Total gas charged (includes intrinsic)\<close>
     total_gas_used = gas_allocated - remaining_gas;

     \<comment> \<open>Split gas price into base fee (burned) and priority fee\<close>
     priority_fee =
       (if gas_price_val > base_fee_val
        then gas_price_val - base_fee_val
        else 0);

     \<comment> \<open>Pay coinbase only the priority fee\<close>
     coinbase_payment =
       priority_fee * word_of_nat total_gas_used;
     coinbase_account = get_account result coinbase_addr;
     coinbase_new_balance =
       Balance coinbase_account + coinbase_payment;
     result_with_coinbase =
       set_account result coinbase_addr
         (coinbase_account\<lparr>Balance := coinbase_new_balance\<rparr>);

     \<comment> \<open>Refund sender the unused execution gas (refunds included)\<close>
     sender_refund =
       gas_price_val * word_of_nat remaining_gas;
     sender_account = get_account result_with_coinbase sender;
     sender_new_balance =
       Balance sender_account + sender_refund;
     result_final =
       set_account result_with_coinbase sender
         (sender_account\<lparr>Balance := sender_new_balance\<rparr>)
   in
     result_final\<lparr>Gas := remaining_gas, Gas_refund := 0\<rparr>
  )"






definition get_accessed_addresses :: "evm_state \<Rightarrow> address list" where
  "get_accessed_addresses \<sigma> =
     sorted_list_of_fset (fimage fst (Accessed_storage_keys \<sigma>))"

definition get_accessed_slots :: "evm_state \<Rightarrow> 256 word list" where
  "get_accessed_slots \<sigma> =
     sorted_list_of_fset (fimage snd (Accessed_storage_keys \<sigma>))"
fun word8_of_int :: "int \<Rightarrow> 8 word" where
  "word8_of_int x = of_int x"

fun debug_gas_info :: "evm_state \<Rightarrow> (nat \<times> nat)" where
  "debug_gas_info \<sigma> = (Gas \<sigma>, Gas_refund \<sigma>)"

definition debug_create_addr where
  "debug_create_addr sender nonce = test_compute_create_addr sender nonce"


export_code
debug_create_addr
debug_gas_info
finalize_balances
word8_of_int
bytes_to_mnemonics
get_accessed_addresses
get_accessed_slots
Accessed_storage_keys
nat_of_integer
String.explode
make_run
test_str_to_mnemonics
int_to_word256
get_Tstorage_slot
get_storage
get_storage_slot
int_of_integer
get_account
int_to_word160
stack_to_int_list
word8_to_int
int_to_word8
Stack
Memory
Accounts
Balance
Accessed_addresses
Accessed_storage_keys
Pc
Gas
Logs
Return_data
Halted
Error
Call_depth
Gas_refund
New_accounts
Selfdestruct_set
word256_to_nat
word160_to_nat
word256_to_int
word160_to_int
get_balance_int
get_nonce_int
  test_exec_loop
  get_gas  
  is_halted
  has_error
get_stack_list

get_balance
  
  get_pc
  get_gas
  get_call_depth
  get_gas_refund
  is_halted
  has_error
  get_logs_count
  get_return_data_size  
integer_of_nat
integer_of_int
in Haskell
module_name EVMRuntime
file "evm_runtime"
end