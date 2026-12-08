theory EVM_Export
  imports EVM_Execution Execution_Proof "HOL-Library.Code_Target_Numeral"
"HOL-Library.Code_Abstract_Char" "HOL-Library.RBT_Mapping"
begin


(* code_module generates dummy file, no way to generate an import without creating a file i think
   however, you can embed the haskell code within isabelle as a code module, see IArray.thy
   subsection on code generation for haskell
*)

code_printing
  code_module EvmHash \<rightharpoonup> (Haskell) "import qualified EvmHash"

code_printing
  constant keccak \<rightharpoonup> (Haskell)
    "(\\xs -> int'_to'_word256 (Int'_of'_integer (EvmHash.keccak256 (map (integer'_of'_int . word8'_to'_int) xs))))"

code_printing
  constant rlp_encode \<rightharpoonup> (Haskell)
    "(\\xss -> map int'_to'_word8 (map Int'_of'_integer (EvmHash.rlpEncodeBytesList (map (map (integer'_of'_int . word8'_to'_int)) xss))))"
(*have to coerce the types to match*)

definition test_exec_loop where "test_exec_loop = exec_loop"
definition test_exec_loop_trace where "test_exec_loop_trace = exec_loop_trace"
definition test_exec_loop_exec where "test_exec_loop_exec = exec_loop_exec"
definition test_exec_loop_trace_exec where "test_exec_loop_trace_exec = exec_loop_trace_exec"
definition test_step where "test_step = step"
definition test_exec_loop_with_calls where "test_exec_loop_with_calls = exec_loop_stepwise"
definition test_CREATE_op where "test_CREATE_op = CREATE_op"
definition test_CREATE2_op where "test_CREATE2_op = CREATE2_op"
definition test_KECCAK256_op where "test_KECCAK256_op = KECCAK256_op"
definition test_EXTCODEHASH_op where "test_EXTCODEHASH_op = EXTCODEHASH_op"
definition test_restore_caller_state where "test_restore_caller_state = restore_caller_state"
definition test_execute_mnemonic where "test_execute_mnemonic = execute_mnemonic"
definition test_mnemonic_to_opcode_entry where "test_mnemonic_to_opcode_entry = mnemonic_to_opcode_entry"
definition test_address_generator_all_opcodes where "test_address_generator_all_opcodes = all_opcodes"
definition test_address_generator_byte_to_opcode where "test_address_generator_byte_to_opcode = byte_to_opcode"
definition test_evm_get_current_instruction where "test_evm_get_current_instruction = get_current_instruction"
definition test_address_generator_mnemonics_to_bytes where "test_address_generator_mnemonics_to_bytes = mnemonics_to_bytes"
definition test_str_to_mnemonics where "test_str_to_mnemonics = str_to_mnemonics"
definition test_exec_loop_old where "test_exec_loop_old = exec_loop_old"
definition test_compute_create_addr where "test_compute_create_addr = compute_create_addr"
definition test_compute_create2_addr where "test_compute_create2_addr = compute_create2_addr"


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

definition is_halted :: "final_state \<Rightarrow> bool" where
  "is_halted fin = (case fin of FHalted \<Rightarrow> True | FReturns _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

definition has_error :: "final_state \<Rightarrow> bool" where
  "has_error fin = (fin = FInvalid)"

definition is_reverted :: "final_state \<Rightarrow> bool" where
  "is_reverted fin = (case fin of FReverts _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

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
     fold (\<lambda>k s'. fmupd k (the (fmlookup s k)) s')
          (sorted_list_of_fset (fmdom s))
          fmempty"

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
              (exec_result, fin) = test_exec_loop env \<sigma>D_warm [];
              \<comment> \<open> top_level_cleanup (called within exec_loop) already: zeroed gas for FInvalid,
                   deployed contract code for FHalted, and handled EIP-3541 (returning FInvalid) \<close>
              success = (fin \<noteq> FInvalid);

              \<comment> \<open> Revert to state before execution if creation failed \<close>
              \<sigma>E =
                (if success then
                   \<comment> \<open> Code already deployed by top_level_cleanup within exec_loop \<close>
                   exec_result
                 else
                   \<comment> \<open> On failure, revert accounts to state before execution (but keep nonce increment) \<close>
                   let
                     \<comment> \<open> Keep the incremented nonce and empty contract account \<close>
                     failed_contract = empty_account\<lparr>Nonce := 1, Balance := 0\<rparr>;
                     \<sigma>_reverted = exec_result\<lparr>Accounts := Accounts \<sigma>C\<rparr>;

                    \<comment> \<open> Restore balance to sender \<close>
                     sender_account = get_account \<sigma>_reverted sender;
                     restored_sender = sender_account\<lparr>Balance := Balance sender_account + call_value_val\<rparr>;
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

              (exec_result, fin) = test_exec_loop env \<sigma>B_warm []
            in
              \<comment> \<open> Revert on failure (error or revert) \<close>
              if fin = FInvalid \<or> (case fin of FReverts _ _ \<Rightarrow> True | _ \<Rightarrow> False) then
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



definition make_run_trace where
  "make_run_trace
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
              (exec_result, fin, trace_lst) = test_exec_loop_trace env \<sigma>D_warm [] [];
              \<comment> \<open> top_level_cleanup (called within exec_loop_trace) already: zeroed gas for FInvalid,
                   deployed contract code for FHalted, and handled EIP-3541 (returning FInvalid) \<close>
              success = (fin \<noteq> FInvalid);

              \<comment> \<open> Revert to state before execution if creation failed \<close>
              \<sigma>E =
                (if success then
                   \<comment> \<open> Code already deployed by top_level_cleanup within exec_loop \<close>
                   exec_result
                 else
                   \<comment> \<open> On failure, revert accounts to state before execution (but keep nonce increment) \<close>
                   let
                     \<comment> \<open> Keep the incremented nonce and empty contract account \<close>
                     failed_contract = empty_account\<lparr>Nonce := 1, Balance := 0\<rparr>;
                     \<sigma>_reverted = exec_result\<lparr>Accounts := Accounts \<sigma>C\<rparr>;

                    \<comment> \<open> Restore balance to sender \<close>
                     sender_account = get_account \<sigma>_reverted sender;
                     restored_sender = sender_account\<lparr>Balance := Balance sender_account + call_value_val\<rparr>;
                     \<sigma>_sender_restored = set_account \<sigma>_reverted sender restored_sender;
                     \<sigma>_with_failed = set_account \<sigma>_sender_restored new_contract_addr failed_contract
                   in \<sigma>_with_failed)
            in
              (\<sigma>E, trace_lst)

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

              (exec_result, fin, trace_lst) = test_exec_loop_trace env \<sigma>B_warm [] []
            in
              \<comment> \<open> Revert on failure (error or revert) \<close>
              if fin = FInvalid \<or> (case fin of FReverts _ _ \<Rightarrow> True | _ \<Rightarrow> False) then
                let
                  \<sigma>_reverted = exec_result\<lparr>Accounts := Accounts \<sigma>B\<rparr>;
                  sender_account = get_account \<sigma>_reverted sender;
                  restored_sender = sender_account\<lparr>Balance := Balance sender_account + call_value_val\<rparr>;
                  \<sigma>_final = set_account \<sigma>_reverted sender restored_sender
                in
                  (\<sigma>_final, trace_lst)
              else
                (exec_result, trace_lst)
)
     in
       (finalize_balances sender coinbase_addr gas_price_val base_fee_val gas_allocated intrinsic (fst result), intrinsic, snd result)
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
make_run_trace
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
  is_reverted
get_stack_list

get_balance

  get_pc
  get_gas
  get_call_depth
  get_gas_refund
  is_halted
  has_error
  is_reverted
  get_logs_count
  get_return_data_size
integer_of_nat
integer_of_int
in Haskell
module_name EVMRuntime
file "evm_runtime"
end
