theory Bank
  imports Bank_Helpers
begin



definition inv :: "evm_state \<Rightarrow> address \<Rightarrow> bool" where
  "inv \<sigma> addr \<equiv> sum_storage (Storage (get_account \<sigma> addr)) \<le> Balance (get_account \<sigma> addr)"

lemma test_evm_step_invalid_inv:
  assumes exec: "step env \<sigma> = Done \<sigma>' FInvalid"
      and inv0: "inv \<sigma> addr"
  shows "inv \<sigma>' addr"
  using step_invalid_Accounts[OF exec] inv0
  by (simp add: inv_def)

lemma test_evm_step_reverts_inv:
  assumes exec: "step env \<sigma> = Done \<sigma>' (FReverts g rd)"
      and inv0: "inv \<sigma> addr"
  shows "inv \<sigma>' addr"
  using step_reverts_Accounts[OF exec] inv0
  by (simp add: inv_def)

consts bank_address :: address

(* bank_inv: the bank owes no more than it holds,
   the sum of all the balances it has recorded in its storage is at most
   the ether it actually holds. *)
abbreviation bank_inv :: "evm_state \<Rightarrow> bool" where
  "bank_inv \<sigma> \<equiv> inv \<sigma> bank_address"

(* terminates_safely: running the bank's code terminates
   (by halting, returning, reverting or failing) and in the final state the
   bank inv holds *)
abbreviation terminates_safely :: "evm_env \<Rightarrow> exec_state \<Rightarrow> bool" where
  "terminates_safely env s \<equiv> \<exists>s' fin. executes_to env s s' fin \<and> bank_inv s'"

(* ends in FInvalid (invalid instruction, out of gas, ...) or
   a REVERT carrying any gas and return data. *)
abbreviation execution_fails :: "final_state \<Rightarrow> bool" where
  "execution_fails fin \<equiv> fin = FInvalid \<or> (\<exists>g rd. fin = FReverts g rd)"

abbreviation withdraw_selector :: "evm_word" where "withdraw_selector \<equiv> 0x3ccfd60b"
abbreviation deposit_selector  :: "evm_word" where "deposit_selector  \<equiv> 0xd0e30db0"

abbreviation selector_of :: "evm_env \<Rightarrow> evm_word" where
  "selector_of env \<equiv>
     (word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                  (replicate 32 (0 :: 8 word))) :: evm_word) >> 224"

abbreviation has_selector :: "evm_env \<Rightarrow> bool" where
  "has_selector env \<equiv> \<not> (of_nat (length (Call_data env)) :: evm_word) < 4"

(* Storage slot of balances[addr]: Solidity maps mapping(address => uint256)
   entries to keccak256(key ++ slot). balances is slot 0, so we hash
   addr (padded to 32 bytes) followed by the 32-byte zero slot number. *)
definition balance_slot :: "address \<Rightarrow> evm_word" where
  "balance_slot addr =
     keccak (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                             255,255,255,255,255,255,255,255,255,255]
                                            :: 8 word list))
                                (ucast addr)) :: evm_word)
             @ word_rsplit (0 :: evm_word))"

abbreviation caller_balance :: "evm_env \<Rightarrow> exec_state \<Rightarrow> evm_word" where
  "caller_balance env sig0 \<equiv> get_storage_slot sig0 (Current_address env) (balance_slot (Caller_address env))"

lemma inv_Accounts_indep:
  "Accounts \<sigma>' = Accounts \<sigma> \<Longrightarrow> bank_inv \<sigma>' = bank_inv \<sigma>"
  by (simp add: inv_def)

lemma inv_storage_slot_le_balance:
  assumes inv0: "inv \<sigma> addr"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma> addr)).
                          unat (the (fmlookup (Storage (get_account \<sigma> addr)) slot)))
                        < 2 ^ LENGTH(256)"
  shows "get_storage_slot \<sigma> addr key \<le> Balance (get_account \<sigma> addr)"
proof -
  define s where "s = Storage (get_account \<sigma> addr)"
  have bound: "sum_storage s \<le> Balance (get_account \<sigma> addr)"
    using inv0 by (simp add: inv_def s_def)
  show ?thesis
  proof (cases "key \<in> fmdom' s")
    case True
    then have slot_eq: "get_storage_slot \<sigma> addr key = the (fmlookup s key)"
      by (force simp: s_def fmlookup_dom'_iff)
    have "get_storage_slot \<sigma> addr key \<le> sum_storage s"
      unfolding slot_eq sum_storage_def
      using word_sum_member_le[OF finite_fmdom' True no_overflow[folded s_def]] by simp
    with bound show ?thesis by simp
  next
    case False
    then show ?thesis
      by (simp add: s_def fmlookup_dom'_iff)
  qed
qed

lemma set_storage_slot_add_preserves_inv:
  fixes \<sigma> :: exec_state and addr :: address and slot v :: "256 word"
  assumes inv0: "bank_inv \<sigma>"
      and no_overflow: "(\<Sum>i \<in> fmdom' (Storage (get_account \<sigma> addr)).
                           unat (the (fmlookup (Storage (get_account \<sigma> addr)) i))) < 2 ^ LENGTH(256)"
      and no_wrap: "\<not> get_storage_slot \<sigma> addr slot > get_storage_slot \<sigma> addr slot + v"
      and bank_balance_includes_call_value: "unat (sum_storage (Storage (get_account \<sigma> addr))) + unat v
                     \<le> unat (Balance (get_account \<sigma> addr))"
  shows "bank_inv (set_storage_slot \<sigma> addr slot (get_storage_slot \<sigma> addr slot + v))"
proof -
  define \<sigma>' where "\<sigma>' = set_storage_slot \<sigma> addr slot (get_storage_slot \<sigma> addr slot + v)"
  have bal_indep: "Balance (get_account \<sigma>' bank_address) = Balance (get_account \<sigma> bank_address)"
    unfolding \<sigma>'_def by (rule get_account_balance_set_storage_slot_indep)
  show ?thesis
    unfolding \<sigma>'_def[symmetric] inv_def
  proof (cases "addr = bank_address")
    case True
    have acc_addr: "get_account \<sigma>' bank_address
                  = (get_account \<sigma> bank_address)\<lparr>Storage := fmupd slot (get_storage_slot \<sigma> bank_address slot + v)
                                                              (Storage (get_account \<sigma> bank_address))\<rparr>"
      unfolding \<sigma>'_def True[symmetric] by (simp add: Let_def)
    have bal_eq: "get_storage_slot \<sigma> bank_address slot
                = (case fmlookup (Storage (get_account \<sigma> bank_address)) slot of None \<Rightarrow> 0 | Some val \<Rightarrow> val)"
      by simp
    have bound_lt: "unat (Balance (get_account \<sigma> bank_address)) < 2 ^ LENGTH(256)"
      using unat_lt2p by blast
    have upd_le: "unat (sum_storage (fmupd slot (get_storage_slot \<sigma> bank_address slot + v)
                                        (Storage (get_account \<sigma> bank_address))))
                \<le> unat (Balance (get_account \<sigma> bank_address))"
      using sum_storage_upd_add_le[OF no_overflow[unfolded True] bal_eq no_wrap[unfolded True]
              bank_balance_includes_call_value[unfolded True] bound_lt] .
    have "sum_storage (Storage (get_account \<sigma>' bank_address))
        = sum_storage (fmupd slot (get_storage_slot \<sigma> bank_address slot + v) (Storage (get_account \<sigma> bank_address)))"
      using acc_addr by simp
    then have "unat (sum_storage (Storage (get_account \<sigma>' bank_address))) \<le> unat (Balance (get_account \<sigma> bank_address))"
      using upd_le by simp
    then have "sum_storage (Storage (get_account \<sigma>' bank_address)) \<le> Balance (get_account \<sigma> bank_address)"
      by (simp add: word_le_nat_alt)
    then show "sum_storage (Storage (get_account \<sigma>' bank_address)) \<le> Balance (get_account \<sigma>' bank_address)"
      using bal_indep by simp
  next
    case False
    have "get_account \<sigma>' bank_address = get_account \<sigma> bank_address"
      unfolding \<sigma>'_def by (simp add: Let_def False)
    then show "sum_storage (Storage (get_account \<sigma>' bank_address)) \<le> Balance (get_account \<sigma>' bank_address)"
      using inv0 unfolding inv_def by simp
  qed
qed

lemma set_storage_slot_zero_preserves_inv:
  fixes \<sigma> :: exec_state and addr :: address and slot :: "256 word"
  assumes inv0: "bank_inv \<sigma>"
      and no_overflow: "(\<Sum>i \<in> fmdom' (Storage (get_account \<sigma> addr)).
                           unat (the (fmlookup (Storage (get_account \<sigma> addr)) i))) < 2 ^ LENGTH(256)"
  shows "bank_inv (set_storage_slot \<sigma> addr slot 0)"
proof -
  define \<sigma>' where "\<sigma>' = set_storage_slot \<sigma> addr slot 0"
  have bal_indep: "Balance (get_account \<sigma>' bank_address) = Balance (get_account \<sigma> bank_address)"
    unfolding \<sigma>'_def by (rule get_account_balance_set_storage_slot_indep)
  show ?thesis
    unfolding \<sigma>'_def[symmetric] inv_def
  proof (cases "addr = bank_address")
    case True
    have acc_addr: "get_account \<sigma>' bank_address
                  = (get_account \<sigma> bank_address)\<lparr>Storage := fmupd slot 0 (Storage (get_account \<sigma> bank_address))\<rparr>"
      unfolding \<sigma>'_def True[symmetric] by (simp add: Let_def)
    have "sum_storage (Storage (get_account \<sigma>' bank_address))
        = sum_storage (fmupd slot 0 (Storage (get_account \<sigma> bank_address)))"
      using acc_addr by simp
    also have "\<dots> \<le> sum_storage (Storage (get_account \<sigma> bank_address))"
      using sum_storage_upd_zero_le[OF no_overflow[unfolded True]] .
    also have "\<dots> \<le> Balance (get_account \<sigma> bank_address)"
      using inv0 unfolding inv_def .
    also have "\<dots> = Balance (get_account \<sigma>' bank_address)"
      using bal_indep by simp
    finally show "sum_storage (Storage (get_account \<sigma>' bank_address)) \<le> Balance (get_account \<sigma>' bank_address)" .
  next
    case False
    have "get_account \<sigma>' bank_address = get_account \<sigma> bank_address"
      unfolding \<sigma>'_def by (simp add: Let_def False)
    then show "sum_storage (Storage (get_account \<sigma>' bank_address)) \<le> Balance (get_account \<sigma>' bank_address)"
      using inv0 unfolding inv_def by simp
  qed
qed

lemma continues_to_executes_to_inv_gen:
  assumes "continues_to env \<sigma> \<sigma>'"
      and "\<exists>sigF fin. executes_to env \<sigma>' sigF fin \<and> bank_inv sigF"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
  using assms continues_to_executes_to by blast

lemma continues_to_executes_to_reverts_inv:
  assumes "continues_to env \<sigma> \<sigma>'"
      and "\<exists>sigF g. executes_to env \<sigma>' sigF (FReverts g []) \<and> bank_inv sigF"
  shows "\<exists>sigF g. executes_to env \<sigma> sigF (FReverts g []) \<and> bank_inv sigF"
  using assms continues_to_executes_to by fast

lemma continues_to_executes_to_inv_halted:
  assumes "continues_to env \<sigma> \<sigma>'"
      and "\<exists>sigF. executes_to env \<sigma>' sigF FHalted \<and> bank_inv sigF"
  shows "\<exists>sigF. executes_to env \<sigma> sigF FHalted \<and> bank_inv sigF"
  using assms continues_to_executes_to by blast

lemma exec_call_inv:
  assumes call_eq: "step env \<sigma> = Call env' \<sigma>_call frame"
      and callee: "executes_to env' \<sigma>_call \<sigma>_ret fin_call"
      and cont: "\<exists>sigF. executes_to (Saved_env frame)
                           (restore_caller_state (Saved_state frame) frame \<sigma>_ret fin_call)
                           sigF FHalted \<and> bank_inv sigF"
  shows "\<exists>sigF. executes_to env \<sigma> sigF FHalted \<and> bank_inv sigF"
  using cont
  apply (elim exE conjE)
  apply (rule exI, rule conjI)
   apply (rule exec_call[OF call_eq callee])
   apply assumption
  apply assumption
  done

lemma exec_call_inv_gen:
  assumes call_eq: "step env \<sigma> = Call env' \<sigma>_call frame"
      and callee: "executes_to env' \<sigma>_call \<sigma>_ret fin_call"
      and cont: "\<exists>sigF fin. executes_to (Saved_env frame)
                           (restore_caller_state (Saved_state frame) frame \<sigma>_ret fin_call)
                           sigF fin \<and> bank_inv sigF"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
  using cont
  apply (elim exE conjE)
  apply (rule exI, rule exI, rule conjI)
   apply (rule exec_call[OF call_eq callee])
   apply assumption
  apply assumption
  done

lemma exists_reverts_to_exists_fin:
  assumes "\<exists>sigF g. executes_to env \<sigma> sigF (FReverts g []) \<and> bank_inv sigF"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
  using assms by blast

lemma exists_reverts_rd_to_exists_fin:
  assumes "\<exists>sigF g rd. executes_to env \<sigma> sigF (FReverts g rd) \<and> bank_inv sigF"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
  using assms by blast

lemma exists_halts_to_exists_fin:
  assumes "\<exists>sigF. executes_to env \<sigma> sigF FHalted \<and> bank_inv sigF"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
  using assms by blast

lemma continues_to_executes_to_invalid_inv:
  assumes "continues_to env \<sigma> \<sigma>'"
      and "\<exists>sigF. executes_to env \<sigma>' sigF FInvalid \<and> bank_inv sigF"
  shows "\<exists>sigF. executes_to env \<sigma> sigF FInvalid \<and> bank_inv sigF"
  using assms continues_to_executes_to by fast

lemma continues_to_executes_to_reverts_rd_inv:
  assumes "continues_to env \<sigma> \<sigma>'"
      and "\<exists>sigF g rd. executes_to env \<sigma>' sigF (FReverts g rd) \<and> bank_inv sigF"
  shows "\<exists>sigF g rd. executes_to env \<sigma> sigF (FReverts g rd) \<and> bank_inv sigF"
  using assms continues_to_executes_to by fast


(*
  bank_code: the deployed bytecode of Bank:

    contract Bank {
      mapping(address => uint256) balances;

      function deposit() public payable {
        balances[msg.sender] = balances[msg.sender] + msg.value;
      }

      function withdraw() public {
        uint256 bal = balances[msg.sender];
        balances[msg.sender] = 0;
        msg.sender.transfer(bal);
      }
    }

  Compiler: solc 0.8.25, EVM version cancun .
  the latest compiler version (0.8.37) produces different yet semantically equivalent bytecode

  from compiler output to deployed code
    1. bank_constructor is solc's own init code
    2. constructor_env/constructor_state set up a minimal run
    3. post_constructor_state runs through exec_loop.
    4. post_constructor_code is the RETURN bytes

*)
definition bank_constructor :: "8 word list" where
  \<open>bank_constructor = hex_chars_to_bytes ''6080604052348015600e575f80fd5b5061023d8061001c5f395ff3fe608060405260043610610028575f3560e01c80633ccfd60b1461002c578063d0e30db014610042575b5f80fd5b348015610037575f80fd5b5061004061004c565b005b61004a610114565b005b5f805f3373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f205490505f805f3373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f20819055503373ffffffffffffffffffffffffffffffffffffffff166108fc8290811502906040515f60405180830381858888f19350505050158015610110573d5f803e3d5ffd5b5050565b345f803373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f205461015c91906101d4565b5f803373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f2081905550565b5f819050919050565b7f4e487b71000000000000000000000000000000000000000000000000000000005f52601160045260245ffd5b5f6101de8261019e565b91506101e98361019e565b9250828201905080821115610201576102006101a7565b5b9291505056fea2646970667358221220f52266df6ab19388ee7be5cbf4e0c9869b1aa9b87e48cbf877d4151ed36f0fda64736f6c63430008190033''\<close>

definition caller_addr :: address where
  "caller_addr = 0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"

definition contract_addr :: address where
  "contract_addr = 0xBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"

definition constructor_env :: evm_env where
  "constructor_env = \<lparr>
    Origin_address = caller_addr,
    Caller_address = caller_addr,
    Current_address = contract_addr,
    Code_address = contract_addr,
    Call_value = 0,
    Call_data = [],
    Static_call = False,
    Gas_price = 1,
    Gas_limit = 1000000,
    Schedule = CANCUN,
    Coinbase = 0,
    Timestamp = 0,
    Number = 0,
    Prevrandao = 0,
    Chain_id = 1,
    Base_fee = 0,
    Original_storage = (\<lambda>_. fmempty),
    Block_hashes = (\<lambda>_. None),
    Blob_hashes = [],
    Blob_base_fee = 0,
    Initial_gas = 1000000,
    Valid_jumpdests = compute_valid_jumpdests_list bank_constructor 0,
    Tx_creates_contract = True,
    Executing_code = IArray bank_constructor
  \<rparr>"

definition constructor_state :: evm_state where
  "constructor_state = \<lparr>
    Stack = [],
    Memory = fmempty,
    Memory_size = 0,
    Accounts = fmupd contract_addr \<lparr>
      Balance = 0,
      Storage = fmempty,
      Transient_storage = fmempty,
      Code = None,
      Nonce = 0
    \<rparr> fmempty,
    Accessed_addresses = {},
    Accessed_storage_keys = {||},
    Pc = 0,
    Gas = 1000000,
    Logs = [],
    Return_data = [],
    Call_depth = 0,
    Gas_refund = 0,
    New_accounts = {||},
    Selfdestruct_set = {||}
  \<rparr>"

definition post_constructor_state :: "evm_state \<times> final_state" where
  "post_constructor_state = exec_loop_exec constructor_env constructor_state []"

definition post_constructor_code :: "8 word list" where
  "post_constructor_code = Return_data (fst post_constructor_state)"

definition bank_code_bytes :: "8 word list" where
  bank_code_bytes_simp [simp]: "bank_code_bytes = [
      96, 128, 96, 64, 82, 96, 4, 54, 16, 97, 0, 40, 87, 95, 53,
      96, 224, 28, 128, 99, 60, 207, 214, 11, 20, 97, 0, 44, 87,
      128, 99, 208, 227, 13, 176, 20, 97, 0, 66, 87, 91, 95, 128,
      253, 91, 52, 128, 21, 97, 0, 55, 87, 95, 128, 253, 91, 80,
      97, 0, 64, 97, 0, 76, 86, 91, 0, 91, 97, 0, 74, 97, 1, 20,
      86, 91, 0, 91, 95, 128, 95, 51, 115, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 22, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 129, 82, 96, 32, 1, 144, 129, 82, 96, 32, 1, 95, 32,
      84, 144, 80, 95, 128, 95, 51, 115, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 22, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 129, 82, 96, 32, 1, 144, 129, 82, 96, 32, 1, 95, 32,
      129, 144, 85, 80, 51, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 97, 8, 252, 130, 144, 129, 21, 2, 144, 96, 64, 81,
      95, 96, 64, 81, 128, 131, 3, 129, 133, 136, 136, 241, 147,
      80, 80, 80, 80, 21, 128, 21, 97, 1, 16, 87, 61, 95, 128, 62,
      61, 95, 253, 91, 80, 80, 86, 91, 52, 95, 128, 51, 115, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 22, 115, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 22, 129, 82, 96, 32, 1, 144, 129,
      82, 96, 32, 1, 95, 32, 84, 97, 1, 92, 145, 144, 97, 1, 212,
      86, 91, 95, 128, 51, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 22,
      129, 82, 96, 32, 1, 144, 129, 82, 96, 32, 1, 95, 32, 129,
      144, 85, 80, 86, 91, 95, 129, 144, 80, 145, 144, 80, 86, 91,
      127, 78, 72, 123, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 82, 96, 17,
      96, 4, 82, 96, 36, 95, 253, 91, 95, 97, 1, 222, 130, 97, 1,
      158, 86, 91, 145, 80, 97, 1, 233, 131, 97, 1, 158, 86, 91,
      146, 80, 130, 130, 1, 144, 80, 128, 130, 17, 21, 97, 2, 1,
      87, 97, 2, 0, 97, 1, 167, 86, 91, 91, 146, 145, 80, 80, 86,
      254, 162, 100, 105, 112, 102, 115, 88, 34, 18, 32, 245, 34,
      102, 223, 106, 177, 147, 136, 238, 123, 229, 203, 244, 224,
      201, 134, 155, 26, 169, 184, 126, 72, 203, 248, 119, 212, 21,
      30, 211, 111, 15, 218, 100, 115, 111, 108, 99, 67, 0, 8, 25,
      0, 51]"

definition bank_code :: code where
  "bank_code = IArray bank_code_bytes"

lemma bank_code_matches_constructor_output:
  "bank_code = IArray post_constructor_code"
  by eval

definition bank_code_jumpdests :: "nat set" where
  "bank_code_jumpdests = compute_valid_jumpdests bank_code"

lemma bank_code_length [simp]:
  "IArray.length bank_code = 573"
  unfolding bank_code_def bank_code_bytes_simp by simp

lemma bank_code_list [simp]:
  "IArray.list_of bank_code = bank_code_bytes"
  unfolding bank_code_def by simp

lemma bank_code_bytes_nonempty [simp]:
  "bank_code_bytes \<noteq> []"
  by simp

declare word_rcat_def [simp]



(*
  Full block trace using EVM_CFG_AbstractStack.thy cfg_traces/generate_blocks,
  7 paths as its own chain of [start_pc-end_pc] block ranges.

  the dispatcher reads the 4-byte selector, compare it against each of the two
  functions
  13: withdraw()=0x3ccfd60b,
  29: deposit()=0xd0e30db0
  and jumps to whichever matches.
  no match, or calldata under 4 bytes, goes to block 40 and reverts

    path 1  (calldata < 4, revert before checking selector):
      0-12 -> 40-43

    path 5  (selector matches neither function, revert):
      0-12 -> 13-28 -> 29-39 -> 40-43

    withdraw() - selector 0x3ccfd60b
    path 4  (Call_value \<noteq> 0 - nonpayable guard, revert): - since it is not annotated with payable where msg.value from solidity is call_value here.
      0-12 -> 13-28 -> 44-51 -> 52-54
    path 2  (CALL fails - revert):
      0-12 -> 13-28 -> 44-51 -> 55-63 -> 76-252 (CALL) -> 253-264 -> 265-271
    path 3  (success - SLOAD, SSTORE 0, CALL succeeds, STOP):
      0-12 -> 13-28 -> 44-51 -> 55-63 -> 76-252 (CALL) -> 253-264 -> 272-275
      -> 64-65

    deposit() - selector 0xd0e30db0
    path 7  (success - SLOAD, checked add (no overflow), SSTORE, STOP): - solidity adds a checked add function for overflows
      0-12 -> 13-28 -> 29-39 -> 66-73 -> 276-347 -> 468-477 -> 414-422 ->
      478-488 -> 414-422 -> 489-504 -> 513-518 -> 348-413 -> 74-75
    path 6  (overflow - checked add, revert):
      0-12 -> 13-28 -> 29-39 -> 66-73 -> 276-347 -> 468-477 -> 414-422 ->
      478-488 -> 414-422 -> 489-504 -> 505-511 -> 423-467

  for all solidity compiled bytecode:
  it starts with free memory pointer setup - 0x00 0x20 are scratch space
  0x40 points to the next free memory space, assigned as 0x80 at the start
  0x60 is a zero spot never overwritten so its a safe zero value/reference

  it then checks for calldata \<ge> 4 bytes for the function selector

  there is also a checked add helper somewhere since solidity checks for overflows

*)

(*

value "cfg_traces (IArray bank_code_bytes) (generate_blocks (IArray bank_code_bytes)) 50"
from abstractstack file

"{[\<lparr>start_pc = 0, end_pc = 12, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 40, end_pc = 43, block_type = KindTerminal\<rparr>],
  [\<lparr>start_pc = 0, end_pc = 12, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 13, end_pc = 28, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 44, end_pc = 51, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 55, end_pc = 63, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 76, end_pc = 252, block_type = KindExternalCall\<rparr>, \<lparr>start_pc = 253, end_pc = 264, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 265, end_pc = 271, block_type = KindTerminal\<rparr>],
  [\<lparr>start_pc = 0, end_pc = 12, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 13, end_pc = 28, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 44, end_pc = 51, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 55, end_pc = 63, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 76, end_pc = 252, block_type = KindExternalCall\<rparr>, \<lparr>start_pc = 253, end_pc = 264, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 272, end_pc = 275, block_type = KindJump\<rparr>, \<lparr>start_pc = 64, end_pc = 65, block_type = KindTerminal\<rparr>],
  [\<lparr>start_pc = 0, end_pc = 12, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 13, end_pc = 28, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 44, end_pc = 51, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 52, end_pc = 54, block_type = KindTerminal\<rparr>],
  [\<lparr>start_pc = 0, end_pc = 12, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 13, end_pc = 28, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 29, end_pc = 39, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 40, end_pc = 43, block_type = KindTerminal\<rparr>],
  [\<lparr>start_pc = 0, end_pc = 12, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 13, end_pc = 28, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 29, end_pc = 39, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 66, end_pc = 73, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 276, end_pc = 347, block_type = KindJump\<rparr>, \<lparr>start_pc = 468, end_pc = 477, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 414, end_pc = 422, block_type = KindJump\<rparr>, \<lparr>start_pc = 478, end_pc = 488, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 414, end_pc = 422, block_type = KindJump\<rparr>, \<lparr>start_pc = 489, end_pc = 504, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 505, end_pc = 511, block_type = KindJump\<rparr>, \<lparr>start_pc = 423, end_pc = 467, block_type = KindTerminal\<rparr>],
  [\<lparr>start_pc = 0, end_pc = 12, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 13, end_pc = 28, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 29, end_pc = 39, block_type = KindJumpi\<rparr>, \<lparr>start_pc = 66, end_pc = 73, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 276, end_pc = 347, block_type = KindJump\<rparr>, \<lparr>start_pc = 468, end_pc = 477, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 414, end_pc = 422, block_type = KindJump\<rparr>, \<lparr>start_pc = 478, end_pc = 488, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 414, end_pc = 422, block_type = KindJump\<rparr>, \<lparr>start_pc = 489, end_pc = 504, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 513, end_pc = 518, block_type = KindJump\<rparr>, \<lparr>start_pc = 348, end_pc = 413, block_type = KindJump\<rparr>,
   \<lparr>start_pc = 74, end_pc = 75, block_type = KindTerminal\<rparr>]}"
  :: "basic_block list set"
*)

end
