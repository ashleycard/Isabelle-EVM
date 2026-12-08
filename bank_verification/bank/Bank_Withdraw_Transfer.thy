theory Bank_Withdraw_Transfer
  imports Bank_Withdraw_Nonpayable_Revert
begin

(* reuses bank_prologue and bank_selector1_matched from withdraw_nonpayable_revert*)

(* 44 -> 55: same as bank_withdraw_nonpayable_guard but
   JUMPI taken instead since Call_value = 0, *)
lemma bank_withdraw_nonpayable_guard_ok:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc44: "Pc \<sigma> = 44" and stk44: "Stack \<sigma> = [sel]"
      and gas44: "Gas \<sigma> \<ge> 22"
      and cval_eq0: "Call_value env = 0"
      and jd55: "55 \<in> Valid_jumpdests env"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Stack := [Call_value env, sel], Gas := Gas \<sigma> - 22, Pc := 55\<rparr>)"
  apply (rule continues_step)
   apply (rule jumpdest_step)
      apply (auto simp add: exec_code pc44 stk44 gas_cost_defs)
  subgoal using gas44 by simp
  apply (rule continues_step)
   apply (rule callvalue_step)
       apply (auto simp add: stk44 exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas44 by simp
  apply (rule continues_step)
   apply (rule dup1_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas44 by simp
  apply (rule continues_step)
   apply (rule iszero_step)
       apply (auto simp add: exec_code cval_eq0 gas_cost_defs)
  subgoal using gas44 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas44 by simp
  apply (rule continues_step)
  apply (rule jumpi_taken_step)
       apply (auto simp add: exec_code cval_eq0 jd55 gas_cost_defs continues_refl)
  subgoal using gas44 by simp
  done

declare step.simps [simp del]
declare get_storage_slot.simps [simp del]
declare get_account.simps [simp del]
declare set_account.simps [simp del]
declare set_balance.simps [simp del]
declare memory_read.simps [simp del]
declare mem_read_byte.simps [simp del]
declare memory_write.simps [simp del]

definition iszero_of :: "evm_word \<Rightarrow> evm_word" where
  "iszero_of x \<equiv> if x = 0 then 1 else 0"

lemma iszero_of_eq:
  "(if x = (0 :: evm_word) then 1 else 0) = iszero_of x"
  by (simp add: iszero_of_def)



(* 55 -> 76: JUMPDEST/POP/PUSH2 64/PUSH2 76/JUMP. *)
lemma bank_withdraw_jump:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and gas55: "Gas \<sigma> \<ge> 17"
      and jd76: "76 \<in> Valid_jumpdests env"
  shows "continues_to env \<sigma> (\<sigma>\<lparr>Stack := [64, sel], Gas := Gas \<sigma> - 17, Pc := 76\<rparr>)"
  apply (rule continues_step)
   apply (rule jumpdest_step)
      apply (auto simp add: exec_code pc55 gas_cost_defs)
  subgoal using gas55 by simp
  apply (rule continues_step)
   apply (rule pop_step)
      apply (auto simp add: exec_code stk55 gas_cost_defs)
  subgoal using gas55 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas55 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas55 by simp
  apply (rule continues_step)
  apply (rule jump_step)
       apply (auto simp add: exec_code jd76 gas_cost_defs continues_refl)
  subgoal using gas55 by simp
  done

(*
  76 -> 141: computes balances[msg.sender]'s slot and SLOADs it.

  split it into two lemmas because the terms get too big and causes slow simp
  due to memory update stuff
  mask since evm words are 256 words and addresses are 160 word
    76-137 (mask+mstore): mask caller mem write + slot index mem write,
           stopping before KECCAK
             \<rightarrow> bank_withdraw_sload_mask
    137-141 (keccak+sload+swap+pop)
             \<rightarrow> bank_withdraw_sload_read

  together into bank_withdraw_sload.
*)

lemma bank_withdraw_sload_mask:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc76: "Pc \<sigma> = 76" and stk76: "Stack \<sigma> = [64, sel]"
      and mem76: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and gas76: "Gas \<sigma> \<ge> 2251"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96, Stack := [0, 64, 0, 64, sel], Gas := Gas \<sigma> - 51, Pc := 137\<rparr>)"
   apply (rule continues_step)
    apply (rule jumpdest_step)
       apply (auto simp add: exec_code pc76 gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: stk76 exec_code op_available max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code stk76 max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule caller_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem76 gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem76 gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
   apply (rule push0_step)
       apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs
                              continues_refl)
   subgoal using gas76 by simp
  done

lemma bank_withdraw_sload_read:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc137: "Pc \<sigma> = 137" and stk137: "Stack \<sigma> = [0, 64, 0, 64, sel]"
      and mem137: "Memory_size \<sigma> = 96"
      and gas137: "Gas \<sigma> \<ge> 2200"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Accessed_storage_keys :=
                finsert (Current_address env, keccak (memory_read 0 64 (Memory \<sigma>)))
                        (Accessed_storage_keys \<sigma>),
              Stack := [get_storage_slot \<sigma> (Current_address env)
                          (keccak (memory_read 0 64 (Memory \<sigma>))), 64, sel],
              Memory_size := 96,
              Gas := Gas \<sigma> - (47 + (if is_storage_warm \<sigma> (Current_address env)
                                         (keccak (memory_read 0 64 (Memory \<sigma>)))
                                     then G_warmaccess else G_coldsload)),
              Pc := 141\<rparr>)"
  apply (rule continues_step)
   apply (rule keccak256_step)
      apply (auto simp add: exec_code pc137 stk137 mem137 gas_cost_defs
                   split del: if_split)
  subgoal using gas137 by simp
    apply (rule continues_step)
     apply (rule sload_step)
        apply (simp add: exec_code)
       apply simp
      apply simp
     apply simp
    apply (rule refl)
    subgoal using gas137 by (auto simp add: gas_cost_defs)
    apply (rule continues_step)
     apply (rule swap1_step)
        apply (simp add: exec_code)
       apply simp
      apply simp
     subgoal using gas137 by (auto simp add: gas_cost_defs)
    apply simp
    apply (rule continues_step)
     apply (rule pop_step)
        apply (simp add: exec_code)
       apply simp
      apply simp
     subgoal using gas137 by (auto simp add: gas_cost_defs)
    apply simp
    apply simp
    apply (subst get_storage_slot_Accounts_indep)
     apply simp
     apply (auto simp add: is_storage_warm_def gas_cost_defs  intro: continues_refl_eq)
     apply (simp add: get_storage_slot.simps get_account.simps continues_refl_eq)
     done


(* The storage key of balances as the code computes it: KECCAK256
   of (masked caller ++ 0) *)
abbreviation withdraw_key :: "evm_env \<Rightarrow> (nat, 8 word) fmap \<Rightarrow> evm_word" where
  "withdraw_key env mem \<equiv>
     keccak (memory_read 0 64
       (memory_write 32 (word_rsplit (0 :: evm_word))
         (memory_write 0
           (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                            255,255,255,255,255,255,255,255,255,255]
                                           :: 8 word list))
                         (ucast (Caller_address env))) :: evm_word))
           mem)))"

lemma withdraw_key_eq_balance_slot:
  "withdraw_key env mem = balance_slot (Caller_address env)"
  unfolding balance_slot_def
  apply (rule arg_cong[where f = keccak])
  apply (rule memory_read_0_64_write_indep)
   apply (simp add: length_word_rsplit_evm_word_to_bytes)
  apply (simp add: length_word_rsplit_evm_word_to_bytes)
  done

lemma set_storage_slot_Accounts_indep:
  assumes "Accounts \<sigma>' = Accounts \<sigma>"
  shows "Accounts (set_storage_slot \<sigma>' addr slot val)
       = Accounts (set_storage_slot \<sigma> addr slot val)"
  by (simp only: set_storage_slot_accounts_eq get_account_Accounts_indep[OF assms] assms)

lemma bank_withdraw_sstore_reaches:
  fixes env :: evm_env and \<sigma> :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc141: "Pc \<sigma> = 141" and stk141: "Stack \<sigma> = [bal, 64, sel]"
      and mem141: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and gas141: "Gas \<sigma> \<ge> 22300"
  shows "\<exists>key. key = withdraw_key env (Memory \<sigma>) \<and> continues_to env \<sigma>
           (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96, Stack := [key, 0, 0, bal, 64, sel],
              Gas := Gas \<sigma> - 98, Pc := 204\<rparr>)"
  apply (rule exI)
  apply (rule conjI)
   apply (rule refl)
  apply (rule continues_step)
   apply (rule push0_step)
      using assms apply (auto simp add: exec_code pc141 op_available max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup1_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule push0_step)
      apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule caller_step)
     apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule push20_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule and_step)
     apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule push20_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule and_step)
     apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup2_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule mstore_step)
     apply (auto simp add: exec_code mem141 gas_cost_defs)
  apply (rule continues_step)
   apply (rule push1_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule add_step)
     apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule swap1_step)
     apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup2_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule mstore_step)
     apply (auto simp add: exec_code mem141 gas_cost_defs)
  apply (rule continues_step)
   apply (rule push1_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule add_step)
     apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule push0_step)
      apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule keccak256_step)
     apply (auto simp add: exec_code mem141 gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup2_step)
      apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule swap1_step)
           apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_refl)
  done

(* 204 -> 206: SSTOREs the same slot to 0,
   over bal the SLOAD  result *)
lemma bank_withdraw_sstore:
  fixes env :: evm_env and \<sigma> :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc141: "Pc \<sigma> = 141" and stk141: "Stack \<sigma> = [bal, 64, sel]"
      and mem141: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static_ok: "\<not> Static_call env"
      and gas141: "Gas \<sigma> \<ge> 22300"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and>
           Accounts \<sigma>' = Accounts (set_storage_slot \<sigma> (Current_address env)
                                      (withdraw_key env (Memory \<sigma>)) 0) \<and>
           ((\<exists>key. Accounts \<sigma>' = Accounts (set_storage_slot \<sigma> (Current_address env) key 0)) \<and>
             Pc \<sigma>' = 206 \<and> Stack \<sigma>' = [bal, 64, sel] \<and> Memory_size \<sigma>' = 96 \<and>
             Call_depth \<sigma>' = Call_depth \<sigma> \<and>
             Balance (get_account \<sigma>' (Current_address env))
               = Balance (get_account \<sigma> (Current_address env))) \<and>
             Gas \<sigma>' \<ge> Gas \<sigma> - 22200"
proof -
  obtain key where key_eq: "key = withdraw_key env (Memory \<sigma>)"
      and reach1: "continues_to env \<sigma>
           (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96, Stack := [key, 0, 0, bal, 64, sel],
              Gas := Gas \<sigma> - 98, Pc := 204\<rparr>)"
    using bank_withdraw_sstore_reaches[OF exec_code pc141 stk141 mem141 op_available gas141]
    by blast
  define \<tau> where "\<tau> = \<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96, Stack := [key, 0, 0, bal, 64, sel],
              Gas := Gas \<sigma> - 98, Pc := 204\<rparr>"
  have reach1': "continues_to env \<sigma> \<tau>"
    using reach1 unfolding \<tau>_def .
  have stk204: "Stack \<tau> = [key, 0, 0, bal, 64, sel]"
   and pc204: "Pc \<tau> = 204" and mem204: "Memory_size \<tau> = 96" and acc204: "Accounts \<tau> = Accounts \<sigma>"
   and cd204: "Call_depth \<tau> = Call_depth \<sigma>" and gas204: "Gas \<tau> \<ge> Gas \<sigma> - 98"
    unfolding \<tau>_def by simp_all
  define \<tau>a where "\<tau>a = set_storage_slot \<tau> (Current_address env) key 0
      \<lparr>Stack := [0, bal, 64, sel],
         Gas := Gas \<tau> - gas_SSTORE_cost 0 (get_storage_slot \<tau> (Current_address env) key)
                         (get_original_storage_slot env (Current_address env) key)
                         (is_storage_warm \<tau> (Current_address env) key),
         Gas_refund := (let current = get_storage_slot \<tau> (Current_address env) key;
                             orig = get_original_storage_slot env (Current_address env) key;
                             r = int (Gas_refund \<tau>) + sstore_gas_refund 0 current orig
                         in if r < 0 then 0 else nat r),
         Accessed_storage_keys := finsert (Current_address env, key) (Accessed_storage_keys \<tau>),
         Pc := Pc \<tau> + 1\<rparr>"
  define \<sigma>' where "\<sigma>' = \<tau>a\<lparr>Stack := [bal, 64, sel], Gas := Gas \<tau>a - G_base, Pc := Pc \<tau>a + 1\<rparr>"
  have step_chain: "continues_to env \<sigma> \<sigma>'"
    apply (rule continues_to_trans[OF reach1'])
    unfolding \<sigma>'_def \<tau>a_def
    apply (rule continues_step)
     apply (rule sstore_step)
        apply (simp add: exec_code)
       apply (simp add: pc204)
      apply (simp add: pc204)
     apply (simp add: static_ok)
    apply (simp add: stk204)
    subgoal using gas141 gas204 by linarith
   apply (rule refl)
   subgoal apply (rule order_trans[OF sstore_cost_le])
     using gas141 gas204 by linarith
  apply (rule refl)
    apply (rule continues_step)
     apply (rule pop_step)
        apply (simp add: exec_code)
       apply (simp add: pc204)
      apply (simp add: pc204)
     subgoal using gas141 gas204 by (auto simp add: gas_cost_defs)
    apply simp
   apply (rule continues_refl)
   done
  have acc_new: "Accounts \<sigma>' = Accounts (set_storage_slot \<sigma> (Current_address env)
                                            (withdraw_key env (Memory \<sigma>)) 0)"
  proof -
    have "Accounts \<sigma>' = Accounts (set_storage_slot \<tau> (Current_address env) key 0)"
      unfolding \<sigma>'_def \<tau>a_def by (simp del: set_storage_slot.simps)
    also have "\<dots> = Accounts (set_storage_slot \<sigma> (Current_address env) key 0)"
      by (rule set_storage_slot_Accounts_indep[OF acc204])
    finally show ?thesis using key_eq by simp
  qed
  show ?thesis
    apply (rule exI[of _ \<sigma>'], rule conjI)
     apply (rule step_chain)
    apply (rule conjI)
     apply (rule acc_new)
    apply (rule conjI)
     subgoal
       unfolding \<sigma>'_def \<tau>a_def
       apply (simp split del: if_split
                   add: Let_def set_account.simps
                        get_account.simps
                        get_account_balance_set_storage_slot_indep[unfolded get_account.simps]
                        set_storage_slot_memory_size_indep
                        set_storage_slot_call_depth_indep
                        set_storage_slot_accounts_eq
                        acc204 cd204 pc204 mem204
                   del: gas_SSTORE_cost.simps sstore_gas_refund.simps
                        set_storage_slot.simps)
       apply (rule exI, rule refl)
       done
    unfolding \<sigma>'_def \<tau>a_def
    apply (simp split del: if_split add: Let_def G_base_def
                 del: gas_SSTORE_cost.simps sstore_gas_refund.simps
                      set_storage_slot.simps)
     using gas141 gas204 apply (auto simp add: Let_def gas_cost_defs)
    done
qed

(* static_call errors on SSTORE so *)
lemma bank_withdraw_sstore_static_invalid:
  fixes env :: evm_env and \<sigma> :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc141: "Pc \<sigma> = 141" and stk141: "Stack \<sigma> = [bal, 64, sel]"
      and mem141: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and gas141: "Gas \<sigma> \<ge> 22300"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and>
           step env \<sigma>' = Done \<sigma>' FInvalid \<and> Accounts \<sigma>' = Accounts \<sigma>"
proof -
  obtain key where reach0: "continues_to env \<sigma>
           (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96, Stack := [key, 0, 0, bal, 64, sel],
              Gas := Gas \<sigma> - 98, Pc := 204\<rparr>)"
    using bank_withdraw_sstore_reaches[OF exec_code pc141 stk141 mem141 op_available gas141]
    by blast
  define \<tau> where "\<tau> = \<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96, Stack := [key, 0, 0, bal, 64, sel],
              Gas := Gas \<sigma> - 98, Pc := 204\<rparr>"
  have reach1: "continues_to env \<sigma> \<tau>"
    using reach0 unfolding \<tau>_def .
  have stk204: "Stack \<tau> = [key, 0, 0, bal, 64, sel]"
   and pc204: "Pc \<tau> = 204" and mem204: "Memory_size \<tau> = 96" and acc204: "Accounts \<tau> = Accounts \<sigma>"
    unfolding \<tau>_def by simp_all
  have pc_ok: "\<not> IArray.length (get_current_code env \<tau>) \<le> Pc \<tau>"
    using exec_code pc204 by simp
  have decode: "get_current_instruction env \<tau> = Some SSTORE"
    using exec_code pc204 stk204
    unfolding get_current_instruction_def
    by simp
  have result: "execute_mnemonic SSTORE env \<tau> = Done \<tau> FInvalid"
    using static by simp
  have invalid: "step env \<tau> = Done \<tau> FInvalid"
    using exec_code pc_ok decode result
    by (simp add: step.simps Let_def)
  show ?thesis
    apply (rule exI, rule conjI)
     apply (rule reach1)
    using invalid acc204
    by simp
qed
(* 206 -> 252: goes to CALL arguments but stops before call_step *)

lemma bank_withdraw_call_prep_reaches_252:
  fixes env :: evm_env and \<sigma> :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc206: "Pc \<sigma> = 206" and stk206: "Stack \<sigma> = [bal, 64, sel]"
      and mem206: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and gas206: "Gas \<sigma> \<ge> 36700"
  shows "\<exists>\<sigma>2. continues_to env \<sigma> \<sigma>2 \<and>
           (Pc \<sigma>2 = 252 \<and>
             Stack \<sigma>2 =
               [iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, word_rcat (memory_read 64 32 (Memory \<sigma>)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>)),
                bal, iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, 64, sel] \<and>
             Memory_size \<sigma>2 = 96 \<and> Memory \<sigma>2 = Memory \<sigma> \<and> Accounts \<sigma>2 = Accounts \<sigma> \<and>
             Call_depth \<sigma>2 = Call_depth \<sigma> \<and> Gas \<sigma>2 \<ge> Gas \<sigma> - 66)"
proof -
  define \<sigma>2 where "\<sigma>2 = \<sigma>\<lparr>Memory_size := 96,
             Stack :=
               [iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, word_rcat (memory_read 64 32 (Memory \<sigma>)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>)),
                bal, iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, 64, sel],
             Gas := Gas \<sigma> - 66, Pc := 252\<rparr>"
  have step_chain: "continues_to env \<sigma> \<sigma>2"
    unfolding \<sigma>2_def
    apply (rule continues_step)
     apply (rule caller_step)
       apply (auto simp add: exec_code pc206 stk206 max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule push20_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule push2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup3_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule iszero_step)
       apply (auto simp add: exec_code gas_cost_defs iszero_of_eq)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule mul_step)
       apply (auto simp add: exec_code gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule push1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule mload_step)
       apply (auto simp add: exec_code mem206 gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule push0_step)
        apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule push1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule mload_step)
       apply (auto simp add: exec_code mem206 gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup4_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule sub_step)
       apply (auto simp add: exec_code gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup6_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup9_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp
    apply (rule continues_step)
     apply (rule dup9_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
    subgoal using gas206 by simp

     apply (rule continues_refl)
    done
  show ?thesis
    apply (rule exI[of _ \<sigma>2], rule conjI)
     apply (rule step_chain)
    unfolding \<sigma>2_def
    apply simp
    done
qed


(* 253 -> REVERT: call fail so the restored flag is 0 so the JUMPI at 264 is not
   taken, falling to 265-271 instead of jumping to 272.*)
lemma bank_withdraw_fail_resume:
  fixes env :: evm_env and \<sigma>' :: exec_state and mval bal sel :: evm_word and rdata :: "8 word list"
    and extra :: gas
  assumes exec_code: "Executing_code env = bank_code"
      and pc253: "Pc \<sigma>' = 253"
      and stk253: "Stack \<sigma>' =
             [0, mval, bal, iszero_of bal * 2300,
              and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                               255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                (ucast (Caller_address env)),
              bal, 64, sel]"
      and rdata253: "Return_data \<sigma>' = rdata"
      and hlen: "length rdata < 2 ^ LENGTH(256)"
      and extra_def: "extra = returndatacopy_extra_cost rdata"
      and gas253: "Gas \<sigma>' \<ge> 100 + extra"
      and op_available: "SHANGHAI \<le> Schedule env"
      and inv_sigma': "bank_inv \<sigma>'"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma>' sigF fin \<and> bank_inv sigF"
proof -
  have h0: "unat (word_of_nat (length rdata) :: evm_word) = length rdata"
    using hlen by (simp add: unat_of_nat)
  have e: "extra = G_copy * ((length rdata + 31) div 32) + memory_cost (required_memory_size 0 (length rdata))"
    unfolding extra_def returndatacopy_extra_cost_def by simp
  have gas253_flat: "Gas \<sigma>' \<ge> 100"
    using gas253 by linarith
  show ?thesis
  apply (rule exI, rule exI, rule conjI)
   apply (rule exec_step)
    apply (rule swap4_step)
       apply (auto simp add: exec_code pc253 stk253 gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule iszero_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule iszero_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule push2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule jumpi_nottaken_step)
       apply (auto simp add: exec_code iszero_of_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule returndatasize_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule returndatacopy_step)
             apply (simp add: exec_code)
            apply simp
           apply simp
          apply simp
         apply (simp add: rdata253 unat_of_nat)
        apply (rule refl)
       apply (simp only: unat_0)
       apply (rule order_trans)
        apply (rule returndatacopy_cost_general)
       apply (simp add: rdata253 h0 del: memory_cost.simps required_memory_size.simps)
       using gas253 e
       unfolding G_verylow_def
       apply linarith
      apply (rule refl)
     apply (rule refl)
   apply (rule exec_step)
    apply (rule returndatasize_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs
                    split del: if_split)
       subgoal
         proof (cases "rdata = []")
      case True
      then show ?thesis using gas253 e
        by (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps memory_cost.simps)
    next
      case False
      then have hne: "length rdata \<noteq> 0" by simp
      have req_eq: "required_memory_size 0 (length rdata) = (length rdata + 31) div 32 * 32"
        using hne by simp
      have e3: "extra = G_copy * ((length rdata + 31) div 32) + memory_cost ((length rdata + 31) div 32 * 32)"
        unfolding e req_eq ..
      have mem_diff: "memory_cost ((length rdata + 31) div 32 * 32) - memory_cost (Memory_size \<sigma>')
                     \<le> memory_cost ((length rdata + 31) div 32 * 32)"
        by (rule diff_le_self)
      show ?thesis
        using gas253 e3 mem_diff False
        apply (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps)
        unfolding G_verylow_def G_copy_def
        by linarith
    qed
   apply (rule exec_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs
                     split del: if_split)
    subgoal
      proof (cases "rdata = []")
      case True
      then show ?thesis using gas253 e
        by (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps memory_cost.simps)
    next
      case False
      then have hne: "length rdata \<noteq> 0" by simp
      have req_eq: "required_memory_size 0 (length rdata) = (length rdata + 31) div 32 * 32"
        using hne by simp
      have e3: "extra = G_copy * ((length rdata + 31) div 32) + memory_cost ((length rdata + 31) div 32 * 32)"
        unfolding e req_eq ..
      have mem_diff: "memory_cost ((length rdata + 31) div 32 * 32) - memory_cost (Memory_size \<sigma>')
                     \<le> memory_cost ((length rdata + 31) div 32 * 32)"
        by (rule diff_le_self)
      show ?thesis
        using gas253 e3 mem_diff False
        apply (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps)
      unfolding G_verylow_def G_copy_def
      by linarith
    qed
   apply (rule exec_done)
   apply (subst revert_step)
       apply (auto simp add: exec_code rdata253 gas_cost_defs
                    split del: if_split)
    subgoal
      using rdata253
      by (smt (verit, ccfv_threshold) less_eq_nat.simps(1) max.cobounded2 unat_0)
   apply (subst inv_Accounts_indep)
    apply (simp del: memory_expansion_cost.simps required_memory_size.simps
             split del: if_split)
   apply (rule inv_sigma')
   done
qed

lemma bank_withdraw_fail_resume_strong:
  fixes env :: evm_env and \<sigma>' :: exec_state and mval bal sel :: evm_word and rdata :: "8 word list"
    and extra :: gas
  assumes exec_code: "Executing_code env = bank_code"
      and pc253: "Pc \<sigma>' = 253"
      and stk253: "Stack \<sigma>' =
             [0, mval, bal, iszero_of bal * 2300,
              and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                               255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                (ucast (Caller_address env)),
              bal, 64, sel]"
      and rdata253: "Return_data \<sigma>' = rdata"
      and hlen: "length rdata < 2 ^ LENGTH(256)"
      and extra_def: "extra = returndatacopy_extra_cost rdata"
      and gas253: "Gas \<sigma>' \<ge> 100 + extra"
      and op_available: "SHANGHAI \<le> Schedule env"
      and inv_sigma': "bank_inv \<sigma>'"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g rd. executes_to env \<sigma>' sigF (FReverts g rd) \<and> bank_inv sigF"
proof -
  have h0: "unat (word_of_nat (length rdata) :: evm_word) = length rdata"
    using hlen by (simp add: unat_of_nat)
  have e: "extra = G_copy * ((length rdata + 31) div 32) + memory_cost (required_memory_size 0 (length rdata))"
    unfolding extra_def returndatacopy_extra_cost_def by simp
  have gas253_flat: "Gas \<sigma>' \<ge> 100"
    using gas253 by linarith
  show ?thesis
  apply (rule exI, rule exI, rule exI, rule conjI)
   apply (rule exec_step)
    apply (rule swap4_step)
       apply (auto simp add: exec_code pc253 stk253 gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule iszero_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule iszero_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule push2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule jumpi_nottaken_step)
       apply (auto simp add: exec_code iszero_of_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule returndatasize_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253_flat by simp
   apply (rule exec_step)
    apply (rule returndatacopy_step)
             apply (simp add: exec_code)
            apply simp
           apply simp
          apply simp
         apply (simp add: rdata253 unat_of_nat)
        apply (rule refl)
       apply (simp only: unat_0)
       apply (rule order_trans)
        apply (rule returndatacopy_cost_general)
       apply (simp add: rdata253 h0 del: memory_cost.simps required_memory_size.simps)
       using gas253 e
       unfolding G_verylow_def
       apply linarith
      apply (rule refl)
     apply (rule refl)
   apply (rule exec_step)
    apply (rule returndatasize_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs
                    split del: if_split)
       subgoal
         proof (cases "rdata = []")
      case True
      then show ?thesis using gas253 e
        by (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps memory_cost.simps)
    next
      case False
      then have hne: "length rdata \<noteq> 0" by simp
      have req_eq: "required_memory_size 0 (length rdata) = (length rdata + 31) div 32 * 32"
        using hne by simp
      have e3: "extra = G_copy * ((length rdata + 31) div 32) + memory_cost ((length rdata + 31) div 32 * 32)"
        unfolding e req_eq ..
      have mem_diff: "memory_cost ((length rdata + 31) div 32 * 32) - memory_cost (Memory_size \<sigma>')
                     \<le> memory_cost ((length rdata + 31) div 32 * 32)"
        by (rule diff_le_self)
      show ?thesis
        using gas253 e3 mem_diff False
        apply (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps)
        unfolding G_verylow_def G_copy_def
        by linarith
    qed
   apply (rule exec_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs
                     split del: if_split)
    subgoal
      proof (cases "rdata = []")
      case True
      then show ?thesis using gas253 e
        by (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps memory_cost.simps)
    next
      case False
      then have hne: "length rdata \<noteq> 0" by simp
      have req_eq: "required_memory_size 0 (length rdata) = (length rdata + 31) div 32 * 32"
        using hne by simp
      have e3: "extra = G_copy * ((length rdata + 31) div 32) + memory_cost ((length rdata + 31) div 32 * 32)"
        unfolding e req_eq ..
      have mem_diff: "memory_cost ((length rdata + 31) div 32 * 32) - memory_cost (Memory_size \<sigma>')
                     \<le> memory_cost ((length rdata + 31) div 32 * 32)"
        by (rule diff_le_self)
      show ?thesis
        using gas253 e3 mem_diff False
        apply (simp add: rdata253 h0 del: memory_expansion_cost.simps required_memory_size.simps memory_cost.simps)
      unfolding G_verylow_def G_copy_def
      by linarith
    qed
   apply (rule exec_done)
   apply (subst revert_step)
       apply (auto simp add: exec_code rdata253 gas_cost_defs
                    split del: if_split)
    subgoal
      using rdata253
      by (smt (verit, ccfv_threshold) less_eq_nat.simps(1) max.cobounded2 unat_0)
   apply (subst inv_Accounts_indep)
    apply (simp del: memory_expansion_cost.simps required_memory_size.simps
             split del: if_split)
   apply (rule inv_sigma')
   done
qed



lemma bank_withdraw_call_setup_reaches_252:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and mem55: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static_ok: "\<not> Static_call env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sigma: "bank_inv \<sigma>"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma> (Current_address env))).
                           unat (the (fmlookup (Storage (get_account \<sigma> (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gasN: "Gas \<sigma> \<ge> 61366"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>\<sigma>4 bal. continues_to env \<sigma> \<sigma>4 \<and> Pc \<sigma>4 = 252 \<and>
           Stack \<sigma>4 =
             [iszero_of bal * 2300,
              and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                               255,255,255,255,255,255,255,255,255,255] :: 8 word list))
               (ucast (Caller_address env)),
              bal, word_rcat (memory_read 64 32 (Memory \<sigma>4)), 0,
              word_rcat (memory_read 64 32 (Memory \<sigma>4)), 0,
              word_rcat (memory_read 64 32 (Memory \<sigma>4)),
              bal, iszero_of bal * 2300,
              and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                               255,255,255,255,255,255,255,255,255,255] :: 8 word list))
               (ucast (Caller_address env)),
              bal, 64, sel] \<and>
           Memory_size \<sigma>4 = 96 \<and>
           Call_depth \<sigma>4 = Call_depth \<sigma> \<and>
           bal \<le> Balance (get_account \<sigma>4 (Current_address env)) \<and>
           bank_inv \<sigma>4 \<and>
           Gas \<sigma>4 \<ge> 36700 \<and>
           bal = get_storage_slot \<sigma> (Current_address env)
                   (keccak (memory_read 0 64
                     (memory_write 32 (word_rsplit (0 :: evm_word))
                       (memory_write 0
                         (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                          255,255,255,255,255,255,255,255,255,255]
                                                         :: 8 word list))
                                       (ucast (Caller_address env))) :: evm_word))
                         (Memory \<sigma>))))) \<and>
           Accounts \<sigma>4 = Accounts (set_storage_slot \<sigma> (Current_address env)
                                      (balance_slot (Caller_address env)) 0)"
proof -
  have gas55: "Gas \<sigma> \<ge> 17" using gasN by simp
  obtain \<sigma>1 where jump1: "continues_to env \<sigma> \<sigma>1" and pc1: "Pc \<sigma>1 = 76" and stk1: "Stack \<sigma>1 = [64, sel]"
      and mem1: "Memory_size \<sigma>1 = 96" and gas1: "Gas \<sigma>1 \<ge> 2251" and gas1_eq: "Gas \<sigma>1 = Gas \<sigma> - 17"
      and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>" and acc1: "Accounts \<sigma>1 = Accounts \<sigma>"
      and mem1_eq: "Memory \<sigma>1 = Memory \<sigma>"
    using bank_withdraw_jump[OF exec_code pc55 stk55 gas55 jd76] mem55 gasN by auto

  obtain \<sigma>1a where mask_step: "continues_to env \<sigma>1 \<sigma>1a" and pc1a: "Pc \<sigma>1a = 137"
      and stk1a: "Stack \<sigma>1a = [0, 64, 0, 64, sel]" and mem1a: "Memory_size \<sigma>1a = 96"
      and gas1a_eq: "Gas \<sigma>1a = Gas \<sigma>1 - 51" and acc1a: "Accounts \<sigma>1a = Accounts \<sigma>1"
      and depth1a: "Call_depth \<sigma>1a = Call_depth \<sigma>1"
      and mem1a_eq: "Memory \<sigma>1a = memory_write 32 (word_rsplit (0 :: evm_word))
                        (memory_write 0
                          (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                           255,255,255,255,255,255,255,255,255,255]
                                                          :: 8 word list))
                                        (ucast (Caller_address env))) :: evm_word))
                          (Memory \<sigma>1))"
    using bank_withdraw_sload_mask[OF exec_code pc1 stk1 mem1 op_available gas1] by auto
  have gas1a: "Gas \<sigma>1a \<ge> 2200" using gas1a_eq gas1 by simp

  have read_ex: "\<exists>\<sigma>2 key. continues_to env \<sigma>1a \<sigma>2 \<and> Pc \<sigma>2 = 141 \<and> Memory_size \<sigma>2 = 96 \<and>
                  Stack \<sigma>2 = [get_storage_slot \<sigma>1a (Current_address env) key, 64, sel] \<and>
                  Accounts \<sigma>2 = Accounts \<sigma>1a \<and> Call_depth \<sigma>2 = Call_depth \<sigma>1a \<and>
                  Gas \<sigma>2 \<ge> Gas \<sigma>1a - 2147 \<and>
                  key = keccak (memory_read 0 64 (Memory \<sigma>1a))"
    apply (rule exI, rule exI, rule conjI)
     apply (rule bank_withdraw_sload_read[OF exec_code pc1a stk1a mem1a gas1a])
    using order_trans[OF sload_cost_le]
    apply (auto simp add: gas_cost_defs)
    done
  obtain \<sigma>2 key where read_step: "continues_to env \<sigma>1a \<sigma>2" and sload2: "Pc \<sigma>2 = 141"
      and sload4: "Memory_size \<sigma>2 = 96"
      and sload3pre: "Stack \<sigma>2 = [get_storage_slot \<sigma>1a (Current_address env) key, 64, sel]"
      and acc2pre: "Accounts \<sigma>2 = Accounts \<sigma>1a" and depth2pre: "Call_depth \<sigma>2 = Call_depth \<sigma>1a"
      and gas2pre: "Gas \<sigma>2 \<ge> Gas \<sigma>1a - 2147"
      and key_eq: "key = keccak (memory_read 0 64 (Memory \<sigma>1a))"
    using read_ex by blast


  have key_eq_generic: "key = keccak (memory_read 0 64
         (memory_write 32 (word_rsplit (0 :: evm_word))
           (memory_write 0
             (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                              255,255,255,255,255,255,255,255,255,255]
                                             :: 8 word list))
                           (ucast (Caller_address env))) :: evm_word))
             (Memory \<sigma>))))"
    unfolding key_eq mem1a_eq mem1_eq ..

  have sload1: "continues_to env \<sigma>1 \<sigma>2" using continues_to_trans[OF mask_step read_step] .
  have slot_eq: "get_storage_slot \<sigma>1a (Current_address env) key = get_storage_slot \<sigma>1 (Current_address env) key"
    using get_storage_slot_Accounts_indep[OF acc1a] .
  have sload3: "Stack \<sigma>2 = [get_storage_slot \<sigma>1 (Current_address env) key, 64, sel]"
    using sload3pre slot_eq by simp
  have sload5: "Accounts \<sigma>2 = Accounts \<sigma>1 \<and> Call_depth \<sigma>2 = Call_depth \<sigma>1 \<and> Gas \<sigma>2 \<ge> Gas \<sigma>1 - 2198"
    using acc2pre depth2pre gas2pre acc1a gas1a_eq depth1a by simp
  have slot_eq1: "get_storage_slot \<sigma>1 (Current_address env) key = get_storage_slot \<sigma> (Current_address env) key"
    using get_storage_slot_Accounts_indep[OF acc1] .
  have acc2: "Accounts \<sigma>2 = Accounts \<sigma>" using sload5 acc1 by simp
  have depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>" using sload5 depth1 by simp
  have gas2: "Gas \<sigma>2 \<ge> 22300" using sload5 gas1_eq gasN by linarith

  obtain \<sigma>3 where sstore1: "continues_to env \<sigma>2 \<sigma>3" and sstore2: "Pc \<sigma>3 = 206"
      and sstore3: "Stack \<sigma>3 = Stack \<sigma>2" and sstore4: "Memory_size \<sigma>3 = 96"
      and sstore5: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
      and sstore6: "Balance (get_account \<sigma>3 (Current_address env)) = Balance (get_account \<sigma>2 (Current_address env))"
      and sstore_key: "\<exists>key. Accounts \<sigma>3 = Accounts (set_storage_slot \<sigma>2 (Current_address env) key 0)"
      and sstore_acc: "Accounts \<sigma>3 = Accounts (set_storage_slot \<sigma>2 (Current_address env)
                                                    (withdraw_key env (Memory \<sigma>2)) 0)"
      and sstore7: "Gas \<sigma>3 \<ge> Gas \<sigma>2 - 22200"
    using bank_withdraw_sstore[OF exec_code sload2 sload3 sload4 op_available static_ok gas2] sload3
    by auto
  have acc3_zeroed: "Accounts \<sigma>3 = Accounts (set_storage_slot \<sigma> (Current_address env)
                                                 (balance_slot (Caller_address env)) 0)"
    unfolding sstore_acc withdraw_key_eq_balance_slot
    by (rule set_storage_slot_Accounts_indep[OF acc2])
  have stk3: "Stack \<sigma>3 = [get_storage_slot \<sigma> (Current_address env) key, 64, sel]"
    using sstore3 sload3 slot_eq1 by simp

  have bal2: "Balance (get_account \<sigma>2 (Current_address env)) = Balance (get_account \<sigma> (Current_address env))"
    using get_account_Accounts_indep[OF acc2] by simp
  have bal3: "get_storage_slot \<sigma> (Current_address env) key \<le> Balance (get_account \<sigma>3 (Current_address env))"
  proof -
    have inv_here: "inv \<sigma> (Current_address env)"
      using inv_sigma by (simp add: bank_addr)
    have "get_storage_slot \<sigma> (Current_address env) key \<le> Balance (get_account \<sigma> (Current_address env))"
      using inv_storage_slot_le_balance[OF inv_here no_overflow] .
    then show ?thesis
      using sstore6 bal2 by simp
  qed
  have gas3: "Gas \<sigma>3 \<ge> 36766"
    using sstore7 sload5 gas1_eq gasN by linarith
  have gas3weak: "Gas \<sigma>3 \<ge> 36700"
    using gas3 by simp

  have inv_sigma2: "bank_inv \<sigma>2"
    using inv_Accounts_indep[OF acc2] inv_sigma by simp
  have no_overflow2: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma>2 (Current_address env))).
                         unat (the (fmlookup (Storage (get_account \<sigma>2 (Current_address env))) slot)))
                       < 2 ^ LENGTH(256)"
    using get_account_Accounts_indep[OF acc2] no_overflow by simp
  obtain key3 where key3_eq: "Accounts \<sigma>3 = Accounts (set_storage_slot \<sigma>2 (Current_address env) key3 0)"
    using sstore_key by blast
  have inv3: "bank_inv \<sigma>3"
    using key3_eq inv_Accounts_indep[of \<sigma>3 "set_storage_slot \<sigma>2 (Current_address env) key3 0"]
          set_storage_slot_zero_preserves_inv[OF inv_sigma2 no_overflow2]
    by simp

  define bal where "bal = get_storage_slot \<sigma> (Current_address env) key"
  have stk3': "Stack \<sigma>3 = [bal, 64, sel]"
    unfolding bal_def using stk3 by simp
  obtain \<sigma>4 where reaches1: "continues_to env \<sigma>3 \<sigma>4" and reaches2: "Pc \<sigma>4 = 252"
      and reaches3: "Stack \<sigma>4 =
                 [iszero_of bal * 2300,
                  and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                   255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                   (ucast (Caller_address env)),
                  bal, word_rcat (memory_read 64 32 (Memory \<sigma>4)), 0,
                  word_rcat (memory_read 64 32 (Memory \<sigma>4)), 0,
                  word_rcat (memory_read 64 32 (Memory \<sigma>4)),
                  bal, iszero_of bal * 2300,
                  and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                   255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                   (ucast (Caller_address env)),
                  bal, 64, sel]"
      and reaches4: "Memory_size \<sigma>4 = 96" and reaches_mem: "Memory \<sigma>4 = Memory \<sigma>3"
      and reaches5: "Accounts \<sigma>4 = Accounts \<sigma>3"
      and reaches6: "Call_depth \<sigma>4 = Call_depth \<sigma>3" and reaches7: "Gas \<sigma>4 \<ge> Gas \<sigma>3 - 66"
    using bank_withdraw_call_prep_reaches_252
            [OF exec_code sstore2 stk3' sstore4 op_available gas3weak]
    by auto
  have bal_le_balance4: "bal \<le> Balance (get_account \<sigma>4 (Current_address env))"
    using get_account_Accounts_indep[OF reaches5] bal3 unfolding bal_def by simp
  have gas252: "Gas \<sigma>4 \<ge> 36700"
    using reaches7 gas3 by simp

  have inv4: "bank_inv \<sigma>4"
    using inv_Accounts_indep[OF reaches5] inv3 by simp
  have depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>"
    using reaches6 sstore5 depth2 by simp
  have bal_eq_final: "bal = get_storage_slot \<sigma> (Current_address env)
                              (keccak (memory_read 0 64
                                (memory_write 32 (word_rsplit (0 :: evm_word))
                                  (memory_write 0
                                    (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                                     255,255,255,255,255,255,255,255,255,255]
                                                                    :: 8 word list))
                                                  (ucast (Caller_address env))) :: evm_word))
                                    (Memory \<sigma>)))))"
    unfolding bal_def using key_eq_generic by simp

  show ?thesis
    apply (rule exI, rule exI, rule conjI)
     apply (rule continues_to_trans[OF jump1
                   continues_to_trans[OF sload1 continues_to_trans[OF sstore1 reaches1]]])
    using reaches2 reaches3 reaches4 depth4 bal_le_balance4 inv4 gas252 bal_eq_final
          reaches5 acc3_zeroed
    by simp
qed



end
