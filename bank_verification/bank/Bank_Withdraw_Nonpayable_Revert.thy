theory Bank_Withdraw_Nonpayable_Revert
  imports Bank_Fallback_Revert
begin

(* Path 4: 0-12 -> 13-28 -> 44-51 -> 52-54 , withdraw()'s selector matches
   but Call_value \<noteq> 0, so its own nonpayable guard reverts *)

(* 13 -> 44: same as bank_selector1, but the
   JUMPI's taken as the selector matches withdraw(). *)
lemma bank_selector1_matched:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc13: "Pc \<sigma> = 13" and stk13: "Stack \<sigma> = []"
      and gas13: "Gas \<sigma> \<ge> 33"
      and op_available: "SHANGHAI \<le> Schedule env"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224
                     = 0x3ccfd60b"
      and jd44: "44 \<in> Valid_jumpdests env"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                          take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                        :: evm_word) >> 224],
                 Gas := Gas \<sigma> - 33, Pc := 44\<rparr>)"
  apply (rule continues_step)
   apply (rule push0_step)
       apply (auto simp add: exec_code pc13 stk13 op_available max_stack_height_def gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
   apply (rule calldataload_step)
       apply (auto simp add: exec_code gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
   apply (rule push1_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
   apply (rule shr_step)
       apply (auto simp add: exec_code gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
   apply (rule dup1_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
   apply (rule push4_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
   apply (rule eq_step)
       apply (auto simp add: exec_code sel_eq1 gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas13 by simp
   apply (rule continues_step)
  apply (rule jumpi_taken_step)
       apply (auto simp add: exec_code sel_eq1 jd44 gas_cost_defs continues_refl)
  subgoal using gas13 by simp
  using sel_eq1 apply simp
  done

(* 44 -> 52: withdraw()'s nonpayable guard, Call_value \<noteq> 0. *)
lemma bank_withdraw_nonpayable_guard:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc44: "Pc \<sigma> = 44" and stk44: "Stack \<sigma> = [sel]"
      and gas44: "Gas \<sigma> \<ge> 22"
      and cval_ne0: "Call_value env \<noteq> 0"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Stack := [Call_value env, sel], Gas := Gas \<sigma> - 22, Pc := 52\<rparr>)"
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
       apply (auto simp add: exec_code cval_ne0 gas_cost_defs)
  subgoal using gas44 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas44 by simp
  apply (rule continues_step)
  apply (rule jumpi_nottaken_step)
       apply (auto simp add: exec_code gas_cost_defs continues_refl)
  subgoal using gas44 by simp
  done

(* 52-54: PUSH0 DUP1 REVERT(0,0) *)
lemma bank_withdraw_nonpayable_revert:
  fixes env :: evm_env and \<sigma> :: exec_state and v sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc52: "Pc \<sigma> = 52" and stk52: "Stack \<sigma> = [v, sel]"
      and gas52: "Gas \<sigma> \<ge> 5" and available: "SHANGHAI \<le> Schedule env"
      and inv_sigma: "bank_inv \<sigma>"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g. executes_to env \<sigma> sigF (FReverts g []) \<and> bank_inv sigF"
  apply (rule exI, rule exI, rule conjI)
  apply (rule exec_step)
   apply (rule push0_step)
       apply (auto simp add: exec_code pc52 stk52 available max_stack_height_def gas_cost_defs)
  subgoal using gas52 by simp
  apply (rule exec_step)
   apply (rule dup1_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas52 by simp
  apply (rule exec_done)
   apply (rule revert_step)
       apply (auto simp add: exec_code gas_cost_defs)
  using inv_sigma apply (simp add: inv_def)
  done

theorem explicit_runtime_withdraw_nonpayable_correct:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []"
      and mem0: "Memory_size sig0 = 0"
      and gas0: "Gas sig0 \<ge> 99"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224
                     = 0x3ccfd60b"
      and jd44: "44 \<in> Valid_jumpdests env"
      and cval_ne0: "Call_value env \<noteq> 0"
      and available: "SHANGHAI \<le> Schedule env"
      and inv0: "bank_inv sig0"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g. executes_to env sig0 sigF (FReverts g []) \<and> bank_inv sigF"
  apply (rule continues_to_executes_to_reverts_inv)
   apply (rule continues_to_trans)
    apply (rule bank_prologue)
           apply (simp add: exec_code)
          apply (simp add: pc0)
         apply (simp add: stk0)
        apply (simp add: mem0)
       using gas0 apply simp
      apply (simp add: cds_ok)
   apply (rule continues_to_trans)
    apply (rule bank_selector1_matched)
           apply (simp add: exec_code)
          apply simp
         apply simp
        using gas0 apply simp
       apply (simp add: available)
      using sel_eq1 apply simp
     apply (simp add: jd44)
   apply (rule bank_withdraw_nonpayable_guard)
        apply (simp add: exec_code)
       apply simp
      apply simp
     using gas0 apply simp
    apply (simp add: cval_ne0)
  apply (rule bank_withdraw_nonpayable_revert)
      apply (simp add: exec_code)
     apply simp
    apply simp
   using gas0 apply simp
   apply (simp add: available)
   using inv0 apply (simp add: inv_def)
   apply(simp add: bank_addr)
  done

end
