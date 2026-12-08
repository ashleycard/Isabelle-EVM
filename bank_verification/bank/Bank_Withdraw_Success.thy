theory Bank_Withdraw_Success
  imports Bank_Withdraw_Transfer
begin


(*
  253 -> 275 -> 64 -> 65: the post CALL resume block on the success part
  restore_caller_state's FHalted case always pushes "1"
  regardless of what the callee did. JUMPI branches on it always taken here
  272-275 is JUMPDEST/POP/POP/JUMP back to 64
*)
lemma bank_withdraw_resume:
  fixes env :: evm_env and \<sigma>' :: exec_state and mval bal sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc253: "Pc \<sigma>' = 253"
      and stk253: "Stack \<sigma>' =
             [1, mval, bal, iszero_of bal * 2300,
              and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                               255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                (ucast (Caller_address env)),
              bal, 64, sel]"
      and gas253: "Gas \<sigma>' \<ge> 100"
      and jd272: "272 \<in> Valid_jumpdests env"
      and jd64: "64 \<in> Valid_jumpdests env"
      and inv_sigma': "bank_inv \<sigma>'"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF. executes_to env \<sigma>' sigF FHalted \<and> bank_inv sigF"
  apply (rule exI, rule conjI)
   apply (rule exec_step)
    apply (rule swap4_step)
       apply (auto simp add: exec_code pc253 stk253 gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule iszero_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule iszero_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule push2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule jumpi_taken_step)
         apply (auto simp add: exec_code jd272 iszero_of_def gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule jumpdest_step)
      apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule jump_step)
       apply (auto simp add: exec_code jd64 gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_step)
    apply (rule jumpdest_step)
      apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas253 by simp
   apply (rule exec_done)
    apply (rule stop_step)
      apply (auto simp add: exec_code)
   using inv_sigma'
   inv_Accounts_indep
   by (metis Accounts_other_updates(1,6,7))

end
