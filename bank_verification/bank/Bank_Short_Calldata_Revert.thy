theory Bank_Short_Calldata_Revert
  imports Bank
begin

(* Path 1: 0-12 -> 40-43, calldata shorter than 4 bytes, reverting before
   reading a selector. *)

lemma bank_prologue_short_calldata:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0:  "Pc sig0 = 0" and stk0: "Stack sig0 = []"
      and mem0: "Memory_size sig0 = 0"
      and gas0: "Gas sig0 \<ge> 39"
      and cds_short: "(of_nat (length (Call_data env)) :: evm_word) < 4"
      and jd40: "40 \<in> Valid_jumpdests env"
  shows "continues_to env sig0
           (sig0\<lparr>Memory :=
                   fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                    (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                    (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                    (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                    (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                    (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
                 Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 40\<rparr>)"
  apply (rule continues_step)
   apply (rule push1_step)
         apply (auto simp add: exec_code pc0 stk0 max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule push1_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule mstore_step)
       apply (auto simp add: exec_code mem0 gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule push1_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule calldatasize_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule lt_step)
       apply (auto simp add: exec_code cds_short gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
  apply(rule jumpi_taken_step)
       apply (auto simp add: exec_code cds_short jd40 gas_cost_defs continues_refl)
  subgoal using gas0 by simp
  done

(* Same 40-43 JUMPDEST/PUSH0/DUP1/REVERT as bank_fallback_revert, 
   has stack [] instead of [sel]. *)
lemma bank_fallback_revert_empty:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc40: "Pc \<sigma> = 40" and stk40: "Stack \<sigma> = []"
      and gas40: "Gas \<sigma> \<ge> 6" and available: "SHANGHAI \<le> Schedule env"
      and inv_sigma: "bank_inv \<sigma>"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g. executes_to env \<sigma> sigF (FReverts g []) \<and> bank_inv sigF"
  apply (rule exI, rule exI, rule conjI)
  apply (rule exec_step)
   apply (rule jumpdest_step)
      apply (auto simp add: exec_code pc40 stk40 gas_cost_defs)
  subgoal using gas40 by simp
  apply (rule exec_step)
   apply (rule push0_step)
       apply (auto simp add: exec_code available stk40 max_stack_height_def gas_cost_defs)
  subgoal using gas40 by simp
  apply (rule exec_step)
   apply (rule dup1_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas40 by simp
  apply (rule exec_done)
   apply (rule revert_step)
       apply (auto simp add: exec_code gas_cost_defs)
  using inv_sigma apply (simp add: inv_def)
  done

theorem explicit_runtime_short_calldata_correct:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []"
      and mem0: "Memory_size sig0 = 0"
      and gas0: "Gas sig0 \<ge> 45"
      and cds_short: "(of_nat (length (Call_data env)) :: evm_word) < 4"
      and jd40: "40 \<in> Valid_jumpdests env"
      and available: "SHANGHAI \<le> Schedule env"
      and inv0: "bank_inv sig0"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g. executes_to env sig0 sigF (FReverts g []) \<and> bank_inv sigF"
  apply (rule continues_to_executes_to_reverts_inv)
   apply (rule bank_prologue_short_calldata)
         apply (simp add: exec_code)
        apply (simp add: pc0)
       apply (simp add: stk0)
      apply (simp add: mem0)
     using gas0 apply simp
    apply (simp add: cds_short)
   apply (simp add: jd40)
  apply (rule bank_fallback_revert_empty)
      apply (simp add: exec_code)
     apply simp
    apply simp
   using gas0 apply simp
   apply (simp add: available)
  using inv0 apply (simp add: inv_def)
  using bank_addr apply simp
  done

end
