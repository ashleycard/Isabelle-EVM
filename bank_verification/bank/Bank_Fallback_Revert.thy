theory Bank_Fallback_Revert
  imports Bank
begin

(* Path 5 0-12 -> 13-28 -> 29-39 -> 40-43, neither withdraw() nor deposit(), reverts *)
lemma bank_prologue:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0:  "Pc sig0 = 0" and stk0: "Stack sig0 = []"
      and mem0: "Memory_size sig0 = 0"
      and gas0: "Gas sig0 \<ge> 39"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
  shows "continues_to env sig0
           (sig0\<lparr>Memory :=
                   fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                    (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                    (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                    (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                    (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                    (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
                 Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 13\<rparr>)"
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
       apply (auto simp add: exec_code cds_ok gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
  apply (rule jumpi_nottaken_step)
       apply (auto simp add: exec_code cds_ok gas_cost_defs continues_refl)
  subgoal using gas0 by simp
  done


(* 13 -> 29: get 4-byte selector and compare against withdraw()'s 0x3ccfd60b.
   JUMPI not taken through to 29, deposit()'s comparison block. *)
lemma bank_selector1:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc13: "Pc \<sigma> = 13" and stk13: "Stack \<sigma> = []"
      and gas13: "Gas \<sigma> \<ge> 33"
      and op_available: "SHANGHAI \<le> Schedule env"
      and sel_ne1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224
                     \<noteq> 0x3ccfd60b"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                          take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                        :: evm_word) >> 224],
                 Gas := Gas \<sigma> - 33, Pc := 29\<rparr>)"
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
       apply (auto simp add: exec_code sel_ne1 gas_cost_defs)
  subgoal using gas13 by simp
  using sel_ne1 apply simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_step)
  apply (rule jumpi_nottaken_step)
       apply (auto simp add: exec_code gas_cost_defs)
  subgoal using gas13 by simp
  apply (rule continues_refl)
  done

(* 29 -> 40: compare against deposit()'s selector 0xd0e30db0; not taken jumpi
   falls through to 40 *)
lemma bank_selector2:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc29: "Pc \<sigma> = 29" and stk29: "Stack \<sigma> = [sel]"
      and gas29: "Gas \<sigma> \<ge> 22"
      and sel_ne2: "sel \<noteq> 0xd0e30db0"
  shows "continues_to env \<sigma> (\<sigma>\<lparr>Stack := [sel], Gas := Gas \<sigma> - 22, Pc := 40\<rparr>)"
  apply (rule continues_step)
   apply (rule dup1_step)
       apply (auto simp add: exec_code pc29 stk29 max_stack_height_def gas_cost_defs)
  subgoal using gas29 by simp
  apply (rule continues_step)
   apply (rule push4_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas29 by simp
  apply (rule continues_step)
   apply (rule eq_step)
       apply (auto simp add: exec_code sel_ne2 gas_cost_defs)
  subgoal using gas29 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas29 by simp
  apply (rule continues_step)
  apply (rule jumpi_nottaken_step)
       apply (auto simp add: exec_code gas_cost_defs)
  subgoal using gas29 by simp
  apply (rule continues_refl)
  done

lemma bank_fallback_revert:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc40: "Pc \<sigma> = 40" and stk40: "Stack \<sigma> = [sel]"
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

end
