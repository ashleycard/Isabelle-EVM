theory Execution_Proof
imports EVM_Execution
begin
context evm
begin


(* Proving that all opcodes decrease gas *)

lemma Stack_update_gas: "Stack (\<sigma>\<lparr>Gas := g\<rparr>) = Stack \<sigma>"
  by (cases \<sigma>) simp

lemma Gas_update_simp: 
  "evm_state.Gas (\<sigma>\<lparr>Gas := g, Stack := s, Memory := m, Memory_size := ms\<rparr>) = g"
  by(cases \<sigma>) simp
declare [[linarith_split_limit = 20]] 
(* seems to make some opcodes like CREATE easier to prove by force splitting *)
(* MCOPY and EXTCODECOPY were being uncooperative *)


lemma execute_mnemonic_MCOPY_gas_decreases:
  assumes "execute_mnemonic (StackOp Mcopy) env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | CallExit \<sigma>' \<Rightarrow> Gas \<sigma>' \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms apply (auto simp add: all_opcodes_def gas_cost_defs Let_def split: if_splits list.splits)
  apply(cases "CANCUN \<le> Schedule env")
   apply auto[2]
apply(cases "Stack \<sigma>")
 subgoal by(auto simp add: Let_def gas_cost_defs split: if_splits)
subgoal for x xs
 apply(cases xs)
  subgoal by(auto simp add: Let_def gas_cost_defs split: if_splits)
 subgoal for y ys
  apply(cases ys)
   subgoal by(auto simp add: Let_def gas_cost_defs split: if_splits)
   subgoal for z zs
     apply(simp only: Let_def)
     apply(simp only: list.case)
     apply(split if_splits)
     apply (rule conjI)
     subgoal
       apply(split if_splits)
       subgoal 
         apply(split list.splits)+
         subgoal 
           apply(simp only: Stack_update_gas) apply force
           done
         apply(split list.splits)
         subgoal
           apply(simp only: Stack_update_gas) by force
         apply(split list.splits)
          apply(simp only: Stack_update_gas) apply force
         apply(simp only: Stack_update_gas) 
         apply(intro conjI)
         subgoal
           apply blast
           done
         apply(intro allI)
         apply(clarify)
         apply(split exec_result.splits)+
         apply safe
         apply(simp only: Gas_update_simp) 
         by (metis (no_types, lifting) G_verylow_def add_is_0 diff_diff_cancel diff_le_self diff_self_eq_0
             nat_less_le zero_neq_numeral)
       apply(simp only: Gas_update_simp)
       by blast
     apply(auto simp add: gas_cost_defs split: if_splits)
     done
     done
   done
  done


lemma execute_mnemonic_EXTCODECOPY_gas_decreases:
  assumes "execute_mnemonic (EnvInfo Extcodecopy) env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | CallExit \<sigma>' \<Rightarrow> Gas \<sigma>' \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms apply (auto simp add: all_opcodes_def gas_cost_defs Let_def)
  apply(split list.splits)
  apply(split nat_diff_splits)
  apply(split list.splits)
  apply(split nat_diff_splits)
  apply(cases "CANCUN \<le> Schedule env")
   apply auto[2]
apply(cases "Stack \<sigma>")
 subgoal by(auto simp add: Let_def gas_cost_defs split: if_splits)
subgoal for x xs
 apply(cases xs)
  subgoal apply(auto simp add: Let_def gas_cost_defs split: if_splits)
       apply(auto simp add: Let_def gas_cost_defs split: list.splits)+
    done
  done
  done

(* some of these take a while *)
lemma execute_mnemonic_gas_decreases:
  assumes "execute_mnemonic m env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | CallExit \<sigma>' \<Rightarrow> Gas \<sigma>' \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
proof(cases m)
case(Arithmetic op)
  then show ?thesis using assms
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: if_splits list.splits)
next
  case(Comparison op)
  then show ?thesis using assms
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: option.splits if_splits list.splits)
next
  case(Bitwise op)
  then show ?thesis using assms
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: option.splits if_splits list.splits)
next
  case(EnvInfo op)
  then show ?thesis using assms
    apply(auto simp add: all_opcodes_def gas_cost_defs split: if_splits)
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_EXTCODECOPY_gas_decreases assms by fast
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: if_splits option.splits list.splits)
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
    done
  next
  case(BlockInfo op)
  then show ?thesis using assms
  apply(auto simp add: all_opcodes_def gas_cost_defs split: if_splits)
            apply(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
     apply(cases "CANCUN \<le> Schedule env")
            apply(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
            apply(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
     apply(cases "CANCUN \<le> Schedule env")
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: option.splits if_splits list.splits)+
next
  case(StackOp op)
  then show ?thesis using assms
    apply(auto simp add: all_opcodes_def gas_cost_defs split: if_splits)
      subgoal
        by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
      subgoal  
        by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits)
      subgoal
        by(clarsimp simp add: Let_def gas_cost_defs split: list.splits if_splits option.splits) 
      subgoal
        by(clarsimp simp add: Let_def gas_cost_defs split: if_splits list.splits option.splits) 
      subgoal
        by(clarsimp simp add: Let_def gas_cost_defs split: if_splits list.splits option.splits)
      subgoal
        by(clarsimp simp add: Let_def gas_cost_defs split: if_splits list.splits option.splits)
      subgoal
        apply(cases "CANCUN \<le> Schedule env")
        by(clarsimp simp add: Let_def gas_cost_defs split: if_splits list.splits option.splits)+
      subgoal
        apply(cases "CANCUN \<le> Schedule env")
        by(clarsimp simp add: Let_def gas_cost_defs split: if_splits list.splits option.splits)+
      subgoal using execute_mnemonic_MCOPY_gas_decreases assms by fast
      done 
next
  case(PushOp op)
  then show ?thesis
  proof(cases op)
    case Push0
    then show ?thesis using assms PushOp
      by((cases "SHANGHAI \<le> Schedule env"; auto simp add: all_opcodes_def Let_def gas_cost_defs split: list.splits option.splits)+)
 next
    case (Push x21 x22)
    then show ?thesis using assms PushOp
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: option.splits if_splits list.splits)
qed
next
  case(DupOp op)
  then show ?thesis using assms
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: option.splits if_splits list.splits)
next
  case(SwapOp op)
  then show ?thesis using assms
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: option.splits if_splits list.splits)
next
  case(LogOp op)
  then show ?thesis using assms
    apply(auto simp add: all_opcodes_def)
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: nat_diff_splits if_splits list.splits)
next
  case(SystemOp op)
  then show ?thesis using assms
    apply(clarsimp simp add: all_opcodes_def gas_cost_defs split: if_splits)
    subgoal
      by ((clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits) | linarith)+
    subgoal
      apply(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits)
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    subgoal
      apply(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits)
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    subgoal
      apply(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits)
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    subgoal
      apply(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits)
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    subgoal
      by(clarsimp simp add: Let_def gas_cost_defs split: nat_diff_splits if_splits list.splits)+
    done
next
  case(ControlFlow op)
  then show ?thesis using assms
    by(auto simp add: all_opcodes_def gas_cost_defs Let_def split: option.splits if_splits list.splits)
qed

lemma restore_caller_state_gas_le:
  "evm_state.Gas (restore_caller_state caller_state frame callee_state success_flag)
   \<le>  evm_state.Gas callee_state + evm_state.Gas (Saved_state frame) "
  unfolding restore_caller_state_def
  by(auto simp add: Let_def split: call_type.splits)

lemma restore_caller_state_gas_less_halted:
  assumes
    "evm_state.Gas
       (restore_caller_state (Saved_state frame) frame (\<sigma>\<lparr>Halted := True\<rparr>) True)
     \<noteq> evm_state.Gas \<sigma> + evm_state.Gas (Saved_state frame)"
  shows
    "evm_state.Gas
       (restore_caller_state (Saved_state frame) frame (\<sigma>\<lparr>Halted := True\<rparr>) True)
     < evm_state.Gas \<sigma> + evm_state.Gas (Saved_state frame)"
proof -
 have
    "evm_state.Gas
       (restore_caller_state (Saved_state frame) frame (\<sigma>\<lparr>Halted := True\<rparr>) True)
     \<le> evm_state.Gas (\<sigma>\<lparr>Halted := True\<rparr>) + evm_state.Gas (Saved_state frame)"
   using restore_caller_state_gas_le by blast
  then have
    "evm_state.Gas
       (restore_caller_state (Saved_state frame) frame (\<sigma>\<lparr>Halted := True\<rparr>) True)
     \<le> evm_state.Gas \<sigma> + evm_state.Gas (Saved_state frame)" by simp
  with assms show ?thesis by linarith
qed

lemma restore_caller_state_gas_le_error:
  "evm_state.Gas
     (restore_caller_state (Saved_state frame) frame (\<sigma>\<lparr>Error := True\<rparr>) False)
   \<le>   evm_state.Gas \<sigma> + evm_state.Gas (Saved_state frame)" 
proof -
  have "evm_state.Gas
         (restore_caller_state (Saved_state frame) frame (\<sigma>\<lparr>Error := True\<rparr>) False)
       \<le>  evm_state.Gas (\<sigma>\<lparr>Error := True\<rparr>) + evm_state.Gas (Saved_state frame) "
    using restore_caller_state_gas_le by blast
  thus ?thesis by simp
qed

lemma restore_caller_state_gas_less_any3:
  assumes "evm_state.Gas callee_state < evm_state.Gas \<sigma>"
  shows "evm_state.Gas (restore_caller_state (Saved_state frame) frame callee_state success_flag)
         < evm_state.Gas \<sigma> + evm_state.Gas (Saved_state frame)"
  using restore_caller_state_gas_le assms 
  by (meson add_mono_thms_linordered_field(3) dual_order.strict_trans2 verit_comp_simplify1(2))

lemma execute_mnemonic_continue_decreases_gas:
  assumes "execute_mnemonic m env \<sigma> = Continue \<sigma>'"
  shows "evm_state.Gas \<sigma>' < evm_state.Gas \<sigma>"
  using assms execute_mnemonic_gas_decreases by fastforce

lemma execute_mnemonic_callexit_less:
  assumes "execute_mnemonic m env \<sigma> = CallExit \<sigma>'"
    and "evm_state.Gas \<sigma>' \<noteq> evm_state.Gas \<sigma>"
  shows "evm_state.Gas \<sigma>' < evm_state.Gas \<sigma>"
  using assms execute_mnemonic_gas_decreases by fastforce

function exec_loop :: "evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> evm_state" where
 "exec_loop env \<sigma> call_stack =
   (if Halted \<sigma> \<or> Error \<sigma> then \<sigma>
    else
      case step env \<sigma> of
        Continue \<sigma>' \<Rightarrow>
          exec_loop env \<sigma>' call_stack
      | Call new_env new_state frame \<Rightarrow>
          exec_loop new_env new_state (frame # call_stack)
      | CallExit exit_state \<Rightarrow>
          (case call_stack of
             [] \<Rightarrow> top_level_cleanup env exit_state
           | frame # rest_stack \<Rightarrow>
               let
                 success = \<not> Error exit_state;
                 restored_state = restore_caller_state (Saved_state frame) frame exit_state success
               in exec_loop (Saved_env frame) restored_state rest_stack))"
  by pat_completeness auto

termination
apply (relation "measures [
    (\<lambda>(env, \<sigma>, call_stack). Gas \<sigma> + sum_list (map (Gas \<circ> Saved_state) call_stack)),
    (\<lambda>(env, \<sigma>, call_stack). length call_stack)
  ]")
  subgoal by simp
  subgoal using execute_mnemonic_gas_decreases                                                                  
    by(auto simp add: Let_def split: list.splits if_splits call_type.splits exec_result.splits option.splits; fastforce)
  
  subgoal using execute_mnemonic_gas_decreases
    apply (auto simp add: Let_def split: call_type.splits if_splits option.splits exec_result.splits)
                        apply(simp add: restore_caller_state_gas_less_halted restore_caller_state_gas_le_error le_neq_implies_less)+
    apply(simp add: restore_caller_state_gas_less_any3 execute_mnemonic_continue_decreases_gas)+ 
    subgoal using restore_caller_state_gas_le restore_caller_state_gas_less_any3 execute_mnemonic_callexit_less  
      by (metis le_neq_implies_less)
    subgoal using restore_caller_state_gas_le restore_caller_state_gas_less_any3 execute_mnemonic_callexit_less  
      by (metis le_neq_implies_less)
                        apply(simp add: execute_mnemonic_continue_decreases_gas restore_caller_state_gas_less_any3)+
    subgoal using restore_caller_state_gas_le restore_caller_state_gas_less_any3 execute_mnemonic_callexit_less 
      by (metis le_neq_implies_less)   
    subgoal using restore_caller_state_gas_le restore_caller_state_gas_less_any3 execute_mnemonic_callexit_less 
      by (metis le_neq_implies_less)
    subgoal using restore_caller_state_gas_le restore_caller_state_gas_less_any3 execute_mnemonic_callexit_less 
      by (metis le_neq_implies_less)   
    subgoal using restore_caller_state_gas_le restore_caller_state_gas_less_any3 execute_mnemonic_callexit_less 
      by (metis le_neq_implies_less)  
    done

    subgoal using execute_mnemonic_gas_decreases 
      by(auto simp add: Let_def split: list.splits if_splits call_type.splits exec_result.splits option.splits; fastforce)
    done





end
end