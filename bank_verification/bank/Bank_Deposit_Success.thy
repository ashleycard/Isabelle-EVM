theory Bank_Deposit_Success
  imports Bank_Deposit_Overflow_Revert
begin


(*
  deposit() path 7 (success - no overflow): SLOAD the caller balance,
  run both ops through the shared cleanup , add them, confirm no overflow,
  then SSTORE the sum back into the caller's
  slot and return (74-75 STOP). Shares (66-73, 276-347
  SLOAD block, 468-477/478-488 , and the 489-504 add+compare
  block's chunks) with path 6 (Bank_Deposit_Overflow_Revert.thy)
*)

(* 489-504 (add + overflow check), success: same chunks as
   path 6 bank_deposit_add_overflow_reaches_505,
   chunk 4 differs since JUMPI taken, to 513 *)
lemma bank_deposit_add_no_overflow_reaches_513:
  fixes env :: evm_env and \<sigma> :: exec_state and bal ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc489: "Pc \<sigma> = 489"
      and stk489: "Stack \<sigma> = [Call_value env, 0, bal, Call_value env, 348, ret] @ rest"
      and mem489: "Memory_size \<sigma> = 96"
      and not_overflow: "\<not> bal > bal + Call_value env"
      and jd513: "513 \<in> Valid_jumpdests env"
      and gas489: "Gas \<sigma> \<ge> 45"
      and rest_bound: "length rest < 1015"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = 513 \<and>
                Stack \<sigma>' = [bal + Call_value env, bal, Call_value env, 348, ret] @ rest \<and>
                Memory_size \<sigma>' = 96 \<and> Call_depth \<sigma>' = Call_depth \<sigma> \<and>
                Accounts \<sigma>' = Accounts \<sigma> \<and> Gas \<sigma>' \<ge> Gas \<sigma> - 45"
proof -
  have rb1019: "length rest < 1019" using rest_bound by linarith
  have rb1018: "length rest < 1018" using rest_bound by linarith
  have partA: "\<exists>\<sigma>a. continues_to env \<sigma> \<sigma>a \<and> Pc \<sigma>a = 493 \<and>
                  Stack \<sigma>a = [Call_value env, 0, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>a = 96 \<and> Call_depth \<sigma>a = Call_depth \<sigma> \<and>
                  Accounts \<sigma>a = Accounts \<sigma> \<and> Gas \<sigma>a \<ge> Gas \<sigma> - 9"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule jumpdest_step)
         apply (auto simp add: exec_code pc489)[3]
     subgoal using gas489 by (simp add: gas_cost_defs)
     apply (rule continues_step)
      apply (rule swap3_step)
         apply (auto simp add: exec_code pc489)[3]
     subgoal using gas489 by (simp add: gas_cost_defs)
     apply (simp add: stk489)
     apply (rule continues_step)
      apply (rule pop_step)
         apply (auto simp add: exec_code pc489)[3]
     subgoal using gas489 by (simp add: gas_cost_defs)
     apply (simp add: stk489)
     apply (rule continues_step)
      apply (rule dup3_step)
         apply (auto simp add: exec_code pc489)[3]
     subgoal using gas489 by (simp add: gas_cost_defs)
     apply (simp add: stk489 rb1019 max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pc489 stk489 mem489 gas_cost_defs)
    done
  obtain \<sigma>a where pa: "continues_to env \<sigma> \<sigma>a" and pca: "Pc \<sigma>a = 493"
      and stka: "Stack \<sigma>a = [Call_value env, 0, bal, Call_value env, 348, ret] @ rest"
      and mema: "Memory_size \<sigma>a = 96" and deptha: "Call_depth \<sigma>a = Call_depth \<sigma>"
      and acca: "Accounts \<sigma>a = Accounts \<sigma>" and gasa: "Gas \<sigma>a \<ge> Gas \<sigma> - 9"
    using partA by blast
  have gasa': "Gas \<sigma>a \<ge> 36"
    using gasa gas489 by linarith
  have partB: "\<exists>\<sigma>b. continues_to env \<sigma>a \<sigma>b \<and> Pc \<sigma>b = 496 \<and>
                  Stack \<sigma>b = [0, bal + Call_value env, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>b = 96 \<and> Call_depth \<sigma>b = Call_depth \<sigma>a \<and>
                  Accounts \<sigma>b = Accounts \<sigma>a \<and> Gas \<sigma>b \<ge> Gas \<sigma>a - 9"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule dup3_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka rb1018 max_stack_height_def)
     apply (rule continues_step)
      apply (rule add_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka)
     apply (rule continues_step)
      apply (rule swap1_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka)
    apply (rule continues_refl)
    apply (simp add: pca stka mema gas_cost_defs)
    done
  obtain \<sigma>b where pb: "continues_to env \<sigma>a \<sigma>b" and pcb: "Pc \<sigma>b = 496"
      and stkb: "Stack \<sigma>b = [0, bal + Call_value env, bal, Call_value env, 348, ret] @ rest"
      and memb: "Memory_size \<sigma>b = 96" and depthb: "Call_depth \<sigma>b = Call_depth \<sigma>a"
      and accb: "Accounts \<sigma>b = Accounts \<sigma>a" and gasb: "Gas \<sigma>b \<ge> Gas \<sigma>a - 9"
    using partB by blast
  have gasb': "Gas \<sigma>b \<ge> 27"
    using gasb gasa' by linarith
  have partC1: "\<exists>\<sigma>c1. continues_to env \<sigma>b \<sigma>c1 \<and> Pc \<sigma>c1 = 498 \<and>
                  Stack \<sigma>c1 = [bal + Call_value env, bal + Call_value env, bal,
                               Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>c1 = 96 \<and> Call_depth \<sigma>c1 = Call_depth \<sigma>b \<and>
                  Accounts \<sigma>c1 = Accounts \<sigma>b \<and> Gas \<sigma>c1 \<ge> Gas \<sigma>b - 5"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule pop_step)
         apply (auto simp add: exec_code pcb)[3]
     subgoal using gasb' by (simp add: gas_cost_defs)
     apply (simp add: stkb)
     apply (rule continues_step)
      apply (rule dup1_step)
         apply (auto simp add: exec_code pcb)[3]
     subgoal using gasb' by (simp add: gas_cost_defs)
     apply (simp add: stkb)
     apply (simp add: stkb rb1019 max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pcb stkb memb gas_cost_defs)
    done
  obtain \<sigma>c1 where pc1': "continues_to env \<sigma>b \<sigma>c1" and pcc1: "Pc \<sigma>c1 = 498"
      and stkc1: "Stack \<sigma>c1 = [bal + Call_value env, bal + Call_value env, bal,
                              Call_value env, 348, ret] @ rest"
      and memc1: "Memory_size \<sigma>c1 = 96" and depthc1: "Call_depth \<sigma>c1 = Call_depth \<sigma>b"
      and accc1: "Accounts \<sigma>c1 = Accounts \<sigma>b" and gasc1: "Gas \<sigma>c1 \<ge> Gas \<sigma>b - 5"
    using partC1 by blast
  have gasc1': "Gas \<sigma>c1 \<ge> 22"
    using gasc1 gasb' by linarith
  have partC2: "\<exists>\<sigma>c. continues_to env \<sigma>c1 \<sigma>c \<and> Pc \<sigma>c = 499 \<and>
                  Stack \<sigma>c = [bal, bal + Call_value env, bal + Call_value env, bal,
                               Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>c = 96 \<and> Call_depth \<sigma>c = Call_depth \<sigma>c1 \<and>
                  Accounts \<sigma>c = Accounts \<sigma>c1 \<and> Gas \<sigma>c \<ge> Gas \<sigma>c1 - 3"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule dup3_step)
         apply (auto simp add: exec_code pcc1)[3]
     subgoal using gasc1' by (simp add: gas_cost_defs)
     apply (simp add: stkc1 rb1018 max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pcc1 stkc1 memc1 gas_cost_defs)
    done
  obtain \<sigma>c where pc12: "continues_to env \<sigma>c1 \<sigma>c" and pcc: "Pc \<sigma>c = 499"
      and stkc: "Stack \<sigma>c = [bal, bal + Call_value env, bal + Call_value env, bal,
                              Call_value env, 348, ret] @ rest"
      and memc: "Memory_size \<sigma>c = 96" and depthc': "Call_depth \<sigma>c = Call_depth \<sigma>c1"
      and accc': "Accounts \<sigma>c = Accounts \<sigma>c1" and gasc2: "Gas \<sigma>c \<ge> Gas \<sigma>c1 - 3"
    using partC2 by blast
  have pc': "continues_to env \<sigma>b \<sigma>c" using continues_to_trans[OF pc1' pc12] .
  have depthc: "Call_depth \<sigma>c = Call_depth \<sigma>b" using depthc' depthc1 by simp
  have accc: "Accounts \<sigma>c = Accounts \<sigma>b" using accc' accc1 by simp
  have gasc: "Gas \<sigma>c \<ge> Gas \<sigma>b - 8"
    using gasc2 gasc1 by linarith
  have gasc': "Gas \<sigma>c \<ge> 19"
    using gasc gasb' by linarith
  have partD: "\<exists>\<sigma>'. continues_to env \<sigma>c \<sigma>' \<and> Pc \<sigma>' = 513 \<and>
                  Stack \<sigma>' = [bal + Call_value env, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>' = 96 \<and> Call_depth \<sigma>' = Call_depth \<sigma>c \<and>
                  Accounts \<sigma>' = Accounts \<sigma>c \<and> Gas \<sigma>' \<ge> Gas \<sigma>c - 19"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule gt_step)
         apply (auto simp add: exec_code pcc)[3]
     subgoal using gasc' by (simp add: gas_cost_defs)
     apply (simp add: stkc)
     apply (rule continues_step)
      apply (rule iszero_step)
         apply (auto simp add: exec_code pcc)[3]
     subgoal using gasc' by (simp add: gas_cost_defs)
     apply (simp add: stkc not_overflow)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pcc)[4]
      apply (simp add: pcc)
     subgoal using gasc' by (simp add: gas_cost_defs)
     subgoal using stkc rb1018 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule jumpi_taken_step)
         apply (auto simp add: exec_code pcc)[3]
     subgoal using gasc' by (simp add: gas_cost_defs)
     apply (simp add: stkc not_overflow)
     apply (simp add: stkc not_overflow)
     apply (simp add: jd513)
    apply (rule continues_refl)
    apply (simp add: memc gas_cost_defs)
    done
  obtain \<sigma>' where pd: "continues_to env \<sigma>c \<sigma>'" and pcd: "Pc \<sigma>' = 513"
      and stkd: "Stack \<sigma>' = [bal + Call_value env, bal, Call_value env, 348, ret] @ rest"
      and memd: "Memory_size \<sigma>' = 96" and depthd: "Call_depth \<sigma>' = Call_depth \<sigma>c"
      and accd: "Accounts \<sigma>' = Accounts \<sigma>c" and gasd: "Gas \<sigma>' \<ge> Gas \<sigma>c - 19"
    using partD by blast
  have ptot: "continues_to env \<sigma> \<sigma>'"
    using continues_to_trans[OF pa continues_to_trans[OF pb continues_to_trans[OF pc' pd]]] .
  have depth_tot: "Call_depth \<sigma>' = Call_depth \<sigma>"
    using depthd depthc depthb deptha by simp
  have acc_tot: "Accounts \<sigma>' = Accounts \<sigma>"
    using accd accc accb acca by simp
  have gas_tot: "Gas \<sigma>' \<ge> Gas \<sigma> - 45"
    using gasd gasc gasb gasa by linarith
  show ?thesis
    using ptot pcd stkd memd depth_tot acc_tot gas_tot
    by blast
qed

(*
  513-518 the JUMPI-taken ending
*)
lemma bank_deposit_513_reaches_348:
  fixes env :: evm_env and \<sigma> :: exec_state and v bal cv ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc513: "Pc \<sigma> = 513"
      and stk513: "Stack \<sigma> = [v, bal, cv, 348, ret] @ rest"
      and mem513: "Memory_size \<sigma> = 96"
      and jd348: "348 \<in> Valid_jumpdests env"
      and gas513: "Gas \<sigma> \<ge> 19"
      and rest_bound: "length rest < 1020"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = 348 \<and>
                Stack \<sigma>' = [v, ret] @ rest \<and>
                Memory_size \<sigma>' = 96 \<and> Call_depth \<sigma>' = Call_depth \<sigma> \<and>
                Accounts \<sigma>' = Accounts \<sigma> \<and> Gas \<sigma>' \<ge> Gas \<sigma> - 19"
proof -
  have partA: "\<exists>\<sigma>a. continues_to env \<sigma> \<sigma>a \<and> Pc \<sigma>a = 515 \<and>
                  Stack \<sigma>a = [348, bal, cv, v, ret] @ rest \<and>
                  Memory_size \<sigma>a = 96 \<and> Call_depth \<sigma>a = Call_depth \<sigma> \<and>
                  Accounts \<sigma>a = Accounts \<sigma> \<and> Gas \<sigma>a \<ge> Gas \<sigma> - 4"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule jumpdest_step)
         apply (auto simp add: exec_code pc513)[3]
     subgoal using gas513 by (simp add: gas_cost_defs)
     apply (rule continues_step)
      apply (rule swap3_step)
         apply (auto simp add: exec_code pc513)[3]
     subgoal using gas513 by (simp add: gas_cost_defs)
     apply (simp add: stk513)
    apply (rule continues_refl)
    apply (simp add: pc513 stk513 mem513 gas_cost_defs)
    done
  obtain \<sigma>a where pa: "continues_to env \<sigma> \<sigma>a" and pca: "Pc \<sigma>a = 515"
      and stka: "Stack \<sigma>a = [348, bal, cv, v, ret] @ rest"
      and mema: "Memory_size \<sigma>a = 96" and deptha: "Call_depth \<sigma>a = Call_depth \<sigma>"
      and acca: "Accounts \<sigma>a = Accounts \<sigma>" and gasa: "Gas \<sigma>a \<ge> Gas \<sigma> - 4"
    using partA by blast
  have gasa': "Gas \<sigma>a \<ge> 15"
    using gasa gas513 by linarith
  have partB: "\<exists>\<sigma>b. continues_to env \<sigma>a \<sigma>b \<and> Pc \<sigma>b = 518 \<and>
                  Stack \<sigma>b = [348, v, ret] @ rest \<and>
                  Memory_size \<sigma>b = 96 \<and> Call_depth \<sigma>b = Call_depth \<sigma>a \<and>
                  Accounts \<sigma>b = Accounts \<sigma>a \<and> Gas \<sigma>b \<ge> Gas \<sigma>a - 7"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule swap2_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka)
     apply (rule continues_step)
      apply (rule pop_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka)
     apply (rule continues_step)
      apply (rule pop_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka)
    apply (rule continues_refl)
    apply (simp add: pca stka mema gas_cost_defs)
    done
  obtain \<sigma>b where pb: "continues_to env \<sigma>a \<sigma>b" and pcb: "Pc \<sigma>b = 518"
      and stkb: "Stack \<sigma>b = [348, v, ret] @ rest"
      and memb: "Memory_size \<sigma>b = 96" and depthb: "Call_depth \<sigma>b = Call_depth \<sigma>a"
      and accb: "Accounts \<sigma>b = Accounts \<sigma>a" and gasb: "Gas \<sigma>b \<ge> Gas \<sigma>a - 7"
    using partB by blast
  have gasb': "Gas \<sigma>b \<ge> 8"
    using gasb gasa' by linarith
  have final: "continues_to env \<sigma>b (\<sigma>b\<lparr>Stack := [v, ret] @ rest, Gas := Gas \<sigma>b - 8, Pc := 348\<rparr>)"
    apply (rule continues_step[OF jump_step])
        apply (auto simp add: exec_code pcb stkb gas_cost_defs continues_refl jd348)
    subgoal using gasb' by (simp add: gas_cost_defs)
    done
  obtain \<sigma>' where pd: "continues_to env \<sigma>b \<sigma>'" and pcd: "Pc \<sigma>' = 348"
      and stkd: "Stack \<sigma>' = [v, ret] @ rest" and memd: "Memory_size \<sigma>' = 96"
      and depthd: "Call_depth \<sigma>' = Call_depth \<sigma>b" and accd: "Accounts \<sigma>' = Accounts \<sigma>b"
      and gasd: "Gas \<sigma>' \<ge> Gas \<sigma>b - 8"
    using final memb by auto
  have ptot: "continues_to env \<sigma> \<sigma>'"
    using continues_to_trans[OF pa continues_to_trans[OF pb pd]] .
  have depth_tot: "Call_depth \<sigma>' = Call_depth \<sigma>"
    using depthd depthb deptha by simp
  have acc_tot: "Accounts \<sigma>' = Accounts \<sigma>"
    using accd accb acca by simp
  have gas_tot: "Gas \<sigma>' \<ge> Gas \<sigma> - 19"
    using gasd gasb gasa by linarith
  show ?thesis
    using ptot pcd stkd memd depth_tot acc_tot gas_tot
    by blast
qed

(* 348-413 the balance slot SSTORE itself: gets the mask
   caller/slot 0/KECCAK key as the SLOAD block *)
lemma bank_deposit_sstore_reaches:
  fixes env :: evm_env and \<sigma> :: exec_state and v ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc348: "Pc \<sigma> = 348" and stk348: "Stack \<sigma> = [v, ret] @ rest"
      and mem348: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static_ok: "\<not> Static_call env"
      and jd_ret: "unat ret \<in> Valid_jumpdests env"
      and gas348: "Gas \<sigma> \<ge> 22207"
      and rest_bound: "length rest < 1015"
  shows "\<exists>\<sigma>' key. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = unat ret \<and>
           Stack \<sigma>' = rest \<and>
           key = keccak (memory_read 0 64
                   (memory_write 32 (word_rsplit (0 :: evm_word))
                     (memory_write 0
                       (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                        255,255,255,255,255,255,255,255,255,255]
                                                       :: 8 word list))
                                     (ucast (Caller_address env))) :: evm_word))
                       (Memory \<sigma>)))) \<and>
           Accounts \<sigma>' = Accounts (set_storage_slot \<sigma> (Current_address env) key v) \<and>
           Memory_size \<sigma>' = 96 \<and>
           Call_depth \<sigma>' = Call_depth \<sigma> \<and>
           Gas \<sigma>' \<ge> Gas \<sigma> - 22207"
proof -  have rb1023: "length rest < 1023" using rest_bound by linarith
  have rb1022: "length rest < 1022" using rest_bound by linarith
  have rb1021: "length rest < 1021" using rest_bound by linarith
  have rb1020: "length rest < 1020" using rest_bound by linarith
  have rb1019: "length rest < 1019" using rest_bound by linarith
  have step1: "continues_to env \<sigma>
      (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                      (memory_write 0
                        (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                         255,255,255,255,255,255,255,255,255,255]
                                                        :: 8 word list))
                                      (ucast (Caller_address env))) :: evm_word))
                        (Memory \<sigma>)),
          Memory_size := 96, Stack := [0, 64, v, ret] @ rest,
          Gas := Gas \<sigma> - 49, Pc := 408\<rparr>)"
   apply (rule continues_step)
    apply (rule jumpdest_step)
       apply (auto simp add: exec_code pc348 gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available stk348 rb1022 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code stk348 rb1021 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule caller_step)
       apply (auto simp add: exec_code stk348 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code stk348 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code stk348 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code stk348 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem348 gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code stk348 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code stk348 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem348 gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code stk348 rb1021 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step[OF push0_step])
       apply (auto simp add: exec_code op_available stk348 rb1021 max_stack_height_def gas_cost_defs
                              continues_refl)
   subgoal using gas348 by simp

  done
  define \<sigma>1 where "\<sigma>1 = \<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                      (memory_write 0
                        (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                         255,255,255,255,255,255,255,255,255,255]
                                                        :: 8 word list))
                                      (ucast (Caller_address env))) :: evm_word))
                        (Memory \<sigma>)),
          Memory_size := 96, Stack := [0, 64, v, ret] @ rest,
          Gas := Gas \<sigma> - 49, Pc := 408\<rparr>"
  have pc1: "Pc \<sigma>1 = 408" and stk1: "Stack \<sigma>1 = [0, 64, v, ret] @ rest"
       and mem1: "Memory_size \<sigma>1 = 96" and gas1: "Gas \<sigma>1 \<ge> Gas \<sigma> - 49"
       and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>" and acc1: "Accounts \<sigma>1 = Accounts \<sigma>"
    unfolding \<sigma>1_def using gas348 by simp_all

  define key where "key = keccak (memory_read 0 64 (Memory \<sigma>1))"
  define \<sigma>1a where "\<sigma>1a = \<sigma>1\<lparr>Stack := [key, v, ret] @ rest, Memory_size := 96,
                              Gas := Gas \<sigma>1 - 42, Pc := 409\<rparr>"
  have keccak_step': "continues_to env \<sigma>1 \<sigma>1a"
    unfolding \<sigma>1a_def key_def
    apply (rule continues_step[OF keccak256_step])
        apply (auto simp add: exec_code pc1 stk1 mem1 gas_cost_defs continues_refl)
    subgoal using gas1 gas348 by simp
    done
  have pc1a: "Pc \<sigma>1a = 409" and stk1a: "Stack \<sigma>1a = [key, v, ret] @ rest"
       and mem1a: "Memory_size \<sigma>1a = 96" and gas1a: "Gas \<sigma>1a = Gas \<sigma>1 - 42"
    unfolding \<sigma>1a_def by simp_all
  have acc1a: "Accounts \<sigma>1a = Accounts \<sigma>1" and depth1a: "Call_depth \<sigma>1a = Call_depth \<sigma>1"
    unfolding \<sigma>1a_def by simp_all
  have gas1a': "Gas \<sigma>1a \<ge> Gas \<sigma> - 91"
    using gas1a gas1 by linarith

  have key_eq: "key = keccak (memory_read 0 64
                  (memory_write 32 (word_rsplit (0 :: evm_word))
                    (memory_write 0
                      (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                       255,255,255,255,255,255,255,255,255,255]
                                                      :: 8 word list))
                                    (ucast (Caller_address env))) :: evm_word))
                      (Memory \<sigma>))))"
    unfolding key_def \<sigma>1_def by simp

  have gas1a'': "Gas \<sigma>1a \<ge> 22116"
    using gas1a' gas348 by linarith
  define \<sigma>1b where "\<sigma>1b = \<sigma>1a\<lparr>Stack := v # key # v # ret # rest, Gas := Gas \<sigma>1a - 3, Pc := 410\<rparr>"
  have dup2_step': "continues_to env \<sigma>1a \<sigma>1b"
    unfolding \<sigma>1b_def
    apply (rule continues_step[OF dup2_step])
       apply (auto simp add: exec_code pc1a stk1a rb1021 max_stack_height_def gas_cost_defs continues_refl)
    subgoal using gas1a'' by (simp add: gas_cost_defs)
    done
  have pc1b: "Pc \<sigma>1b = 410" and stk1b: "Stack \<sigma>1b = v # key # v # ret # rest"
       and mem1b: "Memory_size \<sigma>1b = 96" and gas1b: "Gas \<sigma>1b = Gas \<sigma>1a - 3"
    unfolding \<sigma>1b_def using mem1a by simp_all
  have acc1b: "Accounts \<sigma>1b = Accounts \<sigma>1a" and depth1b: "Call_depth \<sigma>1b = Call_depth \<sigma>1a"
    unfolding \<sigma>1b_def by simp_all
  have gas1b': "Gas \<sigma>1b \<ge> 22113"
    using gas1b gas1a'' by linarith

  define \<sigma>1c where "\<sigma>1c = \<sigma>1b\<lparr>Stack := key # v # v # ret # rest, Gas := Gas \<sigma>1b - 3, Pc := 411\<rparr>"
  have swap1_step': "continues_to env \<sigma>1b \<sigma>1c"
    unfolding \<sigma>1c_def
    apply (rule continues_step[OF swap1_step])
       apply (auto simp add: exec_code pc1b stk1b gas_cost_defs continues_refl)
    subgoal using gas1b' by (simp add: gas_cost_defs)
    done
  have pc1c: "Pc \<sigma>1c = 411" and stk1c: "Stack \<sigma>1c = key # v # v # ret # rest"
       and mem1c: "Memory_size \<sigma>1c = 96" and gas1c: "Gas \<sigma>1c = Gas \<sigma>1b - 3"
    unfolding \<sigma>1c_def using mem1b by simp_all
  have acc1c: "Accounts \<sigma>1c = Accounts \<sigma>1b" and depth1c: "Call_depth \<sigma>1c = Call_depth \<sigma>1b"
    unfolding \<sigma>1c_def by simp_all
  have gas1c': "Gas \<sigma>1c \<ge> 22110"
    using gas1c gas1b' by linarith

  define new_cost where "new_cost = gas_SSTORE_cost v (get_storage_slot \<sigma>1c (Current_address env) key)
                                            (get_original_storage_slot env (Current_address env) key)
                                            (is_storage_warm \<sigma>1c (Current_address env) key)"
  have new_cost_le: "new_cost \<le> 22100"
    unfolding new_cost_def by (rule sstore_cost_le)
  define new_refund where "new_refund =
             (let current = get_storage_slot \<sigma>1c (Current_address env) key;
                  orig = get_original_storage_slot env (Current_address env) key;
                  r = int (Gas_refund \<sigma>1c) + sstore_gas_refund v current orig
              in if r < 0 then 0 else nat r)"

  have sstore_step': "continues_to env \<sigma>1c
      ((set_storage_slot \<sigma>1c (Current_address env) key v)
         \<lparr> Stack := v # ret # rest,
           Gas := Gas \<sigma>1c - new_cost,
           Gas_refund := new_refund,
           Accessed_storage_keys := finsert (Current_address env, key) (Accessed_storage_keys \<sigma>1c),
           Pc := 412 \<rparr>)"
    apply (rule continues_step[OF sstore_step])
           apply (simp add: exec_code)
          apply (simp add: pc1c)
         apply (simp add: pc1c)
        apply (simp add: static_ok)
       apply (simp add: stk1c)
       subgoal using gas1c' by linarith
      apply (rule new_cost_def)
     subgoal using gas1c' new_cost_le by linarith
    apply (rule new_refund_def)
    apply (simp add: pc1c continues_refl)
    done  define \<sigma>2 where "\<sigma>2 = (set_storage_slot \<sigma>1c (Current_address env) key v)
         \<lparr> Stack := v # ret # rest,
           Gas := Gas \<sigma>1c - new_cost,
           Gas_refund := new_refund,
           Accessed_storage_keys := finsert (Current_address env, key) (Accessed_storage_keys \<sigma>1c),
           Pc := 412 \<rparr>"
  have sstore_step'': "continues_to env \<sigma>1c \<sigma>2" using sstore_step' unfolding \<sigma>2_def .
  have pc2: "Pc \<sigma>2 = 412" and stk2: "Stack \<sigma>2 = v # ret # rest"
    unfolding \<sigma>2_def by simp_all
  have mem2: "Memory_size \<sigma>2 = 96"
    unfolding \<sigma>2_def
    using set_storage_slot_memory_size_indep mem1c
    by (simp del: set_storage_slot.simps)
  have depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>1c"
    unfolding \<sigma>2_def
    using set_storage_slot_call_depth_indep
    by (simp del: set_storage_slot.simps)
  have acc2: "Accounts \<sigma>2 = Accounts (set_storage_slot \<sigma>1c (Current_address env) key v)"
    unfolding \<sigma>2_def by simp
  have gas2: "Gas \<sigma>2 \<ge> Gas \<sigma>1c - 22100"
    unfolding \<sigma>2_def
    using new_cost_le by simp
  have pop_ex: "\<exists>\<sigma>3. continues_to env \<sigma>2 \<sigma>3 \<and> Pc \<sigma>3 = 413 \<and> Stack \<sigma>3 = ret # rest \<and>
                  Memory_size \<sigma>3 = 96 \<and> Call_depth \<sigma>3 = Call_depth \<sigma>2 \<and>
                  Accounts \<sigma>3 = Accounts \<sigma>2 \<and> Gas \<sigma>3 \<ge> Gas \<sigma>2 - 2"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule pop_step)
         apply (auto simp add: exec_code pc2)[3]
     subgoal using gas1c' gas2 by (simp add: gas_cost_defs)
     apply (simp add: stk2)
    apply (rule continues_refl)
    apply (simp add: pc2 stk2 mem2 gas_cost_defs)
    done
  obtain \<sigma>3 where pop1: "continues_to env \<sigma>2 \<sigma>3" and pc3: "Pc \<sigma>3 = 413"      and stk3: "Stack \<sigma>3 = ret # rest" and mem3: "Memory_size \<sigma>3 = 96"
      and depth3: "Call_depth \<sigma>3 = Call_depth \<sigma>2" and acc3: "Accounts \<sigma>3 = Accounts \<sigma>2"
      and gas3: "Gas \<sigma>3 \<ge> Gas \<sigma>2 - 2"
    using pop_ex by blast

  have jump_ex: "continues_to env \<sigma>3 (\<sigma>3\<lparr>Stack := rest, Gas := Gas \<sigma>3 - 8, Pc := unat ret\<rparr>)"
    apply (rule continues_step[OF jump_step])
        apply (auto simp add: exec_code pc3 stk3 gas_cost_defs continues_refl jd_ret)
    subgoal using gas1c' gas2 gas3 by linarith
    done
  define \<sigma>' where "\<sigma>' = \<sigma>3\<lparr>Stack := rest, Gas := Gas \<sigma>3 - 8, Pc := unat ret\<rparr>"
  have jump_final: "continues_to env \<sigma>3 \<sigma>'" using jump_ex unfolding \<sigma>'_def .
  have pcd: "Pc \<sigma>' = unat ret" and stkd: "Stack \<sigma>' = rest" and memd: "Memory_size \<sigma>' = 96"
    unfolding \<sigma>'_def using mem3 by simp_all
  have depthd: "Call_depth \<sigma>' = Call_depth \<sigma>3" and accd: "Accounts \<sigma>' = Accounts \<sigma>3"
    unfolding \<sigma>'_def by simp_all

  have full_chain: "continues_to env \<sigma> \<sigma>'"
    using continues_to_trans[OF step1[folded \<sigma>1_def]
            continues_to_trans[OF keccak_step' continues_to_trans[OF dup2_step'
              continues_to_trans[OF swap1_step' continues_to_trans[OF sstore_step''
                continues_to_trans[OF pop1 jump_final]]]]]] .
  have acc_chain: "Accounts \<sigma>1c = Accounts \<sigma>"
    using acc1c acc1b acc1a acc1 by simp
  have get_acc_chain: "get_account \<sigma>1c (Current_address env) = get_account \<sigma> (Current_address env)"
    using acc_chain by (simp add: get_account.simps)
  have acc_final: "Accounts \<sigma>' = Accounts (set_storage_slot \<sigma> (Current_address env) key v)"
    using accd acc3 acc2
    by (simp add: set_storage_slot_accounts_eq acc_chain get_acc_chain Let_def set_account.simps)
  have gas_final: "Gas \<sigma>' \<ge> Gas \<sigma> - 22207"
    unfolding \<sigma>'_def
    apply simp
    using gas3 gas2 gas1c gas1c' gas1b gas1b' gas1a'' gas1a' gas348 by linarith
  have depth_final: "Call_depth \<sigma>' = Call_depth \<sigma>"
    using depthd depth3 depth2 depth1c depth1b depth1a depth1 by simp

  show ?thesis
    apply (rule exI, rule exI, rule conjI)
     apply (rule full_chain)
    using pcd stkd key_eq acc_final memd depth_final gas_final
    by simp
qed

(* Static_call env case so fails since sstore *)
lemma bank_deposit_sstore_static_invalid:
  fixes env :: evm_env and \<sigma> :: exec_state and v ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc348: "Pc \<sigma> = 348" and stk348: "Stack \<sigma> = [v, ret] @ rest"
      and mem348: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and gas348: "Gas \<sigma> \<ge> 22207"
      and rest_bound: "length rest < 1015"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and> step env \<sigma>' = Done \<sigma>' FInvalid \<and>
                Accounts \<sigma>' = Accounts \<sigma>"
proof -
  have rb1023: "length rest < 1023" using rest_bound by linarith
  have rb1022: "length rest < 1022" using rest_bound by linarith
  have rb1021: "length rest < 1021" using rest_bound by linarith
  have rb1020: "length rest < 1020" using rest_bound by linarith
  have rb1019: "length rest < 1019" using rest_bound by linarith
  have step1: "continues_to env \<sigma>
      (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                      (memory_write 0
                        (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                         255,255,255,255,255,255,255,255,255,255]
                                                        :: 8 word list))
                                      (ucast (Caller_address env))) :: evm_word))
                        (Memory \<sigma>)),
          Memory_size := 96, Stack := [0, 64, v, ret] @ rest,
          Gas := Gas \<sigma> - 49, Pc := 408\<rparr>)"
   apply (rule continues_step)
    apply (rule jumpdest_step)
       apply (auto simp add: exec_code pc348 gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available stk348 rb1022 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code stk348 rb1021 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule caller_step)
       apply (auto simp add: exec_code stk348 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code stk348 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code stk348 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code stk348 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem348 gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code stk348 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code stk348 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem348 gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code stk348 rb1021 max_stack_height_def gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas348 by simp
   apply (rule continues_step[OF push0_step])
       apply (auto simp add: exec_code op_available stk348 rb1021 max_stack_height_def gas_cost_defs
                              continues_refl)
   subgoal using gas348 by simp

  done
  define \<sigma>1 where "\<sigma>1 = \<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                      (memory_write 0
                        (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                         255,255,255,255,255,255,255,255,255,255]
                                                        :: 8 word list))
                                      (ucast (Caller_address env))) :: evm_word))
                        (Memory \<sigma>)),
          Memory_size := 96, Stack := [0, 64, v, ret] @ rest,
          Gas := Gas \<sigma> - 49, Pc := 408\<rparr>"
  have pc1: "Pc \<sigma>1 = 408" and stk1: "Stack \<sigma>1 = [0, 64, v, ret] @ rest"
       and mem1: "Memory_size \<sigma>1 = 96" and gas1: "Gas \<sigma>1 \<ge> Gas \<sigma> - 49"
       and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>" and acc1: "Accounts \<sigma>1 = Accounts \<sigma>"
    unfolding \<sigma>1_def using gas348 by simp_all

  define key where "key = keccak (memory_read 0 64 (Memory \<sigma>1))"
  define \<sigma>1a where "\<sigma>1a = \<sigma>1\<lparr>Stack := [key, v, ret] @ rest, Memory_size := 96,
                              Gas := Gas \<sigma>1 - 42, Pc := 409\<rparr>"
  have keccak_step': "continues_to env \<sigma>1 \<sigma>1a"
    unfolding \<sigma>1a_def key_def
    apply (rule continues_step[OF keccak256_step])
        apply (auto simp add: exec_code pc1 stk1 mem1 gas_cost_defs continues_refl)
    subgoal using gas1 gas348 by simp
    done
  have pc1a: "Pc \<sigma>1a = 409" and stk1a: "Stack \<sigma>1a = [key, v, ret] @ rest"
       and mem1a: "Memory_size \<sigma>1a = 96" and gas1a: "Gas \<sigma>1a = Gas \<sigma>1 - 42"
    unfolding \<sigma>1a_def by simp_all
  have acc1a: "Accounts \<sigma>1a = Accounts \<sigma>1" and depth1a: "Call_depth \<sigma>1a = Call_depth \<sigma>1"
    unfolding \<sigma>1a_def by simp_all
  have gas1a': "Gas \<sigma>1a \<ge> Gas \<sigma> - 91"
    using gas1a gas1 by linarith

  have gas1a'': "Gas \<sigma>1a \<ge> 22116"
    using gas1a' gas348 by linarith
  define \<sigma>1b where "\<sigma>1b = \<sigma>1a\<lparr>Stack := v # key # v # ret # rest, Gas := Gas \<sigma>1a - 3, Pc := 410\<rparr>"
  have dup2_step': "continues_to env \<sigma>1a \<sigma>1b"
    unfolding \<sigma>1b_def
    apply (rule continues_step[OF dup2_step])
       apply (auto simp add: exec_code pc1a stk1a rb1021 max_stack_height_def gas_cost_defs continues_refl)
    subgoal using gas1a'' by (simp add: gas_cost_defs)
    done
  have pc1b: "Pc \<sigma>1b = 410" and stk1b: "Stack \<sigma>1b = v # key # v # ret # rest"
       and mem1b: "Memory_size \<sigma>1b = 96" and gas1b: "Gas \<sigma>1b = Gas \<sigma>1a - 3"
    unfolding \<sigma>1b_def using mem1a by simp_all
  have acc1b: "Accounts \<sigma>1b = Accounts \<sigma>1a" and depth1b: "Call_depth \<sigma>1b = Call_depth \<sigma>1a"
    unfolding \<sigma>1b_def by simp_all
  have gas1b': "Gas \<sigma>1b \<ge> 22113"
    using gas1b gas1a'' by linarith

  define \<sigma>1c where "\<sigma>1c = \<sigma>1b\<lparr>Stack := key # v # v # ret # rest, Gas := Gas \<sigma>1b - 3, Pc := 411\<rparr>"
  have swap1_step': "continues_to env \<sigma>1b \<sigma>1c"
    unfolding \<sigma>1c_def
    apply (rule continues_step[OF swap1_step])
       apply (auto simp add: exec_code pc1b stk1b gas_cost_defs continues_refl)
    subgoal using gas1b' by (simp add: gas_cost_defs)
    done
  have pc1c: "Pc \<sigma>1c = 411" and stk1c: "Stack \<sigma>1c = key # v # v # ret # rest"
       and mem1c: "Memory_size \<sigma>1c = 96" and gas1c: "Gas \<sigma>1c = Gas \<sigma>1b - 3"
    unfolding \<sigma>1c_def using mem1b by simp_all
  have acc1c: "Accounts \<sigma>1c = Accounts \<sigma>1b" and depth1c: "Call_depth \<sigma>1c = Call_depth \<sigma>1b"
    unfolding \<sigma>1c_def by simp_all
  have gas1c': "Gas \<sigma>1c \<ge> 22110"
    using gas1c gas1b' by linarith

  have pc_ok: "\<not> IArray.length (get_current_code env \<sigma>1c) \<le> Pc \<sigma>1c"
    using exec_code pc1c by simp
  have decode: "get_current_instruction env \<sigma>1c = Some SSTORE"
    using exec_code pc1c stk1c
    unfolding get_current_instruction_def
    by simp
  have result: "execute_mnemonic SSTORE env \<sigma>1c = Done \<sigma>1c FInvalid"
    using static by simp
  have invalid: "step env \<sigma>1c = Done \<sigma>1c FInvalid"
    using exec_code pc_ok decode result
    by (simp add: step.simps Let_def del: execute_mnemonic_def)
  have full_chain: "continues_to env \<sigma> \<sigma>1c"
    using continues_to_trans[OF step1[folded \<sigma>1_def]
            continues_to_trans[OF keccak_step' continues_to_trans[OF dup2_step' swap1_step']]] .
  have acc_final: "Accounts \<sigma>1c = Accounts \<sigma>"
    using acc1c acc1b acc1a acc1 by simp
  show ?thesis
    using full_chain invalid acc_final by blast
qed

(* 74-75 (JUMPDEST, STOP): deposit() success path ending*)
lemma bank_deposit_stop:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc74: "Pc \<sigma> = 74"
      and gas74: "Gas \<sigma> \<ge> 1"
      and inv_sigma: "bank_inv \<sigma>"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
proof -
  have step1: "continues_to env \<sigma> (\<sigma>\<lparr>Gas := Gas \<sigma> - 1, Pc := 75\<rparr>)"
    apply (rule continues_step[OF jumpdest_step])
       apply (auto simp add: exec_code pc74 gas_cost_defs continues_refl)
    subgoal using gas74 by (simp add: gas_cost_defs)
    done
  define \<sigma>1 where "\<sigma>1 = \<sigma>\<lparr>Gas := Gas \<sigma> - 1, Pc := 75\<rparr>"
  have pc1: "Pc \<sigma>1 = 75" unfolding \<sigma>1_def by simp
  have acc1: "Accounts \<sigma>1 = Accounts \<sigma>" unfolding \<sigma>1_def by simp
  have stop_result: "step env \<sigma>1 = Done \<sigma>1 FHalted"
    apply (rule stop_step)
      apply (simp add: exec_code)
     apply (simp add: pc1)
    apply (simp add: pc1)
    done
  have exec1: "executes_to env \<sigma>1 \<sigma>1 FHalted"
    using exec_done[OF stop_result] .
  have full: "executes_to env \<sigma> \<sigma>1 FHalted"
    using continues_to_executes_to[OF step1[folded \<sigma>1_def] exec1] .
  have inv1: "bank_inv \<sigma>1"
    using inv_sigma inv_Accounts_indep[OF acc1] by simp
  show ?thesis
    using full inv1 by blast
qed


(*
  deposit() leg (path 7): 0-12 -> 13-28 -> 29-39 ->
  66-73 -> 276-347 -> 468-477 -> 414-422 -> 478-488 -> 414-422 -> 489-504
  -> 513-518 -> 348-413 -> 74-75.
*)
theorem bank_deposit_success:
  fixes env :: evm_env and sig0 :: exec_state and \<sigma>1 :: exec_state and key bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static_ok: "\<not> Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0"
      and jd66: "66 \<in> Valid_jumpdests env"
      and jd276: "276 \<in> Valid_jumpdests env"
      and jd468: "468 \<in> Valid_jumpdests env"
      and jd478: "478 \<in> Valid_jumpdests env"
      and jd489: "489 \<in> Valid_jumpdests env"
      and jd414: "414 \<in> Valid_jumpdests env"
      and jd513: "513 \<in> Valid_jumpdests env"
      and jd348: "348 \<in> Valid_jumpdests env"
      and jd74: "74 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and sigma1_def: "\<sigma>1 = sig0\<lparr>
             Memory :=
               fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
             Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 13\<rparr>"
      and key_def: "key = keccak (memory_read 0 64
                      (memory_write 32 (word_rsplit (0 :: evm_word))
                        (memory_write 0
                          (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                           255,255,255,255,255,255,255,255,255,255]
                                                          :: 8 word list))
                                        (ucast (Caller_address env))) :: evm_word))
                          (Memory \<sigma>1))))"
      and bal_def: "bal = get_storage_slot \<sigma>1 (Current_address env) key"
      and not_overflow: "\<not> bal > bal + Call_value env"
      and no_overflow: "(\<Sum>i \<in> fmdom' (Storage (get_account \<sigma>1 (Current_address env))).
                           unat (the (fmlookup (Storage (get_account \<sigma>1 (Current_address env))) i)))
                         < 2 ^ LENGTH(256)"
      and bank_balance_includes_call_value: "unat (sum_storage (Storage (get_account \<sigma>1 (Current_address env))))
                       + unat (Call_value env)
                     \<le> unat (Balance (get_account \<sigma>1 (Current_address env)))"
      and gas0: "Gas sig0 \<ge> 24691"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env sig0 sigF fin \<and> bank_inv sigF"
proof -
  have g0_39: "Gas sig0 \<ge> 39" using gas0 by linarith
  have step1: "continues_to env sig0 \<sigma>1"
    unfolding sigma1_def
    by (rule bank_prologue[OF exec_code pc0 stk0 mem0 g0_39 cds_ok])
  have pc1: "Pc \<sigma>1 = 13" and stk1: "Stack \<sigma>1 = []" and mem1: "Memory_size \<sigma>1 = 96"
       and gas1: "Gas \<sigma>1 = Gas sig0 - 39"
    unfolding sigma1_def by simp_all
  have acc1: "Accounts \<sigma>1 = Accounts sig0" and depth1: "Call_depth \<sigma>1 = Call_depth sig0"
    unfolding sigma1_def by simp_all
  have gas1': "Gas \<sigma>1 \<ge> 24652" using gas1 gas0 by linarith

  have sel_ne1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                    (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 \<noteq> 0x3ccfd60b"
    using sel_eq by simp
  have g1_33: "Gas \<sigma>1 \<ge> 33" using gas1' by linarith
  define \<sigma>2 where "\<sigma>2 = \<sigma>1\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>1 - 33, Pc := 29\<rparr>"
  have step2: "continues_to env \<sigma>1 \<sigma>2"
    unfolding \<sigma>2_def
    by (rule bank_selector1[OF exec_code pc1 stk1 g1_33 op_available sel_ne1])
  have pc2: "Pc \<sigma>2 = 29"
       and stk2: "Stack \<sigma>2 = [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem2: "Memory_size \<sigma>2 = 96" and gas2: "Gas \<sigma>2 = Gas \<sigma>1 - 33"
    unfolding \<sigma>2_def using mem1 by simp_all
  have acc2: "Accounts \<sigma>2 = Accounts \<sigma>1" and depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>1"
    unfolding \<sigma>2_def by simp_all
  have gas2': "Gas \<sigma>2 \<ge> 24619" using gas2 gas1' by linarith

  have sel_eq2: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                    (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0"
    using sel_eq .
  have g2_22: "Gas \<sigma>2 \<ge> 22" using gas2' by linarith
  define \<sigma>3 where "\<sigma>3 = \<sigma>2\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>2 - 22, Pc := 66\<rparr>"
  have step3: "continues_to env \<sigma>2 \<sigma>3"
    unfolding \<sigma>3_def
    by (rule bank_selector2_matched[OF exec_code pc2 stk2 g2_22 sel_eq2 jd66])
  have pc3: "Pc \<sigma>3 = 66"
       and stk3': "Stack \<sigma>3 = [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem3: "Memory_size \<sigma>3 = 96" and gas3: "Gas \<sigma>3 = Gas \<sigma>2 - 22"
    unfolding \<sigma>3_def using mem2 by simp_all
  have acc3: "Accounts \<sigma>3 = Accounts \<sigma>2" and depth3: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
    unfolding \<sigma>3_def by simp_all
  have gas3': "Gas \<sigma>3 \<ge> 24597" using gas3 gas2' by linarith

  have g3_15: "Gas \<sigma>3 \<ge> 15" using gas3' by linarith
  define \<sigma>4 where "\<sigma>4 = \<sigma>3\<lparr>Stack := [74, (word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>3 - 15, Pc := 276\<rparr>"
  have step4: "continues_to env \<sigma>3 \<sigma>4"
    unfolding \<sigma>4_def
    by (rule bank_deposit_body_reaches_276[OF exec_code pc3 stk3' g3_15 jd276])
  have pc4: "Pc \<sigma>4 = 276"
       and stk4: "Stack \<sigma>4 = [74, (word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem4: "Memory_size \<sigma>4 = 96" and gas4: "Gas \<sigma>4 = Gas \<sigma>3 - 15"
    unfolding \<sigma>4_def using mem3 by simp_all
  have acc4: "Accounts \<sigma>4 = Accounts \<sigma>3" and depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>3"
    unfolding \<sigma>4_def by simp_all
  have gas4': "Gas \<sigma>4 \<ge> 24582" using gas4 gas3' by linarith
  have mem_chain4: "Memory \<sigma>4 = Memory \<sigma>1"
    unfolding \<sigma>4_def \<sigma>3_def \<sigma>2_def by simp
  have acc_chain4: "Accounts \<sigma>4 = Accounts \<sigma>1"
    using acc4 acc3 acc2 by simp

  have rest_bound4: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1015"
    by simp
  have g4_2213: "Gas \<sigma>4 \<ge> 2213" using gas4' by linarith
  obtain \<sigma>5 bal5 where sload1: "continues_to env \<sigma>4 \<sigma>5" and pc5: "Pc \<sigma>5 = 468"
      and stk5: "Stack \<sigma>5 = [bal5, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and bal5_def: "bal5 = get_storage_slot \<sigma>4 (Current_address env)
               (keccak (memory_read 0 64
                 (memory_write 32 (word_rsplit (0 :: evm_word))
                   (memory_write 0
                     (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                      255,255,255,255,255,255,255,255,255,255]
                                                     :: 8 word list))
                                   (ucast (Caller_address env))) :: evm_word))
                     (Memory \<sigma>4)))))"
      and mem5: "Memory_size \<sigma>5 = 96" and depth5: "Call_depth \<sigma>5 = Call_depth \<sigma>4"
      and acc5: "Accounts \<sigma>5 = Accounts \<sigma>4" and gas5: "Gas \<sigma>5 \<ge> Gas \<sigma>4 - 2213"
    using bank_deposit_sload_reaches_468
            [OF exec_code pc4 stk4 mem4 op_available jd468 g4_2213 rest_bound4]
    by blast
  have gas5': "Gas \<sigma>5 \<ge> 22369" using gas5 gas4' by linarith
  have bal5_eq: "bal5 = bal"
    unfolding bal5_def bal_def key_def
    by (simp add: mem_chain4 get_storage_slot_Accounts_indep[OF acc_chain4])
  have stk5': "Stack \<sigma>5 = [bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                 take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
               :: evm_word) >> 224]"
    using stk5 bal5_eq by simp

  have g5_52: "Gas \<sigma>5 \<ge> 52" using gas5' by linarith
  obtain \<sigma>6 where tramp1: "continues_to env \<sigma>5 \<sigma>6" and pc6: "Pc \<sigma>6 = 478"
      and stk6: "Stack \<sigma>6 = [bal, 0, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem6: "Memory_size \<sigma>6 = 96" and depth6: "Call_depth \<sigma>6 = Call_depth \<sigma>5"
      and acc6: "Accounts \<sigma>6 = Accounts \<sigma>5" and gas6: "Gas \<sigma>6 \<ge> Gas \<sigma>5 - 47"
    using bank_deposit_trampoline1_reaches_478
            [OF exec_code pc5 stk5' mem5 op_available jd478 jd414 g5_52 rest_bound4]
    by blast
  have gas6': "Gas \<sigma>6 \<ge> 22322" using gas6 gas5' by linarith

  have g6_55: "Gas \<sigma>6 \<ge> 55" using gas6' by linarith
  obtain \<sigma>7 where tramp2: "continues_to env \<sigma>6 \<sigma>7" and pc7: "Pc \<sigma>7 = 489"
      and stk7: "Stack \<sigma>7 = [Call_value env, 0, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem7: "Memory_size \<sigma>7 = 96" and depth7: "Call_depth \<sigma>7 = Call_depth \<sigma>6"
      and acc7: "Accounts \<sigma>7 = Accounts \<sigma>6" and gas7: "Gas \<sigma>7 \<ge> Gas \<sigma>6 - 50"
    using bank_deposit_trampoline2_reaches_489
            [OF exec_code pc6 stk6 mem6 op_available jd489 jd414 g6_55 rest_bound4]
    by blast
  have gas7': "Gas \<sigma>7 \<ge> 22272" using gas7 gas6' by linarith
  have acc_chain7: "Accounts \<sigma>7 = Accounts \<sigma>1"
    using acc7 acc6 acc5 acc_chain4 by simp

  have g7_45: "Gas \<sigma>7 \<ge> 45" using gas7' by linarith
  obtain \<sigma>8 where step8: "continues_to env \<sigma>7 \<sigma>8" and pc8: "Pc \<sigma>8 = 513"
      and stk8: "Stack \<sigma>8 = [bal + Call_value env, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem8: "Memory_size \<sigma>8 = 96" and depth8: "Call_depth \<sigma>8 = Call_depth \<sigma>7"
      and acc8: "Accounts \<sigma>8 = Accounts \<sigma>7" and gas8: "Gas \<sigma>8 \<ge> Gas \<sigma>7 - 45"
    using bank_deposit_add_no_overflow_reaches_513
            [OF exec_code pc7 stk7 mem7 not_overflow jd513 g7_45 rest_bound4]
    by blast
  have gas8': "Gas \<sigma>8 \<ge> 22227" using gas8 gas7' by linarith
  have acc_chain8: "Accounts \<sigma>8 = Accounts \<sigma>1" using acc8 acc_chain7 by simp

  have rest_bound8: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1020"
    by simp
  have g8_19: "Gas \<sigma>8 \<ge> 19" using gas8' by linarith
  obtain \<sigma>9 where step9: "continues_to env \<sigma>8 \<sigma>9" and pc9: "Pc \<sigma>9 = 348"
      and stk9: "Stack \<sigma>9 = [bal + Call_value env, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem9: "Memory_size \<sigma>9 = 96" and depth9: "Call_depth \<sigma>9 = Call_depth \<sigma>8"
      and acc9: "Accounts \<sigma>9 = Accounts \<sigma>8" and gas9: "Gas \<sigma>9 \<ge> Gas \<sigma>8 - 19"
    using bank_deposit_513_reaches_348
            [OF exec_code pc8 stk8 mem8 jd348 g8_19 rest_bound8]
    by blast
  have gas9': "Gas \<sigma>9 \<ge> 22208" using gas9 gas8' by linarith
  have acc_chain9: "Accounts \<sigma>9 = Accounts \<sigma>1" using acc9 acc_chain8 by simp

  have get_acc_chain9: "get_account \<sigma>9 (Current_address env) = get_account \<sigma>1 (Current_address env)"
    using acc_chain9 by (simp add: get_account.simps)
  have no_overflow9: "(\<Sum>i \<in> fmdom' (Storage (get_account \<sigma>9 (Current_address env))).
                         unat (the (fmlookup (Storage (get_account \<sigma>9 (Current_address env))) i)))
                       < 2 ^ LENGTH(256)"
    using no_overflow by (simp add: get_acc_chain9)
  have bank_balance_includes_call_value9: "unat (sum_storage (Storage (get_account \<sigma>9 (Current_address env))))
                     + unat (Call_value env)
                   \<le> unat (Balance (get_account \<sigma>9 (Current_address env)))"
    using bank_balance_includes_call_value by (simp add: get_acc_chain9)
  have bal9_eq: "get_storage_slot \<sigma>9 (Current_address env) key = bal"
    unfolding bal_def using get_storage_slot_Accounts_indep[OF acc_chain9] by simp
  have not_overflow9: "\<not> get_storage_slot \<sigma>9 (Current_address env) key
                          > get_storage_slot \<sigma>9 (Current_address env) key + Call_value env"
    using not_overflow by (simp add: bal9_eq)
  have acc_sig0_9: "Accounts \<sigma>9 = Accounts sig0"
    using acc_chain9 acc1 by simp
  have inv9: "bank_inv \<sigma>9"
    using inv_sig0 inv_Accounts_indep[OF acc_sig0_9] by simp

  have rest_bound9: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1015"
    by simp
  have jd74': "unat (74 :: evm_word) \<in> Valid_jumpdests env"
    using jd74 by simp
  have g9_22207: "Gas \<sigma>9 \<ge> 22207" using gas9' by linarith
  obtain \<sigma>10 key9 where step10: "continues_to env \<sigma>9 \<sigma>10" and pc10raw: "Pc \<sigma>10 = unat (74 :: evm_word)"
      and stk10: "Stack \<sigma>10 = [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and key9_def: "key9 = keccak (memory_read 0 64
                       (memory_write 32 (word_rsplit (0 :: evm_word))
                         (memory_write 0
                           (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                            255,255,255,255,255,255,255,255,255,255]
                                                           :: 8 word list))
                                         (ucast (Caller_address env))) :: evm_word))
                           (Memory \<sigma>9))))"
      and acc10: "Accounts \<sigma>10 = Accounts (set_storage_slot \<sigma>9 (Current_address env) key9
                                              (bal + Call_value env))"
      and mem10: "Memory_size \<sigma>10 = 96" and depth10: "Call_depth \<sigma>10 = Call_depth \<sigma>9"
      and gas10: "Gas \<sigma>10 \<ge> Gas \<sigma>9 - 22207"
    using bank_deposit_sstore_reaches
            [OF exec_code pc9 stk9 mem9 op_available static_ok jd74' g9_22207 rest_bound9]
    by blast
  have pc10: "Pc \<sigma>10 = 74" using pc10raw by simp
  have gas10': "Gas \<sigma>10 \<ge> 1" using gas10 gas9' by linarith

  have key9_eq: "key9 = key"
    unfolding key9_def key_def
    using keccak_key_mem_indep
            [of "(and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                    255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                     (ucast (Caller_address env))) :: evm_word"
                "Memory \<sigma>9" "Memory \<sigma>1"]
    by simp
  have acc10': "Accounts \<sigma>10 = Accounts (set_storage_slot \<sigma>9 (Current_address env) key (bal + Call_value env))"
    using acc10 key9_eq by simp
  have preserve_key: "bank_inv (set_storage_slot \<sigma>9 (Current_address env) key
                             (get_storage_slot \<sigma>9 (Current_address env) key + Call_value env))"
    using set_storage_slot_add_preserves_inv[OF inv9 no_overflow9 not_overflow9 bank_balance_includes_call_value9] .
  have preserve_key': "bank_inv (set_storage_slot \<sigma>9 (Current_address env) key (bal + Call_value env))"
    using preserve_key bal9_eq by simp
  have inv10: "bank_inv \<sigma>10"
    using preserve_key' inv_Accounts_indep[OF acc10'] by simp

  have g10_1: "Gas \<sigma>10 \<ge> 1" using gas10' .
  have full_chain: "continues_to env sig0 \<sigma>10"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 continues_to_trans[OF step3
            continues_to_trans[OF step4 continues_to_trans[OF sload1 continues_to_trans[OF tramp1
            continues_to_trans[OF tramp2 continues_to_trans[OF step8 continues_to_trans[OF step9
              step10]]]]]]]]] .
  obtain sigF fin where done1: "executes_to env \<sigma>10 sigF fin" and inv_sigF: "bank_inv sigF"
    using bank_deposit_stop[OF exec_code pc10 g10_1 inv10 bank_addr]
    by blast
  have "executes_to env sig0 sigF fin"
    using continues_to_executes_to[OF full_chain done1] .
  with inv_sigF show ?thesis by blast
qed

(* Static_call env true from to bank_deposit_success_from_entry: *)
theorem bank_deposit_success_static_invalid:
  fixes env :: evm_env and sig0 :: exec_state and \<sigma>1 :: exec_state and key bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0"
      and jd66: "66 \<in> Valid_jumpdests env"
      and jd276: "276 \<in> Valid_jumpdests env"
      and jd468: "468 \<in> Valid_jumpdests env"
      and jd478: "478 \<in> Valid_jumpdests env"
      and jd489: "489 \<in> Valid_jumpdests env"
      and jd414: "414 \<in> Valid_jumpdests env"
      and jd513: "513 \<in> Valid_jumpdests env"
      and jd348: "348 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and sigma1_def: "\<sigma>1 = sig0\<lparr>
             Memory :=
               fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
             Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 13\<rparr>"
      and key_def: "key = keccak (memory_read 0 64
                      (memory_write 32 (word_rsplit (0 :: evm_word))
                        (memory_write 0
                          (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                           255,255,255,255,255,255,255,255,255,255]
                                                          :: 8 word list))
                                        (ucast (Caller_address env))) :: evm_word))
                          (Memory \<sigma>1))))"
      and bal_def: "bal = get_storage_slot \<sigma>1 (Current_address env) key"
      and not_overflow: "\<not> bal > bal + Call_value env"
      and gas0: "Gas sig0 \<ge> 24691"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env sig0 sigF fin \<and> bank_inv sigF"
proof -
  have g0_39: "Gas sig0 \<ge> 39" using gas0 by linarith
  have step1: "continues_to env sig0 \<sigma>1"
    unfolding sigma1_def
    by (rule bank_prologue[OF exec_code pc0 stk0 mem0 g0_39 cds_ok])
  have pc1: "Pc \<sigma>1 = 13" and stk1: "Stack \<sigma>1 = []" and mem1: "Memory_size \<sigma>1 = 96"
       and gas1: "Gas \<sigma>1 = Gas sig0 - 39"
    unfolding sigma1_def by simp_all
  have acc1: "Accounts \<sigma>1 = Accounts sig0" and depth1: "Call_depth \<sigma>1 = Call_depth sig0"
    unfolding sigma1_def by simp_all
  have gas1': "Gas \<sigma>1 \<ge> 24652" using gas1 gas0 by linarith

  have sel_ne1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                    (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 \<noteq> 0x3ccfd60b"
    using sel_eq by simp
  have g1_33: "Gas \<sigma>1 \<ge> 33" using gas1' by linarith
  define \<sigma>2 where "\<sigma>2 = \<sigma>1\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>1 - 33, Pc := 29\<rparr>"
  have step2: "continues_to env \<sigma>1 \<sigma>2"
    unfolding \<sigma>2_def
    by (rule bank_selector1[OF exec_code pc1 stk1 g1_33 op_available sel_ne1])
  have pc2: "Pc \<sigma>2 = 29"
       and stk2: "Stack \<sigma>2 = [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem2: "Memory_size \<sigma>2 = 96" and gas2: "Gas \<sigma>2 = Gas \<sigma>1 - 33"
    unfolding \<sigma>2_def using mem1 by simp_all
  have acc2: "Accounts \<sigma>2 = Accounts \<sigma>1" and depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>1"
    unfolding \<sigma>2_def by simp_all
  have gas2': "Gas \<sigma>2 \<ge> 24619" using gas2 gas1' by linarith

  have sel_eq2: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                    (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0"
    using sel_eq .
  have g2_22: "Gas \<sigma>2 \<ge> 22" using gas2' by linarith
  define \<sigma>3 where "\<sigma>3 = \<sigma>2\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>2 - 22, Pc := 66\<rparr>"
  have step3: "continues_to env \<sigma>2 \<sigma>3"
    unfolding \<sigma>3_def
    by (rule bank_selector2_matched[OF exec_code pc2 stk2 g2_22 sel_eq2 jd66])
  have pc3: "Pc \<sigma>3 = 66"
       and stk3': "Stack \<sigma>3 = [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem3: "Memory_size \<sigma>3 = 96" and gas3: "Gas \<sigma>3 = Gas \<sigma>2 - 22"
    unfolding \<sigma>3_def using mem2 by simp_all
  have acc3: "Accounts \<sigma>3 = Accounts \<sigma>2" and depth3: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
    unfolding \<sigma>3_def by simp_all
  have gas3': "Gas \<sigma>3 \<ge> 24597" using gas3 gas2' by linarith

  have g3_15: "Gas \<sigma>3 \<ge> 15" using gas3' by linarith
  define \<sigma>4 where "\<sigma>4 = \<sigma>3\<lparr>Stack := [74, (word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>3 - 15, Pc := 276\<rparr>"
  have step4: "continues_to env \<sigma>3 \<sigma>4"
    unfolding \<sigma>4_def
    by (rule bank_deposit_body_reaches_276[OF exec_code pc3 stk3' g3_15 jd276])
  have pc4: "Pc \<sigma>4 = 276"
       and stk4: "Stack \<sigma>4 = [74, (word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem4: "Memory_size \<sigma>4 = 96" and gas4: "Gas \<sigma>4 = Gas \<sigma>3 - 15"
    unfolding \<sigma>4_def using mem3 by simp_all
  have acc4: "Accounts \<sigma>4 = Accounts \<sigma>3" and depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>3"
    unfolding \<sigma>4_def by simp_all
  have gas4': "Gas \<sigma>4 \<ge> 24582" using gas4 gas3' by linarith
  have mem_chain4: "Memory \<sigma>4 = Memory \<sigma>1"
    unfolding \<sigma>4_def \<sigma>3_def \<sigma>2_def by simp
  have acc_chain4: "Accounts \<sigma>4 = Accounts \<sigma>1"
    using acc4 acc3 acc2 by simp

  have rest_bound4: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1015"
    by simp
  have g4_2213: "Gas \<sigma>4 \<ge> 2213" using gas4' by linarith
  obtain \<sigma>5 bal5 where sload1: "continues_to env \<sigma>4 \<sigma>5" and pc5: "Pc \<sigma>5 = 468"
      and stk5: "Stack \<sigma>5 = [bal5, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and bal5_def: "bal5 = get_storage_slot \<sigma>4 (Current_address env)
               (keccak (memory_read 0 64
                 (memory_write 32 (word_rsplit (0 :: evm_word))
                   (memory_write 0
                     (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                      255,255,255,255,255,255,255,255,255,255]
                                                     :: 8 word list))
                                   (ucast (Caller_address env))) :: evm_word))
                     (Memory \<sigma>4)))))"
      and mem5: "Memory_size \<sigma>5 = 96" and depth5: "Call_depth \<sigma>5 = Call_depth \<sigma>4"
      and acc5: "Accounts \<sigma>5 = Accounts \<sigma>4" and gas5: "Gas \<sigma>5 \<ge> Gas \<sigma>4 - 2213"
    using bank_deposit_sload_reaches_468
            [OF exec_code pc4 stk4 mem4 op_available jd468 g4_2213 rest_bound4]
    by blast
  have gas5': "Gas \<sigma>5 \<ge> 22369" using gas5 gas4' by linarith
  have bal5_eq: "bal5 = bal"
    unfolding bal5_def bal_def key_def
    by (simp add: mem_chain4 get_storage_slot_Accounts_indep[OF acc_chain4])
  have stk5': "Stack \<sigma>5 = [bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                 take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
               :: evm_word) >> 224]"
    using stk5 bal5_eq by simp

  have g5_52: "Gas \<sigma>5 \<ge> 52" using gas5' by linarith
  obtain \<sigma>6 where tramp1: "continues_to env \<sigma>5 \<sigma>6" and pc6: "Pc \<sigma>6 = 478"
      and stk6: "Stack \<sigma>6 = [bal, 0, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem6: "Memory_size \<sigma>6 = 96" and depth6: "Call_depth \<sigma>6 = Call_depth \<sigma>5"
      and acc6: "Accounts \<sigma>6 = Accounts \<sigma>5" and gas6: "Gas \<sigma>6 \<ge> Gas \<sigma>5 - 47"
    using bank_deposit_trampoline1_reaches_478
            [OF exec_code pc5 stk5' mem5 op_available jd478 jd414 g5_52 rest_bound4]
    by blast
  have gas6': "Gas \<sigma>6 \<ge> 22322" using gas6 gas5' by linarith

  have g6_55: "Gas \<sigma>6 \<ge> 55" using gas6' by linarith
  obtain \<sigma>7 where tramp2: "continues_to env \<sigma>6 \<sigma>7" and pc7: "Pc \<sigma>7 = 489"
      and stk7: "Stack \<sigma>7 = [Call_value env, 0, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem7: "Memory_size \<sigma>7 = 96" and depth7: "Call_depth \<sigma>7 = Call_depth \<sigma>6"
      and acc7: "Accounts \<sigma>7 = Accounts \<sigma>6" and gas7: "Gas \<sigma>7 \<ge> Gas \<sigma>6 - 50"
    using bank_deposit_trampoline2_reaches_489
            [OF exec_code pc6 stk6 mem6 op_available jd489 jd414 g6_55 rest_bound4]
    by blast
  have gas7': "Gas \<sigma>7 \<ge> 22272" using gas7 gas6' by linarith
  have acc_chain7: "Accounts \<sigma>7 = Accounts \<sigma>1"
    using acc7 acc6 acc5 acc_chain4 by simp

  have g7_45: "Gas \<sigma>7 \<ge> 45" using gas7' by linarith
  obtain \<sigma>8 where step8: "continues_to env \<sigma>7 \<sigma>8" and pc8: "Pc \<sigma>8 = 513"
      and stk8: "Stack \<sigma>8 = [bal + Call_value env, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem8: "Memory_size \<sigma>8 = 96" and depth8: "Call_depth \<sigma>8 = Call_depth \<sigma>7"
      and acc8: "Accounts \<sigma>8 = Accounts \<sigma>7" and gas8: "Gas \<sigma>8 \<ge> Gas \<sigma>7 - 45"
    using bank_deposit_add_no_overflow_reaches_513
            [OF exec_code pc7 stk7 mem7 not_overflow jd513 g7_45 rest_bound4]
    by blast
  have gas8': "Gas \<sigma>8 \<ge> 22227" using gas8 gas7' by linarith
  have acc_chain8: "Accounts \<sigma>8 = Accounts \<sigma>1" using acc8 acc_chain7 by simp

  have rest_bound8: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1020"
    by simp
  have g8_19: "Gas \<sigma>8 \<ge> 19" using gas8' by linarith
  obtain \<sigma>9 where step9: "continues_to env \<sigma>8 \<sigma>9" and pc9: "Pc \<sigma>9 = 348"
      and stk9: "Stack \<sigma>9 = [bal + Call_value env, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem9: "Memory_size \<sigma>9 = 96" and depth9: "Call_depth \<sigma>9 = Call_depth \<sigma>8"
      and acc9: "Accounts \<sigma>9 = Accounts \<sigma>8" and gas9: "Gas \<sigma>9 \<ge> Gas \<sigma>8 - 19"
    using bank_deposit_513_reaches_348
            [OF exec_code pc8 stk8 mem8 jd348 g8_19 rest_bound8]
    by blast
  have gas9': "Gas \<sigma>9 \<ge> 22208" using gas9 gas8' by linarith
  have acc_chain9: "Accounts \<sigma>9 = Accounts \<sigma>1" using acc9 acc_chain8 by simp
  have acc_sig0_9: "Accounts \<sigma>9 = Accounts sig0"
    using acc_chain9 acc1 by simp

  have rest_bound9: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1015"
    by simp
  have g9_22207: "Gas \<sigma>9 \<ge> 22207" using gas9' by linarith
  obtain \<sigma>10 where step10: "continues_to env \<sigma>9 \<sigma>10" and invalid10: "step env \<sigma>10 = Done \<sigma>10 FInvalid"
      and acc10: "Accounts \<sigma>10 = Accounts \<sigma>9"
    using bank_deposit_sstore_static_invalid
            [OF exec_code pc9 stk9 mem9 op_available static g9_22207 rest_bound9]
    by blast
  have acc_sig0_10: "Accounts \<sigma>10 = Accounts sig0"
    using acc10 acc_sig0_9 by simp
  have inv10: "bank_inv \<sigma>10"
    using inv_sig0 inv_Accounts_indep[OF acc_sig0_10] by simp

  have full_chain: "continues_to env sig0 \<sigma>10"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 continues_to_trans[OF step3
            continues_to_trans[OF step4 continues_to_trans[OF sload1 continues_to_trans[OF tramp1
            continues_to_trans[OF tramp2 continues_to_trans[OF step8 continues_to_trans[OF step9
              step10]]]]]]]]] .
  have done1: "executes_to env \<sigma>10 \<sigma>10 FInvalid"
    using exec_done[OF invalid10] .
  have "executes_to env sig0 \<sigma>10 FInvalid"
    using continues_to_executes_to[OF full_chain done1] .
  with inv10 show ?thesis by blast
qed

theorem bank_deposit_success_static_invalid_strong:
  fixes env :: evm_env and sig0 :: exec_state and \<sigma>1 :: exec_state and key bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0"
      and jd66: "66 \<in> Valid_jumpdests env"
      and jd276: "276 \<in> Valid_jumpdests env"
      and jd468: "468 \<in> Valid_jumpdests env"
      and jd478: "478 \<in> Valid_jumpdests env"
      and jd489: "489 \<in> Valid_jumpdests env"
      and jd414: "414 \<in> Valid_jumpdests env"
      and jd513: "513 \<in> Valid_jumpdests env"
      and jd348: "348 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and sigma1_def: "\<sigma>1 = sig0\<lparr>
             Memory :=
               fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
             Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 13\<rparr>"
      and key_def: "key = keccak (memory_read 0 64
                      (memory_write 32 (word_rsplit (0 :: evm_word))
                        (memory_write 0
                          (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                           255,255,255,255,255,255,255,255,255,255]
                                                          :: 8 word list))
                                        (ucast (Caller_address env))) :: evm_word))
                          (Memory \<sigma>1))))"
      and bal_def: "bal = get_storage_slot \<sigma>1 (Current_address env) key"
      and not_overflow: "\<not> bal > bal + Call_value env"
      and gas0: "Gas sig0 \<ge> 24691"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF. executes_to env sig0 sigF FInvalid \<and> bank_inv sigF"
proof -
  have g0_39: "Gas sig0 \<ge> 39" using gas0 by linarith
  have step1: "continues_to env sig0 \<sigma>1"
    unfolding sigma1_def
    by (rule bank_prologue[OF exec_code pc0 stk0 mem0 g0_39 cds_ok])
  have pc1: "Pc \<sigma>1 = 13" and stk1: "Stack \<sigma>1 = []" and mem1: "Memory_size \<sigma>1 = 96"
       and gas1: "Gas \<sigma>1 = Gas sig0 - 39"
    unfolding sigma1_def by simp_all
  have acc1: "Accounts \<sigma>1 = Accounts sig0" and depth1: "Call_depth \<sigma>1 = Call_depth sig0"
    unfolding sigma1_def by simp_all
  have gas1': "Gas \<sigma>1 \<ge> 24652" using gas1 gas0 by linarith

  have sel_ne1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                    (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 \<noteq> 0x3ccfd60b"
    using sel_eq by simp
  have g1_33: "Gas \<sigma>1 \<ge> 33" using gas1' by linarith
  define \<sigma>2 where "\<sigma>2 = \<sigma>1\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>1 - 33, Pc := 29\<rparr>"
  have step2: "continues_to env \<sigma>1 \<sigma>2"
    unfolding \<sigma>2_def
    by (rule bank_selector1[OF exec_code pc1 stk1 g1_33 op_available sel_ne1])
  have pc2: "Pc \<sigma>2 = 29"
       and stk2: "Stack \<sigma>2 = [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem2: "Memory_size \<sigma>2 = 96" and gas2: "Gas \<sigma>2 = Gas \<sigma>1 - 33"
    unfolding \<sigma>2_def using mem1 by simp_all
  have acc2: "Accounts \<sigma>2 = Accounts \<sigma>1" and depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>1"
    unfolding \<sigma>2_def by simp_all
  have gas2': "Gas \<sigma>2 \<ge> 24619" using gas2 gas1' by linarith

  have sel_eq2: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                    (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0"
    using sel_eq .
  have g2_22: "Gas \<sigma>2 \<ge> 22" using gas2' by linarith
  define \<sigma>3 where "\<sigma>3 = \<sigma>2\<lparr>Stack := [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>2 - 22, Pc := 66\<rparr>"
  have step3: "continues_to env \<sigma>2 \<sigma>3"
    unfolding \<sigma>3_def
    by (rule bank_selector2_matched[OF exec_code pc2 stk2 g2_22 sel_eq2 jd66])
  have pc3: "Pc \<sigma>3 = 66"
       and stk3': "Stack \<sigma>3 = [(word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem3: "Memory_size \<sigma>3 = 96" and gas3: "Gas \<sigma>3 = Gas \<sigma>2 - 22"
    unfolding \<sigma>3_def using mem2 by simp_all
  have acc3: "Accounts \<sigma>3 = Accounts \<sigma>2" and depth3: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
    unfolding \<sigma>3_def by simp_all
  have gas3': "Gas \<sigma>3 \<ge> 24597" using gas3 gas2' by linarith

  have g3_15: "Gas \<sigma>3 \<ge> 15" using gas3' by linarith
  define \<sigma>4 where "\<sigma>4 = \<sigma>3\<lparr>Stack := [74, (word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224], Gas := Gas \<sigma>3 - 15, Pc := 276\<rparr>"
  have step4: "continues_to env \<sigma>3 \<sigma>4"
    unfolding \<sigma>4_def
    by (rule bank_deposit_body_reaches_276[OF exec_code pc3 stk3' g3_15 jd276])
  have pc4: "Pc \<sigma>4 = 276"
       and stk4: "Stack \<sigma>4 = [74, (word_rcat (take 32 (Call_data env) @
                    take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                  :: evm_word) >> 224]"
       and mem4: "Memory_size \<sigma>4 = 96" and gas4: "Gas \<sigma>4 = Gas \<sigma>3 - 15"
    unfolding \<sigma>4_def using mem3 by simp_all
  have acc4: "Accounts \<sigma>4 = Accounts \<sigma>3" and depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>3"
    unfolding \<sigma>4_def by simp_all
  have gas4': "Gas \<sigma>4 \<ge> 24582" using gas4 gas3' by linarith
  have mem_chain4: "Memory \<sigma>4 = Memory \<sigma>1"
    unfolding \<sigma>4_def \<sigma>3_def \<sigma>2_def by simp
  have acc_chain4: "Accounts \<sigma>4 = Accounts \<sigma>1"
    using acc4 acc3 acc2 by simp

  have rest_bound4: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1015"
    by simp
  have g4_2213: "Gas \<sigma>4 \<ge> 2213" using gas4' by linarith
  obtain \<sigma>5 bal5 where sload1: "continues_to env \<sigma>4 \<sigma>5" and pc5: "Pc \<sigma>5 = 468"
      and stk5: "Stack \<sigma>5 = [bal5, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and bal5_def: "bal5 = get_storage_slot \<sigma>4 (Current_address env)
               (keccak (memory_read 0 64
                 (memory_write 32 (word_rsplit (0 :: evm_word))
                   (memory_write 0
                     (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                      255,255,255,255,255,255,255,255,255,255]
                                                     :: 8 word list))
                                   (ucast (Caller_address env))) :: evm_word))
                     (Memory \<sigma>4)))))"
      and mem5: "Memory_size \<sigma>5 = 96" and depth5: "Call_depth \<sigma>5 = Call_depth \<sigma>4"
      and acc5: "Accounts \<sigma>5 = Accounts \<sigma>4" and gas5: "Gas \<sigma>5 \<ge> Gas \<sigma>4 - 2213"
    using bank_deposit_sload_reaches_468
            [OF exec_code pc4 stk4 mem4 op_available jd468 g4_2213 rest_bound4]
    by blast
  have gas5': "Gas \<sigma>5 \<ge> 22369" using gas5 gas4' by linarith
  have bal5_eq: "bal5 = bal"
    unfolding bal5_def bal_def key_def
    by (simp add: mem_chain4 get_storage_slot_Accounts_indep[OF acc_chain4])
  have stk5': "Stack \<sigma>5 = [bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                 take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
               :: evm_word) >> 224]"
    using stk5 bal5_eq by simp

  have g5_52: "Gas \<sigma>5 \<ge> 52" using gas5' by linarith
  obtain \<sigma>6 where tramp1: "continues_to env \<sigma>5 \<sigma>6" and pc6: "Pc \<sigma>6 = 478"
      and stk6: "Stack \<sigma>6 = [bal, 0, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem6: "Memory_size \<sigma>6 = 96" and depth6: "Call_depth \<sigma>6 = Call_depth \<sigma>5"
      and acc6: "Accounts \<sigma>6 = Accounts \<sigma>5" and gas6: "Gas \<sigma>6 \<ge> Gas \<sigma>5 - 47"
    using bank_deposit_trampoline1_reaches_478
            [OF exec_code pc5 stk5' mem5 op_available jd478 jd414 g5_52 rest_bound4]
    by blast
  have gas6': "Gas \<sigma>6 \<ge> 22322" using gas6 gas5' by linarith

  have g6_55: "Gas \<sigma>6 \<ge> 55" using gas6' by linarith
  obtain \<sigma>7 where tramp2: "continues_to env \<sigma>6 \<sigma>7" and pc7: "Pc \<sigma>7 = 489"
      and stk7: "Stack \<sigma>7 = [Call_value env, 0, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem7: "Memory_size \<sigma>7 = 96" and depth7: "Call_depth \<sigma>7 = Call_depth \<sigma>6"
      and acc7: "Accounts \<sigma>7 = Accounts \<sigma>6" and gas7: "Gas \<sigma>7 \<ge> Gas \<sigma>6 - 50"
    using bank_deposit_trampoline2_reaches_489
            [OF exec_code pc6 stk6 mem6 op_available jd489 jd414 g6_55 rest_bound4]
    by blast
  have gas7': "Gas \<sigma>7 \<ge> 22272" using gas7 gas6' by linarith
  have acc_chain7: "Accounts \<sigma>7 = Accounts \<sigma>1"
    using acc7 acc6 acc5 acc_chain4 by simp

  have g7_45: "Gas \<sigma>7 \<ge> 45" using gas7' by linarith
  obtain \<sigma>8 where step8: "continues_to env \<sigma>7 \<sigma>8" and pc8: "Pc \<sigma>8 = 513"
      and stk8: "Stack \<sigma>8 = [bal + Call_value env, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem8: "Memory_size \<sigma>8 = 96" and depth8: "Call_depth \<sigma>8 = Call_depth \<sigma>7"
      and acc8: "Accounts \<sigma>8 = Accounts \<sigma>7" and gas8: "Gas \<sigma>8 \<ge> Gas \<sigma>7 - 45"
    using bank_deposit_add_no_overflow_reaches_513
            [OF exec_code pc7 stk7 mem7 not_overflow jd513 g7_45 rest_bound4]
    by blast
  have gas8': "Gas \<sigma>8 \<ge> 22227" using gas8 gas7' by linarith
  have acc_chain8: "Accounts \<sigma>8 = Accounts \<sigma>1" using acc8 acc_chain7 by simp

  have rest_bound8: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1020"
    by simp
  have g8_19: "Gas \<sigma>8 \<ge> 19" using gas8' by linarith
  obtain \<sigma>9 where step9: "continues_to env \<sigma>8 \<sigma>9" and pc9: "Pc \<sigma>9 = 348"
      and stk9: "Stack \<sigma>9 = [bal + Call_value env, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem9: "Memory_size \<sigma>9 = 96" and depth9: "Call_depth \<sigma>9 = Call_depth \<sigma>8"
      and acc9: "Accounts \<sigma>9 = Accounts \<sigma>8" and gas9: "Gas \<sigma>9 \<ge> Gas \<sigma>8 - 19"
    using bank_deposit_513_reaches_348
            [OF exec_code pc8 stk8 mem8 jd348 g8_19 rest_bound8]
    by blast
  have gas9': "Gas \<sigma>9 \<ge> 22208" using gas9 gas8' by linarith
  have acc_chain9: "Accounts \<sigma>9 = Accounts \<sigma>1" using acc9 acc_chain8 by simp
  have acc_sig0_9: "Accounts \<sigma>9 = Accounts sig0"
    using acc_chain9 acc1 by simp

  have rest_bound9: "length ([(word_rcat (take 32 (Call_data env) @
                       take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                     :: evm_word) >> 224] :: evm_word list) < 1015"
    by simp
  have g9_22207: "Gas \<sigma>9 \<ge> 22207" using gas9' by linarith
  obtain \<sigma>10 where step10: "continues_to env \<sigma>9 \<sigma>10" and invalid10: "step env \<sigma>10 = Done \<sigma>10 FInvalid"
      and acc10: "Accounts \<sigma>10 = Accounts \<sigma>9"
    using bank_deposit_sstore_static_invalid
            [OF exec_code pc9 stk9 mem9 op_available static g9_22207 rest_bound9]
    by blast
  have acc_sig0_10: "Accounts \<sigma>10 = Accounts sig0"
    using acc10 acc_sig0_9 by simp
  have inv10: "bank_inv \<sigma>10"
    using inv_sig0 inv_Accounts_indep[OF acc_sig0_10] by simp

  have full_chain: "continues_to env sig0 \<sigma>10"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 continues_to_trans[OF step3
            continues_to_trans[OF step4 continues_to_trans[OF sload1 continues_to_trans[OF tramp1
            continues_to_trans[OF tramp2 continues_to_trans[OF step8 continues_to_trans[OF step9
              step10]]]]]]]]] .
  have done1: "executes_to env \<sigma>10 \<sigma>10 FInvalid"
    using exec_done[OF invalid10] .
  have strong: "executes_to env sig0 \<sigma>10 FInvalid"
    using continues_to_executes_to[OF full_chain done1] .
  with inv10 show ?thesis by blast
qed

end
