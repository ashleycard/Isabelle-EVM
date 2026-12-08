theory Bank_Deposit_Overflow_Revert
  imports Bank_Withdraw_Transfer
begin


(*
  deposit() checked add path 6 (overflow -> revert);
  path 7 (success) reuses the shared stuff through
  the overflow/no overflow JUMPI at 489-504

  414-422 is a Solidity op cleanup function

*)

(* 29 -> 66: same shape as bank_selector2, the taken part
    (selector matches deposit()), goes to 66 instead of through to 40. *)
lemma bank_selector2_matched:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc29: "Pc \<sigma> = 29" and stk29: "Stack \<sigma> = [sel]"
      and gas29: "Gas \<sigma> \<ge> 22"
      and sel_eq2: "sel = 0xd0e30db0"
      and jd66: "66 \<in> Valid_jumpdests env"
  shows "continues_to env \<sigma> (\<sigma>\<lparr>Stack := [sel], Gas := Gas \<sigma> - 22, Pc := 66\<rparr>)"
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
       apply (auto simp add: exec_code sel_eq2 gas_cost_defs)
  subgoal using gas29 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  subgoal using gas29 by simp
  apply (rule continues_step)
  apply (rule jumpi_taken_step)
       apply (auto simp add: exec_code sel_eq2 jd66 gas_cost_defs continues_refl)
  subgoal using gas29 by simp
  done

(* 66 -> 276: deposit() *)
lemma bank_deposit_body_reaches_276:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc66: "Pc \<sigma> = 66" and stk66: "Stack \<sigma> = [sel]"
      and gas66: "Gas \<sigma> \<ge> 15"
      and jd276: "276 \<in> Valid_jumpdests env"
  shows "continues_to env \<sigma> (\<sigma>\<lparr>Stack := [74, sel], Gas := Gas \<sigma> - 15, Pc := 276\<rparr>)"
  apply (rule continues_step)
   apply (rule jumpdest_step)
      apply (auto simp add: exec_code pc66 gas_cost_defs)
  subgoal using gas66 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code stk66 max_stack_height_def gas_cost_defs)
  subgoal using gas66 by simp
  apply (rule continues_step)
   apply (rule push2_step)
       apply (auto simp add: exec_code stk66 max_stack_height_def gas_cost_defs)
  subgoal using gas66 by simp
  apply (rule continues_step[OF jump_step])
      apply (auto simp add: exec_code jd276 gas_cost_defs continues_refl)
  subgoal using gas66 by simp
  done

(* 414-422  Generic "v"/"ret"/"rest" so
   (468-477 and 478-488) can use this . *)
lemma bank_deposit_checked_add_cleanup:
  fixes env :: evm_env and \<sigma> :: exec_state and v ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc414: "Pc \<sigma> = 414" and stk414: "Stack \<sigma> = v # ret # rest"
      and op_available: "SHANGHAI \<le> Schedule env"
      and gas414: "Gas \<sigma> \<ge> 32"
      and jd_ret: "unat ret \<in> Valid_jumpdests env"
      and rest_bound: "length rest < 1021"
  shows "continues_to env \<sigma> (\<sigma>\<lparr>Stack := v # rest, Gas := Gas \<sigma> - 27, Pc := unat ret\<rparr>)"
proof -
  have rest_bound1022: "length rest < 1022"
    using rest_bound by linarith
  show ?thesis
   apply (rule continues_step)
    apply (rule jumpdest_step)
       apply (auto simp add: exec_code pc414 gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code stk414 op_available rest_bound1022 max_stack_height_def gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code rest_bound max_stack_height_def gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step)
    apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step)
    apply (rule swap2_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step)
    apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step)
    apply (rule pop_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas414 by simp
   apply (rule continues_step[OF jump_step])
       apply (auto simp add: exec_code jd_ret gas_cost_defs continues_refl)
   subgoal using gas414 by simp
  done
qed

(* 276-347 SLOAD block: computes the msg.sender -> balance storage slot *)
lemma bank_deposit_sload_reaches_468:
  fixes env :: evm_env and \<sigma> :: exec_state and ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc276: "Pc \<sigma> = 276" and stk276: "Stack \<sigma> = ret # rest"
      and mem276: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and jd468: "468 \<in> Valid_jumpdests env"
      and gas276: "Gas \<sigma> \<ge> 2213"
      and rest_bound: "length rest < 1015"
  shows "\<exists>\<sigma>' bal. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = 468 \<and>
           Stack \<sigma>' = [bal, Call_value env, 348, ret] @ rest \<and>
           bal = get_storage_slot \<sigma> (Current_address env)
                   (keccak (memory_read 0 64
                     (memory_write 32 (word_rsplit (0 :: evm_word))
                       (memory_write 0
                         (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                          255,255,255,255,255,255,255,255,255,255]
                                                         :: 8 word list))
                                       (ucast (Caller_address env))) :: evm_word))
                         (Memory \<sigma>))))) \<and>
           Memory_size \<sigma>' = 96 \<and>
           Call_depth \<sigma>' = Call_depth \<sigma> \<and>
           Accounts \<sigma>' = Accounts \<sigma> \<and>
           Gas \<sigma>' \<ge> Gas \<sigma> - 2213"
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
          Memory_size := 96, Stack := [0, 64, Call_value env, ret] @ rest,
          Gas := Gas \<sigma> - 51, Pc := 337\<rparr>)"
   apply (rule continues_step)
    apply (rule jumpdest_step)
       apply (auto simp add: exec_code pc276 gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule callvalue_step)
       apply (auto simp add: exec_code stk276 rb1023 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available stk276 rb1022 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code stk276 rb1021 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule caller_step)
       apply (auto simp add: exec_code stk276 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code stk276 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code stk276 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code stk276 rb1019 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem276 gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code stk276 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code stk276 rb1020 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem276 gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code stk276 rb1021 max_stack_height_def gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas276 by simp
   apply (rule continues_step[OF push0_step])
       apply (auto simp add: exec_code op_available stk276 rb1021 max_stack_height_def gas_cost_defs
                              continues_refl)
   subgoal using gas276 by simp
  done
  define \<sigma>1 where "\<sigma>1 = \<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                      (memory_write 0
                        (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                         255,255,255,255,255,255,255,255,255,255]
                                                        :: 8 word list))
                                      (ucast (Caller_address env))) :: evm_word))
                        (Memory \<sigma>)),
          Memory_size := 96, Stack := [0, 64, Call_value env, ret] @ rest,
          Gas := Gas \<sigma> - 51, Pc := 337\<rparr>"
  have pc1: "Pc \<sigma>1 = 337" and stk1: "Stack \<sigma>1 = [0, 64, Call_value env, ret] @ rest"
       and mem1: "Memory_size \<sigma>1 = 96" and gas1: "Gas \<sigma>1 \<ge> Gas \<sigma> - 51"
       and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>" and acc1: "Accounts \<sigma>1 = Accounts \<sigma>"
    unfolding \<sigma>1_def using gas276 by simp_all

  define key where "key = keccak (memory_read 0 64 (Memory \<sigma>1))"
  define \<sigma>1a where "\<sigma>1a = \<sigma>1\<lparr>Stack := [key, Call_value env, ret] @ rest, Memory_size := 96,
                              Gas := Gas \<sigma>1 - 42, Pc := 338\<rparr>"
  have keccak_step': "continues_to env \<sigma>1 \<sigma>1a"
    unfolding \<sigma>1a_def key_def
    apply (rule continues_step[OF keccak256_step])
        apply (auto simp add: exec_code pc1 stk1 mem1 gas_cost_defs continues_refl)
    subgoal using gas1 gas276 by simp
    done
  have pc1a: "Pc \<sigma>1a = 338" and stk1a: "Stack \<sigma>1a = [key, Call_value env, ret] @ rest"
       and mem1a: "Memory_size \<sigma>1a = 96" and gas1a: "Gas \<sigma>1a = Gas \<sigma>1 - 42"
    unfolding \<sigma>1a_def by simp_all
  have acc1a: "Accounts \<sigma>1a = Accounts \<sigma>1" and depth1a: "Call_depth \<sigma>1a = Call_depth \<sigma>1"
    unfolding \<sigma>1a_def by simp_all
  have gas1a': "Gas \<sigma>1a \<ge> Gas \<sigma> - 93"
    using gas1a gas1 by linarith

  define cost2 :: gas where "cost2 = (if is_storage_warm \<sigma>1a (Current_address env) key
                                then G_warmaccess else G_coldsload)"
  have cost2_le: "cost2 \<le> 2100"
    using sload_cost_le[of \<sigma>1a "Current_address env" key]
    unfolding cost2_def gas_cost_defs by simp
  have sload_ex: "\<exists>\<sigma>2. continues_to env \<sigma>1a \<sigma>2 \<and> Pc \<sigma>2 = 342 \<and>
                   Stack \<sigma>2 = [348, get_storage_slot \<sigma>1a (Current_address env) key,
                                Call_value env, ret] @ rest \<and>
                   Memory_size \<sigma>2 = Memory_size \<sigma>1a \<and>
                   Accounts \<sigma>2 = Accounts \<sigma>1a \<and> Call_depth \<sigma>2 = Call_depth \<sigma>1a \<and>
                   Gas \<sigma>2 \<ge> Gas \<sigma>1a - 2103"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule sload_step[where cost = cost2])
         apply (simp add: exec_code)
        apply (simp add: pc1a)
       apply (simp add: pc1a)
      apply (simp add: stk1a)
     apply (simp add: cost2_def)
     subgoal using gas1a' gas276 cost2_le by linarith
    apply (rule continues_step[OF push2_step])
        apply (simp add: exec_code pc1a)
       apply (simp add: pc1a)
      apply (simp add: pc1a)
     apply (simp add: pc1a)
    apply (rule refl)
    subgoal using gas1a' gas276 cost2_le by (simp add: gas_cost_defs)
    subgoal using rb1021 by (simp add: pc1a stk1a max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pc1a)
    using cost2_le apply (simp add: gas_cost_defs)
    done
  obtain \<sigma>2 where sload1: "continues_to env \<sigma>1a \<sigma>2" and pc2: "Pc \<sigma>2 = 342"
      and stk2: "Stack \<sigma>2 = [348, get_storage_slot \<sigma>1a (Current_address env) key,
                              Call_value env, ret] @ rest"
      and mem2: "Memory_size \<sigma>2 = Memory_size \<sigma>1a"
      and acc2: "Accounts \<sigma>2 = Accounts \<sigma>1a" and depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>1a"
      and gas2: "Gas \<sigma>2 \<ge> Gas \<sigma>1a - 2103"
    using sload_ex by force

  define bal where "bal = get_storage_slot \<sigma>1a (Current_address env) key"
  have stk2': "Stack \<sigma>2 = [348, bal, Call_value env, ret] @ rest"
    unfolding bal_def using stk2 by simp
  have gas2': "Gas \<sigma>2 \<ge> Gas \<sigma> - 2196"
    using gas2 gas1a' by linarith

  have swap2_ex: "\<exists>\<sigma>3. continues_to env \<sigma>2 \<sigma>3 \<and> Pc \<sigma>3 = 468 \<and>
                   Stack \<sigma>3 = [bal, Call_value env, 348, ret] @ rest \<and>
                   Memory_size \<sigma>3 = Memory_size \<sigma>2 \<and>
                   Accounts \<sigma>3 = Accounts \<sigma>2 \<and> Call_depth \<sigma>3 = Call_depth \<sigma>2 \<and>
                   Gas \<sigma>3 \<ge> Gas \<sigma>2 - 17"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule swap2_step)
         apply (auto simp add: exec_code pc2 stk2')[3]
      subgoal using gas2' gas276 by (simp add: gas_cost_defs)
     apply (auto simp add: pc2 stk2')[1]
     apply (rule continues_step)
      apply (rule swap1_step)
         apply (auto simp add: exec_code pc2)[3]
      subgoal using gas2' gas276 by (simp add: gas_cost_defs)
     apply auto[1]
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pc2)[4]
      apply (simp add: pc2)
      subgoal using gas2' gas276 by (simp add: gas_cost_defs)
      subgoal using rb1020 by (simp add: stk2' max_stack_height_def)
     apply (rule continues_step)
      apply (rule jump_step)
         apply (auto simp add: exec_code pc2)[3]
      subgoal using gas2' gas276 by (simp add: gas_cost_defs)
     apply simp
     apply (simp add: jd468)
    apply (rule continues_refl)
    apply (simp add: gas_cost_defs)
    done
  obtain \<sigma>3 where swap2_1: "continues_to env \<sigma>2 \<sigma>3" and pc3: "Pc \<sigma>3 = 468"
      and stk3: "Stack \<sigma>3 = [bal, Call_value env, 348, ret] @ rest"
      and mem3: "Memory_size \<sigma>3 = Memory_size \<sigma>2"
      and acc3: "Accounts \<sigma>3 = Accounts \<sigma>2" and depth3: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
      and gas3: "Gas \<sigma>3 \<ge> Gas \<sigma>2 - 17"
    using swap2_ex by blast
  have gas3': "Gas \<sigma>3 \<ge> Gas \<sigma> - 2213"
    using gas3 gas2' by linarith

  have bal_eq: "bal = get_storage_slot \<sigma> (Current_address env)
                  (keccak (memory_read 0 64
                    (memory_write 32 (word_rsplit (0 :: evm_word))
                      (memory_write 0
                        (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                         255,255,255,255,255,255,255,255,255,255]
                                                        :: 8 word list))
                                      (ucast (Caller_address env))) :: evm_word))
                        (Memory \<sigma>)))))"
    unfolding bal_def key_def \<sigma>1_def
    using get_storage_slot_Accounts_indep[OF acc1a] get_storage_slot_Accounts_indep[OF acc1]
    by simp

  show ?thesis
    apply (rule exI, rule exI, rule conjI)
     apply (rule continues_to_trans[OF step1[folded \<sigma>1_def]
                   continues_to_trans[OF keccak_step' continues_to_trans[OF sload1 swap2_1]]])
    using pc3 stk3 bal_eq mem1 mem1a mem2 mem3 depth1 depth1a depth2 depth3 acc1 acc1a acc2 acc3
          gas3'
    by simp
qed

(*
  468-477 some checked add cleanup stuff
*)
lemma bank_deposit_trampoline1_reaches_478:
  fixes env :: evm_env and \<sigma> :: exec_state and bal ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc468: "Pc \<sigma> = 468" and stk468: "Stack \<sigma> = [bal, Call_value env, 348, ret] @ rest"
      and mem468: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and jd478: "478 \<in> Valid_jumpdests env"
      and jd414: "414 \<in> Valid_jumpdests env"
      and gas468: "Gas \<sigma> \<ge> 52"
      and rest_bound: "length rest < 1015"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = 478 \<and>
                Stack \<sigma>' = [bal, 0, bal, Call_value env, 348, ret] @ rest \<and>
                Memory_size \<sigma>' = 96 \<and> Call_depth \<sigma>' = Call_depth \<sigma> \<and>
                Accounts \<sigma>' = Accounts \<sigma> \<and> Gas \<sigma>' \<ge> Gas \<sigma> - 47"
proof -
  have rb1020: "length rest < 1020" using rest_bound by linarith
  have rb1019: "length rest < 1019" using rest_bound by linarith
  have rb1018: "length rest < 1018" using rest_bound by linarith
  have rb1017: "length rest < 1017" using rest_bound by linarith
  have rb1016: "length rest < 1016" using rest_bound by linarith
  have prologue_a: "\<exists>\<sigma>a. continues_to env \<sigma> \<sigma>a \<and> Pc \<sigma>a = 473 \<and>
                  Stack \<sigma>a = [478, 0, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>a = 96 \<and> Call_depth \<sigma>a = Call_depth \<sigma> \<and>
                  Accounts \<sigma>a = Accounts \<sigma> \<and> Gas \<sigma>a \<ge> Gas \<sigma> - 6"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule jumpdest_step)
         apply (auto simp add: exec_code pc468)[3]
     subgoal using gas468 by (simp add: gas_cost_defs)
     apply (rule continues_step)
      apply (rule push0_step)
           apply (auto simp add: exec_code op_available pc468)[4]
     subgoal using gas468 by (simp add: gas_cost_defs)
     apply (simp add: stk468 rb1020 max_stack_height_def)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pc468)[4]
      apply (simp add: pc468)
     subgoal using gas468 by (simp add: gas_cost_defs)
     subgoal using stk468 rb1019 by (simp add: max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pc468 stk468 mem468 gas_cost_defs)
    done
  obtain \<sigma>a where pa: "continues_to env \<sigma> \<sigma>a" and pca: "Pc \<sigma>a = 473"
      and stka: "Stack \<sigma>a = [478, 0, bal, Call_value env, 348, ret] @ rest"
      and mema: "Memory_size \<sigma>a = 96" and deptha: "Call_depth \<sigma>a = Call_depth \<sigma>"
      and acca: "Accounts \<sigma>a = Accounts \<sigma>" and gasa: "Gas \<sigma>a \<ge> Gas \<sigma> - 6"
    using prologue_a by blast
  have gasa': "Gas \<sigma>a \<ge> 46"
    using gasa gas468 by linarith
  have prologue_b: "\<exists>\<sigma>1. continues_to env \<sigma>a \<sigma>1 \<and> Pc \<sigma>1 = 414 \<and>
                  Stack \<sigma>1 = [bal, 478, 0, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>1 = 96 \<and> Call_depth \<sigma>1 = Call_depth \<sigma>a \<and>
                  Accounts \<sigma>1 = Accounts \<sigma>a \<and> Gas \<sigma>1 \<ge> Gas \<sigma>a - 14"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule dup3_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka rb1018 max_stack_height_def)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pca)[4]
      apply (simp add: pca)
     subgoal using gasa' by (simp add: gas_cost_defs)
     subgoal using stka rb1017 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule jump_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply simp
     apply (simp add: jd414)
    apply (rule continues_refl)
    apply (simp add: pca stka mema gas_cost_defs)
    done
  obtain \<sigma>1 where p1a: "continues_to env \<sigma>a \<sigma>1" and pc1: "Pc \<sigma>1 = 414"
      and stk1: "Stack \<sigma>1 = [bal, 478, 0, bal, Call_value env, 348, ret] @ rest"
      and mem1: "Memory_size \<sigma>1 = 96" and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>a"
      and acc1: "Accounts \<sigma>1 = Accounts \<sigma>a" and gas1a: "Gas \<sigma>1 \<ge> Gas \<sigma>a - 14"
    using prologue_b by blast
  have p1: "continues_to env \<sigma> \<sigma>1" using continues_to_trans[OF pa p1a] .
  have gas1: "Gas \<sigma>1 \<ge> Gas \<sigma> - 20"
    using gas1a gasa by linarith
  have gas1': "Gas \<sigma>1 \<ge> 32"
    using gas1 gas468 by linarith
  have jd_ret478: "unat (478::evm_word) \<in> Valid_jumpdests env"
    using jd478 by simp
  have rb1_len: "length (0 # bal # Call_value env # 348 # ret # rest :: evm_word list) = 5 + length rest"
    by simp
  have rest_bound1: "length (0 # bal # Call_value env # 348 # ret # rest :: evm_word list) < 1021"
    using rb1_len rb1016 by linarith
  have stk1_cons: "Stack \<sigma>1 = bal # 478 # 0 # bal # Call_value env # 348 # ret # rest"
    using stk1 by simp
  have cleanup: "continues_to env \<sigma>1 (\<sigma>1\<lparr>Stack := bal # (0 # bal # Call_value env # 348 # ret # rest),
                                          Gas := Gas \<sigma>1 - 27, Pc := 478\<rparr>)"
    using bank_deposit_checked_add_cleanup
            [OF exec_code pc1 stk1_cons op_available gas1' jd_ret478 rest_bound1]
    by simp
  have depth1': "Call_depth \<sigma>1 = Call_depth \<sigma>" using depth1 deptha by simp
  have acc1': "Accounts \<sigma>1 = Accounts \<sigma>" using acc1 acca by simp
  show ?thesis
    apply (rule exI, rule conjI)
     apply (rule continues_to_trans[OF p1 cleanup])
    using pc1 stk1 mem1 depth1' acc1' gas1 gas468
    by simp
qed

(*
  478-488 some more checked add cleanup
*)
lemma bank_deposit_trampoline2_reaches_489:
  fixes env :: evm_env and \<sigma> :: exec_state and bal ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc478: "Pc \<sigma> = 478"
      and stk478: "Stack \<sigma> = [bal, 0, bal, Call_value env, 348, ret] @ rest"
      and mem478: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and jd489: "489 \<in> Valid_jumpdests env"
      and jd414: "414 \<in> Valid_jumpdests env"
      and gas478: "Gas \<sigma> \<ge> 55"
      and rest_bound: "length rest < 1015"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = 489 \<and>
                Stack \<sigma>' = [Call_value env, 0, bal, Call_value env, 348, ret] @ rest \<and>
                Memory_size \<sigma>' = 96 \<and> Call_depth \<sigma>' = Call_depth \<sigma> \<and>
                Accounts \<sigma>' = Accounts \<sigma> \<and> Gas \<sigma>' \<ge> Gas \<sigma> - 50"
proof -
  have rb1019: "length rest < 1019" using rest_bound by linarith
  have rb1018: "length rest < 1018" using rest_bound by linarith
  have rb1017: "length rest < 1017" using rest_bound by linarith
  have rb1016: "length rest < 1016" using rest_bound by linarith
  have prologue_a: "\<exists>\<sigma>a. continues_to env \<sigma> \<sigma>a \<and> Pc \<sigma>a = 484 \<and>
                  Stack \<sigma>a = [489, 0, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>a = 96 \<and> Call_depth \<sigma>a = Call_depth \<sigma> \<and>
                  Accounts \<sigma>a = Accounts \<sigma> \<and> Gas \<sigma>a \<ge> Gas \<sigma> - 9"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule jumpdest_step)
         apply (auto simp add: exec_code pc478)[3]
     subgoal using gas478 by (simp add: gas_cost_defs)
     apply (rule continues_step)
      apply (rule swap2_step)
         apply (auto simp add: exec_code pc478)[3]
     subgoal using gas478 by (simp add: gas_cost_defs)
     apply (simp add: stk478)
     apply (rule continues_step)
      apply (rule pop_step)
         apply (auto simp add: exec_code pc478)[3]
     subgoal using gas478 by (simp add: gas_cost_defs)
     apply (simp add: stk478)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pc478)[4]
      apply (simp add: pc478)
     subgoal using gas478 by (simp add: gas_cost_defs)
     subgoal using stk478 rb1019 by (simp add: max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pc478 stk478 mem478 gas_cost_defs)
    done
  obtain \<sigma>a where pa: "continues_to env \<sigma> \<sigma>a" and pca: "Pc \<sigma>a = 484"
      and stka: "Stack \<sigma>a = [489, 0, bal, Call_value env, 348, ret] @ rest"
      and mema: "Memory_size \<sigma>a = 96" and deptha: "Call_depth \<sigma>a = Call_depth \<sigma>"
      and acca: "Accounts \<sigma>a = Accounts \<sigma>" and gasa: "Gas \<sigma>a \<ge> Gas \<sigma> - 9"
    using prologue_a by blast
  have gasa': "Gas \<sigma>a \<ge> 46"
    using gasa gas478 by linarith
  have prologue_b: "\<exists>\<sigma>1. continues_to env \<sigma>a \<sigma>1 \<and> Pc \<sigma>1 = 414 \<and>
                  Stack \<sigma>1 = [Call_value env, 489, 0, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>1 = 96 \<and> Call_depth \<sigma>1 = Call_depth \<sigma>a \<and>
                  Accounts \<sigma>1 = Accounts \<sigma>a \<and> Gas \<sigma>1 \<ge> Gas \<sigma>a - 14"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule dup4_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply (simp add: stka rb1018 max_stack_height_def)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pca)[4]
      apply (simp add: pca)
     subgoal using gasa' by (simp add: gas_cost_defs)
     subgoal using stka rb1017 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule jump_step)
         apply (auto simp add: exec_code pca)[3]
     subgoal using gasa' by (simp add: gas_cost_defs)
     apply simp
     apply (simp add: jd414)
    apply (rule continues_refl)
    apply (simp add: pca stka mema gas_cost_defs)
    done
  obtain \<sigma>1 where p1a: "continues_to env \<sigma>a \<sigma>1" and pc1: "Pc \<sigma>1 = 414"
      and stk1: "Stack \<sigma>1 = [Call_value env, 489, 0, bal, Call_value env, 348, ret] @ rest"
      and mem1: "Memory_size \<sigma>1 = 96" and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>a"
      and acc1: "Accounts \<sigma>1 = Accounts \<sigma>a" and gas1a: "Gas \<sigma>1 \<ge> Gas \<sigma>a - 14"
    using prologue_b by blast
  have p1: "continues_to env \<sigma> \<sigma>1" using continues_to_trans[OF pa p1a] .
  have gas1: "Gas \<sigma>1 \<ge> Gas \<sigma> - 23"
    using gas1a gasa by linarith
  have gas1': "Gas \<sigma>1 \<ge> 32"
    using gas1 gas478 by linarith
  have jd_ret489: "unat (489::evm_word) \<in> Valid_jumpdests env"
    using jd489 by simp
  have rb1_len: "length (0 # bal # Call_value env # 348 # ret # rest :: evm_word list) = 5 + length rest"
    by simp
  have rest_bound1: "length (0 # bal # Call_value env # 348 # ret # rest :: evm_word list) < 1021"
    using rb1_len rb1016 by linarith
  have stk1_cons: "Stack \<sigma>1 = Call_value env # 489 # 0 # bal # Call_value env # 348 # ret # rest"
    using stk1 by simp
  have cleanup: "continues_to env \<sigma>1 (\<sigma>1\<lparr>Stack := Call_value env # (0 # bal # Call_value env # 348 # ret # rest),
                                          Gas := Gas \<sigma>1 - 27, Pc := 489\<rparr>)"
    using bank_deposit_checked_add_cleanup
            [OF exec_code pc1 stk1_cons op_available gas1' jd_ret489 rest_bound1]
    by simp
  have depth1': "Call_depth \<sigma>1 = Call_depth \<sigma>" using depth1 deptha by simp
  have acc1': "Accounts \<sigma>1 = Accounts \<sigma>" using acc1 acca by simp
  show ?thesis
    apply (rule exI, rule conjI)
     apply (rule continues_to_trans[OF p1 cleanup])
    using pc1 stk1 mem1 depth1' acc1' gas1 gas478
    by simp
qed

(*
  489-504 (add + overflow check) split into four chunks because computation
*)
lemma bank_deposit_add_overflow_reaches_505:
  fixes env :: evm_env and \<sigma> :: exec_state and bal ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc489: "Pc \<sigma> = 489"
      and stk489: "Stack \<sigma> = [Call_value env, 0, bal, Call_value env, 348, ret] @ rest"
      and mem489: "Memory_size \<sigma> = 96"
      and overflow: "bal > bal + Call_value env"
      and gas489: "Gas \<sigma> \<ge> 45"
      and rest_bound: "length rest < 1015"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = 505 \<and>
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
  have partD: "\<exists>\<sigma>'. continues_to env \<sigma>c \<sigma>' \<and> Pc \<sigma>' = 505 \<and>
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
     apply (simp add: stkc overflow)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pcc)[4]
      apply (simp add: pcc)
     subgoal using gasc' by (simp add: gas_cost_defs)
     subgoal using stkc rb1018 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule jumpi_nottaken_step)
         apply (auto simp add: exec_code pcc)[3]
     subgoal using gasc' by (simp add: gas_cost_defs)
     apply (simp add: stkc overflow)
     apply (simp add: stkc overflow)
    apply (rule continues_refl)
    apply (simp add: pcc stkc memc overflow gas_cost_defs)
    done
  obtain \<sigma>' where pd: "continues_to env \<sigma>c \<sigma>'" and pcd: "Pc \<sigma>' = 505"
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

(* 505-511 (overflow revert) -> 423-467 revert *)
lemma bank_deposit_panic_revert:
  fixes env :: evm_env and \<sigma> :: exec_state and bal ret :: evm_word and rest :: "evm_word list"
  assumes exec_code: "Executing_code env = bank_code"
      and pc505: "Pc \<sigma> = 505"
      and stk505: "Stack \<sigma> = [bal + Call_value env, bal, Call_value env, 348, ret] @ rest"
      and mem505: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and jd423: "423 \<in> Valid_jumpdests env"
      and gas505: "Gas \<sigma> \<ge> 37"
      and inv_sigma: "bank_inv \<sigma>"
      and rest_bound: "length rest < 1015"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g rd. executes_to env \<sigma> sigF (FReverts g rd) \<and> bank_inv sigF"
proof -
  have rb1019: "length rest < 1019" using rest_bound by linarith
  have rb1018: "length rest < 1018" using rest_bound by linarith
  have rb1017: "length rest < 1017" using rest_bound by linarith
  have part1: "\<exists>\<sigma>1. continues_to env \<sigma> \<sigma>1 \<and> Pc \<sigma>1 = 423 \<and>
                  Stack \<sigma>1 = [512, bal + Call_value env, bal, Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>1 = 96 \<and> Call_depth \<sigma>1 = Call_depth \<sigma> \<and>
                  Accounts \<sigma>1 = Accounts \<sigma> \<and> Gas \<sigma>1 \<ge> Gas \<sigma> - 14"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pc505)[4]
      apply (simp add: pc505)
     subgoal using gas505 by (simp add: gas_cost_defs)
     subgoal using stk505 rb1019 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule push2_step)
          apply (auto simp add: exec_code pc505)[4]
      apply (simp add: pc505)
     subgoal using gas505 by (simp add: gas_cost_defs)
     subgoal using stk505 rb1018 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule jump_step)
         apply (auto simp add: exec_code pc505)[3]
     subgoal using gas505 by (simp add: gas_cost_defs)
     apply simp
     apply (simp add: jd423)
    apply (rule continues_refl)
    apply (simp add: pc505 stk505 mem505 gas_cost_defs)
    done
  obtain \<sigma>1 where p1: "continues_to env \<sigma> \<sigma>1" and pc1: "Pc \<sigma>1 = 423"
      and stk1: "Stack \<sigma>1 = [512, bal + Call_value env, bal, Call_value env, 348, ret] @ rest"
      and mem1: "Memory_size \<sigma>1 = 96" and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>"
      and acc1: "Accounts \<sigma>1 = Accounts \<sigma>" and gas1: "Gas \<sigma>1 \<ge> Gas \<sigma> - 14"
    using part1 by blast
  have gas1': "Gas \<sigma>1 \<ge> 23"
    using gas1 gas505 by linarith
  have partA: "\<exists>\<sigma>a sel. continues_to env \<sigma>1 \<sigma>a \<and> Pc \<sigma>a = 458 \<and>
                  Stack \<sigma>a = [0, sel, 512, bal + Call_value env, bal,
                               Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>a = 96 \<and> Call_depth \<sigma>a = Call_depth \<sigma>1 \<and>
                  Accounts \<sigma>a = Accounts \<sigma>1 \<and> Gas \<sigma>a \<ge> Gas \<sigma>1 - 6"
    apply (rule exI, rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule jumpdest_step)
         apply (auto simp add: exec_code pc1)[3]
     subgoal using gas1' by (simp add: gas_cost_defs)
     apply (rule continues_step)
      apply (rule push32_step)
          apply (auto simp add: exec_code pc1)[4]
      apply (rule refl)
     subgoal using gas1' by (simp add: gas_cost_defs)
     subgoal using stk1 rb1018 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule push0_step)
           apply (auto simp add: exec_code pc1 op_available)[4]
     subgoal using gas1' by (simp add: gas_cost_defs)
     apply (simp add: stk1 rb1017 max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pc1 stk1 mem1 gas_cost_defs)
    done
  obtain \<sigma>a sel where pa: "continues_to env \<sigma>1 \<sigma>a" and pca: "Pc \<sigma>a = 458"
      and stka: "Stack \<sigma>a = [0, sel, 512, bal + Call_value env, bal, Call_value env, 348, ret] @ rest"
      and mema: "Memory_size \<sigma>a = 96" and deptha: "Call_depth \<sigma>a = Call_depth \<sigma>1"
      and acca: "Accounts \<sigma>a = Accounts \<sigma>1" and gasa: "Gas \<sigma>a \<ge> Gas \<sigma>1 - 6"
    using partA by blast
  have gasa': "Gas \<sigma>a \<ge> 17"
    using gasa gas1' by linarith
  have partB: "\<exists>\<sigma>b v17. continues_to env \<sigma>a \<sigma>b \<and> Pc \<sigma>b = 463 \<and>
                  Stack \<sigma>b = [4, v17, 512, bal + Call_value env, bal,
                               Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>b = 96 \<and> Call_depth \<sigma>b = Call_depth \<sigma>a \<and>
                  Accounts \<sigma>b = Accounts \<sigma>a \<and> Gas \<sigma>b \<ge> Gas \<sigma>a - 9"
    apply (rule exI, rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule mstore_step)
          apply (auto simp add: exec_code pca)[3]
       apply (simp add: stka)
      apply (simp add: pca mema)
     subgoal using gasa' by (simp add: pca mema gas_cost_defs)
     apply (rule continues_step)
      apply (rule push1_step)
          apply (auto simp add: exec_code pca)[4]
      apply (rule refl)
     subgoal using gasa' by (simp add: gas_cost_defs)
     subgoal using stka rb1018 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule push1_step)
          apply (auto simp add: exec_code pca)[4]
      apply (rule refl)
     subgoal using gasa' by (simp add: gas_cost_defs)
     subgoal using stka rb1017 by (simp add: max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pca stka mema gas_cost_defs)
    done
  obtain \<sigma>b v17 where pb: "continues_to env \<sigma>a \<sigma>b" and pcb: "Pc \<sigma>b = 463"
      and stkb: "Stack \<sigma>b = [4, v17, 512, bal + Call_value env, bal, Call_value env, 348, ret] @ rest"
      and memb: "Memory_size \<sigma>b = 96" and depthb: "Call_depth \<sigma>b = Call_depth \<sigma>a"
      and accb: "Accounts \<sigma>b = Accounts \<sigma>a" and gasb: "Gas \<sigma>b \<ge> Gas \<sigma>a - 9"
    using partB by blast
  have gasb': "Gas \<sigma>b \<ge> 8"
    using gasb gasa' by linarith
  have partC: "\<exists>\<sigma>c. continues_to env \<sigma>b \<sigma>c \<and> Pc \<sigma>c = 467 \<and>
                  Stack \<sigma>c = [0, 36, 512, bal + Call_value env, bal,
                               Call_value env, 348, ret] @ rest \<and>
                  Memory_size \<sigma>c = 96 \<and> Call_depth \<sigma>c = Call_depth \<sigma>b \<and>
                  Accounts \<sigma>c = Accounts \<sigma>b \<and> Gas \<sigma>c \<ge> Gas \<sigma>b - 8"
    apply (rule exI, rule conjI)
     apply (rule continues_step)
      apply (rule mstore_step)
          apply (auto simp add: exec_code pcb)[3]
       apply (simp add: stkb)
      apply (simp add: pcb memb)
     subgoal using gasb' by (simp add: pcb memb gas_cost_defs)
     apply (rule continues_step)
      apply (rule push1_step)
          apply (auto simp add: exec_code pcb)[4]
      apply (rule refl)
     subgoal using gasb' by (simp add: gas_cost_defs)
     subgoal using stkb rb1018 by (simp add: max_stack_height_def)
     apply (rule continues_step)
      apply (rule push0_step)
           apply (auto simp add: exec_code pcb op_available)[4]
     subgoal using gasb' by (simp add: gas_cost_defs)
     apply (simp add: stkb rb1017 max_stack_height_def)
    apply (rule continues_refl)
    apply (simp add: pcb stkb memb gas_cost_defs)
    done
  obtain \<sigma>c where pc'' : "continues_to env \<sigma>b \<sigma>c" and pcc: "Pc \<sigma>c = 467"
      and stkc: "Stack \<sigma>c = [0, 36, 512, bal + Call_value env, bal, Call_value env, 348, ret] @ rest"
      and memc: "Memory_size \<sigma>c = 96" and depthc: "Call_depth \<sigma>c = Call_depth \<sigma>b"
      and accc: "Accounts \<sigma>c = Accounts \<sigma>b" and gasc: "Gas \<sigma>c \<ge> Gas \<sigma>b - 8"
    using partC by blast
  have full_chain: "continues_to env \<sigma> \<sigma>c"
    using continues_to_trans[OF p1 continues_to_trans[OF pa continues_to_trans[OF pb pc'']]] .
  have acc_c: "Accounts \<sigma>c = Accounts \<sigma>"
    using accc accb acca acc1 by simp
  have inv_c: "bank_inv \<sigma>c"
    using inv_sigma by (simp add: acc_c inv_def get_account.simps)
  have revert_step_result: "step env \<sigma>c
      = Done (\<sigma>c\<lparr>Return_data := memory_read 0 36 (Memory \<sigma>c), Memory_size := 96,
                  Gas := Gas \<sigma>c - 0\<rparr>)
              (FReverts (Gas \<sigma>c - 0) (memory_read 0 36 (Memory \<sigma>c)))"
    apply (rule revert_step[where cost = 0])
        apply (simp add: exec_code)
       apply (simp add: pcc)
      apply (simp add: pcc)
     apply (simp add: stkc)
    apply (simp add: memc)
   apply simp
  apply (simp add: memc)
  apply (simp add: memc)
  done
  have revert_step_result': "step env \<sigma>c
      = Done (\<sigma>c\<lparr>Return_data := memory_read 0 36 (Memory \<sigma>c), Memory_size := 96,
                  Gas := Gas \<sigma>c\<rparr>)
              (FReverts (Gas \<sigma>c) (memory_read 0 36 (Memory \<sigma>c)))"
    using revert_step_result by simp
  have revert_exec: "executes_to env \<sigma>c
      (\<sigma>c\<lparr>Return_data := memory_read 0 36 (Memory \<sigma>c), Memory_size := 96, Gas := Gas \<sigma>c\<rparr>)
      (FReverts (Gas \<sigma>c) (memory_read 0 36 (Memory \<sigma>c)))"
    using exec_done[OF revert_step_result'] .
  have final_exec: "executes_to env \<sigma>
      (\<sigma>c\<lparr>Return_data := memory_read 0 36 (Memory \<sigma>c), Memory_size := 96, Gas := Gas \<sigma>c\<rparr>)
      (FReverts (Gas \<sigma>c) (memory_read 0 36 (Memory \<sigma>c)))"
    using continues_to_executes_to[OF full_chain revert_exec] .
  have acc_final: "Accounts (\<sigma>c\<lparr>Return_data := memory_read 0 36 (Memory \<sigma>c), Memory_size := 96,
                            Gas := Gas \<sigma>c\<rparr>) = Accounts \<sigma>c"
    by simp
  have inv_final: "bank_inv (\<sigma>c\<lparr>Return_data := memory_read 0 36 (Memory \<sigma>c), Memory_size := 96,
                            Gas := Gas \<sigma>c\<rparr>)"
    using inv_c by (simp add: acc_final inv_def get_account.simps)
  show ?thesis
    using final_exec inv_final by blast
qed

(*
  Full path 6 (overflow -> revert )
*)
theorem bank_deposit_overflow_revert:
  fixes env :: evm_env and sig0 :: exec_state and \<sigma>1 :: exec_state and key bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0"
      and jd66: "66 \<in> Valid_jumpdests env"
      and jd276: "276 \<in> Valid_jumpdests env"
      and jd468: "468 \<in> Valid_jumpdests env"
      and jd478: "478 \<in> Valid_jumpdests env"
      and jd489: "489 \<in> Valid_jumpdests env"
      and jd414: "414 \<in> Valid_jumpdests env"
      and jd423: "423 \<in> Valid_jumpdests env"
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
      and overflow: "bal > bal + Call_value env"
      and gas0: "Gas sig0 \<ge> 2501"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g rd. executes_to env sig0 sigF (FReverts g rd) \<and> bank_inv sigF"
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
  have gas1': "Gas \<sigma>1 \<ge> 2462" using gas1 gas0 by linarith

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
  have gas2': "Gas \<sigma>2 \<ge> 2429" using gas2 gas1' by linarith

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
  have gas3': "Gas \<sigma>3 \<ge> 2407" using gas3 gas2' by linarith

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
  have gas4': "Gas \<sigma>4 \<ge> 2392" using gas4 gas3' by linarith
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
  have gas5': "Gas \<sigma>5 \<ge> 179" using gas5 gas4' by linarith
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
  have gas6': "Gas \<sigma>6 \<ge> 132" using gas6 gas5' by linarith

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
  have gas7': "Gas \<sigma>7 \<ge> 82" using gas7 gas6' by linarith

  have g7_45: "Gas \<sigma>7 \<ge> 45" using gas7' by linarith
  obtain \<sigma>8 where step8: "continues_to env \<sigma>7 \<sigma>8" and pc8: "Pc \<sigma>8 = 505"
      and stk8: "Stack \<sigma>8 = [bal + Call_value env, bal, Call_value env, 348, 74] @ [(word_rcat (take 32 (Call_data env) @
                   take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word)))
                 :: evm_word) >> 224]"
      and mem8: "Memory_size \<sigma>8 = 96" and depth8: "Call_depth \<sigma>8 = Call_depth \<sigma>7"
      and acc8: "Accounts \<sigma>8 = Accounts \<sigma>7" and gas8: "Gas \<sigma>8 \<ge> Gas \<sigma>7 - 45"
    using bank_deposit_add_overflow_reaches_505
            [OF exec_code pc7 stk7 mem7 overflow g7_45 rest_bound4]
    by blast
  have gas8': "Gas \<sigma>8 \<ge> 37" using gas8 gas7' by linarith

  have acc_sig0_8: "Accounts \<sigma>8 = Accounts sig0"
    using acc8 acc7 acc6 acc5 acc_chain4 acc1 by simp
  have inv8: "bank_inv \<sigma>8"
    using inv_sig0 by (simp add: acc_sig0_8 inv_def get_account.simps)
  have full_chain: "continues_to env sig0 \<sigma>8"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 continues_to_trans[OF step3
            continues_to_trans[OF step4 continues_to_trans[OF sload1 continues_to_trans[OF tramp1
            continues_to_trans[OF tramp2 step8]]]]]]] .
  obtain sigF g rd where panic: "executes_to env \<sigma>8 sigF (FReverts g rd)" and inv_sigF: "bank_inv sigF"
    using bank_deposit_panic_revert
            [OF exec_code pc8 stk8 mem8 op_available jd423 gas8' inv8 rest_bound4 bank_addr]
    by fast
  have "executes_to env sig0 sigF (FReverts g rd)"
    using continues_to_executes_to[OF full_chain panic] .
  with inv_sigF show ?thesis by blast
qed

end
