theory Bank_Withdraw_Call_Fails
  imports Bank_Withdraw_Transfer
begin


(*
  252 -> CALL (fails) -> 253-264 -> 265-271 -> REVERT: the CALL fails is
  path 2.
*)

(* 252 -> CALL fails immediately -- uses call_step_fail
   a reaches lemma like bank_withdraw_call_prep_reaches_252
*)
lemma bank_withdraw_call_fail_reaches_253:
  fixes env :: evm_env and \<sigma>2 :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc252: "Pc \<sigma>2 = 252"
      and stk252: "Stack \<sigma>2 =
               [iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, word_rcat (memory_read 64 32 (Memory \<sigma>2)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>2)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>2)),
                bal, iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, 64, sel]"
      and static_ok: "\<not> Static_call env"
      and fail_cond: "Call_depth \<sigma>2 \<ge> 1024 \<or> bal > Balance (get_account \<sigma>2 (Current_address env))"
      and gas252: "Gas \<sigma>2 \<ge> 36700"
  shows "\<exists>\<sigma>2a. step env \<sigma>2 = Continue \<sigma>2a \<and> Pc \<sigma>2a = 253 \<and>
           Stack \<sigma>2a = [0, word_rcat (memory_read 64 32 (Memory \<sigma>2)), bal,
                        iszero_of bal * 2300,
                        and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                         255,255,255,255,255,255,255,255,255,255]
                                        :: 8 word list))
                          (ucast (Caller_address env)), bal, 64, sel] \<and>
           Return_data \<sigma>2a = [] \<and> Gas \<sigma>2a \<ge> 100 \<and> Accounts \<sigma>2a = Accounts \<sigma>2"
  apply (rule exI, rule conjI)
   apply (rule call_step_fail)
            apply (simp add: exec_code)
           apply (simp add: pc252)
          apply (simp add: pc252)
         apply (simp add: stk252)
        apply (simp add: static_ok)
       apply (rule refl)
       apply (rule order_trans[OF call_cost_le])
       using gas252 apply simp
      apply (rule refl)
     apply (simp add: fail_cond)
    apply (rule refl)
  apply (rule conjI)
   using pc252 apply simp
  apply (rule conjI)
   using stk252 apply simp
  apply (rule conjI)
   apply simp
  apply (rule conjI)
   apply (simp split del: if_split
                del: address_access_cost.simps
                     is_empty_account.simps memory_expansion_cost.simps
                     required_memory_size.simps)
   apply (rule gas_left_after_cost)
    apply (rule call_cost_le_mem0 call_cost_le_req0 call_cost_le)
   using gas252 apply simp
  apply simp
  done


(*
  Combines call_fail_reaches_253 above with Bank_Withdraw_Transfer.thy's
  own fail_resume
*)
lemma bank_withdraw_call_fails_and_resumes:
  fixes env :: evm_env and \<sigma>2 :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc252: "Pc \<sigma>2 = 252"
      and stk252: "Stack \<sigma>2 =
               [iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, word_rcat (memory_read 64 32 (Memory \<sigma>2)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>2)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>2)),
                bal, iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, 64, sel]"
      and static_ok: "\<not> Static_call env"
      and op_available: "SHANGHAI \<le> Schedule env"
      and fail_cond: "Call_depth \<sigma>2 \<ge> 1024 \<or> bal > Balance (get_account \<sigma>2 (Current_address env))"
      and gas252: "Gas \<sigma>2 \<ge> 36700"
      and inv_sigma2: "bank_inv \<sigma>2"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma>2 sigF fin \<and> bank_inv sigF"
proof -
  obtain \<sigma>2a where step1: "step env \<sigma>2 = Continue \<sigma>2a" and pc253: "Pc \<sigma>2a = 253"
      and stk253: "Stack \<sigma>2a =
               [0, word_rcat (memory_read 64 32 (Memory \<sigma>2)), bal, iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                  (ucast (Caller_address env)), bal, 64, sel]"
      and rdata253: "Return_data \<sigma>2a = []" and gas253: "Gas \<sigma>2a \<ge> 100"
      and acc253: "Accounts \<sigma>2a = Accounts \<sigma>2"
    using bank_withdraw_call_fail_reaches_253
            [OF exec_code pc252 stk252 static_ok fail_cond gas252]
    by blast
  have inv253: "bank_inv \<sigma>2a"
    using inv_sigma2 acc253 using inv_Accounts_indep by fast
  have resumes: "\<exists>sigF fin. executes_to env \<sigma>2a sigF fin \<and> bank_inv sigF"
    apply (rule bank_withdraw_fail_resume)
              apply (simp add: exec_code)
             apply (simp add: pc253)
            apply (simp add: stk253)
           apply (simp add: rdata253)
          apply simp
         apply (rule refl)
        apply (simp add: gas253)
        apply (simp add: op_available)
     apply (simp add: inv253)
    apply(simp add: bank_addr)
    done
  show ?thesis
    using exec_step[OF step1] resumes by blast
qed

lemma bank_withdraw_call_fails_and_resumes_strong:
  fixes env :: evm_env and \<sigma>2 :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc252: "Pc \<sigma>2 = 252"
      and stk252: "Stack \<sigma>2 =
               [iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, word_rcat (memory_read 64 32 (Memory \<sigma>2)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>2)), 0,
                word_rcat (memory_read 64 32 (Memory \<sigma>2)),
                bal, iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                 (ucast (Caller_address env)),
                bal, 64, sel]"
      and static_ok: "\<not> Static_call env"
      and op_available: "SHANGHAI \<le> Schedule env"
      and fail_cond: "Call_depth \<sigma>2 \<ge> 1024 \<or> bal > Balance (get_account \<sigma>2 (Current_address env))"
      and gas252: "Gas \<sigma>2 \<ge> 36700"
      and inv_sigma2: "bank_inv \<sigma>2"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g rd. executes_to env \<sigma>2 sigF (FReverts g rd) \<and> bank_inv sigF"
proof -
  obtain \<sigma>2a where step1: "step env \<sigma>2 = Continue \<sigma>2a" and pc253: "Pc \<sigma>2a = 253"
      and stk253: "Stack \<sigma>2a =
               [0, word_rcat (memory_read 64 32 (Memory \<sigma>2)), bal, iszero_of bal * 2300,
                and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                 255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                  (ucast (Caller_address env)), bal, 64, sel]"
      and rdata253: "Return_data \<sigma>2a = []" and gas253: "Gas \<sigma>2a \<ge> 100"
      and acc253: "Accounts \<sigma>2a = Accounts \<sigma>2"
    using bank_withdraw_call_fail_reaches_253
            [OF exec_code pc252 stk252 static_ok fail_cond gas252]
    by blast
  have inv253: "bank_inv \<sigma>2a"
    using inv_sigma2 acc253 using inv_Accounts_indep by fast
  have resumes: "\<exists>sigF g rd. executes_to env \<sigma>2a sigF (FReverts g rd) \<and> bank_inv sigF"
    apply (rule bank_withdraw_fail_resume_strong)
              apply (simp add: exec_code)
             apply (simp add: pc253)
            apply (simp add: stk253)
           apply (simp add: rdata253)
          apply simp
         apply (rule refl)
        apply (simp add: gas253)
        apply (simp add: op_available)
     apply (simp add: inv253)
    apply(simp add: bank_addr)
    done
  show ?thesis
    using exec_step[OF step1] resumes by blast
qed


(*
  55 -> CALL fails immediately since Call_depth \<sigma> \<ge> 1024, so call_step_fail
  
*)
theorem bank_withdraw_full_call_fails:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and mem55: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and depth_exceeded: "Call_depth \<sigma> \<ge> 1024"
      and static_ok: "\<not> Static_call env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sigma: "bank_inv \<sigma>"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma> (Current_address env))).
                           unat (the (fmlookup (Storage (get_account \<sigma> (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gasN: "Gas \<sigma> \<ge> 61366"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
proof -
  obtain \<sigma>4 bal where cont252: "continues_to env \<sigma> \<sigma>4" and reaches2: "Pc \<sigma>4 = 252"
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
      and reaches4: "Memory_size \<sigma>4 = 96"
      and depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>"
      and bal_le_balance4: "bal \<le> Balance (get_account \<sigma>4 (Current_address env))"
      and inv4: "bank_inv \<sigma>4"
      and gas252: "Gas \<sigma>4 \<ge> 36700"
    using bank_withdraw_call_setup_reaches_252
            [OF exec_code pc55 stk55 mem55 op_available static_ok jd76 inv_sigma no_overflow gasN bank_addr]
    by blast
  have fail_cond4: "Call_depth \<sigma>4 \<ge> 1024 \<or> bal > Balance (get_account \<sigma>4 (Current_address env))"
    using depth4 depth_exceeded by simp
  show ?thesis
    apply (rule continues_to_executes_to_inv_gen[OF cont252])
    apply (rule bank_withdraw_call_fails_and_resumes
                  [OF exec_code reaches2 reaches3 static_ok op_available fail_cond4 gas252 inv4 bank_addr])
    done
  qed

theorem bank_withdraw_full_call_fails_strong:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and mem55: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and depth_exceeded: "Call_depth \<sigma> \<ge> 1024"
      and static_ok: "\<not> Static_call env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sigma: "bank_inv \<sigma>"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma> (Current_address env))).
                           unat (the (fmlookup (Storage (get_account \<sigma> (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gasN: "Gas \<sigma> \<ge> 61366"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g rd. executes_to env \<sigma> sigF (FReverts g rd) \<and> bank_inv sigF"
proof -
  obtain \<sigma>4 bal where cont252: "continues_to env \<sigma> \<sigma>4" and reaches2: "Pc \<sigma>4 = 252"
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
      and reaches4: "Memory_size \<sigma>4 = 96"
      and depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>"
      and bal_le_balance4: "bal \<le> Balance (get_account \<sigma>4 (Current_address env))"
      and inv4: "bank_inv \<sigma>4"
      and gas252: "Gas \<sigma>4 \<ge> 36700"
    using bank_withdraw_call_setup_reaches_252
            [OF exec_code pc55 stk55 mem55 op_available static_ok jd76 inv_sigma no_overflow gasN bank_addr]
    by blast
  have fail_cond4: "Call_depth \<sigma>4 \<ge> 1024 \<or> bal > Balance (get_account \<sigma>4 (Current_address env))"
    using depth4 depth_exceeded by simp
  show ?thesis
    apply (rule continues_to_executes_to_reverts_rd_inv[OF cont252])
    apply (rule bank_withdraw_call_fails_and_resumes_strong
                  [OF exec_code reaches2 reaches3 static_ok op_available fail_cond4 gas252 inv4 bank_addr])
    done
qed

(*
  0 -> ... -> final state, using bank_withdraw_full_call_fails above, after the
  0 -> 55 dispatch.
*)
theorem bank_withdraw_full_call_fails_from_entry:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and depth_exceeded: "Call_depth sig0 \<ge> 1024"
      and static_ok: "\<not> Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0x3ccfd60b"
      and cval_eq0: "Call_value env = 0"
      and jd44: "44 \<in> Valid_jumpdests env"
      and jd55: "55 \<in> Valid_jumpdests env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account sig0 (Current_address env))).
                           unat (the (fmlookup (Storage (get_account sig0 (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gas0: "Gas sig0 \<ge> 61460"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env sig0 sigF fin \<and> bank_inv sigF"
proof -
  define sel where "sel = (word_rcat (take 32 (Call_data env) @
                     take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word))) :: evm_word) >> 224"
  have sel_eq1': "sel = 0x3ccfd60b"
    unfolding sel_def using sel_eq1 by simp

  define \<sigma>1 where "\<sigma>1 = sig0\<lparr>
             Memory :=
               fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
             Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 13\<rparr>"
  have step1: "continues_to env sig0 \<sigma>1"
    unfolding \<sigma>1_def
    apply (rule bank_prologue)
         apply (simp add: exec_code) apply (simp add: pc0) apply (simp add: stk0)
        apply (simp add: mem0)
       using gas0 apply linarith
      apply (simp add: cds_ok)
    done
  have pc1: "Pc \<sigma>1 = 13" and stk1: "Stack \<sigma>1 = []" and mem1: "Memory_size \<sigma>1 = 96"
       and gas1: "Gas \<sigma>1 = Gas sig0 - 39"
    unfolding \<sigma>1_def by simp_all
  have acc1: "Accounts \<sigma>1 = Accounts sig0" and depth1: "Call_depth \<sigma>1 = Call_depth sig0"
    unfolding \<sigma>1_def by simp_all

  define \<sigma>2 where "\<sigma>2 = \<sigma>1\<lparr>Stack := [sel], Gas := Gas \<sigma>1 - 33, Pc := 44\<rparr>"
  have step2: "continues_to env \<sigma>1 \<sigma>2"
    unfolding \<sigma>2_def sel_def
    apply (rule bank_selector1_matched)
        apply (simp add: exec_code) apply (simp add: pc1) apply (simp add: stk1)
       using gas1 gas0 apply linarith
      apply (simp add: op_available)
     subgoal using sel_eq1 by simp
    apply (simp add: jd44)
    done
  have pc2: "Pc \<sigma>2 = 44" and stk2: "Stack \<sigma>2 = [sel]" and gas2: "Gas \<sigma>2 = Gas \<sigma>1 - 33"
    unfolding \<sigma>2_def by simp_all
  have mem2: "Memory_size \<sigma>2 = 96" and acc2: "Accounts \<sigma>2 = Accounts \<sigma>1"
       and depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>1"
    unfolding \<sigma>2_def using mem1 by simp_all

  define \<sigma>3 where "\<sigma>3 = \<sigma>2\<lparr>Stack := [Call_value env, sel], Gas := Gas \<sigma>2 - 22, Pc := 55\<rparr>"
  have step3: "continues_to env \<sigma>2 \<sigma>3"
    unfolding \<sigma>3_def
    apply (rule bank_withdraw_nonpayable_guard_ok)
        apply (simp add: exec_code) apply (simp add: pc2) apply (simp add: stk2)
       using gas2 gas1 gas0 apply linarith
      apply (simp add: cval_eq0)
    apply (simp add: jd55)
    done
  have pc3: "Pc \<sigma>3 = 55" and stk3: "Stack \<sigma>3 = [0, sel]" and gas3: "Gas \<sigma>3 = Gas \<sigma>2 - 22"
    unfolding \<sigma>3_def using cval_eq0 by simp_all
  have mem3: "Memory_size \<sigma>3 = 96" and acc3: "Accounts \<sigma>3 = Accounts \<sigma>2"
       and depth3: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
    unfolding \<sigma>3_def using mem2 by simp_all

  have prefix: "continues_to env sig0 \<sigma>3"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 step3]] .

  have acc3': "Accounts \<sigma>3 = Accounts sig0"
    using acc3 acc2 acc1 by simp
  have depth3': "Call_depth \<sigma>3 = Call_depth sig0"
    using depth3 depth2 depth1 by simp
  have inv3: "bank_inv \<sigma>3"
    using inv_Accounts_indep[OF acc3'] inv_sig0 by simp
  have no_overflow3: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma>3 (Current_address env))).
                         unat (the (fmlookup (Storage (get_account \<sigma>3 (Current_address env))) slot)))
                       < 2 ^ LENGTH(256)"
    using get_account_Accounts_indep[OF acc3'] no_overflow by simp
  have depth_exceeded3: "Call_depth \<sigma>3 \<ge> 1024"
    using depth3' depth_exceeded by simp
  have gas3': "Gas \<sigma>3 \<ge> 61366"
    using gas3 gas2 gas1 gas0 by linarith

  have tail: "\<exists>sigF fin. executes_to env \<sigma>3 sigF fin \<and> bank_inv sigF"
    using bank_withdraw_full_call_fails
            [OF exec_code pc3 stk3 mem3 op_available depth_exceeded3 static_ok jd76
                inv3 no_overflow3 gas3' bank_addr] .
  show ?thesis
    using continues_to_executes_to_inv_gen[OF prefix tail] .
qed

theorem bank_withdraw_full_call_fails_from_entry_strong:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and depth_exceeded: "Call_depth sig0 \<ge> 1024"
      and static_ok: "\<not> Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0x3ccfd60b"
      and cval_eq0: "Call_value env = 0"
      and jd44: "44 \<in> Valid_jumpdests env"
      and jd55: "55 \<in> Valid_jumpdests env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account sig0 (Current_address env))).
                           unat (the (fmlookup (Storage (get_account sig0 (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gas0: "Gas sig0 \<ge> 61460"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g rd. executes_to env sig0 sigF (FReverts g rd) \<and> bank_inv sigF"
proof -
  define sel where "sel = (word_rcat (take 32 (Call_data env) @
                     take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word))) :: evm_word) >> 224"
  have sel_eq1': "sel = 0x3ccfd60b"
    unfolding sel_def using sel_eq1 by simp

  define \<sigma>1 where "\<sigma>1 = sig0\<lparr>
             Memory :=
               fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
             Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 13\<rparr>"
  have step1: "continues_to env sig0 \<sigma>1"
    unfolding \<sigma>1_def
    apply (rule bank_prologue)
         apply (simp add: exec_code) apply (simp add: pc0) apply (simp add: stk0)
        apply (simp add: mem0)
       using gas0 apply linarith
      apply (simp add: cds_ok)
    done
  have pc1: "Pc \<sigma>1 = 13" and stk1: "Stack \<sigma>1 = []" and mem1: "Memory_size \<sigma>1 = 96"
       and gas1: "Gas \<sigma>1 = Gas sig0 - 39"
    unfolding \<sigma>1_def by simp_all
  have acc1: "Accounts \<sigma>1 = Accounts sig0" and depth1: "Call_depth \<sigma>1 = Call_depth sig0"
    unfolding \<sigma>1_def by simp_all

  define \<sigma>2 where "\<sigma>2 = \<sigma>1\<lparr>Stack := [sel], Gas := Gas \<sigma>1 - 33, Pc := 44\<rparr>"
  have step2: "continues_to env \<sigma>1 \<sigma>2"
    unfolding \<sigma>2_def sel_def
    apply (rule bank_selector1_matched)
        apply (simp add: exec_code) apply (simp add: pc1) apply (simp add: stk1)
       using gas1 gas0 apply linarith
      apply (simp add: op_available)
     subgoal using sel_eq1 by simp
    apply (simp add: jd44)
    done
  have pc2: "Pc \<sigma>2 = 44" and stk2: "Stack \<sigma>2 = [sel]" and gas2: "Gas \<sigma>2 = Gas \<sigma>1 - 33"
    unfolding \<sigma>2_def by simp_all
  have mem2: "Memory_size \<sigma>2 = 96" and acc2: "Accounts \<sigma>2 = Accounts \<sigma>1"
       and depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>1"
    unfolding \<sigma>2_def using mem1 by simp_all

  define \<sigma>3 where "\<sigma>3 = \<sigma>2\<lparr>Stack := [Call_value env, sel], Gas := Gas \<sigma>2 - 22, Pc := 55\<rparr>"
  have step3: "continues_to env \<sigma>2 \<sigma>3"
    unfolding \<sigma>3_def
    apply (rule bank_withdraw_nonpayable_guard_ok)
        apply (simp add: exec_code) apply (simp add: pc2) apply (simp add: stk2)
       using gas2 gas1 gas0 apply linarith
      apply (simp add: cval_eq0)
    apply (simp add: jd55)
    done
  have pc3: "Pc \<sigma>3 = 55" and stk3: "Stack \<sigma>3 = [0, sel]" and gas3: "Gas \<sigma>3 = Gas \<sigma>2 - 22"
    unfolding \<sigma>3_def using cval_eq0 by simp_all
  have mem3: "Memory_size \<sigma>3 = 96" and acc3: "Accounts \<sigma>3 = Accounts \<sigma>2"
       and depth3: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
    unfolding \<sigma>3_def using mem2 by simp_all

  have prefix: "continues_to env sig0 \<sigma>3"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 step3]] .

  have acc3': "Accounts \<sigma>3 = Accounts sig0"
    using acc3 acc2 acc1 by simp
  have depth3': "Call_depth \<sigma>3 = Call_depth sig0"
    using depth3 depth2 depth1 by simp
  have inv3: "bank_inv \<sigma>3"
    using inv_Accounts_indep[OF acc3'] inv_sig0 by simp
  have no_overflow3: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma>3 (Current_address env))).
                         unat (the (fmlookup (Storage (get_account \<sigma>3 (Current_address env))) slot)))
                       < 2 ^ LENGTH(256)"
    using get_account_Accounts_indep[OF acc3'] no_overflow by simp
  have depth_exceeded3: "Call_depth \<sigma>3 \<ge> 1024"
    using depth3' depth_exceeded by simp
  have gas3': "Gas \<sigma>3 \<ge> 61366"
    using gas3 gas2 gas1 gas0 by linarith

  have tail: "\<exists>sigF g rd. executes_to env \<sigma>3 sigF (FReverts g rd) \<and> bank_inv sigF"
    using bank_withdraw_full_call_fails_strong
            [OF exec_code pc3 stk3 mem3 op_available depth_exceeded3 static_ok jd76
                inv3 no_overflow3 gas3' bank_addr] .
  show ?thesis
    using continues_to_executes_to_reverts_rd_inv[OF prefix tail] .
qed


end
