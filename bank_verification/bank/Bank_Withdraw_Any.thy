theory Bank_Withdraw_Any
  imports Bank_Withdraw_Success Bank_Withdraw_Call_Invalid
begin

(*
  withdraw() with the CALL's callee ending in any of the exec results
*)


(* The callee succeeds (halts, or returns any data), leaving at least 100 gas
   to resume with. *)
abbreviation callee_succeeds :: "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> bool" where
  "callee_succeeds ne ns c \<equiv>
     (executes_to ne ns c FHalted
       \<or> executes_to ne ns c (FReturns (Gas c) (Return_data c)))
     \<and> 100 \<le> Gas c"

(* The callee reverts (its remaining gas is refunded), with enough gas left to
   copy the returned data back. *)
abbreviation callee_reverts :: "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> bool" where
  "callee_reverts ne ns c \<equiv>
     executes_to ne ns c (FReverts (Gas c) (Return_data c))
     \<and> 100 + returndatacopy_extra_cost (Return_data c) \<le> Gas c"

(* The callee fails outright (FInvalid). No gas comes back from the callee, so
   the gas to resume must come from the caller's own gas. *)
abbreviation callee_fails_invalid ::
  "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> nat \<Rightarrow> bool" where
  "callee_fails_invalid ne ns c entry_gas \<equiv>
     executes_to ne ns c FInvalid
     \<and> 63760 + returndatacopy_extra_cost (Return_data c) \<le> entry_gas"

(* The callee ends in one of the three ways above, and the bank is still
   able to cover every recorded balance afterwards.
   entry_gas is the gas of the state where bank_code was entered. *)
abbreviation callee_ends_well ::
  "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> nat \<Rightarrow> bool" where
  "callee_ends_well ne ns c entry_gas \<equiv>
     bank_inv c
     \<and> (callee_succeeds ne ns c \<or> callee_reverts ne ns c
        \<or> callee_fails_invalid ne ns c entry_gas)"

definition call_any_ok ::
  "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "call_any_ok ne ns c K G \<equiv>
     ((executes_to ne ns c FHalted
        \<or> executes_to ne ns c (FReturns (Gas c) (Return_data c)))
       \<and> bank_inv c \<and> 100 \<le> Gas c)
     \<or> call_fail_ok ne ns c K G"

lemma call_any_ok_shift:
  assumes "call_any_ok ne ns c K G" and "K' + G \<le> K + G'"
  shows "call_any_ok ne ns c K' G'"
  using assms call_fail_ok_shift unfolding call_any_ok_def by blast

(* pc 252, about to dispatch the CALL. *)
lemma bank_withdraw_call_any_and_resumes:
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
      and depth_ok: "Call_depth \<sigma>2 < 1024"
      and bal_le_balance: "bal \<le> Balance (get_account \<sigma>2 (Current_address env))"
      and gasw: "Gas \<sigma>2 \<ge> 36700"
      and inv_sigma2: "bank_inv \<sigma>2"
      and rdata2: "length (Return_data \<sigma>2) < 2 ^ LENGTH(256)"
      and jd272: "272 \<in> Valid_jumpdests env"
      and jd64: "64 \<in> Valid_jumpdests env"
      and outcome: "\<And>ne ns fr. step env \<sigma>2 = Call ne ns fr \<Longrightarrow>
                       \<exists>c. call_any_ok ne ns c 39000 (Gas \<sigma>2)"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma>2 sigF fin \<and> bank_inv sigF"
proof -
  obtain ne ns fr where
      step_call: "step env \<sigma>2 = Call ne ns fr"
      and saved_env: "Saved_env fr = env"
      and saved_pc: "Pc (Saved_state fr) = Pc \<sigma>2"
      and saved_stack: "Stack (Saved_state fr) = Stack \<sigma>2"
      and saved_accounts: "Accounts (Saved_state fr) = Accounts \<sigma>2"
      and ret_offset: "Return_offset fr = unat (word_rcat (memory_read 64 32 (Memory \<sigma>2)) :: evm_word)"
      and ret_size: "Return_size fr = 0"
      and call_type: "Call_type fr = CallOp"
      and saved_gas: "Gas \<sigma>2 \<le> Gas (Saved_state fr) + 38900"
    using call_dispatch_saved_gas[OF exec_code pc252 stk252 static_ok depth_ok bal_le_balance gasw]
    by blast
  have rdata_ns: "length (Return_data ns) < 2 ^ LENGTH(256)"
    using step_call step_return_data_pres rdata2
    by (metis (mono_tags, lifting) exec_result.simps(11))
  obtain sigma_ret where oc: "call_any_ok ne ns sigma_ret 39000 (Gas \<sigma>2)"
    using outcome[OF step_call] by blast
  have three:
    "((executes_to ne ns sigma_ret FHalted
        \<or> executes_to ne ns sigma_ret (FReturns (Gas sigma_ret) (Return_data sigma_ret)))
       \<and> bank_inv sigma_ret \<and> 100 \<le> Gas sigma_ret)
     \<or> (executes_to ne ns sigma_ret (FReverts (Gas sigma_ret) (Return_data sigma_ret))
         \<and> bank_inv sigma_ret
         \<and> 100 + returndatacopy_extra_cost (Return_data sigma_ret) \<le> Gas sigma_ret)
     \<or> (executes_to ne ns sigma_ret FInvalid
         \<and> bank_inv sigma_ret
         \<and> 39000 + returndatacopy_extra_cost (Return_data sigma_ret) \<le> Gas \<sigma>2)"
    using oc unfolding call_any_ok_def call_fail_ok_def by blast
  show ?thesis
  proof (rule disjE[OF three])
    assume okh: "(executes_to ne ns sigma_ret FHalted
        \<or> executes_to ne ns sigma_ret (FReturns (Gas sigma_ret) (Return_data sigma_ret)))
       \<and> bank_inv sigma_ret \<and> 100 \<le> Gas sigma_ret"
    have disj: "executes_to ne ns sigma_ret FHalted
              \<or> executes_to ne ns sigma_ret (FReturns (Gas sigma_ret) (Return_data sigma_ret))"
      using okh by blast
    have inv_ret: "bank_inv sigma_ret"
      using okh by blast
    have gas_ret: "Gas sigma_ret \<ge> 100"
      using okh by blast
    from disj show ?thesis
    proof (elim disjE)
      assume callee: "executes_to ne ns sigma_ret FHalted"
      define sigma' where "sigma' = restore_caller_state (Saved_state fr) fr sigma_ret FHalted"
      have pc253: "Pc sigma' = 253"
        unfolding sigma'_def restore_caller_state_def Let_def call_type saved_pc pc252
        by simp
      have stk253: "Stack sigma' =
                 [1, word_rcat (memory_read 64 32 (Memory \<sigma>2)), bal, iszero_of bal * 2300,
                  and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                   255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                    (ucast (Caller_address env)), bal, 64, sel]"
        unfolding sigma'_def restore_caller_state_def Let_def call_type saved_stack stk252
        by simp
      have gas253: "Gas sigma' \<ge> 100"
        unfolding sigma'_def restore_caller_state_def Let_def call_type
        using order_trans[OF gas_ret le_add2] by simp
      have acc_eq: "Accounts sigma' = Accounts sigma_ret"
        unfolding sigma'_def restore_caller_state_def Let_def call_type
        by simp
      have inv253: "bank_inv sigma'"
        using inv_Accounts_indep[OF acc_eq] inv_ret by simp
      have res: "\<exists>sigF. executes_to env sigma' sigF FHalted \<and> bank_inv sigF"
        apply (rule bank_withdraw_resume)
              apply (simp add: exec_code)
             apply (simp add: pc253)
            apply (simp add: stk253)
           apply (rule gas253)
          apply (simp add: jd272)
         apply (simp add: jd64)
        apply (simp add: inv253)
       apply (simp add: bank_addr)
       done
      have res_gen: "\<exists>sigF fin. executes_to env sigma' sigF fin \<and> bank_inv sigF"
        using res by blast
      show ?thesis
        apply (rule exec_call_inv_gen[OF step_call callee])
        apply (simp only: saved_env sigma'_def[symmetric])
        using res_gen apply assumption
        done
    next
      assume callee: "executes_to ne ns sigma_ret (FReturns (Gas sigma_ret) (Return_data sigma_ret))"
      define sigma' where "sigma' = restore_caller_state (Saved_state fr) fr sigma_ret
                              (FReturns (Gas sigma_ret) (Return_data sigma_ret))"
      have pc253: "Pc sigma' = 253"
        unfolding sigma'_def restore_caller_state_def Let_def call_type saved_pc pc252
        by simp
      have stk253: "Stack sigma' =
                 [1, word_rcat (memory_read 64 32 (Memory \<sigma>2)), bal, iszero_of bal * 2300,
                  and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                   255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                    (ucast (Caller_address env)), bal, 64, sel]"
        unfolding sigma'_def restore_caller_state_def Let_def call_type saved_stack stk252
        by simp
      have gas253: "Gas sigma' \<ge> 100"
        unfolding sigma'_def restore_caller_state_def Let_def call_type
        using order_trans[OF gas_ret le_add2] by simp
      have acc_eq: "Accounts sigma' = Accounts sigma_ret"
        unfolding sigma'_def restore_caller_state_def Let_def call_type
        by simp
      have inv253: "bank_inv sigma'"
        using inv_Accounts_indep[OF acc_eq] inv_ret by simp
      have res: "\<exists>sigF. executes_to env sigma' sigF FHalted \<and> bank_inv sigF"
        apply (rule bank_withdraw_resume)
              apply (simp add: exec_code)
             apply (simp add: pc253)
            apply (simp add: stk253)
           apply (rule gas253)
          apply (simp add: jd272)
         apply (simp add: jd64)
        apply (simp add: inv253)
       apply (simp add: bank_addr)
       done
      have res_gen: "\<exists>sigF fin. executes_to env sigma' sigF fin \<and> bank_inv sigF"
        using res by blast
      show ?thesis
        apply (rule exec_call_inv_gen[OF step_call callee])
        apply (simp only: saved_env sigma'_def[symmetric])
        using res_gen apply assumption
        done
    qed
  next
    assume rest:
      "(executes_to ne ns sigma_ret (FReverts (Gas sigma_ret) (Return_data sigma_ret))
         \<and> bank_inv sigma_ret
         \<and> 100 + returndatacopy_extra_cost (Return_data sigma_ret) \<le> Gas sigma_ret)
       \<or> (executes_to ne ns sigma_ret FInvalid
         \<and> bank_inv sigma_ret
         \<and> 39000 + returndatacopy_extra_cost (Return_data sigma_ret) \<le> Gas \<sigma>2)"
    show ?thesis
    proof (rule disjE[OF rest])
      assume rv: "executes_to ne ns sigma_ret (FReverts (Gas sigma_ret) (Return_data sigma_ret))
          \<and> bank_inv sigma_ret
          \<and> 100 + returndatacopy_extra_cost (Return_data sigma_ret) \<le> Gas sigma_ret"
      have callee: "executes_to ne ns sigma_ret (FReverts (Gas sigma_ret) (Return_data sigma_ret))"
        using rv by blast
      have hlen: "length (Return_data sigma_ret) < 2 ^ LENGTH(256)"
        using executes_to_return_data_bound[OF callee rdata_ns] .
      have gas_ret: "Gas sigma_ret \<ge> 100 + returndatacopy_extra_cost (Return_data sigma_ret)"
        using rv by blast
      define sigma' where "sigma' = restore_caller_state (Saved_state fr) fr sigma_ret
                                      (FReverts (Gas sigma_ret) (Return_data sigma_ret))"
      have pc253: "Pc sigma' = 253"
        unfolding sigma'_def restore_caller_state_def Let_def call_type saved_pc pc252
        by simp
      have stk253: "Stack sigma' =
                 [0, word_rcat (memory_read 64 32 (Memory \<sigma>2)), bal, iszero_of bal * 2300,
                  and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                   255,255,255,255,255,255,255,255,255,255] :: 8 word list))
                    (ucast (Caller_address env)),
                  bal, 64, sel]"
        unfolding sigma'_def restore_caller_state_def Let_def call_type saved_stack stk252
        by simp
      have rdata253: "Return_data sigma' = Return_data sigma_ret"
        unfolding sigma'_def restore_caller_state_def Let_def call_type
        by simp
      have gas253: "Gas sigma' \<ge> 100 + returndatacopy_extra_cost (Return_data sigma_ret)"
        unfolding sigma'_def restore_caller_state_def Let_def call_type
        using gas_ret by simp
      have acc_eq: "Accounts sigma' = Accounts \<sigma>2"
        unfolding sigma'_def restore_caller_state_def Let_def call_type saved_accounts
        by simp
      have inv253: "bank_inv sigma'"
        using inv_Accounts_indep[OF acc_eq] inv_sigma2 by simp
      have fail_res: "\<exists>sigF fin. executes_to env sigma' sigF fin \<and> bank_inv sigF"
        apply (rule bank_withdraw_fail_resume)
                 apply (simp add: exec_code)
                apply (simp add: pc253)
               apply (simp add: stk253)
              apply (simp add: rdata253)
             using hlen apply simp
            apply (rule refl)
           apply (rule gas253)
          apply (simp add: op_available)
         apply (simp add: inv253)
        apply (simp add: bank_addr)
        done
      show ?thesis
        apply (rule exec_call_inv_gen[OF step_call callee])
        apply (simp only: saved_env sigma'_def[symmetric])
        using fail_res apply assumption
        done
    next
      assume iv: "executes_to ne ns sigma_ret FInvalid
          \<and> bank_inv sigma_ret
          \<and> 39000 + returndatacopy_extra_cost (Return_data sigma_ret) \<le> Gas \<sigma>2"
      have callee: "executes_to ne ns sigma_ret FInvalid"
        using iv by blast
      have hlen: "length (Return_data sigma_ret) < 2 ^ LENGTH(256)"
        using executes_to_return_data_bound[OF callee rdata_ns] .
      have gas_ret: "Gas \<sigma>2 \<ge> 39000 + returndatacopy_extra_cost (Return_data sigma_ret)"
        using iv by blast
      show ?thesis
        using bank_withdraw_call_invalid_resume_from_call
                [OF exec_code pc252 stk252 step_call saved_env saved_pc saved_stack saved_accounts
                    call_type saved_gas op_available inv_sigma2 callee hlen gas_ret bank_addr] .
    qed
  qed
qed

(* pc 55 after the selector and the nonpayable guard *)
theorem bank_withdraw_full_call_any:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and mem55: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and depth_ok: "Call_depth \<sigma> < 1024"
      and static_ok: "\<not> Static_call env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and jd272: "272 \<in> Valid_jumpdests env"
      and jd64: "64 \<in> Valid_jumpdests env"
      and inv_sigma: "bank_inv \<sigma>"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma> (Current_address env))).
                           unat (the (fmlookup (Storage (get_account \<sigma> (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gasN: "Gas \<sigma> \<ge> 61366"
      and rdata: "length (Return_data \<sigma>) < 2 ^ LENGTH(256)"
      and outcome: "\<And>\<sigma>k ne ns fr. continues_to env \<sigma> \<sigma>k \<Longrightarrow> step env \<sigma>k = Call ne ns fr \<Longrightarrow>
                       \<exists>c. call_any_ok ne ns c 63666 (Gas \<sigma>)"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
proof -
  define m where "m = Gas \<sigma> - 61366"
  have m_eq: "61366 + m = Gas \<sigma>"
    unfolding m_def using gasN by simp
  have gasM: "Gas \<sigma> \<ge> 61366 + m" using m_eq by simp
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
      and gas252m: "Gas \<sigma>4 \<ge> 36700 + m"
    using bank_withdraw_call_setup_reaches_252_margin
            [OF exec_code pc55 stk55 mem55 op_available static_ok jd76 inv_sigma no_overflow gasM bank_addr]
    by blast
  have depth_ok4: "Call_depth \<sigma>4 < 1024"
    using depth4 depth_ok by simp
  have gasw: "Gas \<sigma>4 \<ge> 36700" using gas252m by simp
  have rdata4: "length (Return_data \<sigma>4) < 2 ^ LENGTH(256)"
    using continues_to_return_data_bound[OF cont252 rdata] .
  have outcome4: "\<And>ne ns fr. step env \<sigma>4 = Call ne ns fr \<Longrightarrow>
                     \<exists>c. call_any_ok ne ns c 39000 (Gas \<sigma>4)"
  proof -
    fix ne ns fr
    assume sc: "step env \<sigma>4 = Call ne ns fr"
    have "39000 + Gas \<sigma> \<le> 63666 + Gas \<sigma>4"
      using gas252m m_eq by linarith
    then show "\<exists>c. call_any_ok ne ns c 39000 (Gas \<sigma>4)"
      using outcome[OF cont252 sc] call_any_ok_shift by blast
  qed
  show ?thesis
    apply (rule continues_to_executes_to_inv_gen[OF cont252])
    apply (rule bank_withdraw_call_any_and_resumes
                  [OF exec_code reaches2 reaches3 static_ok op_available depth_ok4 bal_le_balance4
                      gasw inv4 rdata4 jd272 jd64 _ bank_addr])
    apply (erule outcome4)
    done
qed

(* pc 0, through the selector dispatch. *)
theorem bank_withdraw_full_call_any_from_entry:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and depth_ok: "Call_depth sig0 < 1024"
      and static_ok: "\<not> Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0x3ccfd60b"
      and cval_eq0: "Call_value env = 0"
      and jd44: "44 \<in> Valid_jumpdests env"
      and jd55: "55 \<in> Valid_jumpdests env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and jd272: "272 \<in> Valid_jumpdests env"
      and jd64: "64 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account sig0 (Current_address env))).
                           unat (the (fmlookup (Storage (get_account sig0 (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gas0w: "Gas sig0 \<ge> 61460"
      and rdata0: "length (Return_data sig0) < 2 ^ LENGTH(256)"
      and outcome: "\<And>\<sigma>k ne ns fr. continues_to env sig0 \<sigma>k \<Longrightarrow> step env \<sigma>k = Call ne ns fr \<Longrightarrow>
                       \<exists>c. call_any_ok ne ns c 63760 (Gas sig0)"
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
       using gas0w apply linarith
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
       using gas1 gas0w apply linarith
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
       using gas2 gas1 gas0w apply linarith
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

  have rdata3: "length (Return_data \<sigma>3) < 2 ^ LENGTH(256)"
    using continues_to_return_data_bound[OF prefix rdata0] .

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
  have depth_ok3: "Call_depth \<sigma>3 < 1024"
    using depth3' depth_ok by simp
  have gas3': "Gas \<sigma>3 \<ge> 61366"
    using gas3 gas2 gas1 gas0w by linarith
  have outcome3: "\<And>\<sigma>k ne ns fr. continues_to env \<sigma>3 \<sigma>k \<Longrightarrow> step env \<sigma>k = Call ne ns fr \<Longrightarrow>
                     \<exists>c. call_any_ok ne ns c 63666 (Gas \<sigma>3)"
  proof -
    fix \<sigma>k ne ns fr
    assume ct: "continues_to env \<sigma>3 \<sigma>k" and sc: "step env \<sigma>k = Call ne ns fr"
    have "63666 + Gas sig0 \<le> 63760 + Gas \<sigma>3"
      using gas3 gas2 gas1 gas0w by linarith
    then show "\<exists>c. call_any_ok ne ns c 63666 (Gas \<sigma>3)"
      using outcome[OF continues_to_trans[OF prefix ct] sc] call_any_ok_shift by blast
  qed

  have tail: "\<exists>sigF fin. executes_to env \<sigma>3 sigF fin \<and> bank_inv sigF"
    apply (rule bank_withdraw_full_call_any
                  [OF exec_code pc3 stk3 mem3 op_available depth_ok3 static_ok jd76 jd272 jd64
                      inv3 no_overflow3 gas3' rdata3 _ bank_addr])
    apply (erule outcome3)
    apply assumption
    done
  show ?thesis
    using continues_to_executes_to_inv_gen[OF prefix tail] .
qed

end
