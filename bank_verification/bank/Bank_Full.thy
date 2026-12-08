theory Bank_Full
  imports Bank_Withdraw_Success Bank_Withdraw_Call_Fails
          Bank_Withdraw_Static_Invalid Bank_Fallback_Revert Bank_Short_Calldata_Revert
          Bank_Withdraw_Nonpayable_Revert Bank_Deposit_Success Bank_Withdraw_Any
          "Bank_Base.EVM_Reverts_Return_Data_Bounded"
begin

(*
  Top level correctness theorem for bank_code.
*)

theorem bank_code_correct:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []"
      and mem0: "Memory_size sig0 = 0"
      and rdata0: "Return_data sig0 = []"
      and gas0: "Gas sig0 \<ge> 61460"
      and op_available: "SHANGHAI \<le> Schedule env"
      and inv0: "bank_inv sig0"
      and jd: "Valid_jumpdests env = bank_code_jumpdests"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account sig0 (Current_address env))).
                           unat (the (fmlookup (Storage (get_account sig0 (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and bank_balance_includes_call_value: "unat (sum_storage (Storage (get_account sig0 (Current_address env))))
                       + unat (Call_value env)
                     \<le> unat (Balance (get_account sig0 (Current_address env)))"
      and callee_outcome:
        "\<And>\<sigma>2 ne ns fr. continues_to env sig0 \<sigma>2 \<Longrightarrow> step env \<sigma>2 = Call ne ns fr \<Longrightarrow>
           \<exists>c. callee_ends_well ne ns c (Gas sig0)"
      and bank_addr: "Current_address env = bank_address"
  shows "terminates_safely env sig0"
proof -
  have jd_all: "{40, 44, 55, 76, 272, 64} \<subseteq> Valid_jumpdests env"
    unfolding jd bank_code_jumpdests_def by eval
  then have jd40: "40 \<in> Valid_jumpdests env" and jd44: "44 \<in> Valid_jumpdests env"
       and jd55: "55 \<in> Valid_jumpdests env" and jd76: "76 \<in> Valid_jumpdests env"
       and jd272: "272 \<in> Valid_jumpdests env" and jd64: "64 \<in> Valid_jumpdests env"
    by auto

  (* jumpdests needed by paths 6-7 (deposit() overflow revert / success). *)
  have jd_deposit_all: "{66, 276, 468, 478, 489, 414, 423, 513, 348, 74} \<subseteq> Valid_jumpdests env"
    unfolding jd bank_code_jumpdests_def by eval
  then have jd66: "66 \<in> Valid_jumpdests env" and jd276: "276 \<in> Valid_jumpdests env"
       and jd468: "468 \<in> Valid_jumpdests env" and jd478: "478 \<in> Valid_jumpdests env"
       and jd489: "489 \<in> Valid_jumpdests env" and jd414: "414 \<in> Valid_jumpdests env"
       and jd423: "423 \<in> Valid_jumpdests env" and jd513: "513 \<in> Valid_jumpdests env"
       and jd348: "348 \<in> Valid_jumpdests env" and jd74: "74 \<in> Valid_jumpdests env"
    by auto
  have callee_any_ok:
    "\<And>\<sigma>2 ne ns fr. continues_to env sig0 \<sigma>2 \<Longrightarrow> step env \<sigma>2 = Call ne ns fr \<Longrightarrow>
       \<exists>c. call_any_ok ne ns c 63760 (Gas sig0)"
  proof -
    fix \<sigma>2 ne ns fr
    assume h1: "continues_to env sig0 \<sigma>2" and h2: "step env \<sigma>2 = Call ne ns fr"
    obtain c where "callee_ends_well ne ns c (Gas sig0)"
      using callee_outcome[OF h1 h2] by blast
    then show "\<exists>c. call_any_ok ne ns c 63760 (Gas sig0)"
      unfolding call_any_ok_def call_fail_ok_def by blast
  qed
  have gas0_394: "Gas sig0 \<ge> 61394"
    using gas0 by linarith
  show ?thesis
  apply (cases "(of_nat (length (Call_data env)) :: evm_word) < 4")

  (* path 1: calldata < 4, revert before reading a selector *)
   subgoal
     apply (rule continues_to_executes_to_inv_gen)
      apply (rule bank_prologue_short_calldata)
            apply (simp add: exec_code)
           apply (simp add: pc0)
          apply (simp add: stk0)
         apply (simp add: mem0)
        using gas0 apply simp
       apply assumption
      apply (simp add: jd40)
     apply (rule exists_reverts_to_exists_fin)
     apply (rule bank_fallback_revert_empty)
         apply (simp add: exec_code)
        apply simp
       apply simp
      using gas0 apply simp
      apply (simp add: op_available)
     using inv0 apply (simp add: inv_def)
     apply (simp_all add: bank_addr)
     done
  apply (cases "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                   (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0x3ccfd60b")
   subgoal
     apply (cases "Call_value env \<noteq> 0")
      (* path 4: Call_value \<noteq> 0, nonpayable guard reverts *)
      subgoal
        apply (rule continues_to_executes_to_inv_gen)
         apply (rule continues_to_trans)
          apply (rule bank_prologue)
                 apply (simp add: exec_code)
                apply (simp add: pc0)
               apply (simp add: stk0)
              apply (simp add: mem0)
             using gas0 apply simp
            apply assumption
         apply (rule continues_to_trans)
          apply (rule bank_selector1_matched)
                 apply (simp add: exec_code)
                apply simp
               apply simp
              using gas0 apply simp
             apply (simp add: op_available)
            apply assumption
           apply (simp add: jd44)
         apply (rule bank_withdraw_nonpayable_guard)
              apply (simp add: exec_code)
             apply simp
            apply simp
           using gas0 apply simp
          apply assumption
        apply (rule exists_reverts_to_exists_fin)
        apply (rule bank_withdraw_nonpayable_revert)
            apply (simp add: exec_code)
           apply simp
          apply simp
         using gas0 apply simp
         apply (simp add: op_available)
        using inv0 apply (simp add: inv_def)
        apply (simp_all add: bank_addr)
        done
     apply (cases "Static_call env")
      (* Static_call env: withdraw()'s SSTORE , FInvalid *)
      subgoal
        apply (rule bank_withdraw_static_invalid_from_entry)
                    apply (simp add: exec_code)
                   apply (simp add: pc0)
                  apply (simp add: stk0)
                 apply (simp add: mem0)
                apply (simp add: op_available)
               apply assumption
              apply assumption
             apply assumption
            apply simp
           apply (simp add: jd44)
          apply (simp add: jd55)
         apply (simp add: jd76)
        apply (simp add: inv0)
       apply (simp add: gas0_394)
       apply (simp_all add: bank_addr)
       done
     apply (cases "Call_depth sig0 < 1024")
      (* paths 2-3: CALL dispatches; the callee succeeds, reverts or hits FInvalid *)
      subgoal
        apply (rule bank_withdraw_full_call_any_from_entry)
                            apply (simp add: exec_code)
                           apply (simp add: pc0)
                          apply (simp add: stk0)
                         apply (simp add: mem0)
                        apply (simp add: op_available)
                       apply assumption
                      apply assumption
                     apply assumption
                    apply assumption
                   apply simp
                  apply (simp add: jd44)
                 apply (simp add: jd55)
                apply (simp add: jd76)
               apply (simp add: jd272)
              apply (simp add: jd64)
             apply (simp add: inv0)
            using no_overflow apply simp
           using gas0 apply simp
          using rdata0 apply simp
         apply (erule callee_any_ok)
         apply assumption
        apply (simp_all add: bank_addr)
        done
      (* Call_depth \<ge> 1024: CALL fails immediately *)
      subgoal
        apply (rule bank_withdraw_full_call_fails_from_entry)
                    apply (simp add: exec_code)
                   apply (simp add: pc0)
                  apply (simp add: stk0)
                 apply (simp add: mem0)
                apply (simp add: op_available)
               apply simp
              apply assumption
             apply assumption
            apply assumption
           apply simp
          apply (simp add: jd44)
         apply (simp add: jd55)
        apply (simp add: jd76)
       apply (simp add: inv0)
      using no_overflow apply simp
     using gas0 apply simp
     apply (simp_all add: bank_addr)
     done
    done
  apply (cases "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                   (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0xd0e30db0")
    subgoal
      apply (cases "get_storage_slot sig0 (Current_address env)
                      (keccak (memory_read 0 64
                        (memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory sig0)))))
                    > get_storage_slot sig0 (Current_address env)
                      (keccak (memory_read 0 64
                        (memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory sig0)))))
                      + Call_value env")
      (* path 6: overflow, checked-add's sum overflows, reverts*)
      subgoal
        apply (rule exists_reverts_rd_to_exists_fin)
        apply (rule bank_deposit_overflow_revert)
                           apply (simp add: exec_code)
                          apply (simp add: pc0)
                         apply (simp add: stk0)
                        apply (simp add: mem0)
                       apply (simp add: op_available)
                      apply assumption
                     apply assumption
                    apply (simp add: jd66)
                   apply (simp add: jd276)
                  apply (simp add: jd468)
                 apply (simp add: jd478)
                apply (simp add: jd489)
               apply (simp add: jd414)
              apply (simp add: jd423)
             apply (simp add: inv0)
            apply (rule refl)
           apply (rule refl)
          apply (rule refl)
         apply (subst (1 2) keccak_key_mem_indep[where M' = "Memory sig0"])
         apply (subst (1 2) get_storage_slot_Accounts_indep[where \<sigma> = sig0])
          apply simp
         apply assumption
        using gas0 apply simp
        apply (simp_all add: bank_addr)
        done
      (* path 7: success, no overflow. Static_call env case split first: when true
         SSTORE errors, when false SSTORE runs *)
      subgoal
        apply (cases "Static_call env")
        subgoal
          apply (rule bank_deposit_success_static_invalid)
                             apply (simp add: exec_code)
                            apply (simp add: pc0)
                           apply (simp add: stk0)
                          apply (simp add: mem0)
                         apply (simp add: op_available)
                        apply assumption
                       apply assumption
                      apply assumption
                     apply (simp add: jd66)
                    apply (simp add: jd276)
                   apply (simp add: jd468)
                  apply (simp add: jd478)
                 apply (simp add: jd489)
                apply (simp add: jd414)
               apply (simp add: jd513)
              apply (simp add: jd348)
             apply (simp add: inv0)
            apply (rule refl)
           apply (rule refl)
          apply (rule refl)
         apply (subst (1 2) keccak_key_mem_indep[where M' = "Memory sig0"])
         apply (subst (1 2) get_storage_slot_Accounts_indep[where \<sigma> = sig0])
          apply simp
         apply assumption
        using gas0 apply simp
        apply (simp_all add: bank_addr)
        done
       apply (rule bank_deposit_success)
                          apply (simp add: exec_code)
                         apply (simp add: pc0)
                        apply (simp add: stk0)
                       apply (simp add: mem0)
                      apply (simp add: op_available)
                     apply assumption
                    apply assumption
                   apply assumption
                  apply (simp add: jd66)
                 apply (simp add: jd276)
                apply (simp add: jd468)
               apply (simp add: jd478)
              apply (simp add: jd489)
             apply (simp add: jd414)
            apply (simp add: jd513)
           apply (simp add: jd348)
          apply (simp add: jd74)
         apply (simp add: inv0)
        apply (rule refl)
       apply (rule refl)
      apply (rule refl)
     apply (subst (1 2) keccak_key_mem_indep[where M' = "Memory sig0"])
     apply (subst (1 2) get_storage_slot_Accounts_indep[where \<sigma> = sig0])
      apply simp
     apply assumption
    using no_overflow apply simp
   using bank_balance_includes_call_value apply simp
  using gas0 apply simp
      apply (simp_all add: bank_addr)
      done
  done
  (* path 5: selector matches neither function, empty revert *)
  apply (rule continues_to_executes_to_inv_gen)
   apply (rule continues_to_trans)
    apply (rule bank_prologue)
           apply (simp add: exec_code)
          apply (simp add: pc0)
         apply (simp add: stk0)
        apply (simp add: mem0)
       using gas0 apply simp
      apply assumption
   apply (rule continues_to_trans)
    apply (rule bank_selector1)
           apply (simp add: exec_code)
          apply simp
         apply simp
        using gas0 apply simp
       apply (simp add: op_available)
      apply assumption
    apply (rule bank_selector2)
           apply (simp add: exec_code)
          apply simp
         apply simp
        using gas0 apply simp
        apply simp
  apply (rule exists_reverts_to_exists_fin)
  apply (rule bank_fallback_revert)
      apply (simp add: exec_code)
     apply simp
    apply simp
   using gas0 apply simp
   apply (simp add: op_available)
  using inv0 apply (simp add: inv_def)
  apply (simp_all add: bank_addr)
  done
qed

end
