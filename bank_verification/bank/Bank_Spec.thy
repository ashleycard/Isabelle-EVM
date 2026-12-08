theory Bank_Spec
  imports Bank_Full
begin



abbreviation sigma1_' :: "exec_state \<Rightarrow> exec_state" where
  "sigma1_' sig0 \<equiv> sig0\<lparr>
     Memory :=
       fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
        (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
        (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
        (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
        (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
        (fmupd 65 0 (fmupd 64 0 (Memory sig0)))))))))))))))))))))))))))))))),
     Memory_size := 96, Stack := [], Gas := Gas sig0 - 39, Pc := 13\<rparr>"

abbreviation key_' :: "evm_env \<Rightarrow> exec_state \<Rightarrow> evm_word" where
  "key_' env sig0 \<equiv> keccak (memory_read 0 64
     (memory_write 32 (word_rsplit (0 :: evm_word))
       (memory_write 0
         (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                          255,255,255,255,255,255,255,255,255,255]
                                         :: 8 word list))
                       (ucast (Caller_address env))) :: evm_word))
         (Memory (sigma1_' sig0)))))"


(* Ether held by account addr in state s. *)
abbreviation eth_balance :: "exec_state \<Rightarrow> address \<Rightarrow> evm_word" where
  "eth_balance s addr \<equiv> Balance (get_account s addr)"

(* Frame condition for a single storage write: s' is s with exactly one
   change, storage slot "slot" of account "addr" now holding v. Every other
   storage slot, and every other part of every account (balances, code,
   other accounts), is exactly as in s. *)
abbreviation storage_slot_frame ::
  "exec_state \<Rightarrow> exec_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> 256 word \<Rightarrow> bool" where
  "storage_slot_frame s' s addr slot v \<equiv>
     Accounts s' = Accounts (set_storage_slot s addr slot v)"

lemma storage_slot_frame_get:
  assumes "storage_slot_frame s' s addr slot v"
  shows "get_storage_slot s' addr slot = v"
proof -
  have "get_storage_slot s' addr slot
        = get_storage_slot (set_storage_slot s addr slot v) addr slot"
    by (rule get_storage_slot_Accounts_indep[OF assms])
  also have "\<dots> = v"
    by (simp add: get_storage_slot.simps get_account.simps set_account.simps Let_def)
  finally show ?thesis .
qed

definition issues_correct_call :: "evm_env \<Rightarrow> exec_state \<Rightarrow> evm_word \<Rightarrow> bool" where
  "issues_correct_call env \<sigma>4 amount \<equiv>
     (\<exists>env' \<sigma>_call frame.
        step env \<sigma>4 = Call env' \<sigma>_call frame \<and>
        eth_balance \<sigma>_call (Current_address env)
          = eth_balance \<sigma>4 (Current_address env) - amount \<and>
        eth_balance \<sigma>_call (Caller_address env)
          = eth_balance \<sigma>4 (Caller_address env) + amount)"

(* Adding msg.value to the caller's old balance does not wrap around 2^256. *)
abbreviation deposit_fits :: "evm_word \<Rightarrow> evm_env \<Rightarrow> bool" where
  "deposit_fits old_bal env \<equiv> \<not> old_bal > old_bal + Call_value env"

abbreviation is_withdraw_call :: "evm_env \<Rightarrow> exec_state \<Rightarrow> bool" where
  "is_withdraw_call env s \<equiv>
     has_selector env \<and> selector_of env = withdraw_selector \<and> Call_value env = 0
     \<and> \<not> Static_call env \<and> Call_depth s < 1024"

abbreviation is_deposit_call :: "evm_env \<Rightarrow> evm_word \<Rightarrow> bool" where
  "is_deposit_call env old_bal \<equiv>
     has_selector env \<and> selector_of env = deposit_selector
     \<and> deposit_fits old_bal env \<and> \<not> Static_call env"

(* withdraw(): code proceeds to a state that
   issues the correct CALL (issues_correct_call), and at that point the
   caller's recorded balance has already been set to zero, with nothing else
   in any account changed. *)
abbreviation withdraw_outcome :: "evm_env \<Rightarrow> exec_state \<Rightarrow> evm_word \<Rightarrow> bool" where
  "withdraw_outcome env s old_bal \<equiv>
     \<exists>s4. continues_to env s s4 \<and> issues_correct_call env s4 old_bal
          \<and> caller_balance env s4 = 0
          \<and> storage_slot_frame s4 s (Current_address env)
              (balance_slot (Caller_address env)) 0"

(* deposit(): the code halts normally, bank_inv holds,
    and the caller's recorded balance is now
   old_bal + msg.value, with nothing else in any account changed. *)
abbreviation deposit_outcome :: "evm_env \<Rightarrow> exec_state \<Rightarrow> evm_word \<Rightarrow> bool" where
  "deposit_outcome env s old_bal \<equiv>
     \<exists>s'. executes_to env s s' FHalted \<and> bank_inv s'
          \<and> caller_balance env s' = old_bal + Call_value env
          \<and> storage_slot_frame s' s (Current_address env)
              (balance_slot (Caller_address env)) (old_bal + Call_value env)"

(* Any call that is neither of the two above (unknown selector, or a bad
   deposit/withdraw): the code ends in an error (invalid instruction or revert),
   and bank_inv holds. *)
abbreviation error_outcome :: "evm_env \<Rightarrow> exec_state \<Rightarrow> bool" where
  "error_outcome env s \<equiv>
     \<exists>s' fin. executes_to env s s' fin \<and> execution_fails fin \<and> bank_inv s'"

definition bank_spec :: "evm_env \<Rightarrow> exec_state \<Rightarrow> evm_word \<Rightarrow> bool" where
  "bank_spec env sig0 old_bal =
     (if is_withdraw_call env sig0 then withdraw_outcome env sig0 old_bal
      else if is_deposit_call env old_bal then deposit_outcome env sig0 old_bal
      else error_outcome env sig0)"

lemma bank_deposit_stop_correct:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc74: "Pc \<sigma> = 74"
      and gas74: "Gas \<sigma> \<ge> 1"
      and inv_sigma: "bank_inv \<sigma>"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF. executes_to env \<sigma> sigF FHalted \<and> bank_inv sigF \<and> Accounts sigF = Accounts \<sigma>"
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
    using full inv1 acc1 by blast
qed

(* deposit() actually deposits: bank_deposit_success *)
theorem bank_deposit_success_correct:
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
      and sigma1_def: "\<sigma>1 = sigma1_' sig0"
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
  shows "\<exists>sigF. executes_to env sig0 sigF FHalted \<and> bank_inv sigF \<and>
           get_storage_slot sigF (Current_address env) (balance_slot (Caller_address env))
             = bal + Call_value env \<and>
           storage_slot_frame sigF sig0 (Current_address env)
             (balance_slot (Caller_address env)) (bal + Call_value env)"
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
    unfolding bal5_def bal_def key_def mem_chain4
    by (rule get_storage_slot_Accounts_indep[OF acc_chain4])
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
    using acc_chain9 by simp
  have no_overflow9: "(\<Sum>i \<in> fmdom' (Storage (get_account \<sigma>9 (Current_address env))).
                         unat (the (fmlookup (Storage (get_account \<sigma>9 (Current_address env))) i)))
                       < 2 ^ LENGTH(256)"
    unfolding get_acc_chain9 using no_overflow .
  have bank_balance_includes_call_value9: "unat (sum_storage (Storage (get_account \<sigma>9 (Current_address env))))
                     + unat (Call_value env)
                   \<le> unat (Balance (get_account \<sigma>9 (Current_address env)))"
    unfolding get_acc_chain9 using bank_balance_includes_call_value .
  have bal9_eq: "get_storage_slot \<sigma>9 (Current_address env) key = bal"
    unfolding bal_def by (rule get_storage_slot_Accounts_indep[OF acc_chain9])
  have not_overflow9: "\<not> get_storage_slot \<sigma>9 (Current_address env) key
                          > get_storage_slot \<sigma>9 (Current_address env) key + Call_value env"
    unfolding bal9_eq using not_overflow .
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
    by (rule arg_cong[where f = keccak, OF keccak_key_mem_indep])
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

  have key_eq_slot: "key = balance_slot (Caller_address env)"
    unfolding key_def balance_slot_def
    apply (rule arg_cong[where f = keccak])
    apply (rule memory_read_0_64_write_indep)
     apply (simp add: length_word_rsplit_evm_word_to_bytes)
    apply (simp add: length_word_rsplit_evm_word_to_bytes)
    done
  have slot10: "get_storage_slot \<sigma>10 (Current_address env) key = bal + Call_value env"
    apply (rule trans)
     apply (rule get_storage_slot_Accounts_indep[OF acc10'])
    apply (simp add: Let_def)
    done

  obtain sigF where done1: "executes_to env \<sigma>10 sigF FHalted" and inv_sigF: "bank_inv sigF"
      and acc_sigF: "Accounts sigF = Accounts \<sigma>10"
    using bank_deposit_stop_correct[OF exec_code pc10 g10_1 inv10 bank_addr]
    by blast
  have slot_sigF_key: "get_storage_slot sigF (Current_address env) key = bal + Call_value env"
    apply (rule trans)
     apply (rule get_storage_slot_Accounts_indep[OF acc_sigF])
    apply (rule slot10)
    done
  have slot_sigF: "get_storage_slot sigF (Current_address env) (balance_slot (Caller_address env))
                     = bal + Call_value env"
    unfolding key_eq_slot[symmetric] using slot_sigF_key .
  have run: "executes_to env sig0 sigF FHalted"
    using continues_to_executes_to[OF full_chain done1] .
  have frame_sigF: "Accounts sigF = Accounts (set_storage_slot sig0 (Current_address env)
                       (balance_slot (Caller_address env)) (bal + Call_value env))"
    unfolding key_eq_slot[symmetric]
    apply (subst acc_sigF)
    apply (subst acc10')
    apply (rule set_storage_slot_Accounts_indep[OF acc_sig0_9])
    done
  show ?thesis using run inv_sigF slot_sigF frame_sigF by blast
qed

(* withdraw() actually withdraws*)

theorem bank_withdraw_call_value_correct:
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
      and depth_ok: "Call_depth \<sigma>2 < 1024"
      and static_ok: "\<not> Static_call env"
      and bal_le_balance: "bal \<le> Balance (get_account \<sigma>2 (Current_address env))"
      and gas252: "Gas \<sigma>2 \<ge> 36634"
      and caller_neq: "Caller_address env \<noteq> Current_address env"
  shows "\<exists>env' \<sigma>_call frame. step env \<sigma>2 = Call env' \<sigma>_call frame \<and>
           Balance (get_account \<sigma>_call (Current_address env))
             = Balance (get_account \<sigma>2 (Current_address env)) - bal \<and>
           Balance (get_account \<sigma>_call (Caller_address env))
             = Balance (get_account \<sigma>2 (Caller_address env)) + bal"
  apply (rule exI, rule exI, rule exI, rule conjI)
   apply (rule call_step)
            apply (simp add: exec_code)
           apply (simp add: pc252)
          apply (simp add: pc252)
         apply (simp add: stk252)
        apply (simp add: static_ok)
       apply (rule refl)
      apply (rule order_trans[OF call_cost_le])
      using gas252 apply simp
     apply (rule refl)
    apply (rule refl)
   apply (simp add: depth_ok)
  apply (rule bal_le_balance)
   apply (rule refl)
     apply (rule prod.collapse)
    apply (rule refl)
   apply (rule refl)
  apply (rule refl)
  apply (rule conjI)
       apply (simp add: init_call_state_def caller_mask_ucast_id caller_neq caller_mask_ucast_id_num)
  apply (simp add: init_call_state_def caller_mask_ucast_id caller_neq caller_mask_ucast_id_num)
  done


theorem bank_withdraw_call_value_correct_from_entry:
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
      and inv_sig0: "bank_inv sig0"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account sig0 (Current_address env))).
                           unat (the (fmlookup (Storage (get_account sig0 (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gas0: "Gas sig0 \<ge> 61460"
      and caller_neq: "Caller_address env \<noteq> Current_address env"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>\<sigma>4 bal env' \<sigma>_call frame.
           continues_to env sig0 \<sigma>4 \<and>
           step env \<sigma>4 = Call env' \<sigma>_call frame \<and>
           Balance (get_account \<sigma>_call (Current_address env))
             = Balance (get_account \<sigma>4 (Current_address env)) - bal \<and>
           Balance (get_account \<sigma>_call (Caller_address env))
             = Balance (get_account \<sigma>4 (Caller_address env)) + bal \<and>
           bal = get_storage_slot sig0 (Current_address env) (balance_slot (Caller_address env)) \<and>
           storage_slot_frame \<sigma>4 sig0 (Current_address env)
             (balance_slot (Caller_address env)) 0"
proof -
  define sel where "sel = (word_rcat (take 32 (Call_data env) @
                     take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word))) :: evm_word) >> 224"
  have sel_eq1': "sel = 0x3ccfd60b"
    unfolding sel_def using sel_eq1 by simp

  define \<sigma>1 where "\<sigma>1 = sigma1_' sig0"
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
  have gas3': "Gas \<sigma>3 \<ge> 61366"
    using gas3 gas2 gas1 gas0 by linarith

  obtain \<sigma>4 bal where cont252: "continues_to env \<sigma>3 \<sigma>4" and pc4: "Pc \<sigma>4 = 252"
      and stk4: "Stack \<sigma>4 =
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
      and mem4: "Memory_size \<sigma>4 = 96" and depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>3"
      and bal_le_balance4: "bal \<le> Balance (get_account \<sigma>4 (Current_address env))"
      and inv4: "bank_inv \<sigma>4" and gas4: "Gas \<sigma>4 \<ge> 36700"
      and bal_eq3: "bal = get_storage_slot \<sigma>3 (Current_address env)
                             (keccak (memory_read 0 64
                               (memory_write 32 (word_rsplit (0 :: evm_word))
                                 (memory_write 0
                                   (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                                    255,255,255,255,255,255,255,255,255,255]
                                                                   :: 8 word list))
                                                 (ucast (Caller_address env))) :: evm_word))
                                   (Memory \<sigma>3)))))"
      and acc4_eq: "Accounts \<sigma>4 = Accounts (set_storage_slot \<sigma>3 (Current_address env)
                                            (balance_slot (Caller_address env)) 0)"
    using bank_withdraw_call_setup_reaches_252
            [OF exec_code pc3 stk3 mem3 op_available static_ok jd76 inv3 no_overflow3 gas3' bank_addr]
    by blast

  have bal_key_eq: "keccak (memory_read 0 64
         (memory_write 32 (word_rsplit (0 :: evm_word))
           (memory_write 0
             (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                              255,255,255,255,255,255,255,255,255,255]
                                             :: 8 word list))
                           (ucast (Caller_address env))) :: evm_word))
             (Memory \<sigma>3)))) = balance_slot (Caller_address env)"
    unfolding balance_slot_def
    apply (rule arg_cong[where f = keccak])
    apply (rule memory_read_0_64_write_indep)
     apply (simp add: length_word_rsplit_evm_word_to_bytes)
    apply (simp add: length_word_rsplit_evm_word_to_bytes)
    done
  have bal_eq_sig0: "bal = get_storage_slot sig0 (Current_address env) (balance_slot (Caller_address env))"
    unfolding bal_eq3 bal_key_eq
    by (rule get_storage_slot_Accounts_indep[OF acc3'])

  have full_prefix: "continues_to env sig0 \<sigma>4"
    using continues_to_trans[OF prefix cont252] .
  have depth_ok4: "Call_depth \<sigma>4 < 1024"
    using depth4 depth3' depth_ok by simp
  have gas4': "Gas \<sigma>4 \<ge> 36634"
    using gas4 by linarith

  obtain env' \<sigma>_call frame where call_eq: "step env \<sigma>4 = Call env' \<sigma>_call frame"
      and bal_out: "Balance (get_account \<sigma>_call (Current_address env))
                      = Balance (get_account \<sigma>4 (Current_address env)) - bal"
      and bal_in: "Balance (get_account \<sigma>_call (Caller_address env))
                     = Balance (get_account \<sigma>4 (Caller_address env)) + bal"
    using bank_withdraw_call_value_correct
            [OF exec_code pc4 stk4 depth_ok4 static_ok bal_le_balance4 gas4' caller_neq]
    by blast

  have acc4_zeroed: "Accounts \<sigma>4 = Accounts (set_storage_slot sig0 (Current_address env)
                                              (balance_slot (Caller_address env)) 0)"
    apply (subst acc4_eq)
    apply (rule set_storage_slot_Accounts_indep[OF acc3'])
    done

  show ?thesis
    using full_prefix call_eq bal_out bal_in bal_eq_sig0 acc4_zeroed by blast
qed

(* Path 5 wrong selector reverts *)
theorem bank_fallback_revert_from_entry:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_ne1: "selector_of env \<noteq> withdraw_selector"
      and sel_ne2: "selector_of env \<noteq> deposit_selector"
      and inv0: "bank_inv sig0"
      and gas0: "Gas sig0 \<ge> 100"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF g. executes_to env sig0 sigF (FReverts g []) \<and> bank_inv sigF"
proof -
  have g0_39: "Gas sig0 \<ge> 39" using gas0 by linarith
  obtain \<sigma>1 where step1: "continues_to env sig0 \<sigma>1" and pc1: "Pc \<sigma>1 = 13" and stk1: "Stack \<sigma>1 = []"
      and gas1: "Gas \<sigma>1 = Gas sig0 - 39" and acc1: "Accounts \<sigma>1 = Accounts sig0"
    using bank_prologue[OF exec_code pc0 stk0 mem0 g0_39 cds_ok] by auto
  have gas1': "Gas \<sigma>1 \<ge> 61" using gas1 gas0 by linarith
  have gas1_33: "Gas \<sigma>1 \<ge> 33" using gas1' by linarith
  obtain \<sigma>2 where step2: "continues_to env \<sigma>1 \<sigma>2" and pc2: "Pc \<sigma>2 = 29"
      and stk2: "Stack \<sigma>2 = [selector_of env]" and gas2: "Gas \<sigma>2 = Gas \<sigma>1 - 33"
      and acc2: "Accounts \<sigma>2 = Accounts \<sigma>1"
    using bank_selector1[OF exec_code pc1 stk1 gas1_33 op_available sel_ne1] by auto
  have gas2': "Gas \<sigma>2 \<ge> 28" using gas2 gas1' by linarith
  have gas2_22: "Gas \<sigma>2 \<ge> 22" using gas2' by linarith
  obtain \<sigma>3 where step3: "continues_to env \<sigma>2 \<sigma>3" and pc3: "Pc \<sigma>3 = 40"
      and stk3: "Stack \<sigma>3 = [selector_of env]" and gas3: "Gas \<sigma>3 = Gas \<sigma>2 - 22"
      and acc3: "Accounts \<sigma>3 = Accounts \<sigma>2"
    using bank_selector2[OF exec_code pc2 stk2 gas2_22 sel_ne2] by auto
  have gas3': "Gas \<sigma>3 \<ge> 6" using gas3 gas2' by linarith
  have full_chain: "continues_to env sig0 \<sigma>3"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 step3]] .
  have acc3': "Accounts \<sigma>3 = Accounts sig0" using acc3 acc2 acc1 by simp
  have inv3: "bank_inv \<sigma>3" using inv_Accounts_indep[OF acc3'] inv0 by simp
  obtain sigF g where fallback: "executes_to env \<sigma>3 sigF (FReverts g [])" and inv_sigF: "bank_inv sigF"
    using bank_fallback_revert[OF exec_code pc3 stk3 gas3' op_available inv3 bank_addr] by blast
  have "executes_to env sig0 sigF (FReverts g [])"
    using continues_to_executes_to[OF full_chain fallback] .
  with inv_sigF show ?thesis by blast
qed

lemma bank_jumpdests_needed:
  assumes jd: "Valid_jumpdests env = bank_code_jumpdests"
  shows "{44, 55, 66, 74, 76, 276, 348, 414, 423, 468, 478, 489, 513} \<subseteq> Valid_jumpdests env"
  unfolding jd bank_code_jumpdests_def by eval

(*

  run the bank's code from a new entry state. Then
    (1) it terminates, and the bank still covers every recorded balance
        (terminates_safely), and
    (2) the outcome is the one required by bank_spec above (withdraw: zero the
        caller's balance, then issue the right CALL; deposit: halt with the
        balance credited and nothing else changed; anything else: fail).

  Assumptions:
    - the code being run is bank_code, entered fresh: pc 0, empty stack, no
      memory, no return data, has enough gas, Shanghai schedule or later;
    - the bank starts out holding at least as much ether as it owes (inv0);
      its recorded balances do not overflow when added up (no_overflow); and
      the bank's balance already includes the ether attached to this call, on
      top of what it owes: recorded total + msg.value <= balance
      (bank_balance_includes_call_value);
    - the caller is not the bank itself, and the running contract is the bank (obviously...);
    - callee_outcome: whatever the withdraw() CALL dispatches ends well
      (callee_ends_well: it succeeds, reverts or fails, and the bank still
      covers every recorded balance afterwards).
*)
theorem bank_code_functionally_correct:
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
      and caller_neq: "Caller_address env \<noteq> Current_address env"
      and bank_addr: "Current_address env = bank_address"
  shows "terminates_safely env sig0 \<and> bank_spec env sig0 (caller_balance env sig0)"
proof (intro conjI)
  show "terminates_safely env sig0"
    by (rule bank_code_correct
          [OF exec_code pc0 stk0 mem0 rdata0 gas0 op_available inv0 jd no_overflow bank_balance_includes_call_value
              callee_outcome bank_addr])
next
  have jd_needed: "{44, 55, 66, 74, 76, 276, 348, 414, 423, 468, 478, 489, 513} \<subseteq> Valid_jumpdests env"
    using bank_jumpdests_needed[OF jd] .
  then have jd44: "44 \<in> Valid_jumpdests env" and jd55: "55 \<in> Valid_jumpdests env"
       and jd76: "76 \<in> Valid_jumpdests env"
       and jd66: "66 \<in> Valid_jumpdests env" and jd276: "276 \<in> Valid_jumpdests env"
       and jd468: "468 \<in> Valid_jumpdests env" and jd478: "478 \<in> Valid_jumpdests env"
       and jd489: "489 \<in> Valid_jumpdests env" and jd414: "414 \<in> Valid_jumpdests env"
       and jd423: "423 \<in> Valid_jumpdests env"
       and jd513: "513 \<in> Valid_jumpdests env" and jd348: "348 \<in> Valid_jumpdests env"
       and jd74: "74 \<in> Valid_jumpdests env"
    by auto
  have gas0_24691: "Gas sig0 \<ge> 24691" using gas0 by linarith
  have gas0_100: "Gas sig0 \<ge> 100" using gas0 by linarith
  have gas0_99: "Gas sig0 \<ge> 99" using gas0 by linarith
  have gas0_2501: "Gas sig0 \<ge> 2501" using gas0 by linarith
  have gas0_61394: "Gas sig0 \<ge> 61394" using gas0 by linarith
  have key_'_eq: "key_' env sig0 = balance_slot (Caller_address env)"
    unfolding balance_slot_def
    apply (rule arg_cong[where f = keccak])
    apply (rule memory_read_0_64_write_indep)
     apply (simp add: length_word_rsplit_evm_word_to_bytes)
    apply (simp add: length_word_rsplit_evm_word_to_bytes)
    done
  have acc_sig0_dep1: "Accounts (sigma1_' sig0) = Accounts sig0"
    by simp
  have no_overflow1: "(\<Sum>i \<in> fmdom' (Storage (get_account (sigma1_' sig0) (Current_address env))).
             unat (the (fmlookup (Storage (get_account (sigma1_' sig0) (Current_address env))) i)))
        < 2 ^ LENGTH(256)"
    using no_overflow get_account_Accounts_indep[OF acc_sig0_dep1] by simp
  have bank_balance_includes_call_value1: "unat (sum_storage (Storage (get_account (sigma1_' sig0) (Current_address env))))
        + unat (Call_value env)
      \<le> unat (Balance (get_account (sigma1_' sig0) (Current_address env)))"
    using bank_balance_includes_call_value get_account_Accounts_indep[OF acc_sig0_dep1] by simp
  have bal_eq: "get_storage_slot sig0 (Current_address env) (balance_slot (Caller_address env))
      = get_storage_slot (sigma1_' sig0) (Current_address env) (key_' env sig0)"
  proof -
    have step1: "get_storage_slot sig0 (Current_address env) (balance_slot (Caller_address env))
        = get_storage_slot (sigma1_' sig0)
            (Current_address env) (balance_slot (Caller_address env))"
      by (rule get_storage_slot_Accounts_indep[OF acc_sig0_dep1, symmetric])
    also have "... = get_storage_slot (sigma1_' sig0)
            (Current_address env) (key_' env sig0)"
      unfolding key_'_eq by (rule refl)
    finally show ?thesis .
  qed
  have sel_case: "has_selector env \<longrightarrow> bank_spec env sig0 (caller_balance env sig0)"
  proof (rule impI)
    assume cds_ok: "has_selector env"
    show "bank_spec env sig0 (caller_balance env sig0)"
    proof (cases "is_withdraw_call env sig0")
      case True
      then have sel_w: "selector_of env = withdraw_selector" and val0: "Call_value env = 0"
           and static_ok: "\<not> Static_call env" and depth_ok: "Call_depth sig0 < 1024"
        by auto
      obtain \<sigma>4 bal' env' \<sigma>_call frame where wtrace: "continues_to env sig0 \<sigma>4"
          and call_eq: "step env \<sigma>4 = Call env' \<sigma>_call frame"
          and bal_out: "Balance (get_account \<sigma>_call (Current_address env))
                          = Balance (get_account \<sigma>4 (Current_address env)) - bal'"
          and bal_in: "Balance (get_account \<sigma>_call (Caller_address env))
                         = Balance (get_account \<sigma>4 (Caller_address env)) + bal'"
          and bal_pin: "bal' = get_storage_slot sig0 (Current_address env) (balance_slot (Caller_address env))"
          and frame4: "storage_slot_frame \<sigma>4 sig0 (Current_address env)
                         (balance_slot (Caller_address env)) 0"
        using bank_withdraw_call_value_correct_from_entry
                [OF exec_code pc0 stk0 mem0 op_available depth_ok static_ok cds_ok sel_w val0
                    jd44 jd55 jd76 inv0 no_overflow gas0 caller_neq bank_addr]
        by blast
      have zero4: "caller_balance env \<sigma>4 = 0"
        using storage_slot_frame_get[OF frame4] by simp
      show ?thesis
        unfolding bank_spec_def issues_correct_call_def
        using True wtrace call_eq bal_out bal_in bal_pin frame4 zero4 by auto
    next
      case False
      note not_C1 = False
      show ?thesis
      proof (cases "is_deposit_call env (caller_balance env sig0)")
      case True
      then have sel_d: "selector_of env = deposit_selector"
             and not_overflow: "\<not> caller_balance env sig0 > caller_balance env sig0 + Call_value env"
             and static_ok: "\<not> Static_call env"
        by auto
      have goal_d: "\<exists>sigF'. executes_to env sig0 sigF' FHalted \<and> bank_inv sigF' \<and>
              get_storage_slot sigF' (Current_address env) (balance_slot (Caller_address env))
                = caller_balance env sig0 + Call_value env \<and>
              storage_slot_frame sigF' sig0 (Current_address env)
                (balance_slot (Caller_address env)) (caller_balance env sig0 + Call_value env)"
        apply (rule bank_deposit_success_correct)
                           apply (rule exec_code)
                          apply (rule pc0)
                         apply (rule stk0)
                        apply (rule mem0)
                       apply (rule op_available)
                      apply (rule static_ok)
                     apply (rule cds_ok)
                    apply (rule sel_d)
                   apply (rule jd66)
                  apply (rule jd276)
                 apply (rule jd468)
                apply (rule jd478)
               apply (rule jd489)
              apply (rule jd414)
             apply (rule jd513)
            apply (rule jd348)
           apply (rule jd74)
          apply (rule inv0)
         apply (rule refl)
        apply (rule refl)
       apply (rule bal_eq)
       apply (rule not_overflow)
      apply (rule no_overflow1)
     apply (rule bank_balance_includes_call_value1)
         apply (rule gas0_24691)
        apply(rule bank_addr)
    done
      then show ?thesis unfolding bank_spec_def using not_C1 True by simp
    next
      case False
      note not_C2 = False

      have target: "\<exists>sigF fin. executes_to env sig0 sigF fin \<and>
                       (fin = FInvalid \<or> (\<exists>g rd. fin = FReverts g rd)) \<and> bank_inv sigF"
      proof (cases "selector_of env = withdraw_selector")
        case True
        note sel_w = True
        show ?thesis
        proof (cases "Call_value env \<noteq> 0")
          case True
          then show ?thesis
            using explicit_runtime_withdraw_nonpayable_correct
                    [OF exec_code pc0 stk0 mem0 gas0_99 cds_ok sel_w jd44 True op_available inv0 bank_addr]
            by blast
        next
          case False
          then have val0: "Call_value env = 0" by simp
          show ?thesis
          proof (cases "Static_call env")
            case True
            then show ?thesis
              using bank_withdraw_static_invalid_from_entry_strong
                      [OF exec_code pc0 stk0 mem0 op_available True cds_ok sel_w val0
                          jd44 jd55 jd76 inv0 gas0_61394 bank_addr]
              by blast
          next
            case False
            then have depth_ge: "Call_depth sig0 \<ge> 1024"
              using not_C1 cds_ok sel_w val0 by auto
            show ?thesis
              using bank_withdraw_full_call_fails_from_entry_strong
                      [OF exec_code pc0 stk0 mem0 op_available depth_ge False cds_ok sel_w val0
                          jd44 jd55 jd76 inv0 no_overflow gas0 bank_addr]
              by blast
          qed
        qed
      next
        case False
        note sel_not_w = False
        show ?thesis
        proof (cases "selector_of env = deposit_selector")
          case True
          note sel_d = True
          show ?thesis
          proof (cases "caller_balance env sig0 > caller_balance env sig0 + Call_value env")
            case True
            note overflow = True
            have overflow_target: "\<exists>sigF g rd. executes_to env sig0 sigF (FReverts g rd) \<and> bank_inv sigF"
              apply (rule bank_deposit_overflow_revert)
                                 apply (rule exec_code)
                                apply (rule pc0)
                               apply (rule stk0)
                              apply (rule mem0)
                             apply (rule op_available)
                            apply (rule cds_ok)
                           apply (rule sel_d)
                          apply (rule jd66)
                         apply (rule jd276)
                        apply (rule jd468)
                       apply (rule jd478)
                      apply (rule jd489)
                     apply (rule jd414)
                    apply (rule jd423)
                   apply (rule inv0)
                  apply (rule refl)
                 apply (rule refl)
                apply (rule refl)
               apply (simp only: bal_eq[symmetric])
               apply (rule overflow)
               apply (rule gas0_2501)
              apply(rule bank_addr)
              done
            show ?thesis using overflow_target by blast
          next
            case False
            then have not_overflow: "\<not> caller_balance env sig0 > caller_balance env sig0 + Call_value env"
              by simp
            have static: "Static_call env" using not_C2 cds_ok sel_d not_overflow by auto
            show ?thesis
              using bank_deposit_success_static_invalid_strong
                      [OF exec_code pc0 stk0 mem0 op_available static cds_ok sel_d
                          jd66 jd276 jd468 jd478 jd489 jd414 jd513 jd348 inv0
                          refl refl bal_eq not_overflow gas0_24691 bank_addr]
              by blast
          qed
        next
          case False
          note sel_not_d = False
          show ?thesis
            using bank_fallback_revert_from_entry
                    [OF exec_code pc0 stk0 mem0 op_available cds_ok sel_not_w sel_not_d inv0 gas0_100 bank_addr]
            by blast
        qed
      qed
      show ?thesis
        unfolding bank_spec_def if_not_P[OF not_C1] if_not_P[OF not_C2]
        using target .
    qed
  qed
  qed
  show "bank_spec env sig0 (caller_balance env sig0)"
  proof (cases "has_selector env")
    case True
    then show ?thesis using sel_case by blast
  next
    case False
    have short: "(of_nat (length (Call_data env)) :: evm_word) < 4"
      using False by simp
    have jd40: "40 \<in> Valid_jumpdests env"
      unfolding jd bank_code_jumpdests_def by eval
    have gas0_45: "Gas sig0 \<ge> 45" using gas0 by linarith
    obtain sigF g where run: "executes_to env sig0 sigF (FReverts g [])"
        and inv_sigF: "bank_inv sigF"
      using explicit_runtime_short_calldata_correct
              [OF exec_code pc0 stk0 mem0 gas0_45 short jd40 op_available inv0 bank_addr]
      by blast
    have eo: "error_outcome env sig0"
      using run inv_sigF by blast
    show ?thesis
      unfolding bank_spec_def using False eo by simp
  qed
qed

end
