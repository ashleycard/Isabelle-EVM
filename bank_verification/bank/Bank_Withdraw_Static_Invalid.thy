theory Bank_Withdraw_Static_Invalid
  imports "Bank_Withdraw_Transfer"
begin


theorem bank_withdraw_static_invalid:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and mem55: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sigma: "bank_inv \<sigma>"
      and gasN: "Gas \<sigma> \<ge> 61300"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma> sigF fin \<and> bank_inv sigF"
proof -
  have jump1: "continues_to env \<sigma> (\<sigma>\<lparr>Stack := [64, sel], Gas := Gas \<sigma> - 17, Pc := 76\<rparr>)"
    apply (rule bank_withdraw_jump)
        apply (simp add: exec_code) apply (simp add: pc55) apply (simp add: stk55)
       using gasN apply simp
      apply (simp add: jd76)
    done
  define \<sigma>1 where "\<sigma>1 = \<sigma>\<lparr>Stack := [64, sel], Gas := Gas \<sigma> - 17, Pc := 76\<rparr>"
  have pc1: "Pc \<sigma>1 = 76" and stk1: "Stack \<sigma>1 = [64, sel]" and mem1: "Memory_size \<sigma>1 = 96"
       and gas1: "Gas \<sigma>1 \<ge> 2251" and gas1_eq: "Gas \<sigma>1 = Gas \<sigma> - 17"
    unfolding \<sigma>1_def using mem55 gasN by simp_all
  have acc1: "Accounts \<sigma>1 = Accounts \<sigma>"
    unfolding \<sigma>1_def by simp

  define \<sigma>1a where "\<sigma>1a = \<sigma>1\<lparr>
              Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>1)),
              Memory_size := 96, Stack := [0, 64, 0, 64, sel], Gas := Gas \<sigma>1 - 51, Pc := 137\<rparr>"
  have mask_step: "continues_to env \<sigma>1 \<sigma>1a"
    unfolding \<sigma>1a_def
    by (rule bank_withdraw_sload_mask[OF exec_code pc1 stk1 mem1 op_available gas1])
  have pc1a: "Pc \<sigma>1a = 137" and stk1a: "Stack \<sigma>1a = [0, 64, 0, 64, sel]"
       and mem1a: "Memory_size \<sigma>1a = 96" and gas1a: "Gas \<sigma>1a \<ge> 2200"
    unfolding \<sigma>1a_def using gas1 by simp_all
  have acc1a: "Accounts \<sigma>1a = Accounts \<sigma>1"
    unfolding \<sigma>1a_def by simp
  define key where "key = keccak (memory_read 0 64 (Memory \<sigma>1a))"
  define \<sigma>2 where "\<sigma>2 = \<sigma>1a\<lparr>Accessed_storage_keys :=
                finsert (Current_address env, key) (Accessed_storage_keys \<sigma>1a),
              Stack := [get_storage_slot \<sigma>1a (Current_address env) key, 64, sel],
              Memory_size := 96,
              Gas := Gas \<sigma>1a - (47 + (if is_storage_warm \<sigma>1a (Current_address env) key
                                     then G_warmaccess else G_coldsload)),
              Pc := 141\<rparr>"
  have read_step: "continues_to env \<sigma>1a \<sigma>2"
    unfolding \<sigma>2_def key_def
    by (rule bank_withdraw_sload_read[OF exec_code pc1a stk1a mem1a gas1a])
  have sload1: "continues_to env \<sigma>1 \<sigma>2"
    using continues_to_trans[OF mask_step read_step] .
  have sload2: "Pc \<sigma>2 = 141" and sload4: "Memory_size \<sigma>2 = 96"
    unfolding \<sigma>2_def by simp_all
  have slot_eq: "get_storage_slot \<sigma>1a (Current_address env) key
               = get_storage_slot \<sigma>1 (Current_address env) key"
    using get_storage_slot_Accounts_indep[OF acc1a] .
  have sload3: "Stack \<sigma>2 = [get_storage_slot \<sigma>1 (Current_address env) key, 64, sel]"
    unfolding \<sigma>2_def using slot_eq by simp
  have sload5: "Accounts \<sigma>2 = Accounts \<sigma>1 \<and> Gas \<sigma>2 \<ge> Gas \<sigma>1 - 2198"
    unfolding \<sigma>2_def using gas1a order_trans[OF sload_cost_le]
    by (auto simp add: \<sigma>1a_def gas_cost_defs)
  have acc2: "Accounts \<sigma>2 = Accounts \<sigma>"
    using sload5 acc1 by simp
  have gas2: "Gas \<sigma>2 \<ge> 22300"
    using sload5 gas1_eq gasN by linarith
  have sstore_ex: "\<exists>\<sigma>3. continues_to env \<sigma>2 \<sigma>3 \<and> step env \<sigma>3 = Done \<sigma>3 FInvalid \<and>
                   Accounts \<sigma>3 = Accounts \<sigma>2"
    using bank_withdraw_sstore_static_invalid
            [OF exec_code sload2 sload3 sload4 op_available static gas2]
    by blast
  obtain \<sigma>3 where sstore1: "continues_to env \<sigma>2 \<sigma>3" and invalid3: "step env \<sigma>3 = Done \<sigma>3 FInvalid"
      and accounts_eq3: "Accounts \<sigma>3 = Accounts \<sigma>2"
    using sstore_ex by blast
  have acc3: "Accounts \<sigma>3 = Accounts \<sigma>"
    using accounts_eq3 acc2 by simp
  have inv3: "bank_inv \<sigma>3"
    using inv_Accounts_indep[OF acc3] inv_sigma by simp

  show ?thesis
    apply (rule exI, rule exI, rule conjI)
     apply (rule continues_to_executes_to
             [OF continues_to_trans[OF jump1[folded \<sigma>1_def] continues_to_trans[OF sload1 sstore1]]
                 exec_done[OF invalid3]])
    using inv3 apply assumption
    done
qed

theorem bank_withdraw_static_invalid_strong:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and mem55: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sigma: "bank_inv \<sigma>"
      and gasN: "Gas \<sigma> \<ge> 61300"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF. executes_to env \<sigma> sigF FInvalid \<and> bank_inv sigF"
proof -
  have jump1: "continues_to env \<sigma> (\<sigma>\<lparr>Stack := [64, sel], Gas := Gas \<sigma> - 17, Pc := 76\<rparr>)"
    apply (rule bank_withdraw_jump)
        apply (simp add: exec_code) apply (simp add: pc55) apply (simp add: stk55)
       using gasN apply simp
      apply (simp add: jd76)
    done
  define \<sigma>1 where "\<sigma>1 = \<sigma>\<lparr>Stack := [64, sel], Gas := Gas \<sigma> - 17, Pc := 76\<rparr>"
  have pc1: "Pc \<sigma>1 = 76" and stk1: "Stack \<sigma>1 = [64, sel]" and mem1: "Memory_size \<sigma>1 = 96"
       and gas1: "Gas \<sigma>1 \<ge> 2251" and gas1_eq: "Gas \<sigma>1 = Gas \<sigma> - 17"
    unfolding \<sigma>1_def using mem55 gasN by simp_all
  have acc1: "Accounts \<sigma>1 = Accounts \<sigma>"
    unfolding \<sigma>1_def by simp

  define \<sigma>1a where "\<sigma>1a = \<sigma>1\<lparr>
              Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>1)),
              Memory_size := 96, Stack := [0, 64, 0, 64, sel], Gas := Gas \<sigma>1 - 51, Pc := 137\<rparr>"
  have mask_step: "continues_to env \<sigma>1 \<sigma>1a"
    unfolding \<sigma>1a_def
    by (rule bank_withdraw_sload_mask[OF exec_code pc1 stk1 mem1 op_available gas1])
  have pc1a: "Pc \<sigma>1a = 137" and stk1a: "Stack \<sigma>1a = [0, 64, 0, 64, sel]"
       and mem1a: "Memory_size \<sigma>1a = 96" and gas1a: "Gas \<sigma>1a \<ge> 2200"
    unfolding \<sigma>1a_def using gas1 by simp_all
  have acc1a: "Accounts \<sigma>1a = Accounts \<sigma>1"
    unfolding \<sigma>1a_def by simp
  define key where "key = keccak (memory_read 0 64 (Memory \<sigma>1a))"
  define \<sigma>2 where "\<sigma>2 = \<sigma>1a\<lparr>Accessed_storage_keys :=
                finsert (Current_address env, key) (Accessed_storage_keys \<sigma>1a),
              Stack := [get_storage_slot \<sigma>1a (Current_address env) key, 64, sel],
              Memory_size := 96,
              Gas := Gas \<sigma>1a - (47 + (if is_storage_warm \<sigma>1a (Current_address env) key
                                     then G_warmaccess else G_coldsload)),
              Pc := 141\<rparr>"
  have read_step: "continues_to env \<sigma>1a \<sigma>2"
    unfolding \<sigma>2_def key_def
    by (rule bank_withdraw_sload_read[OF exec_code pc1a stk1a mem1a gas1a])
  have sload1: "continues_to env \<sigma>1 \<sigma>2"
    using continues_to_trans[OF mask_step read_step] .
  have sload2: "Pc \<sigma>2 = 141" and sload4: "Memory_size \<sigma>2 = 96"
    unfolding \<sigma>2_def by simp_all
  have slot_eq: "get_storage_slot \<sigma>1a (Current_address env) key
               = get_storage_slot \<sigma>1 (Current_address env) key"
    using get_storage_slot_Accounts_indep[OF acc1a] .
  have sload3: "Stack \<sigma>2 = [get_storage_slot \<sigma>1 (Current_address env) key, 64, sel]"
    unfolding \<sigma>2_def using slot_eq by simp
  have sload5: "Accounts \<sigma>2 = Accounts \<sigma>1 \<and> Gas \<sigma>2 \<ge> Gas \<sigma>1 - 2198"
    unfolding \<sigma>2_def using gas1a order_trans[OF sload_cost_le]
    by (auto simp add: \<sigma>1a_def gas_cost_defs)
  have acc2: "Accounts \<sigma>2 = Accounts \<sigma>"
    using sload5 acc1 by simp
  have gas2: "Gas \<sigma>2 \<ge> 22300"
    using sload5 gas1_eq gasN by linarith
  have sstore_ex: "\<exists>\<sigma>3. continues_to env \<sigma>2 \<sigma>3 \<and> step env \<sigma>3 = Done \<sigma>3 FInvalid \<and>
                   Accounts \<sigma>3 = Accounts \<sigma>2"
    using bank_withdraw_sstore_static_invalid
            [OF exec_code sload2 sload3 sload4 op_available static gas2]
    by blast
  obtain \<sigma>3 where sstore1: "continues_to env \<sigma>2 \<sigma>3" and invalid3: "step env \<sigma>3 = Done \<sigma>3 FInvalid"
      and accounts_eq3: "Accounts \<sigma>3 = Accounts \<sigma>2"
    using sstore_ex by blast
  have acc3: "Accounts \<sigma>3 = Accounts \<sigma>"
    using accounts_eq3 acc2 by simp
  have inv3: "bank_inv \<sigma>3"
    using inv_Accounts_indep[OF acc3] inv_sigma by simp

  show ?thesis
    apply (rule exI, rule conjI)
     apply (rule continues_to_executes_to
             [OF continues_to_trans[OF jump1[folded \<sigma>1_def] continues_to_trans[OF sload1 sstore1]]
                 exec_done[OF invalid3]])
    using inv3 apply assumption
    done
qed

theorem bank_withdraw_static_invalid_from_entry:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0x3ccfd60b"
      and cval_eq0: "Call_value env = 0"
      and jd44: "44 \<in> Valid_jumpdests env"
      and jd55: "55 \<in> Valid_jumpdests env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and gas0: "Gas sig0 \<ge> 61394"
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
  have acc1: "Accounts \<sigma>1 = Accounts sig0"
    unfolding \<sigma>1_def by simp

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
    unfolding \<sigma>3_def using mem2 by simp_all

  have prefix: "continues_to env sig0 \<sigma>3"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 step3]] .
  have acc3': "Accounts \<sigma>3 = Accounts sig0"
    using acc3 acc2 acc1 by simp
  have inv3: "bank_inv \<sigma>3"
    using inv_Accounts_indep[OF acc3'] inv_sig0 by simp
  have gas3': "Gas \<sigma>3 \<ge> 61300"
    using gas3 gas2 gas1 gas0 by linarith

  have tail: "\<exists>sigF fin. executes_to env \<sigma>3 sigF fin \<and> bank_inv sigF"
    using bank_withdraw_static_invalid
            [OF exec_code pc3 stk3 mem3 op_available static jd76 inv3 gas3' bank_addr] .

  show ?thesis
    using continues_to_executes_to_inv_gen[OF prefix tail] .
qed

theorem bank_withdraw_static_invalid_from_entry_strong:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static: "Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0x3ccfd60b"
      and cval_eq0: "Call_value env = 0"
      and jd44: "44 \<in> Valid_jumpdests env"
      and jd55: "55 \<in> Valid_jumpdests env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sig0: "bank_inv sig0"
      and gas0: "Gas sig0 \<ge> 61394"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF. executes_to env sig0 sigF FInvalid \<and> bank_inv sigF"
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
  have acc1: "Accounts \<sigma>1 = Accounts sig0"
    unfolding \<sigma>1_def by simp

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
    unfolding \<sigma>3_def using mem2 by simp_all

  have prefix: "continues_to env sig0 \<sigma>3"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 step3]] .
  have acc3': "Accounts \<sigma>3 = Accounts sig0"
    using acc3 acc2 acc1 by simp
  have inv3: "bank_inv \<sigma>3"
    using inv_Accounts_indep[OF acc3'] inv_sig0 by simp
  have gas3': "Gas \<sigma>3 \<ge> 61300"
    using gas3 gas2 gas1 gas0 by linarith

  have tail: "\<exists>sigF. executes_to env \<sigma>3 sigF FInvalid \<and> bank_inv sigF"
    using bank_withdraw_static_invalid_strong
            [OF exec_code pc3 stk3 mem3 op_available static jd76 inv3 gas3' bank_addr] .

  show ?thesis
    using continues_to_executes_to_invalid_inv[OF prefix tail] .
qed

end
