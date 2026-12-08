theory Bank_Withdraw_Call_Invalid
  imports Bank_Withdraw_Transfer "Bank_Base.EVM_Reverts_Return_Data_Bounded"
begin

declare Return_data_set_balance[simp del] Return_data_set_account[simp del]
        Return_data_mark_address_warm[simp del] Return_data_set_nonce[simp del]
        Return_data_init_call_state[simp del] Return_data_mark_storage_warm[simp del]


lemma bank_withdraw_call_setup_reaches_252_margin:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word and m :: gas
  assumes exec_code: "Executing_code env = bank_code"
      and pc55: "Pc \<sigma> = 55" and stk55: "Stack \<sigma> = [0, sel]"
      and mem55: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and static_ok: "\<not> Static_call env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and inv_sigma: "bank_inv \<sigma>"
      and no_overflow: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma> (Current_address env))).
                           unat (the (fmlookup (Storage (get_account \<sigma> (Current_address env))) slot)))
                         < 2 ^ LENGTH(256)"
      and gasN: "Gas \<sigma> \<ge> 61366 + m"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>\<sigma>4 bal. continues_to env \<sigma> \<sigma>4 \<and> Pc \<sigma>4 = 252 \<and>
           Stack \<sigma>4 =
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
              bal, 64, sel] \<and>
           Memory_size \<sigma>4 = 96 \<and>
           Call_depth \<sigma>4 = Call_depth \<sigma> \<and>
           bal \<le> Balance (get_account \<sigma>4 (Current_address env)) \<and>
           bank_inv \<sigma>4 \<and>
           Gas \<sigma>4 \<ge> 36700 + m \<and>
           bal = get_storage_slot \<sigma> (Current_address env)
                   (keccak (memory_read 0 64
                     (memory_write 32 (word_rsplit (0 :: evm_word))
                       (memory_write 0
                         (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                          255,255,255,255,255,255,255,255,255,255]
                                                         :: 8 word list))
                                       (ucast (Caller_address env))) :: evm_word))
                         (Memory \<sigma>)))))"
proof -
  have gas55: "Gas \<sigma> \<ge> 17" using gasN by simp
  obtain \<sigma>1 where jump1: "continues_to env \<sigma> \<sigma>1" and pc1: "Pc \<sigma>1 = 76" and stk1: "Stack \<sigma>1 = [64, sel]"
      and mem1: "Memory_size \<sigma>1 = 96" and gas1: "Gas \<sigma>1 \<ge> 2251" and gas1_eq: "Gas \<sigma>1 = Gas \<sigma> - 17"
      and depth1: "Call_depth \<sigma>1 = Call_depth \<sigma>" and acc1: "Accounts \<sigma>1 = Accounts \<sigma>"
      and mem1_eq: "Memory \<sigma>1 = Memory \<sigma>"
    using bank_withdraw_jump[OF exec_code pc55 stk55 gas55 jd76] mem55 gasN by auto

  obtain \<sigma>1a where mask_step: "continues_to env \<sigma>1 \<sigma>1a" and pc1a: "Pc \<sigma>1a = 137"
      and stk1a: "Stack \<sigma>1a = [0, 64, 0, 64, sel]" and mem1a: "Memory_size \<sigma>1a = 96"
      and gas1a_eq: "Gas \<sigma>1a = Gas \<sigma>1 - 51" and acc1a: "Accounts \<sigma>1a = Accounts \<sigma>1"
      and depth1a: "Call_depth \<sigma>1a = Call_depth \<sigma>1"
      and mem1a_eq: "Memory \<sigma>1a = memory_write 32 (word_rsplit (0 :: evm_word))
                        (memory_write 0
                          (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                           255,255,255,255,255,255,255,255,255,255]
                                                          :: 8 word list))
                                        (ucast (Caller_address env))) :: evm_word))
                          (Memory \<sigma>1))"
    using bank_withdraw_sload_mask[OF exec_code pc1 stk1 mem1 op_available gas1] by auto
  have gas1a: "Gas \<sigma>1a \<ge> 2200" using gas1a_eq gas1 by simp

  have read_ex: "\<exists>\<sigma>2 key. continues_to env \<sigma>1a \<sigma>2 \<and> Pc \<sigma>2 = 141 \<and> Memory_size \<sigma>2 = 96 \<and>
                  Stack \<sigma>2 = [get_storage_slot \<sigma>1a (Current_address env) key, 64, sel] \<and>
                  Accounts \<sigma>2 = Accounts \<sigma>1a \<and> Call_depth \<sigma>2 = Call_depth \<sigma>1a \<and>
                  Gas \<sigma>2 \<ge> Gas \<sigma>1a - 2147 \<and>
                  key = keccak (memory_read 0 64 (Memory \<sigma>1a))"
    apply (rule exI, rule exI, rule conjI)
     apply (rule bank_withdraw_sload_read[OF exec_code pc1a stk1a mem1a gas1a])
    using order_trans[OF sload_cost_le]
    apply (auto simp add: gas_cost_defs)
    done
  obtain \<sigma>2 key where read_step: "continues_to env \<sigma>1a \<sigma>2" and sload2: "Pc \<sigma>2 = 141"
      and sload4: "Memory_size \<sigma>2 = 96"
      and sload3pre: "Stack \<sigma>2 = [get_storage_slot \<sigma>1a (Current_address env) key, 64, sel]"
      and acc2pre: "Accounts \<sigma>2 = Accounts \<sigma>1a" and depth2pre: "Call_depth \<sigma>2 = Call_depth \<sigma>1a"
      and gas2pre: "Gas \<sigma>2 \<ge> Gas \<sigma>1a - 2147"
      and key_eq: "key = keccak (memory_read 0 64 (Memory \<sigma>1a))"
    using read_ex by blast


  have key_eq_generic: "key = keccak (memory_read 0 64
         (memory_write 32 (word_rsplit (0 :: evm_word))
           (memory_write 0
             (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                              255,255,255,255,255,255,255,255,255,255]
                                             :: 8 word list))
                           (ucast (Caller_address env))) :: evm_word))
             (Memory \<sigma>))))"
    unfolding key_eq mem1a_eq mem1_eq ..

  have sload1: "continues_to env \<sigma>1 \<sigma>2" using continues_to_trans[OF mask_step read_step] .
  have slot_eq: "get_storage_slot \<sigma>1a (Current_address env) key = get_storage_slot \<sigma>1 (Current_address env) key"
    using get_storage_slot_Accounts_indep[OF acc1a] .
  have sload3: "Stack \<sigma>2 = [get_storage_slot \<sigma>1 (Current_address env) key, 64, sel]"
    using sload3pre slot_eq by simp
  have sload5: "Accounts \<sigma>2 = Accounts \<sigma>1 \<and> Call_depth \<sigma>2 = Call_depth \<sigma>1 \<and> Gas \<sigma>2 \<ge> Gas \<sigma>1 - 2198"
    using acc2pre depth2pre gas2pre acc1a gas1a_eq depth1a by simp
  have slot_eq1: "get_storage_slot \<sigma>1 (Current_address env) key = get_storage_slot \<sigma> (Current_address env) key"
    using get_storage_slot_Accounts_indep[OF acc1] .
  have acc2: "Accounts \<sigma>2 = Accounts \<sigma>" using sload5 acc1 by simp
  have depth2: "Call_depth \<sigma>2 = Call_depth \<sigma>" using sload5 depth1 by simp
  have gas2: "Gas \<sigma>2 \<ge> 22300 + m" using sload5 gas1_eq gasN by linarith
  have gas2weak: "Gas \<sigma>2 \<ge> 22300" using gas2 by simp

  obtain \<sigma>3 where sstore1: "continues_to env \<sigma>2 \<sigma>3" and sstore2: "Pc \<sigma>3 = 206"
      and sstore3: "Stack \<sigma>3 = Stack \<sigma>2" and sstore4: "Memory_size \<sigma>3 = 96"
      and sstore5: "Call_depth \<sigma>3 = Call_depth \<sigma>2"
      and sstore6: "Balance (get_account \<sigma>3 (Current_address env)) = Balance (get_account \<sigma>2 (Current_address env))"
      and sstore_key: "\<exists>key. Accounts \<sigma>3 = Accounts (set_storage_slot \<sigma>2 (Current_address env) key 0)"
      and sstore7: "Gas \<sigma>3 \<ge> Gas \<sigma>2 - 22200"
    using bank_withdraw_sstore[OF exec_code sload2 sload3 sload4 op_available static_ok gas2weak] sload3
    by auto
  have stk3: "Stack \<sigma>3 = [get_storage_slot \<sigma> (Current_address env) key, 64, sel]"
    using sstore3 sload3 slot_eq1 by simp

  have bal2: "Balance (get_account \<sigma>2 (Current_address env)) = Balance (get_account \<sigma> (Current_address env))"
    using get_account_Accounts_indep[OF acc2] by simp
  have bal3: "get_storage_slot \<sigma> (Current_address env) key \<le> Balance (get_account \<sigma>3 (Current_address env))"
  proof -
    have inv_here: "inv \<sigma> (Current_address env)"
      using inv_sigma by (simp add: bank_addr)
    have "get_storage_slot \<sigma> (Current_address env) key \<le> Balance (get_account \<sigma> (Current_address env))"
      using inv_storage_slot_le_balance[OF inv_here no_overflow] .
    then show ?thesis
      using sstore6 bal2 by simp
  qed
  have gas3: "Gas \<sigma>3 \<ge> 36766 + m"
    using sstore7 sload5 gas1_eq gasN by linarith
  have gas3weak: "Gas \<sigma>3 \<ge> 36700"
    using gas3 by simp

  have inv_sigma2: "bank_inv \<sigma>2"
    using inv_Accounts_indep[OF acc2] inv_sigma by simp
  have no_overflow2: "(\<Sum>slot \<in> fmdom' (Storage (get_account \<sigma>2 (Current_address env))).
                         unat (the (fmlookup (Storage (get_account \<sigma>2 (Current_address env))) slot)))
                       < 2 ^ LENGTH(256)"
    using get_account_Accounts_indep[OF acc2] no_overflow by simp
  obtain key3 where key3_eq: "Accounts \<sigma>3 = Accounts (set_storage_slot \<sigma>2 (Current_address env) key3 0)"
    using sstore_key by blast
  have inv3: "bank_inv \<sigma>3"
    using key3_eq inv_Accounts_indep[of \<sigma>3 "set_storage_slot \<sigma>2 (Current_address env) key3 0"]
          set_storage_slot_zero_preserves_inv[OF inv_sigma2 no_overflow2]
    by simp

  define bal where "bal = get_storage_slot \<sigma> (Current_address env) key"
  have stk3': "Stack \<sigma>3 = [bal, 64, sel]"
    unfolding bal_def using stk3 by simp
  obtain \<sigma>4 where reaches1: "continues_to env \<sigma>3 \<sigma>4" and reaches2: "Pc \<sigma>4 = 252"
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
      and reaches4: "Memory_size \<sigma>4 = 96" and reaches_mem: "Memory \<sigma>4 = Memory \<sigma>3"
      and reaches5: "Accounts \<sigma>4 = Accounts \<sigma>3"
      and reaches6: "Call_depth \<sigma>4 = Call_depth \<sigma>3" and reaches7: "Gas \<sigma>4 \<ge> Gas \<sigma>3 - 66"
    using bank_withdraw_call_prep_reaches_252
            [OF exec_code sstore2 stk3' sstore4 op_available gas3weak]
    by auto
  have bal_le_balance4: "bal \<le> Balance (get_account \<sigma>4 (Current_address env))"
    using get_account_Accounts_indep[OF reaches5] bal3 unfolding bal_def by simp
  have gas252: "Gas \<sigma>4 \<ge> 36700 + m"
    using reaches7 gas3 by simp

  have inv4: "bank_inv \<sigma>4"
    using inv_Accounts_indep[OF reaches5] inv3 by simp
  have depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>"
    using reaches6 sstore5 depth2 by simp
  have bal_eq_final: "bal = get_storage_slot \<sigma> (Current_address env)
                              (keccak (memory_read 0 64
                                (memory_write 32 (word_rsplit (0 :: evm_word))
                                  (memory_write 0
                                    (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                                     255,255,255,255,255,255,255,255,255,255]
                                                                    :: 8 word list))
                                                  (ucast (Caller_address env))) :: evm_word))
                                    (Memory \<sigma>)))))"
    unfolding bal_def using key_eq_generic by simp

  show ?thesis
    apply (rule exI, rule exI, rule conjI)
     apply (rule continues_to_trans[OF jump1
                   continues_to_trans[OF sload1 continues_to_trans[OF sstore1 reaches1]]])
    using reaches2 reaches3 reaches4 depth4 bal_le_balance4 inv4 gas252 bal_eq_final
    by simp
qed

lemma compute_call_gas_snd_ge:
  "rem \<le> snd (compute_call_gas req rem v hs) + req"
  unfolding compute_call_gas_def Let_def min_def
  by (split if_splits) (auto split: if_splits)

lemma unat_iszero_of_2300_le: "unat (iszero_of b * 2300 :: evm_word) \<le> 2300"
  by (cases "b = 0") (simp_all add: iszero_of_def)

lemma saved_gas_bound:
  fixes g cost req :: nat
  assumes "cost \<le> 36600" and "req \<le> 2300"
  shows "g \<le> snd (compute_call_gas req (g - cost) v hs) + 38900"
  using compute_call_gas_snd_ge[of "g - cost" req v hs] assms by linarith

lemma call_dispatch_saved_gas:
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
      and depth_ok: "Call_depth \<sigma>2 < 1024"
      and bal_le_balance: "bal \<le> Balance (get_account \<sigma>2 (Current_address env))"
      and gas252: "Gas \<sigma>2 \<ge> 36700"
  shows "\<exists>ne ns fr.
      step env \<sigma>2 = Call ne ns fr \<and>
      Saved_env fr = env \<and>
      Pc (Saved_state fr) = Pc \<sigma>2 \<and>
      Stack (Saved_state fr) = Stack \<sigma>2 \<and>
      Accounts (Saved_state fr) = Accounts \<sigma>2 \<and>
      Return_offset fr = unat (word_rcat (memory_read 64 32 (Memory \<sigma>2)) :: evm_word) \<and>
      Return_size fr = 0 \<and>
      Call_type fr = CallOp \<and>
      Gas \<sigma>2 \<le> Gas (Saved_state fr) + 38900"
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
      subgoal using bal_le_balance by simp
  apply (rule refl)
    apply (rule prod.collapse)
   apply (rule refl)
  apply (rule refl)
  apply (rule refl)
  apply (simp add: create_call_frame_def
               split del: if_split
               del: address_access_cost.simps
                    is_empty_account.simps memory_expansion_cost.simps
                    required_memory_size.simps)
      using saved_gas_bound[OF call_cost_le_req0 unat_iszero_of_2300_le]
      apply (metis get_account.simps)
  done


lemma bank_withdraw_call_invalid_resume_from_call:
  fixes env :: evm_env and \<sigma>2 :: exec_state and sel bal :: evm_word
    and ne :: evm_env and ns sigma_ret :: exec_state and fr :: call_frame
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
      and step_call: "step env \<sigma>2 = Call ne ns fr"
      and saved_env: "Saved_env fr = env"
      and saved_pc: "Pc (Saved_state fr) = Pc \<sigma>2"
      and saved_stack: "Stack (Saved_state fr) = Stack \<sigma>2"
      and saved_accounts: "Accounts (Saved_state fr) = Accounts \<sigma>2"
      and call_type: "Call_type fr = CallOp"
      and saved_gas: "Gas \<sigma>2 \<le> Gas (Saved_state fr) + 38900"
      and op_available: "SHANGHAI \<le> Schedule env"
      and inv_sigma2: "bank_inv \<sigma>2"
      and callee: "executes_to ne ns sigma_ret FInvalid"
      and hlen: "length (Return_data sigma_ret) < 2 ^ LENGTH(256)"
      and gas_ret: "Gas \<sigma>2 \<ge> 39000 + returndatacopy_extra_cost (Return_data sigma_ret)"
      and bank_addr: "Current_address env = bank_address"
  shows "\<exists>sigF fin. executes_to env \<sigma>2 sigF fin \<and> bank_inv sigF"
proof -
  define sigma' where "sigma' = restore_caller_state (Saved_state fr) fr sigma_ret FInvalid"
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
  have gas_eq: "Gas sigma' = Gas (Saved_state fr)"
    unfolding sigma'_def restore_caller_state_def Let_def call_type
    by simp
  have gas253: "Gas sigma' \<ge> 100 + returndatacopy_extra_cost (Return_data sigma_ret)"
    unfolding gas_eq using saved_gas gas_ret by linarith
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
qed

(* The callee of the withdraw() CALL fails: it reverts, or hits FInvalid *)
definition call_fail_ok ::
  "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "call_fail_ok ne ns c K G \<equiv>
     (executes_to ne ns c (FReverts (Gas c) (Return_data c))
        \<and> bank_inv c
        \<and> 100 + returndatacopy_extra_cost (Return_data c) \<le> Gas c)
   \<or> (executes_to ne ns c FInvalid
        \<and> bank_inv c
        \<and> K + returndatacopy_extra_cost (Return_data c) \<le> G)"

lemma call_fail_ok_shift:
  assumes "call_fail_ok ne ns c K G" and "K' + G \<le> K + G'"
  shows "call_fail_ok ne ns c K' G'"
  using assms unfolding call_fail_ok_def by auto

end
