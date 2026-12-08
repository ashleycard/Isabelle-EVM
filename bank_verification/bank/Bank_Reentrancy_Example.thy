theory Bank_Reentrancy_Example
  imports Bank_Spec
begin



(* The malicious contract *)

consts malicious_address :: address

(*
  mnemonics:
    PUSH32 (selector)
    PUSH0                    -- memory offset 0
    MSTORE                   -- calldata word now sits at memory[0:32)

    PUSH0                    -- out_size   = 0
    PUSH0                    -- out_offset = 0
    PUSH1 4                  -- in_size    = 4   (just the selector)
    PUSH0                    -- in_offset  = 0
    PUSH0                    -- value      = 0
    PUSH20 bank_address      -- destination
    GAS                      -- forward whatever's left of our own budget
    CALL

    STOP
*)
abbreviation malicious_code_bytes :: "8 word list" where
  "malicious_code_bytes \<equiv>
     [0x7f, 0x3c, 0xcf, 0xd6, 0x0b,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0x5f,
      0x52,
      0x5f,
      0x5f,
      0x60, 4,
      0x5f,
      0x5f,
      0x73] @ drop 12 (word_rsplit (ucast bank_address :: evm_word) :: 8 word list) @
     [0x5a,
      0xf1,
      0x00]"

definition malicious_code :: code where
  "malicious_code = IArray malicious_code_bytes"

lemma malicious_code_len [simp]: "IArray.length malicious_code = 65"
  unfolding malicious_code_def by (simp add: length_word_rsplit_evm_word_to_bytes)

lemma malicious_code_list [simp]: "IArray.list_of malicious_code = malicious_code_bytes"
  unfolding malicious_code_def by simp

definition malicious_calldata_word :: evm_word where
  "malicious_calldata_word = word_rcat ([0x3c, 0xcf, 0xd6, 0x0b] @ (replicate 28 (0 :: 8 word)))"

lemma malicious_calldata_word_shifted:
  "malicious_calldata_word >> 224 = withdraw_selector"
  unfolding malicious_calldata_word_def
  by simp

lemma malicious_calldata_word_shifted_raw:
  "(word_rcat ([0x3c, 0xcf, 0xd6, 0x0b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 0, 0, 0] :: 8 word list) :: evm_word) >> 224 = withdraw_selector"
proof -
  have flat_list_eq: "([0x3c, 0xcf, 0xd6, 0x0b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                   0, 0, 0, 0, 0, 0, 0, 0] :: 8 word list)
               = [0x3c, 0xcf, 0xd6, 0x0b] @ replicate 28 (0 :: 8 word)"
    by simp
  have "(word_rcat ([0x3c, 0xcf, 0xd6, 0x0b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0] :: 8 word list) :: evm_word)
           = word_rcat ([0x3c, 0xcf, 0xd6, 0x0b] @ replicate 28 (0 :: 8 word))"
    by (simp only: flat_list_eq)
  also have "... = malicious_calldata_word" unfolding malicious_calldata_word_def ..
  finally show ?thesis using malicious_calldata_word_shifted by simp
qed

lemma malicious_calldata_word_rsplit:
  "word_rsplit malicious_calldata_word = ([0x3c, 0xcf, 0xd6, 0x0b] @ replicate 28 (0 :: 8 word))"
  unfolding malicious_calldata_word_def
  by (rule word_rsplit_rcat_size) (simp add: word_size)

lemma ucast_evm_word_address_id: "ucast (ucast (addr :: address) :: evm_word) = addr"
  apply (rule word_eqI)
  apply (auto simp add: word_size bit_simps)
  done


lemma gas_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x5a"
      and "Gas \<sigma> \<ge> G_base"
      and "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := of_nat (Gas \<sigma> - G_base) # Stack \<sigma>,
                                    Gas := Gas \<sigma> - G_base, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_base_def max_stack_height_def)


lemma memory_read_write_prefix:
  assumes "n \<le> length data"
  shows "memory_read offset n (memory_write offset data mem) = take n data"
proof (rule nth_equalityI)
  show "length (memory_read offset n (memory_write offset data mem)) = length (take n data)"
    using assms by simp
next
  fix i assume "i < length (memory_read offset n (memory_write offset data mem))"
  then have i_bound: "i < n" by simp
  then have i_bound': "i < length data" using assms by simp
  show "memory_read offset n (memory_write offset data mem) ! i = take n data ! i"
    using i_bound i_bound' by (simp add: memory_write_read_same del: memory_write.simps mem_read_byte.simps)
qed

lemma nat_div64_gas_left:
  fixes cost g :: nat
  assumes "cost \<le> 36600" and "40000 \<le> g"
  shows "2300 \<le> g - cost - (g - cost) div 64"
  using assms by linarith

lemma nat_div64_gas_left_warm:
  fixes g :: nat
  assumes "40000 \<le> g"
  shows "2300 \<le> g - (G_warmaccess + G_callvalue) - (g - (G_warmaccess + G_callvalue)) div 64"
  using nat_div64_gas_left[of "G_warmaccess + G_callvalue" g] assms
  by (simp add: gas_cost_defs)

lemma nat_div64_gas_left_cold:
  fixes g :: nat
  assumes "40000 \<le> g"
  shows "2300 \<le> g - (G_coldaccountaccess + G_callvalue) - (g - (G_coldaccountaccess + G_callvalue)) div 64"
  using nat_div64_gas_left[of "G_coldaccountaccess + G_callvalue" g] assms
  by (simp add: gas_cost_defs)

lemma nat_div64_gas_left_warm0:
  fixes g :: nat
  assumes "40000 \<le> g"
  shows "2300 \<le> g - G_warmaccess - (g - G_warmaccess) div 64"
  using nat_div64_gas_left[of "G_warmaccess" g] assms
  by (simp add: gas_cost_defs)

lemma compute_call_gas_fst:
  "fst (compute_call_gas req rem v hs) = min req (rem - rem div 64) + (if hs \<and> v \<noteq> 0 then 2300 else 0)"
  by (simp add: compute_call_gas_def Let_def)

lemma nat_div64_gas_left_cold0:
  fixes g :: nat
  assumes "40000 \<le> g"
  shows "2300 \<le> g - G_coldaccountaccess - (g - G_coldaccountaccess) div 64"
  using nat_div64_gas_left[of "G_coldaccountaccess" g] assms
  by (simp add: gas_cost_defs)

theorem bank_calls_malicious_contract:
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
      and gas252: "Gas \<sigma>2 \<ge> 40000"
      and caller_neq: "Caller_address env \<noteq> Current_address env"
      and caller_eq: "Caller_address env = malicious_address"
      and bank_addr: "Current_address env = bank_address"
      and malicious_code_eq: "Code (get_account \<sigma>2 malicious_address) = Some malicious_code"
  shows "\<exists>env' \<sigma>_call frame.
           step env \<sigma>2 = Call env' \<sigma>_call frame \<and>
           Executing_code env' = malicious_code \<and>
           Current_address env' = malicious_address \<and>
           Caller_address env' = bank_address \<and>
           Call_value env' = bal \<and>
           Pc \<sigma>_call = 0 \<and> Stack \<sigma>_call = [] \<and> Memory_size \<sigma>_call = 0 \<and>
           Call_depth \<sigma>_call = Call_depth \<sigma>2 + 1 \<and>
           Gas \<sigma>_call = 2300 \<and>
           bank_address \<in> Accessed_addresses \<sigma>_call"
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
  apply (insert caller_neq[unfolded caller_eq])
  apply (intro conjI)
           apply (simp add: create_call_env_def Let_def caller_mask_ucast_id caller_neq
                             caller_mask_ucast_id_num caller_eq malicious_code_eq[unfolded get_account.simps])
          apply (simp add: create_call_env_def Let_def caller_mask_ucast_id caller_neq
                            caller_mask_ucast_id_num caller_eq)
         apply (simp add: create_call_env_def Let_def bank_addr)
        apply (simp add: create_call_env_def Let_def)
       apply (simp add: init_call_state_def)
      apply (simp add: init_call_state_def)
     apply (simp add: init_call_state_def)
    apply (simp add: init_call_state_def)
   apply (simp add: caller_mask_ucast_id caller_neq caller_mask_ucast_id_num caller_eq
                     ucast_evm_word_address_id)
   apply (cases "bal = 0")
    apply (cases "is_address_warm \<sigma>2 malicious_address")
     apply (simp add: init_call_state_def compute_call_gas_fst iszero_of_def min_def)
     using nat_div64_gas_left_warm0[OF gas252] apply linarith
    apply (simp add: init_call_state_def compute_call_gas_fst iszero_of_def min_def)
    using nat_div64_gas_left_cold0[OF gas252] apply linarith
   apply (simp add: init_call_state_def compute_call_gas_fst iszero_of_def min_def)
  apply (simp add: init_call_state_def caller_eq bank_addr caller_mask_ucast_id
                    caller_neq caller_mask_ucast_id_num ucast_evm_word_address_id)
  apply (auto simp: init_call_state_def caller_eq bank_addr
                     caller_mask_ucast_id caller_neq caller_mask_ucast_id_num
                     ucast_evm_word_address_id word_neq_0_conv)
  done

lemma bank_withdraw_sload_mask_tight:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc76: "Pc \<sigma> = 76" and stk76: "Stack \<sigma> = [64, sel]"
      and mem76: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and gas76: "Gas \<sigma> \<ge> 51"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96, Stack := [0, 64, 0, 64, sel], Gas := Gas \<sigma> - 51, Pc := 137\<rparr>)"
   apply (rule continues_step)
    apply (rule jumpdest_step)
       apply (auto simp add: exec_code pc76 gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: stk76 exec_code op_available max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule dup1_step)
        apply (auto simp add: exec_code stk76 max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push0_step)
        apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule caller_step)
       apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push20_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule and_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem76 gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule swap1_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule dup2_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule mstore_step)
       apply (auto simp add: exec_code mem76 gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule push1_step)
        apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
    apply (rule add_step)
       apply (auto simp add: exec_code gas_cost_defs)
   subgoal using gas76 by simp
   apply (rule continues_step)
   apply (rule push0_step)
       apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs
                              continues_refl)
   subgoal using gas76 by simp
  done

lemma bank_withdraw_sload_read_tight:
  fixes env :: evm_env and \<sigma> :: exec_state and sel :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc137: "Pc \<sigma> = 137" and stk137: "Stack \<sigma> = [0, 64, 0, 64, sel]"
      and mem137: "Memory_size \<sigma> = 96"
      and warm137: "is_storage_warm \<sigma> (Current_address env) (keccak (memory_read 0 64 (Memory \<sigma>)))"
      and gas137: "Gas \<sigma> \<ge> 147"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Accessed_storage_keys :=
                finsert (Current_address env, keccak (memory_read 0 64 (Memory \<sigma>)))
                        (Accessed_storage_keys \<sigma>),
              Stack := [get_storage_slot \<sigma> (Current_address env)
                          (keccak (memory_read 0 64 (Memory \<sigma>))), 64, sel],
              Memory_size := 96,
              Gas := Gas \<sigma> - (47 + (if is_storage_warm \<sigma> (Current_address env)
                                         (keccak (memory_read 0 64 (Memory \<sigma>)))
                                     then G_warmaccess else G_coldsload)),
              Pc := 141\<rparr>)"
  apply (rule continues_step)
   apply (rule keccak256_step)
      apply (auto simp add: exec_code pc137 stk137 mem137 gas_cost_defs
                   split del: if_split)
  subgoal using gas137 by simp
    apply (rule continues_step)
     apply (rule sload_step)
        apply (simp add: exec_code)
       apply simp
      apply simp
     apply simp
    apply (rule refl)
    subgoal using gas137 warm137 by (simp add: gas_cost_defs is_storage_warm_def)
    apply (rule continues_step)
     apply (rule swap1_step)
        apply (simp add: exec_code)
       apply simp
      apply simp
     subgoal using gas137 warm137 by (simp add: gas_cost_defs is_storage_warm_def)
    apply simp
    apply (rule continues_step)
     apply (rule pop_step)
        apply (simp add: exec_code)
       apply simp
      apply simp
     subgoal using gas137 warm137 by (simp add: gas_cost_defs is_storage_warm_def)
    apply simp
    apply (simp add: is_storage_warm_def
                      warm137[unfolded is_storage_warm_def memory_read.simps mem_read_byte.simps])
    apply (auto simp add: is_storage_warm_def gas_cost_defs intro: continues_refl_eq)
    done

lemma bank_withdraw_sstore_reaches_tight:
  fixes env :: evm_env and \<sigma> :: exec_state and sel bal :: evm_word
  assumes exec_code: "Executing_code env = bank_code"
      and pc141: "Pc \<sigma> = 141" and stk141: "Stack \<sigma> = [bal, 64, sel]"
      and mem141: "Memory_size \<sigma> = 96"
      and op_available: "SHANGHAI \<le> Schedule env"
      and gas141: "Gas \<sigma> \<ge> 98"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>)),
              Memory_size := 96,
              Stack := [keccak (memory_read 0 64
                          (memory_write 32 (word_rsplit (0 :: evm_word))
                            (memory_write 0
                              (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                               255,255,255,255,255,255,255,255,255,255]
                                                              :: 8 word list))
                                            (ucast (Caller_address env))) :: evm_word))
                              (Memory \<sigma>)))),
                         0, 0, bal, 64, sel],
              Gas := Gas \<sigma> - 98, Pc := 204\<rparr>)"
  apply (rule continues_step)
   apply (rule push0_step)
      using assms apply (auto simp add: exec_code pc141 op_available max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup1_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule push0_step)
      using assms apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule caller_step)
     using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule push20_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule and_step)
     using assms apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule push20_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule and_step)
     using assms apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup2_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule mstore_step)
     using assms apply (auto simp add: exec_code mem141 gas_cost_defs)
  apply (rule continues_step)
   apply (rule push1_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule add_step)
     using assms apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule swap1_step)
     using assms apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup2_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule mstore_step)
     using assms apply (auto simp add: exec_code mem141 gas_cost_defs)
  apply (rule continues_step)
   apply (rule push1_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule add_step)
     using assms apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_step)
   apply (rule push0_step)
      using assms apply (auto simp add: exec_code op_available max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule keccak256_step)
     using assms apply (auto simp add: exec_code mem141 gas_cost_defs)
  apply (rule continues_step)
   apply (rule dup2_step)
      using assms apply (auto simp add: exec_code max_stack_height_def gas_cost_defs)
  apply (rule continues_step)
   apply (rule swap1_step)
     using assms apply (auto simp add: exec_code gas_cost_defs)
  apply (rule continues_refl)
  done

lemma bank_withdraw_reentrant_sstore_fails:
  fixes env :: evm_env and sig0 :: exec_state
  assumes exec_code: "Executing_code env = bank_code"
      and pc0: "Pc sig0 = 0" and stk0: "Stack sig0 = []" and mem0: "Memory_size sig0 = 0"
      and op_available: "SHANGHAI \<le> Schedule env"
      and gas0: "Gas sig0 = 2140"
      and static_ok: "\<not> Static_call env"
      and cds_ok: "\<not> (of_nat (length (Call_data env)) :: evm_word) < 4"
      and cval_eq0: "Call_value env = 0"
      and sel_eq1: "(word_rcat (take 32 (Call_data env) @ take (32 - length (Call_data env))
                       (replicate 32 (0 :: 8 word))) :: evm_word) >> 224 = 0x3ccfd60b"
      and jd44: "44 \<in> Valid_jumpdests env"
      and jd55: "55 \<in> Valid_jumpdests env"
      and jd76: "76 \<in> Valid_jumpdests env"
      and bal_warm: "is_storage_warm sig0 (Current_address env) (balance_slot (Caller_address env))"
  shows "\<exists>\<sigma>'. executes_to env sig0 \<sigma>' FInvalid"
proof -
  define sel where "sel = (word_rcat (take 32 (Call_data env) @
                     take (32 - length (Call_data env)) (replicate 32 (0 :: 8 word))) :: evm_word) >> 224"
  have sel_eq: "sel = 0x3ccfd60b" unfolding sel_def using sel_eq1 by simp

  define \<sigma>1 where "\<sigma>1 = sig0\<lparr>Memory :=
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
       and addrw1: "Accessed_addresses \<sigma>1 = Accessed_addresses sig0"
       and storw1: "Accessed_storage_keys \<sigma>1 = Accessed_storage_keys sig0"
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
       and addrw2: "Accessed_addresses \<sigma>2 = Accessed_addresses \<sigma>1"
       and storw2: "Accessed_storage_keys \<sigma>2 = Accessed_storage_keys \<sigma>1"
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
       and addrw3: "Accessed_addresses \<sigma>3 = Accessed_addresses \<sigma>2"
       and storw3: "Accessed_storage_keys \<sigma>3 = Accessed_storage_keys \<sigma>2"
    unfolding \<sigma>3_def using mem2 by simp_all

  define \<sigma>4 where "\<sigma>4 = \<sigma>3\<lparr>Stack := [64, sel], Gas := Gas \<sigma>3 - 17, Pc := 76\<rparr>"
  have step4: "continues_to env \<sigma>3 \<sigma>4"
    unfolding \<sigma>4_def
    apply (rule bank_withdraw_jump)
       apply (simp add: exec_code) apply (simp add: pc3) apply (simp add: stk3)
      using gas3 gas2 gas1 gas0 apply linarith
    apply (simp add: jd76)
    done
  have pc4: "Pc \<sigma>4 = 76" and stk4: "Stack \<sigma>4 = [64, sel]" and gas4: "Gas \<sigma>4 = Gas \<sigma>3 - 17"
    unfolding \<sigma>4_def by simp_all
  have mem4: "Memory_size \<sigma>4 = 96" and acc4: "Accounts \<sigma>4 = Accounts \<sigma>3"
       and depth4: "Call_depth \<sigma>4 = Call_depth \<sigma>3"
       and addrw4: "Accessed_addresses \<sigma>4 = Accessed_addresses \<sigma>3"
       and storw4: "Accessed_storage_keys \<sigma>4 = Accessed_storage_keys \<sigma>3"
    unfolding \<sigma>4_def using mem3 by simp_all

  define \<sigma>5 where "\<sigma>5 = \<sigma>4\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>4)),
              Memory_size := 96, Stack := [0, 64, 0, 64, sel], Gas := Gas \<sigma>4 - 51, Pc := 137\<rparr>"
  have step5: "continues_to env \<sigma>4 \<sigma>5"
    unfolding \<sigma>5_def
    apply (rule bank_withdraw_sload_mask_tight)
        apply (simp add: exec_code) apply (simp add: pc4) apply (simp add: stk4)
       apply (simp add: mem4)
      apply (simp add: op_available)
     using gas4 gas3 gas2 gas1 gas0 apply linarith
    done
  have pc5: "Pc \<sigma>5 = 137" and stk5: "Stack \<sigma>5 = [0, 64, 0, 64, sel]" and mem5: "Memory_size \<sigma>5 = 96"
       and gas5: "Gas \<sigma>5 = Gas \<sigma>4 - 51"
    unfolding \<sigma>5_def by simp_all
  have acc5: "Accounts \<sigma>5 = Accounts \<sigma>4" and depth5: "Call_depth \<sigma>5 = Call_depth \<sigma>4"
       and addrw5: "Accessed_addresses \<sigma>5 = Accessed_addresses \<sigma>4"
       and storw5: "Accessed_storage_keys \<sigma>5 = Accessed_storage_keys \<sigma>4"
    unfolding \<sigma>5_def by simp_all

  have acc_chain5: "Accounts \<sigma>5 = Accounts sig0" using acc5 acc4 acc3 acc2 acc1 by simp
  have addrw_chain5: "Accessed_addresses \<sigma>5 = Accessed_addresses sig0"
    using addrw5 addrw4 addrw3 addrw2 addrw1 by simp
  have storw_chain5: "Accessed_storage_keys \<sigma>5 = Accessed_storage_keys sig0"
    using storw5 storw4 storw3 storw2 storw1 by simp

  have mem_eq5: "Memory \<sigma>5 = memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>4))"
    unfolding \<sigma>5_def by simp
  have key_eq5: "keccak (memory_read 0 64 (Memory \<sigma>5)) = balance_slot (Caller_address env)"
    unfolding mem_eq5 balance_slot_def
    apply (rule arg_cong[where f = keccak])
    apply (rule memory_read_0_64_write_indep)
     apply (simp add: length_word_rsplit_evm_word_to_bytes)
    apply (simp add: length_word_rsplit_evm_word_to_bytes)
    done

  have warm5: "is_storage_warm \<sigma>5 (Current_address env) (keccak (memory_read 0 64 (Memory \<sigma>5)))"
    unfolding key_eq5 is_storage_warm_def storw_chain5
    using bal_warm unfolding is_storage_warm_def by simp

  define \<sigma>6 where "\<sigma>6 = \<sigma>5\<lparr>Accessed_storage_keys :=
                finsert (Current_address env, keccak (memory_read 0 64 (Memory \<sigma>5)))
                        (Accessed_storage_keys \<sigma>5),
              Stack := [get_storage_slot \<sigma>5 (Current_address env)
                          (keccak (memory_read 0 64 (Memory \<sigma>5))), 64, sel],
              Memory_size := 96,
              Gas := Gas \<sigma>5 - (47 + (if is_storage_warm \<sigma>5 (Current_address env)
                                         (keccak (memory_read 0 64 (Memory \<sigma>5)))
                                     then G_warmaccess else G_coldsload)),
              Pc := 141\<rparr>"
  have step6: "continues_to env \<sigma>5 \<sigma>6"
    unfolding \<sigma>6_def
    apply (rule bank_withdraw_sload_read_tight)
        apply (simp add: exec_code) apply (simp add: pc5) apply (simp add: stk5)
       apply (simp add: mem5)
      apply (rule warm5)
     using gas5 gas4 gas3 gas2 gas1 gas0 apply linarith
    done
  have pc6: "Pc \<sigma>6 = 141" and mem6: "Memory_size \<sigma>6 = 96" and mem_eq6: "Memory \<sigma>6 = Memory \<sigma>5"
    unfolding \<sigma>6_def by simp_all
  have acc6: "Accounts \<sigma>6 = Accounts \<sigma>5" and depth6: "Call_depth \<sigma>6 = Call_depth \<sigma>5"
       and addrw6: "Accessed_addresses \<sigma>6 = Accessed_addresses \<sigma>5"
    unfolding \<sigma>6_def by simp_all
  have acc_chain6: "Accounts \<sigma>6 = Accounts sig0" using acc6 acc_chain5 by simp

  have gas6: "Gas \<sigma>6 = Gas \<sigma>5 - 147"
    unfolding \<sigma>6_def using warm5 by (simp add: G_warmaccess_def is_storage_warm_def)
  have gas6': "Gas \<sigma>6 = 1831"
    using gas6 gas5 gas4 gas3 gas2 gas1 gas0 by simp
  have stk6: "Stack \<sigma>6 = [get_storage_slot \<sigma>5 (Current_address env)
                          (keccak (memory_read 0 64 (Memory \<sigma>5))), 64, sel]"
    unfolding \<sigma>6_def by simp

  (* pc141 -> pc204 *)
  define \<sigma>7 where "\<sigma>7 = \<sigma>6\<lparr>Memory := memory_write 32 (word_rsplit (0 :: evm_word))
                          (memory_write 0
                            (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                             255,255,255,255,255,255,255,255,255,255]
                                                            :: 8 word list))
                                          (ucast (Caller_address env))) :: evm_word))
                            (Memory \<sigma>6)),
              Memory_size := 96,
              Stack := [keccak (memory_read 0 64
                          (memory_write 32 (word_rsplit (0 :: evm_word))
                            (memory_write 0
                              (word_rsplit ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                                                               255,255,255,255,255,255,255,255,255,255]
                                                              :: 8 word list))
                                            (ucast (Caller_address env))) :: evm_word))
                              (Memory \<sigma>6)))),
                         0, 0, get_storage_slot \<sigma>5 (Current_address env)
                                  (keccak (memory_read 0 64 (Memory \<sigma>5))), 64, sel],
              Gas := Gas \<sigma>6 - 98, Pc := 204\<rparr>"
  have step7: "continues_to env \<sigma>6 \<sigma>7"
    unfolding \<sigma>7_def
    apply (rule bank_withdraw_sstore_reaches_tight)
        apply (simp add: exec_code) apply (simp add: pc6) apply (simp add: stk6)
       apply (simp add: mem6)
      apply (simp add: op_available)
     using gas6' apply linarith
    done
  have pc7: "Pc \<sigma>7 = 204"
    unfolding \<sigma>7_def by simp
  have gas7: "Gas \<sigma>7 = Gas \<sigma>6 - 98"
    unfolding \<sigma>7_def by simp
  have gas7': "Gas \<sigma>7 = 1733" using gas7 gas6' by simp
  have gas7_floor: "Gas \<sigma>7 \<le> 2300" \<comment> \<open> EIP-2200: short of the floor before the SSTORE even starts \<close>
    using gas7' by simp

  have full_chain: "continues_to env sig0 \<sigma>7"
    using continues_to_trans[OF step1 continues_to_trans[OF step2 continues_to_trans[OF step3
            continues_to_trans[OF step4 continues_to_trans[OF step5 continues_to_trans[OF step6 step7]]]]]] .

  have pc_ok: "\<not> IArray.length (get_current_code env \<sigma>7) \<le> Pc \<sigma>7"
    using exec_code pc7 by simp
  have decode: "get_current_instruction env \<sigma>7 = Some (StackOp Sstore)"
    using exec_code pc7
    unfolding get_current_instruction_def
    by simp
  have not_static_check: "\<not> (nonstatic_opcode (StackOp Sstore) \<and> Static_call env)"
    using static_ok by simp
  have sstore_eq: "SSTORE_op env \<sigma>7 = Done \<sigma>7 FInvalid"
    using gas7_floor by simp
  have result: "execute_mnemonic (StackOp Sstore) env \<sigma>7 = Done \<sigma>7 FInvalid"
    using not_static_check sstore_eq
    by (simp add: execute_mnemonic_def)
  have invalid: "step env \<sigma>7 = Done \<sigma>7 FInvalid"
    using exec_code pc_ok decode result
    by (simp add: step.simps Let_def)
  have done7: "executes_to env \<sigma>7 \<sigma>7 FInvalid"
    using exec_done[OF invalid] .

  show ?thesis
    using continues_to_executes_to[OF full_chain done7] by blast
qed

theorem malicious_code_reenters_bank:
  fixes env' :: evm_env and \<sigma>_call :: exec_state
  assumes exec_code': "Executing_code env' = malicious_code"
      and cur_addr': "Current_address env' = malicious_address"
      and pc0': "Pc \<sigma>_call = 0" and stk0': "Stack \<sigma>_call = []"
      and mem0': "Memory_size \<sigma>_call = 0"
      and op_available: "SHANGHAI \<le> Schedule env'"
      and gas0': "Gas \<sigma>_call = 2300"
      and gas_bound': "Gas \<sigma>_call < 2 ^ LENGTH(256)"
      and depth_ok': "Call_depth \<sigma>_call < 1023"
      and warm': "bank_address \<in> Accessed_addresses \<sigma>_call"
      and addr_neq': "malicious_address \<noteq> bank_address"
      and bank_code_eq': "Code (get_account \<sigma>_call bank_address) = Some bank_code"
      and static_ok': "\<not> Static_call env'"
      and bal_warm': "is_storage_warm \<sigma>_call bank_address (balance_slot malicious_address)"
      and bal_zero': "get_storage_slot \<sigma>_call bank_address (balance_slot malicious_address) = 0"
  shows "\<exists>\<sigma>_m env'' \<sigma>_call2 frame2.
           continues_to env' \<sigma>_call \<sigma>_m \<and>
           step env' \<sigma>_m = Call env'' \<sigma>_call2 frame2 \<and>
           Current_address env'' = bank_address \<and>
           Caller_address env'' = malicious_address \<and>
           Call_value env'' = 0 \<and>
           (\<exists>\<sigma>'. executes_to env'' \<sigma>_call2 \<sigma>' FInvalid) \<and>
           (word_rcat (take 32 (Call_data env'' @ take (32 - length (Call_data env''))
                (replicate 32 (0 :: 8 word)))) :: evm_word) >> 224 = withdraw_selector"
proof -

  (* 0 -> 33: PUSH32 malicious_calldata_word *)
  define \<sigma>m1 where "\<sigma>m1 = \<sigma>_call\<lparr>Stack := [malicious_calldata_word], Gas := Gas \<sigma>_call - G_verylow, Pc := 33\<rparr>"
  have step1: "step env' \<sigma>_call = Continue \<sigma>m1"
  proof -
    have "step env' \<sigma>_call = Continue (\<sigma>_call\<lparr>Stack := malicious_calldata_word # Stack \<sigma>_call,
                                              Gas := Gas \<sigma>_call - G_verylow, Pc := Pc \<sigma>_call + 33\<rparr>)"
      apply (rule push32_step)
            apply (simp add: exec_code')
           apply (simp add: exec_code' pc0')
          apply (simp add: exec_code' pc0')
         apply (simp add: exec_code' pc0')
        apply (simp add: exec_code' pc0' malicious_calldata_word_def)
       apply (simp add: exec_code' G_verylow_def)
       using gas0' apply linarith
      apply (simp add: stk0' max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m1_def using stk0' pc0' by simp
  qed
  have gas1: "Gas \<sigma>m1 = 2297" using gas0' unfolding \<sigma>m1_def G_verylow_def by simp
  have pc1: "Pc \<sigma>m1 = 33" and stk1: "Stack \<sigma>m1 = [malicious_calldata_word]"
       and mem1: "Memory_size \<sigma>m1 = 0" and depth1: "Call_depth \<sigma>m1 = Call_depth \<sigma>_call"
       and warm1: "bank_address \<in> Accessed_addresses \<sigma>m1"
    unfolding \<sigma>m1_def using mem0' warm' by simp_all

  (* 33 -> 34: PUSH0 (offset 0) *)
  define \<sigma>m2 where "\<sigma>m2 = \<sigma>m1\<lparr>Stack := [0, malicious_calldata_word], Gas := Gas \<sigma>m1 - G_base, Pc := 34\<rparr>"
  have step2: "step env' \<sigma>m1 = Continue \<sigma>m2"
  proof -
    have "step env' \<sigma>m1 = Continue (\<sigma>m1\<lparr>Stack := 0 # Stack \<sigma>m1, Gas := Gas \<sigma>m1 - G_base, Pc := Pc \<sigma>m1 + 1\<rparr>)"
      apply (rule push0_step)
           apply (simp add: exec_code')
          apply (simp add: exec_code' pc1)
         apply (simp add: exec_code' pc1)
        apply (simp add: op_available)
       apply (simp add: G_base_def)
      using gas1 apply linarith
      apply (simp add: stk1 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m2_def using stk1 pc1 by simp
  qed
  have gas2: "Gas \<sigma>m2 = 2295" using gas1 unfolding \<sigma>m2_def G_base_def by simp
  have pc2: "Pc \<sigma>m2 = 34" and stk2: "Stack \<sigma>m2 = [0, malicious_calldata_word]"
       and mem2: "Memory_size \<sigma>m2 = 0" and depth2: "Call_depth \<sigma>m2 = Call_depth \<sigma>m1"
       and warm2: "bank_address \<in> Accessed_addresses \<sigma>m2"
    unfolding \<sigma>m2_def using mem1 warm1 by simp_all

  (* 34 -> 35: MSTORE(0, malicious_calldata_word) *)
  define \<sigma>m3 where "\<sigma>m3 = \<sigma>m2\<lparr>Stack := [],
        Memory := memory_write 0 (word_rsplit malicious_calldata_word) (Memory \<sigma>m2),
        Memory_size := 32,
        Gas := Gas \<sigma>m2 - (G_verylow + memory_expansion_cost (Memory_size \<sigma>m2) 32), Pc := 35\<rparr>"
  have step3: "step env' \<sigma>m2 = Continue \<sigma>m3"
  proof -
    have "step env' \<sigma>m2 = Continue (\<sigma>m2\<lparr>Stack := [],
            Memory := memory_write (unat (0::evm_word)) (word_rsplit malicious_calldata_word) (Memory \<sigma>m2),
            Memory_size := max (Memory_size \<sigma>m2) (required_memory_size (unat (0::evm_word)) 32),
            Gas := Gas \<sigma>m2 - (G_verylow + memory_expansion_cost (Memory_size \<sigma>m2) (required_memory_size (unat (0::evm_word)) 32)), Pc := Pc \<sigma>m2 + 1\<rparr>)"
      apply (rule mstore_step)
          apply (simp add: exec_code')
         apply (simp add: exec_code' pc2)
        apply (simp add: exec_code' pc2)
       apply (simp add: stk2)
      apply (simp add: mem2)
    apply (simp add: mem2 gas_cost_defs)
    using gas2 apply linarith
    done
    then show ?thesis
      unfolding \<sigma>m3_def using stk2 pc2 mem2 by simp
  qed
  have gas3: "Gas \<sigma>m3 = 2289"
    using gas2 unfolding \<sigma>m3_def G_verylow_def by (simp add: mem2 gas_cost_defs)
  have pc3: "Pc \<sigma>m3 = 35" and stk3: "Stack \<sigma>m3 = []" and mem3: "Memory_size \<sigma>m3 = 32"
       and depth3: "Call_depth \<sigma>m3 = Call_depth \<sigma>m2" and warm3: "bank_address \<in> Accessed_addresses \<sigma>m3"
    unfolding \<sigma>m3_def using warm2 by simp_all
  have mem3_content: "memory_read 0 4 (Memory \<sigma>m3) = take 4 (word_rsplit malicious_calldata_word :: 8 word list)"
    unfolding \<sigma>m3_def
    by (simp add: memory_read_write_prefix length_word_rsplit_evm_word_to_bytes
                  del: memory_write.simps memory_read.simps mem_read_byte.simps)

  have mem3_content_raw: "map (\<lambda>i. case fmlookup (Memory \<sigma>m3) i of None \<Rightarrow> 0 | Some byte \<Rightarrow> byte) [0..<4]
                         = take 4 (word_rsplit malicious_calldata_word :: 8 word list)"
    using mem3_content by simp

  (* 35 -> 36: PUSH0 (out_size = 0) *)
  define \<sigma>m4 where "\<sigma>m4 = \<sigma>m3\<lparr>Stack := [0], Gas := Gas \<sigma>m3 - G_base, Pc := 36\<rparr>"
  have step4: "step env' \<sigma>m3 = Continue \<sigma>m4"
  proof -
    have "step env' \<sigma>m3 = Continue (\<sigma>m3\<lparr>Stack := 0 # Stack \<sigma>m3, Gas := Gas \<sigma>m3 - G_base, Pc := Pc \<sigma>m3 + 1\<rparr>)"
      apply (rule push0_step)
           apply (simp add: exec_code')
          apply (simp add: exec_code' pc3)
         apply (simp add: exec_code' pc3)
        apply (simp add: op_available)
       apply (simp add: G_base_def)
      using gas3 apply linarith
      apply (simp add: stk3 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m4_def using stk3 pc3 by simp
  qed
  have gas4: "Gas \<sigma>m4 = 2287" using gas3 unfolding \<sigma>m4_def G_base_def by simp
  have pc4: "Pc \<sigma>m4 = 36" and stk4: "Stack \<sigma>m4 = [0]" and mem4: "Memory_size \<sigma>m4 = 32"
       and warm4: "bank_address \<in> Accessed_addresses \<sigma>m4"
    unfolding \<sigma>m4_def using mem3 warm3 by simp_all

  (* 36 -> 37: PUSH0 (out_offset = 0) *)
  define \<sigma>m5 where "\<sigma>m5 = \<sigma>m4\<lparr>Stack := [0, 0], Gas := Gas \<sigma>m4 - G_base, Pc := 37\<rparr>"
  have step5: "step env' \<sigma>m4 = Continue \<sigma>m5"
  proof -
    have "step env' \<sigma>m4 = Continue (\<sigma>m4\<lparr>Stack := 0 # Stack \<sigma>m4, Gas := Gas \<sigma>m4 - G_base, Pc := Pc \<sigma>m4 + 1\<rparr>)"
      apply (rule push0_step)
           apply (simp add: exec_code')
          apply (simp add: exec_code' pc4)
         apply (simp add: exec_code' pc4)
        apply (simp add: op_available)
       apply (simp add: G_base_def)
      using gas4 apply linarith
      apply (simp add: stk4 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m5_def using stk4 pc4 by simp
  qed
  have gas5: "Gas \<sigma>m5 = 2285" using gas4 unfolding \<sigma>m5_def G_base_def by simp
  have pc5: "Pc \<sigma>m5 = 37" and stk5: "Stack \<sigma>m5 = [0, 0]" and mem5: "Memory_size \<sigma>m5 = 32"
       and warm5: "bank_address \<in> Accessed_addresses \<sigma>m5"
    unfolding \<sigma>m5_def using mem4 warm4 by simp_all

  (* 37 -> 39: PUSH1 4 (in_size = 4) *)
  define \<sigma>m6 where "\<sigma>m6 = \<sigma>m5\<lparr>Stack := [4, 0, 0], Gas := Gas \<sigma>m5 - G_verylow, Pc := 39\<rparr>"
  have step6: "step env' \<sigma>m5 = Continue \<sigma>m6"
  proof -
    have "step env' \<sigma>m5 = Continue (\<sigma>m5\<lparr>Stack := 4 # Stack \<sigma>m5, Gas := Gas \<sigma>m5 - G_verylow, Pc := Pc \<sigma>m5 + 2\<rparr>)"
      apply (rule push1_step)
            apply (simp add: exec_code')
           apply (simp add: exec_code' pc5)
          apply (simp add: exec_code' pc5)
         apply (simp add: exec_code' pc5)
        apply (simp add: exec_code' pc5)
       apply (simp add: G_verylow_def)
      using gas5 apply linarith
      apply (simp add: stk5 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m6_def using stk5 pc5 by simp
  qed
  have gas6: "Gas \<sigma>m6 = 2282" using gas5 unfolding \<sigma>m6_def G_verylow_def by simp
  have pc6: "Pc \<sigma>m6 = 39" and stk6: "Stack \<sigma>m6 = [4, 0, 0]" and mem6: "Memory_size \<sigma>m6 = 32"
       and warm6: "bank_address \<in> Accessed_addresses \<sigma>m6"
    unfolding \<sigma>m6_def using mem5 warm5 by simp_all

  (* 39 -> 40: PUSH0 (in_offset = 0) *)
  define \<sigma>m7 where "\<sigma>m7 = \<sigma>m6\<lparr>Stack := [0, 4, 0, 0], Gas := Gas \<sigma>m6 - G_base, Pc := 40\<rparr>"
  have step7: "step env' \<sigma>m6 = Continue \<sigma>m7"
  proof -
    have "step env' \<sigma>m6 = Continue (\<sigma>m6\<lparr>Stack := 0 # Stack \<sigma>m6, Gas := Gas \<sigma>m6 - G_base, Pc := Pc \<sigma>m6 + 1\<rparr>)"
      apply (rule push0_step)
           apply (simp add: exec_code')
          apply (simp add: exec_code' pc6)
         apply (simp add: exec_code' pc6)
        apply (simp add: op_available)
       apply (simp add: G_base_def)
      using gas6 apply linarith
      apply (simp add: stk6 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m7_def using stk6 pc6 by simp
  qed
  have gas7: "Gas \<sigma>m7 = 2280" using gas6 unfolding \<sigma>m7_def G_base_def by simp
  have pc7: "Pc \<sigma>m7 = 40" and stk7: "Stack \<sigma>m7 = [0, 4, 0, 0]" and mem7: "Memory_size \<sigma>m7 = 32"
       and warm7: "bank_address \<in> Accessed_addresses \<sigma>m7"
    unfolding \<sigma>m7_def using mem6 warm6 by simp_all

  (* 40 -> 41: PUSH0 (value = 0) *)
  define \<sigma>m8 where "\<sigma>m8 = \<sigma>m7\<lparr>Stack := [0, 0, 4, 0, 0], Gas := Gas \<sigma>m7 - G_base, Pc := 41\<rparr>"
  have step8: "step env' \<sigma>m7 = Continue \<sigma>m8"
  proof -
    have "step env' \<sigma>m7 = Continue (\<sigma>m7\<lparr>Stack := 0 # Stack \<sigma>m7, Gas := Gas \<sigma>m7 - G_base, Pc := Pc \<sigma>m7 + 1\<rparr>)"
      apply (rule push0_step)
           apply (simp add: exec_code')
          apply (simp add: exec_code' pc7)
         apply (simp add: exec_code' pc7)
        apply (simp add: op_available)
       apply (simp add: G_base_def)
      using gas7 apply linarith
      apply (simp add: stk7 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m8_def using stk7 pc7 by simp
  qed
  have gas8: "Gas \<sigma>m8 = 2278" using gas7 unfolding \<sigma>m8_def G_base_def by simp
  have pc8: "Pc \<sigma>m8 = 41" and stk8: "Stack \<sigma>m8 = [0, 0, 4, 0, 0]" and mem8: "Memory_size \<sigma>m8 = 32"
       and warm8: "bank_address \<in> Accessed_addresses \<sigma>m8"
    unfolding \<sigma>m8_def using mem7 warm7 by simp_all

  (* 41 -> 62: PUSH20 bank_address (destination) *)
  define \<sigma>m9 where "\<sigma>m9 = \<sigma>m8\<lparr>Stack := [ucast bank_address, 0, 0, 4, 0, 0], Gas := Gas \<sigma>m8 - G_verylow, Pc := 62\<rparr>"
  have push20_arg: "take 20 (drop 42 malicious_code_bytes) = drop 12 (word_rsplit (ucast bank_address :: evm_word) :: 8 word list)"
    by (simp add: length_word_rsplit_evm_word_to_bytes)

  have push20_val_core: "word_rcat (drop 12 (word_rsplit (ucast bank_address :: evm_word) :: 8 word list))
                        = (ucast bank_address :: evm_word)"
  proof (rule word_eqI)
    fix n :: nat
    define X where "X = (ucast bank_address :: evm_word)"
    assume n_lt: "n < size (word_rcat (drop 12 (word_rsplit X :: 8 word list)) :: evm_word)"
    have n256: "n < 256" using n_lt by (simp add: word_size)
    have lenFULL: "length (word_rsplit X :: 8 word list) = 32"
      unfolding X_def by (simp add: length_word_rsplit_evm_word_to_bytes)
    have rc_char: "bit (word_rcat (drop 12 (word_rsplit X :: 8 word list)) :: evm_word) n =
                   (n < 256 \<and> n div 8 < 20 \<and>
                    bit (rev (drop 12 (word_rsplit X :: 8 word list)) ! (n div 8)) (n mod 8))"
      using test_bit_rcat[of "size (hd (drop 12 (word_rsplit X :: 8 word list)))"
                              "drop 12 (word_rsplit X :: 8 word list)"
                              "word_rcat (drop 12 (word_rsplit X :: 8 word list)) :: evm_word" n]
      by (simp add: word_size lenFULL)
    show "bit (word_rcat (drop 12 (word_rsplit X :: 8 word list)) :: evm_word) n = bit X n"
    proof (cases "n < 160")
      case True
      then have kbound: "n div 8 < 20" by presburger
      have rev_eq: "rev (drop 12 (word_rsplit X :: 8 word list)) ! (n div 8)
                  = rev (word_rsplit X :: 8 word list) ! (n div 8)"
        using kbound lenFULL by (simp add: rev_drop)
      have step: "bit (rev (word_rsplit X :: 8 word list) ! (n div 8)) (n mod 8)
                = bit X ((n div 8) * 8 + n mod 8)"
        using test_bit_rsplit[where m = "n mod 8" and k = "n div 8" and w = X and 'a = "8"]
              kbound lenFULL
        by (simp add: word_size)
      have nrec: "(n div 8) * 8 + n mod 8 = n" by presburger
      show ?thesis
        using rc_char n256 kbound rev_eq step nrec by simp
    next
      case False
      then have kbound_not: "\<not> n div 8 < 20" by presburger
      have "\<not> bit X n"
      proof
        assume "bit X n"
        then have bitaddr: "bit bank_address n"
          unfolding X_def by (simp add: bit_ucast_iff)
        then have "n < 160" using bit_imp_le_length by fastforce
        then show False using False by simp
      qed
      then show ?thesis using rc_char kbound_not by simp
    qed
  qed
  have push20_val: "word_rcat (take 20 (drop 42 malicious_code_bytes)) = (ucast bank_address :: evm_word)"
    unfolding push20_arg by (rule push20_val_core)
  have step9: "step env' \<sigma>m8 = Continue \<sigma>m9"
  proof -
    have "step env' \<sigma>m8 = Continue (\<sigma>m8\<lparr>Stack := ucast bank_address # Stack \<sigma>m8, Gas := Gas \<sigma>m8 - G_verylow, Pc := Pc \<sigma>m8 + 21\<rparr>)"
      apply (rule push20_step)
            apply (simp add: exec_code')
           apply (simp add: exec_code' pc8)
          apply (simp add: exec_code' pc8)
         apply (simp add: exec_code' pc8 length_word_rsplit_evm_word_to_bytes)
        apply (simp add: exec_code' pc8 push20_arg push20_val_core
                          length_word_rsplit_evm_word_to_bytes del: word_rcat_def)
       apply (simp add: G_verylow_def)
      using gas8 apply linarith
      apply (simp add: stk8 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m9_def using stk8 pc8 by simp
  qed
  have gas9: "Gas \<sigma>m9 = 2275" using gas8 unfolding \<sigma>m9_def G_verylow_def by simp
  have gas9_le: "Gas \<sigma>m9 \<le> Gas \<sigma>_call"
    unfolding \<sigma>m9_def \<sigma>m8_def \<sigma>m7_def \<sigma>m6_def \<sigma>m5_def \<sigma>m4_def \<sigma>m3_def \<sigma>m2_def \<sigma>m1_def by simp
  have gas9_bound: "Gas \<sigma>m9 < 2 ^ LENGTH(256)"
    using gas9_le gas_bound' by simp
  have pc9: "Pc \<sigma>m9 = 62" and stk9: "Stack \<sigma>m9 = [ucast bank_address, 0, 0, 4, 0, 0]"
       and mem9: "Memory_size \<sigma>m9 = 32" and warm9: "bank_address \<in> Accessed_addresses \<sigma>m9"
    unfolding \<sigma>m9_def using mem8 warm8 by simp_all

  (* 62 -> 63: GAS *)
  define \<sigma>m10 where "\<sigma>m10 = \<sigma>m9\<lparr>Stack := [of_nat (Gas \<sigma>m9 - G_base), ucast bank_address, 0, 0, 4, 0, 0],
                                Gas := Gas \<sigma>m9 - G_base, Pc := 63\<rparr>"
  have step10: "step env' \<sigma>m9 = Continue \<sigma>m10"
  proof -
    have "step env' \<sigma>m9 = Continue (\<sigma>m9\<lparr>Stack := of_nat (Gas \<sigma>m9 - G_base) # Stack \<sigma>m9, Gas := Gas \<sigma>m9 - G_base, Pc := Pc \<sigma>m9 + 1\<rparr>)"
      apply (rule gas_step)
          apply (simp add: exec_code')
         apply (simp add: exec_code' pc9 length_word_rsplit_evm_word_to_bytes)
        apply (simp add: exec_code' pc9 length_word_rsplit_evm_word_to_bytes nth_append)
       apply (simp add: G_base_def)
      using gas9 apply linarith
      apply (simp add: stk9 max_stack_height_def)
      done
    then show ?thesis
      unfolding \<sigma>m10_def using stk9 pc9 by simp
  qed
  have gas10: "Gas \<sigma>m10 = 2273" using gas9 unfolding \<sigma>m10_def G_base_def by simp
  have pc10: "Pc \<sigma>m10 = 63"
       and stk10: "Stack \<sigma>m10 = [of_nat (Gas \<sigma>m9 - G_base), ucast bank_address, 0, 0, 4, 0, 0]"
       and mem10: "Memory_size \<sigma>m10 = 32" and depth10: "Call_depth \<sigma>m10 = Call_depth \<sigma>_call"
       and warm10: "bank_address \<in> Accessed_addresses \<sigma>m10"
    unfolding \<sigma>m10_def
    using mem9 warm9 depth1 depth2 depth3 unfolding \<sigma>m4_def \<sigma>m5_def \<sigma>m6_def \<sigma>m7_def \<sigma>m8_def \<sigma>m9_def
    by simp_all
  have mem10_eq: "Memory \<sigma>m10 = Memory \<sigma>m3"
    unfolding \<sigma>m10_def \<sigma>m9_def \<sigma>m8_def \<sigma>m7_def \<sigma>m6_def \<sigma>m5_def \<sigma>m4_def by simp

  have prefix: "continues_to env' \<sigma>_call \<sigma>m10"
    using continues_step[OF step1 continues_step[OF step2 continues_step[OF step3
            continues_step[OF step4 continues_step[OF step5 continues_step[OF step6
            continues_step[OF step7 continues_step[OF step8 continues_step[OF step9
              continues_step[OF step10 continues_refl]]]]]]]]]] .

  have not_static_value: "\<not> (Static_call env' \<and> (0 :: evm_word) > 0)" by simp
  have depth_ok10: "Call_depth \<sigma>m10 < 1024" using depth_ok' unfolding depth10 by simp
  have depth_ok10': "Call_depth \<sigma>m10 < 1023" using depth_ok' unfolding depth10 .
  have acc10: "Accounts \<sigma>m10 = Accounts \<sigma>_call" and storw10: "Accessed_storage_keys \<sigma>m10 = Accessed_storage_keys \<sigma>_call"
       and addrw10: "Accessed_addresses \<sigma>m10 = Accessed_addresses \<sigma>_call"
    unfolding \<sigma>m10_def \<sigma>m9_def \<sigma>m8_def \<sigma>m7_def \<sigma>m6_def \<sigma>m5_def \<sigma>m4_def \<sigma>m3_def \<sigma>m2_def \<sigma>m1_def
    by simp_all
  have bal_warm10: "is_storage_warm \<sigma>m10 bank_address (balance_slot malicious_address)"
    unfolding is_storage_warm_def storw10 using bal_warm' unfolding is_storage_warm_def by simp
  have bal_zero10: "get_storage_slot \<sigma>m10 bank_address (balance_slot malicious_address) = 0"
    using get_storage_slot_Accounts_indep[OF acc10] bal_zero' by simp
  have balance_ok10: "(0 :: evm_word) \<le> Balance (get_account \<sigma>m10 (Current_address env'))"
    by simp
  have target_addr_eq: "ucast (ucast bank_address :: evm_word) = bank_address"
    by (rule ucast_evm_word_address_id)
  have cost10_le: "address_access_cost \<sigma>m10 bank_address + 0 + 0 + memory_expansion_cost 32 32 \<le> Gas \<sigma>m10"
    using gas10 warm10 by (simp add: G_warmaccess_def is_address_warm_def)
  have cost10_eq: "address_access_cost \<sigma>m10 bank_address = 100"
    using warm10 by (simp add: G_warmaccess_def is_address_warm_def)
  have memexp10_eq: "memory_expansion_cost (Memory_size \<sigma>m10)
                        (max (required_memory_size 0 4) (required_memory_size 0 0)) = 0"
    using mem10 by simp
  have hb: "Gas \<sigma>m9 - 2 < 2 ^ LENGTH(256)" using gas9_bound by simp
  have h0: "unat (word_of_nat (Gas \<sigma>m9 - 2) :: evm_word) = Gas \<sigma>m9 - 2"
    using hb by (simp add: unat_of_nat_eq)
  have hr: "Gas \<sigma>m10 - 100 = 2173" using gas10 by simp
  have hcap: "Gas \<sigma>m10 - (100 + (Gas \<sigma>m10 - 100) div 64) = 2140"
    using hr by simp

  have gas_for_call_eq: "fst (compute_call_gas (unat (word_of_nat (Gas \<sigma>m9 - G_base) :: evm_word))
                                (Gas \<sigma>m10 - (address_access_cost \<sigma>m10 bank_address +
                                             memory_expansion_cost (Memory_size \<sigma>m10)
                                               (max (required_memory_size 0 4) (required_memory_size 0 0))))
                                0 False)
                          = 2140"
    apply (simp add: compute_call_gas_def Let_def cost10_eq memexp10_eq h0 G_base_def
                 del: address_access_cost.simps memory_expansion_cost.simps required_memory_size.simps)
    using gas9 hcap by simp

  have create_call_env_calldata: "Call_data (create_call_env caller target value input_data current_env \<sigma>) = input_data"
    unfolding create_call_env_def Let_def by simp

  show ?thesis
    apply (rule exI[where x = "\<sigma>m10"], rule exI, rule exI, rule exI, rule conjI)
     apply (rule prefix)
    apply (rule conjI)
     apply (rule call_step)
              apply (simp add: exec_code')
             apply (simp add: exec_code' pc10 length_word_rsplit_evm_word_to_bytes)
            apply (simp add: exec_code' pc10 length_word_rsplit_evm_word_to_bytes nth_append)
           apply (simp add: stk10)
          apply (simp add: not_static_value)
         apply (rule refl)
        apply (simp add: stk10 mem10 target_addr_eq del: address_access_cost.simps)
        using cost10_le apply linarith
       apply (rule refl)
      apply (simp add: stk10 del: memory_write.simps memory_read.simps mem_read_byte.simps)
     apply (simp add: depth_ok10)
    apply (rule balance_ok10)
    apply (rule refl)
    apply (rule prod.collapse)
   apply (rule refl)
  apply (rule refl)
  apply (rule refl)
  apply (intro conjI)
       apply (simp add: create_call_env_def Let_def stk10 target_addr_eq cur_addr' addr_neq')
      apply (simp add: create_call_env_def Let_def stk10 cur_addr' addr_neq')
     apply (simp add: create_call_env_def Let_def stk10 cur_addr' addr_neq')
    apply (rule bank_withdraw_reentrant_sstore_fails)
                  apply (simp add: create_call_env_def Let_def target_addr_eq acc10
                                    bank_code_eq'[unfolded get_account.simps])
                 apply (simp add: init_call_state_def)
                apply (simp add: init_call_state_def)
               apply (simp add: init_call_state_def)
              apply (simp add: create_call_env_def Let_def target_addr_eq op_available)
             apply (simp add: init_call_state_def target_addr_eq gas_for_call_eq
                          del: address_access_cost.simps memory_expansion_cost.simps
                               required_memory_size.simps)
            apply (simp add: create_call_env_def Let_def target_addr_eq static_ok')
           apply (simp add: create_call_env_def Let_def target_addr_eq create_call_env_calldata)
          apply (simp add: create_call_env_def Let_def target_addr_eq)
         apply (simp add: stk10 cur_addr' addr_neq' target_addr_eq del: word_rcat_def)
         apply (simp add: create_call_env_def Let_def target_addr_eq stk10 mem10_eq mem3_content_raw
                     del: word_rcat_def)
         apply (simp add: malicious_calldata_word_rsplit malicious_calldata_word_shifted_raw
                     del: word_rcat_def)
        apply (simp add: create_call_env_def Let_def target_addr_eq acc10
                          bank_code_eq'[unfolded get_account.simps])
        apply eval
       apply (simp add: create_call_env_def Let_def target_addr_eq acc10
                         bank_code_eq'[unfolded get_account.simps])
       apply eval
      apply (simp add: create_call_env_def Let_def target_addr_eq acc10
                        bank_code_eq'[unfolded get_account.simps])
      apply eval
     apply (simp add: init_call_state_def create_call_env_def Let_def
                       target_addr_eq cur_addr' addr_neq' is_storage_warm_def
                       bal_warm10[unfolded is_storage_warm_def])
  apply (simp add: stk10 cur_addr' addr_neq' target_addr_eq del: word_rcat_def)
  apply (simp add: create_call_env_def Let_def stk10 mem10_eq mem3_content_raw
              del: word_rcat_def)
  apply (simp add: malicious_calldata_word_rsplit malicious_calldata_word_shifted_raw
              del: word_rcat_def)
  done
qed



end
