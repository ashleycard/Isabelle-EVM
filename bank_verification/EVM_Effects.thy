theory EVM_Effects
  imports "EVM.EVM_Execution" "EVM.Execution_Proof" "EVM.Keccak"
          "proofs/EVM_Invalid_Preserves_Accounts" "proofs/EVM_Reverts_Preserves_Accounts"
begin

context
begin
declare execute_mnemonic_def[simp]

lemma push1_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0x60"
      and pc1_ok:    "\<not> IArray.length code \<le> Pc \<sigma> + 1"
      and v_eq:      "v = ucast (IArray.list_of code ! (Pc \<sigma> + 1))"
      and gas_ok:    "Gas \<sigma> \<ge> G_verylow"
      and stack_ok:  "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := v # Stack \<sigma>,
                                    Gas := Gas \<sigma> - G_verylow,
                                    Pc := Pc \<sigma> + 2\<rparr>)"
proof -
  have len: "Suc (Pc \<sigma>) < length (IArray.list_of code)"
    using pc1_ok by simp
  have take_eq: "take (Suc 0) (drop (Suc (Pc \<sigma>)) (IArray.list_of code))
               = [IArray.list_of code ! Suc (Pc \<sigma>)]"
    by (simp add: drop_Suc_nth len)
  show ?thesis
    using assms
    by (simp add: get_current_instruction_def Let_def mk_push_size_def
                  force_range_def max_stack_height_def word_rcat_def
                  take_eq)
qed



lemma push2_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x61"
      and pc2_ok:   "\<not> IArray.length code \<le> Pc \<sigma> + 2"
      and v_def:    "v = word_rcat (take 2 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_ok: "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := v # Stack \<sigma>, Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 3\<rparr>)"
proof -
  have len2: "2 \<le> length (IArray.list_of code) - Suc (Pc \<sigma>)"
    using pc2_ok by simp
  have needed0: "extract_push_bytes (IArray.list_of code) (Pc \<sigma> + 1) 2
               = Some (take 2 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
    using len2 by simp
  show ?thesis
    using code_eq pc_ok byte_eq v_def gas_ok stack_ok needed0
    by (simp add: get_current_instruction_def Let_def mk_push_size_def
                  force_range_def G_verylow_def max_stack_height_def)
qed



lemma push4_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x63"
      and pc4_ok:   "\<not> IArray.length code \<le> Pc \<sigma> + 4"
      and v_def:    "v = word_rcat (take 4 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_ok: "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := v # Stack \<sigma>, Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 5\<rparr>)"
proof -
  have len4: "4 \<le> length (IArray.list_of code) - Suc (Pc \<sigma>)"
    using pc4_ok by simp
  have needed0: "extract_push_bytes (IArray.list_of code) (Pc \<sigma> + 1) 4
               = Some (take 4 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
    using len4 by simp
  show ?thesis
    using code_eq pc_ok byte_eq v_def gas_ok stack_ok needed0
    by (simp add: get_current_instruction_def Let_def mk_push_size_def
                  force_range_def G_verylow_def max_stack_height_def)
qed



lemma push0_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x5f"
      and "SHANGHAI \<le> Schedule env"
      and "Gas \<sigma> \<ge> G_base"
      and "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := 0 # Stack \<sigma>, Gas := Gas \<sigma> - G_base, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_base_def max_stack_height_def)



lemma jump_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x56"
      and gas_ok:   "Gas \<sigma> \<ge> G_mid"
      and stack_eq: "Stack \<sigma> = dest # rest"
      and jd:       "unat dest \<in> Valid_jumpdests env"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := rest, Gas := Gas \<sigma> - G_mid, Pc := unat dest\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_mid_def)



lemma jumpdest_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x5b"
      and gas_ok:   "Gas \<sigma> \<ge> G_jumpdest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Gas := Gas \<sigma> - G_jumpdest, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_jumpdest_def)



lemma add_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x01"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (x + y) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def word_rcat_def word_le_nat_alt)



lemma sub_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x03"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (x - y) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma mul_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x02"
      and gas_ok:   "Gas \<sigma> \<ge> G_low"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (x * y) # rest,
                                    Gas := Gas \<sigma> - G_low, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_low_def)



lemma lt_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x10"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (if x < y then 1 else 0) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma gt_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x11"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (if x > y then 1 else 0) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma slt_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x12"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (if sint x < sint y then 1 else 0) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma eq_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x14"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (if x = y then 1 else 0) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma iszero_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x15"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (if x = 0 then 1 else 0) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma and_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x16"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = x # y # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (and x y) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma shr_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x1c"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_eq: "Stack \<sigma> = shift # value # rest"
      and shift_ok: "unat shift < 256"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := (value >> unat shift) # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma calldatasize_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x36"
      and "Gas \<sigma> \<ge> G_base"
      and "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := of_nat (length (Call_data env)) # Stack \<sigma>,
                                    Gas := Gas \<sigma> - G_base, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_base_def max_stack_height_def)



lemma calldataload_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x35"
      and "Gas \<sigma> \<ge> G_verylow"
      and "Stack \<sigma> = offset # rest"
      and "value = word_rcat (take 32 (drop (unat offset) (Call_data env) @ replicate 32 0))"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := value # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def)



lemma dup1_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x80"
      and "Gas \<sigma> \<ge> G_verylow"
      and "Stack \<sigma> = x # rest"
      and "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := x # x # rest,
                                    Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def max_stack_height_def)



lemma jumpi_taken_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x57"
      and "Gas \<sigma> \<ge> G_high"
      and "Stack \<sigma> = dest # cond # rest"
      and "cond \<noteq> 0"
      and "unat dest \<in> Valid_jumpdests env"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := rest, Gas := Gas \<sigma> - G_high, Pc := unat dest\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_high_def)



lemma jumpi_nottaken_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x57"
      and "Gas \<sigma> \<ge> G_high"
      and "Stack \<sigma> = dest # cond # rest"
      and "cond = 0"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := rest, Gas := Gas \<sigma> - G_high, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_high_def)



lemma mstore_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0x52"
      and stack_eq:  "Stack \<sigma> = offset # value # rest"
      and cost_def:  "cost = G_verylow + memory_expansion_cost (Memory_size \<sigma>)
                                            (required_memory_size (unat offset) 32)"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := rest,
                     Memory := memory_write (unat offset) (word_rsplit value) (Memory \<sigma>),
                     Memory_size := max (Memory_size \<sigma>) (required_memory_size (unat offset) 32),
                     Gas := Gas \<sigma> - cost, Pc := Pc \<sigma> + 1\<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some MSTORE"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec MSTORE env \<sigma> = cost"
    using stack_eq cost_def
    by simp

  have len32: "length (word_rsplit value :: 8 word list) = 32"
    by (simp add: length_word_rsplit_exp_size' word_size)

  have result: "execute_mnemonic MSTORE env \<sigma> =
        Continue (\<sigma>\<lparr>Stack := rest,
                     Memory := memory_write (unat offset) (word_rsplit value) (Memory \<sigma>),
                     Memory_size := max (Memory_size \<sigma>) (required_memory_size (unat offset) 32),
                     Gas := Gas \<sigma> - cost\<rparr>)"
    using gas_ok stack_eq gas_eq len32
    by (auto simp add: Let_def del: gas_exec.simps)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed



lemma pop_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x50"
      and "Gas \<sigma> \<ge> G_base"
      and "Stack \<sigma> = x # rest"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := rest, Gas := Gas \<sigma> - G_base, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_base_def)



lemma mload_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0x51"
      and stack_eq:  "Stack \<sigma> = offset # rest"
      and cost_def:  "cost = G_verylow + memory_expansion_cost (Memory_size \<sigma>)
                                            (required_memory_size (unat offset) 32)"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and sz_def:    "sz' = max (Memory_size \<sigma>) (required_memory_size (unat offset) 32)"
      and value_def: "value = word_rcat (memory_read (unat offset) 32 (Memory \<sigma>))"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := value # rest,
                     Memory_size := sz', Gas := Gas \<sigma> - cost, Pc := Pc \<sigma> + 1\<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some MLOAD"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec MLOAD env \<sigma> = cost"
    using stack_eq cost_def
    by (simp add: Let_def)

  have result: "execute_mnemonic MLOAD env \<sigma> =
        Continue (\<sigma>\<lparr>Stack := value # rest, Memory_size := sz', Gas := Gas \<sigma> - cost\<rparr>)"
    using gas_ok stack_eq gas_eq sz_def value_def
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed



lemma revert_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0xfd"
      and stack_eq:  "Stack \<sigma> = offset # ret_size # rest"
      and cost_def:  "cost = memory_expansion_cost (Memory_size \<sigma>)
                                (required_memory_size (unat offset) (unat ret_size))"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and rdata_def: "rdata = memory_read (unat offset) (unat ret_size) (Memory \<sigma>)"
      and sz_def:    "sz' = max (Memory_size \<sigma>) (required_memory_size (unat offset) (unat ret_size))"
  shows "step env \<sigma> = Done (\<sigma>\<lparr>Return_data := rdata, Memory_size := sz', Gas := Gas \<sigma> - cost\<rparr>)
                              (FReverts (Gas \<sigma> - cost) rdata)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some REVERT"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec REVERT env \<sigma> = cost"
    using stack_eq cost_def
    by simp

  have result: "execute_mnemonic REVERT env \<sigma> =
        Done (\<sigma>\<lparr>Return_data := rdata, Memory_size := sz', Gas := Gas \<sigma> - cost\<rparr>)
             (FReverts (Gas \<sigma> - cost) rdata)"
    using gas_ok stack_eq gas_eq rdata_def sz_def
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed



lemma return_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0xf3"
      and stack_eq:  "Stack \<sigma> = offset # ret_size # rest"
      and cost_def:  "cost = memory_expansion_cost (Memory_size \<sigma>)
                                (required_memory_size (unat offset) (unat ret_size))"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and rdata_def: "rdata = memory_read (unat offset) (unat ret_size) (Memory \<sigma>)"
      and sz_def:    "sz' = max (Memory_size \<sigma>) (required_memory_size (unat offset) (unat ret_size))"
  shows "step env \<sigma> = Done (\<sigma>\<lparr>Return_data := rdata, Memory_size := sz', Gas := Gas \<sigma> - cost\<rparr>)
                              (FReturns (Gas \<sigma> - cost) rdata)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some RETURN"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec RETURN env \<sigma> = cost"
    using stack_eq cost_def
    by simp

  have result: "execute_mnemonic RETURN env \<sigma> =
        Done (\<sigma>\<lparr>Return_data := rdata, Memory_size := sz', Gas := Gas \<sigma> - cost\<rparr>)
             (FReturns (Gas \<sigma> - cost) rdata)"
    using gas_ok stack_eq gas_eq rdata_def sz_def
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed


lemma stop_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x00"
  shows "step env \<sigma> = Done \<sigma> FHalted"
  using assms
  by (simp add: Let_def get_current_instruction_def G_zero_def)



lemma halt_step:
  assumes "get_current_code env \<sigma> = code" "Pc \<sigma> = IArray.length code"
  shows "step env \<sigma> = Done \<sigma> FHalted"
  using assms
  by (simp add: Let_def)


lemma sload_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x54"
      and stack_eq: "Stack \<sigma> = key # rest"
      and cost_def: "cost = (if is_storage_warm \<sigma> (Current_address env) key
                              then G_warmaccess else G_coldsload)"
      and gas_ok:   "Gas \<sigma> \<ge> cost"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>
           Accessed_storage_keys := finsert (Current_address env, key) (Accessed_storage_keys \<sigma>),
           Stack := get_storage_slot \<sigma> (Current_address env) key # rest,
           Gas := Gas \<sigma> - cost, Pc := Pc \<sigma> + 1\<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some SLOAD"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec SLOAD env \<sigma> = cost"
    using stack_eq cost_def
    by simp

  have result: "execute_mnemonic SLOAD env \<sigma> =
        Continue (\<sigma>\<lparr>
           Accessed_storage_keys := finsert (Current_address env, key) (Accessed_storage_keys \<sigma>),
           Stack := get_storage_slot \<sigma> (Current_address env) key # rest,
           Gas := Gas \<sigma> - cost\<rparr>)"
    using gas_ok stack_eq gas_eq
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed


lemma sstore_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x55"
      and not_static: "\<not> Static_call env"
      and stack_eq: "Stack \<sigma> = key # value # rest"
      and stipend_ok: "2300 < Gas \<sigma>" \<comment> \<open> EIP-2200 \<close>
      and cost_def: "cost = gas_SSTORE_cost value (get_storage_slot \<sigma> (Current_address env) key)
                                            (get_original_storage_slot env (Current_address env) key)
                                            (is_storage_warm \<sigma> (Current_address env) key)"
      and gas_ok:   "Gas \<sigma> \<ge> cost"
      and refund_def: "new_refund = (
             let current = get_storage_slot \<sigma> (Current_address env) key;
                 orig = get_original_storage_slot env (Current_address env) key;
                 r = int (Gas_refund \<sigma>) + sstore_gas_refund value current orig
             in if r < 0 then 0 else nat r)"
  shows "step env \<sigma> = Continue (
           (set_storage_slot \<sigma> (Current_address env) key value)
             \<lparr> Stack := rest,
               Gas := Gas \<sigma> - cost,
               Gas_refund := new_refund,
               Accessed_storage_keys := finsert (Current_address env, key) (Accessed_storage_keys \<sigma>),
               Pc := Pc \<sigma> + 1 \<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some SSTORE"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec SSTORE env \<sigma> = cost"
    using stack_eq cost_def
    by (simp add: Let_def)

  have result: "execute_mnemonic SSTORE env \<sigma> =
        Continue ((set_storage_slot \<sigma> (Current_address env) key value)
             \<lparr> Stack := rest, Gas := Gas \<sigma> - cost, Gas_refund := new_refund,
               Accessed_storage_keys := finsert (Current_address env, key) (Accessed_storage_keys \<sigma>) \<rparr>)"
    using gas_ok stack_eq gas_eq not_static refund_def stipend_ok
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed



lemma caller_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x33"
      and "Gas \<sigma> \<ge> G_base"
      and "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := ucast (Caller_address env) # Stack \<sigma>,
                                    Gas := Gas \<sigma> - G_base, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_base_def max_stack_height_def)



lemma callvalue_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x34"
      and "Gas \<sigma> \<ge> G_base"
      and "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := Call_value env # Stack \<sigma>,
                                    Gas := Gas \<sigma> - G_base, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_base_def max_stack_height_def)


lemma keccak256_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x20"
      and stack_eq: "Stack \<sigma> = mem_offset # mem_size # rest"
      and cost_def: "cost = G_keccak256 + G_keccak256word * ((unat mem_size + 31) div 32)
                            + memory_expansion_cost (Memory_size \<sigma>)
                                (required_memory_size (unat mem_offset) (unat mem_size))"
      and gas_ok:   "Gas \<sigma> \<ge> cost"
      and sz_def:   "sz' = max (Memory_size \<sigma>) (required_memory_size (unat mem_offset) (unat mem_size))"
      and hash_def: "hash = keccak (memory_read (unat mem_offset) (unat mem_size) (Memory \<sigma>))"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := hash # rest, Memory_size := sz',
                                    Gas := Gas \<sigma> - cost, Pc := Pc \<sigma> + 1\<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some KECCAK256"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec KECCAK256 env \<sigma> = cost"
    using stack_eq cost_def
    by (simp add: Let_def)

  have result: "execute_mnemonic KECCAK256 env \<sigma> =
        Continue (\<sigma>\<lparr>Stack := hash # rest, Memory_size := sz', Gas := Gas \<sigma> - cost\<rparr>)"
    using gas_ok stack_eq gas_eq sz_def hash_def
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed



lemma returndatasize_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x3d"
      and gas_ok:   "Gas \<sigma> \<ge> G_base"
      and stack_ok: "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := word_of_nat (length (Return_data \<sigma>)) # Stack \<sigma>,
                                    Gas := Gas \<sigma> - G_base, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_base_def max_stack_height_def)



lemma returndatacopy_step:
  assumes code_eq:    "get_current_code env \<sigma> = code"
      and pc_ok:       "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:     "IArray.list_of code ! Pc \<sigma> = 0x3e"
      and stack_eq:    "Stack \<sigma> = dest_offset # data_offset # sz # rest"
      and bounds_ok:   "unat data_offset + unat sz \<le> length (Return_data \<sigma>)"
      and cost_def:    "cost = G_verylow + G_copy * ((unat sz + 31) div 32)
                              + memory_expansion_cost (Memory_size \<sigma>)
                                  (required_memory_size (unat dest_offset) (unat sz))"
      and gas_ok:      "Gas \<sigma> \<ge> cost"
      and sz_def:      "sz' = max (Memory_size \<sigma>) (required_memory_size (unat dest_offset) (unat sz))"
      and to_copy_def: "to_copy = take (unat sz) (drop (unat data_offset) (Return_data \<sigma>))"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := rest,
                     Memory := memory_write (unat dest_offset) to_copy (Memory \<sigma>),
                     Memory_size := sz', Gas := Gas \<sigma> - cost, Pc := Pc \<sigma> + 1\<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some RETURNDATACOPY"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec RETURNDATACOPY env \<sigma> = cost"
    using stack_eq cost_def
    by (simp add: Let_def)

  have result: "execute_mnemonic RETURNDATACOPY env \<sigma> =
        Continue (\<sigma>\<lparr>Stack := rest,
                     Memory := memory_write (unat dest_offset) to_copy (Memory \<sigma>),
                     Memory_size := sz', Gas := Gas \<sigma> - cost\<rparr>)"
    using gas_ok stack_eq gas_eq sz_def to_copy_def bounds_ok
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed



lemma dup2_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x81"
      and "Gas \<sigma> \<ge> G_verylow"
      and "dup_n 2 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma dup3_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x82"
      and "Gas \<sigma> \<ge> G_verylow"
      and "dup_n 3 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma dup4_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x83"
      and "Gas \<sigma> \<ge> G_verylow"
      and "dup_n 4 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma dup5_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x84"
      and "Gas \<sigma> \<ge> G_verylow"
      and "dup_n 5 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma dup6_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x85"
      and "Gas \<sigma> \<ge> G_verylow"
      and "dup_n 6 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma dup9_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x88"
      and "Gas \<sigma> \<ge> G_verylow"
      and "dup_n 9 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)



lemma swap1_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x90"
      and "Gas \<sigma> \<ge> G_verylow"
      and "swap_n 1 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma swap2_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x91"
      and "Gas \<sigma> \<ge> G_verylow"
      and "swap_n 2 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma swap3_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x92"
      and "Gas \<sigma> \<ge> G_verylow"
      and "swap_n 3 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)

lemma swap4_step:
  assumes "get_current_code env \<sigma> = code"
      and "\<not> IArray.length code \<le> Pc \<sigma>"
      and "IArray.list_of code ! Pc \<sigma> = 0x93"
      and "Gas \<sigma> \<ge> G_verylow"
      and "swap_n 4 (Stack \<sigma>) = Some stk'"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := stk', Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 1\<rparr>)"
  using assms
  by (simp add: Let_def get_current_instruction_def G_verylow_def split: if_splits)



lemma push20_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x73"
      and pc20_ok:  "\<not> IArray.length code \<le> Pc \<sigma> + 20"
      and v_def:    "v = word_rcat (take 20 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_ok: "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := v # Stack \<sigma>, Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 21\<rparr>)"
proof -
  have len20: "20 \<le> length (IArray.list_of code) - Suc (Pc \<sigma>)"
    using pc20_ok by simp
  have needed0: "extract_push_bytes (IArray.list_of code) (Pc \<sigma> + 1) 20
               = Some (take 20 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
    using len20 by simp
  show ?thesis
    using code_eq pc_ok byte_eq v_def gas_ok stack_ok needed0
    by (simp add: get_current_instruction_def Let_def mk_push_size_def
                  force_range_def G_verylow_def max_stack_height_def)
qed

lemma push32_step:
  assumes code_eq: "get_current_code env \<sigma> = code"
      and pc_ok:    "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:  "IArray.list_of code ! Pc \<sigma> = 0x7f"
      and pc32_ok:  "\<not> IArray.length code \<le> Pc \<sigma> + 32"
      and v_def:    "v = word_rcat (take 32 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
      and gas_ok:   "Gas \<sigma> \<ge> G_verylow"
      and stack_ok: "length (Stack \<sigma>) < max_stack_height"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := v # Stack \<sigma>, Gas := Gas \<sigma> - G_verylow, Pc := Pc \<sigma> + 33\<rparr>)"
proof -
  have len32: "32 \<le> length (IArray.list_of code) - Suc (Pc \<sigma>)"
    using pc32_ok by simp
  have needed0: "extract_push_bytes (IArray.list_of code) (Pc \<sigma> + 1) 32
               = Some (take 32 (drop (Pc \<sigma> + 1) (IArray.list_of code)))"
    using len32 by simp
  show ?thesis
    using code_eq pc_ok byte_eq v_def gas_ok stack_ok needed0
    by (simp add: get_current_instruction_def Let_def mk_push_size_def
                  force_range_def G_verylow_def max_stack_height_def)
qed


lemma expand_memory_for_call_eq:
  assumes calldata_def: "call_data = memory_read args_offset args_size (Memory \<sigma>)"
      and mem_def: "mem_size' = max (Memory_size \<sigma>)
                                     (max (required_memory_size args_offset args_size)
                                          (required_memory_size ret_offset ret_size))"
  shows "expand_memory_for_call args_offset args_size ret_offset ret_size \<sigma>
       = (call_data, \<sigma>\<lparr>Memory_size := mem_size'\<rparr>)"
  unfolding expand_memory_for_call_def mem_read.simps mem_expand.simps Let_def
  by (simp add: calldata_def mem_def max.assoc
           del: memory_read.simps required_memory_size.simps)


lemma get_account_gas_mem_indep:
  "get_account (\<sigma>\<lparr>Gas := g, Memory_size := m\<rparr>) addr = get_account \<sigma> addr"
  by simp

lemma create_call_env_gas_mem_indep:
  "create_call_env caller target value data env (\<sigma>\<lparr>Gas := g, Memory_size := m\<rparr>)
 = create_call_env caller target value data env \<sigma>"
  unfolding create_call_env_def
  by (simp only: get_account_gas_mem_indep Let_def)

lemma init_call_state_gas_mem_indep:
  "init_call_state (\<sigma>\<lparr>Gas := g, Memory_size := m\<rparr>) gas_for_call caller target
 = init_call_state \<sigma> gas_for_call caller target"
  unfolding init_call_state_def
  by simp

lemma create_call_frame_gas_indep:
  "create_call_frame (\<sigma>\<lparr>Gas := g\<rparr>) env gaf ro rs ct = create_call_frame \<sigma> env gaf ro rs ct"
  unfolding create_call_frame_def
  by simp

lemma call_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0xf1"
      and stack_eq:  "Stack \<sigma> = call_gas_val # target_addr_val # call_value # args_offset_val
                                  # args_size_val # ret_offset_val # ret_size_val # stk'"
      and not_static_value: "\<not> (Static_call env \<and> call_value > 0)"
      and cost_def:  "cost = address_access_cost \<sigma> (ucast target_addr_val)
                            + (if call_value = 0 then 0 else G_callvalue)
                            + (if call_value \<noteq> 0 \<and> is_empty_account (get_account \<sigma> (ucast target_addr_val))
                               then G_newaccount else 0)
                            + memory_expansion_cost (Memory_size \<sigma>)
                                (max (required_memory_size (unat args_offset_val) (unat args_size_val))
                                     (required_memory_size (unat ret_offset_val) (unat ret_size_val)))"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and mem_def:   "mem_size' = max (Memory_size \<sigma>)
                                       (max (required_memory_size (unat args_offset_val) (unat args_size_val))
                                            (required_memory_size (unat ret_offset_val) (unat ret_size_val)))"
      and calldata_def: "call_data = memory_read (unat args_offset_val) (unat args_size_val) (Memory \<sigma>)"
      and depth_ok:  "Call_depth \<sigma> < 1024"
      and balance_ok: "call_value \<le> Balance (get_account \<sigma> (Current_address env))"
      and sigma_transferred_def:
            "\<sigma>_transferred =
               set_balance (set_balance \<sigma> (Current_address env)
                              (Balance (get_account \<sigma> (Current_address env)) - call_value))
                            (ucast target_addr_val)
                            (Balance (get_account \<sigma> (ucast target_addr_val)) + call_value)"
      and gascall_def: "(gas_for_call, gas_after_call) =
             compute_call_gas (unat call_gas_val) (Gas \<sigma> - cost) call_value (call_value > 0)"
      and new_env_def: "new_env = create_call_env (Current_address env) (ucast target_addr_val)
                                     call_value call_data env \<sigma>_transferred"
      and new_state_def: "new_state = init_call_state \<sigma>_transferred gas_for_call
                                        (Current_address env) (ucast target_addr_val)"
      and frame_def: "frame = create_call_frame (\<sigma>\<lparr>Memory_size := mem_size'\<rparr>) env
                                gas_after_call (unat ret_offset_val) (unat ret_size_val) CallOp"
  shows "step env \<sigma> = Call new_env new_state frame"
proof -
  have decode: "get_current_instruction env \<sigma> = Some CALL"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec CALL env \<sigma> = cost"
    using stack_eq cost_def
    by (simp add: Let_def)

  have gas_mem_indep: "Memory (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) = Memory \<sigma>"
    by simp

  have gas_memsize_indep: "Memory_size (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) = Memory_size \<sigma>"
    by simp

  have calldata_def': "call_data = memory_read (unat args_offset_val) (unat args_size_val)
                                      (Memory (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>))"
    unfolding gas_mem_indep
    by (rule calldata_def)

  have mem_def': "mem_size' = max (Memory_size (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>))
                                   (max (required_memory_size (unat args_offset_val) (unat args_size_val))
                                        (required_memory_size (unat ret_offset_val) (unat ret_size_val)))"
    unfolding gas_memsize_indep
    by (rule mem_def)

  have mem_step: "expand_memory_for_call (unat args_offset_val) (unat args_size_val)
                     (unat ret_offset_val) (unat ret_size_val) (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)
                   = (call_data, \<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>)"
    using expand_memory_for_call_eq[OF calldata_def' mem_def']
    by simp

  have proceeds: "\<not> (\<not> call_depth_check (\<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>)
                    \<or> \<not> Balance (get_account \<sigma> (Current_address env)) \<ge> call_value)"
    using depth_ok balance_ok
    by simp

  have transfer_eq: "set_balance (set_balance (\<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>)
                        (Current_address env) (Balance (get_account \<sigma> (Current_address env)) - call_value))
                      (ucast target_addr_val) (Balance (get_account \<sigma> (ucast target_addr_val)) + call_value)
                    = \<sigma>_transferred\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>"
    using sigma_transferred_def
    by simp

  have frame_indep: "create_call_frame (\<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>) env
                        gas_after_call (unat ret_offset_val) (unat ret_size_val) CallOp
                    = frame"
    unfolding create_call_frame_def frame_def
    by simp

  have result: "CALL_op env \<sigma> = Call new_env new_state frame"
    using gas_ok stack_eq gas_eq not_static_value mem_step proceeds transfer_eq
          gascall_def[symmetric] new_env_def new_state_def frame_indep
          create_call_env_gas_mem_indep init_call_state_gas_mem_indep
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode byte_eq result
    by (simp add: Let_def)
qed


lemma call_step_fail:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0xf1"
      and stack_eq:  "Stack \<sigma> = call_gas_val # target_addr_val # call_value # args_offset_val
                                  # args_size_val # ret_offset_val # ret_size_val # stk'"
      and not_static_value: "\<not> (Static_call env \<and> call_value > 0)"
      and cost_def:  "cost = address_access_cost \<sigma> (ucast target_addr_val)
                            + (if call_value = 0 then 0 else G_callvalue)
                            + (if call_value \<noteq> 0 \<and> is_empty_account (get_account \<sigma> (ucast target_addr_val))
                               then G_newaccount else 0)
                            + memory_expansion_cost (Memory_size \<sigma>)
                                (max (required_memory_size (unat args_offset_val) (unat args_size_val))
                                     (required_memory_size (unat ret_offset_val) (unat ret_size_val)))"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and mem_def:   "mem_size' = max (Memory_size \<sigma>)
                                       (max (required_memory_size (unat args_offset_val) (unat args_size_val))
                                            (required_memory_size (unat ret_offset_val) (unat ret_size_val)))"
      and fail_cond: "Call_depth \<sigma> \<ge> 1024 \<or> call_value > Balance (get_account \<sigma> (Current_address env))"
      and stipend_def: "stipend = (if call_value > 0 then 2300 else 0)"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Memory_size := mem_size', Stack := 0 # stk',
                                    Pc := Pc \<sigma> + 1, Return_data := [],
                                    Gas := Gas \<sigma> - cost + stipend\<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some CALL"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec CALL env \<sigma> = cost"
    using stack_eq cost_def
    by (simp add: Let_def)

  have gas_memsize_indep: "Memory_size (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) = Memory_size \<sigma>"
    by simp

  have mem_def': "mem_size' = max (Memory_size (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>))
                                   (max (required_memory_size (unat args_offset_val) (unat args_size_val))
                                        (required_memory_size (unat ret_offset_val) (unat ret_size_val)))"
    unfolding gas_memsize_indep
    by (rule mem_def)

  have mem_step: "expand_memory_for_call (unat args_offset_val) (unat args_size_val)
                     (unat ret_offset_val) (unat ret_size_val) (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)
                   = (memory_read (unat args_offset_val) (unat args_size_val) (Memory \<sigma>),
                      \<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>)"
    using expand_memory_for_call_eq[OF refl mem_def']
    by simp

  have fails: "\<not> call_depth_check (\<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>)
             \<or> \<not> Balance (get_account \<sigma> (Current_address env)) \<ge> call_value"
    using fail_cond
    by (simp add: not_le not_less)

  have result: "CALL_op env \<sigma> =
        Continue (\<sigma>\<lparr>Memory_size := mem_size', Stack := 0 # stk', Pc := Pc \<sigma> + 1,
                     Return_data := [], Gas := Gas \<sigma> - cost + stipend\<rparr>)"
    using gas_ok stack_eq gas_eq not_static_value mem_step fails stipend_def
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode byte_eq result
    by (simp add: Let_def)
qed
end
end
