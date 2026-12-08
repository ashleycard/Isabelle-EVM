theory Bank_Helpers
  imports "Bank_Base.Execution_Relations"
begin


definition sum_storage :: "storage \<Rightarrow> 256 word" where
  "sum_storage s = (\<Sum>slot \<in> fmdom' s. the (fmlookup s slot))"

(* Memory helpers *)

lemma memory_write_snoc:
  "memory_write offset (data @ [x]) mem = fmupd (offset + length data) x (memory_write offset data mem)"
  by simp

lemma memory_write_read_same:
  "i < length data \<Longrightarrow> mem_read_byte (offset + i) (memory_write offset data mem) = data ! i"
proof (induction data arbitrary: i rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc x xs)
  show ?case
  proof (cases "i = length xs")
    case True
    then show ?thesis
      by (simp add: memory_write_snoc True nth_append)
  next
    case False
    then have "i < length xs" using snoc.prems by simp
    then show ?thesis
      using snoc.IH[of i] False
      by (simp add: memory_write_snoc nth_append)
  qed
qed

lemma memory_write_read_outside:
  "\<not> (offset \<le> k \<and> k < offset + length data) \<Longrightarrow>
   mem_read_byte k (memory_write offset data mem) = mem_read_byte k mem"
proof (induction data arbitrary: mem rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc x xs)
  show ?case
    using snoc.prems snoc.IH[of mem]
    by (auto simp add: memory_write_snoc)
qed

lemma memory_read_0_64_write_indep:
  assumes lenX: "length X = 32" and lenY: "length Y = 32"
  shows "memory_read 0 64 (memory_write 32 Y (memory_write 0 X mem)) = X @ Y"
proof (rule nth_equalityI)
  show "length (memory_read 0 64 (memory_write 32 Y (memory_write 0 X mem))) = length (X @ Y)"
    by (simp add: lenX lenY)
next
  fix i assume i_bound: "i < length (memory_read 0 64 (memory_write 32 Y (memory_write 0 X mem)))"
  then have i64: "i < 64" by simp
  show "memory_read 0 64 (memory_write 32 Y (memory_write 0 X mem)) ! i = (X @ Y) ! i"
  proof (cases "i < 32")
    case True
    have "memory_read 0 64 (memory_write 32 Y (memory_write 0 X mem)) ! i
            = mem_read_byte i (memory_write 32 Y (memory_write 0 X mem))"
      using i64 by simp
    also have "... = mem_read_byte i (memory_write 0 X mem)"
      using True
      by (simp add: memory_write_read_outside lenY del: memory_write.simps mem_read_byte.simps)
    also have "... = X ! i"
      using True lenX memory_write_read_same[of i X 0 mem] by simp
    also have "... = (X @ Y) ! i"
      using True lenX by (simp add: nth_append)
    finally show ?thesis .
  next
    case False
    then have i32: "i \<ge> 32" by simp
    have "memory_read 0 64 (memory_write 32 Y (memory_write 0 X mem)) ! i
            = mem_read_byte i (memory_write 32 Y (memory_write 0 X mem))"
      using i64 by simp
    also have "... = Y ! (i - 32)"
      using i32 i64 lenY memory_write_read_same[of "i - 32" Y 32 "memory_write 0 X mem"]
      by simp
    also have "... = (X @ Y) ! i"
      using i32 i64 lenX by (simp add: nth_append)
    finally show ?thesis .
  qed
qed

lemma memory_read_write_exact:
  "memory_read offset (length data) (memory_write offset data mem) = data"
proof (rule nth_equalityI)
  show "length (memory_read offset (length data) (memory_write offset data mem)) = length data"
    by simp
next
  fix i assume "i < length (memory_read offset (length data) (memory_write offset data mem))"
  then have i_bound: "i < length data" by simp
  show "memory_read offset (length data) (memory_write offset data mem) ! i = data ! i"
    using i_bound by (simp add: memory_write_read_same del: memory_write.simps mem_read_byte.simps)
qed

lemma length_word_rsplit_evm_word_to_bytes:
  "length (word_rsplit (w :: evm_word) :: 8 word list) = 32"
  by (simp add: length_word_rsplit_exp_size' word_size)

lemma keccak_key_mem_indep:
  "memory_read 0 64 (memory_write 32 (word_rsplit (0 :: evm_word))
     (memory_write 0 (word_rsplit (v :: evm_word)) M))
 = memory_read 0 64 (memory_write 32 (word_rsplit (0 :: evm_word))
     (memory_write 0 (word_rsplit (v :: evm_word)) M'))"
  by (simp add: memory_read_0_64_write_indep length_word_rsplit_evm_word_to_bytes
      del: memory_read.simps memory_write.simps mem_read_byte.simps)


(* Word helpers *)

lemma unat_sum_eq:
  assumes "finite A" and "(\<Sum>i\<in>A. unat (f i :: ('n::len) word)) < 2 ^ LENGTH('n)"
  shows "unat (\<Sum>i\<in>A. f i) = (\<Sum>i\<in>A. unat (f i))"
  using assms
proof (induction)
  case empty
  then show ?case by simp
next
  case (insert x F)
  then show ?case
    using unat_of_nat_len by force
qed

lemma word_sum_member_le:
  fixes f :: "'a \<Rightarrow> ('n::len) word"
  assumes fin: "finite A" and mem: "k \<in> A"
      and no_overflow: "(\<Sum>i\<in>A. unat (f i)) < 2 ^ LENGTH('n)"
    shows "f k \<le> (\<Sum>i\<in>A. f i)"
proof -
  have "unat (f k) \<le> (\<Sum>i\<in>A. unat (f i))"
    using sum.remove[OF fin mem, of "\<lambda>i. unat (f i)"] by simp
  also have "\<dots> = unat (\<Sum>i\<in>A. f i)"
    using unat_sum_eq[OF fin no_overflow] by simp
  finally show ?thesis
    by (simp add: word_le_nat_alt)
qed

lemma unat_no_overflow_add:
  fixes a b :: "256 word"
  assumes "\<not> a > a + b"
  shows "unat (a + b) = unat a + unat b"
proof -
  have le: "a \<le> a + b" using assms by (simp add: not_less)
  show ?thesis using le unat_plus_simple by blast
qed

lemma unat_add_bounded:
  fixes x y :: "256 word" and bound :: nat
  assumes "unat x + unat y \<le> bound" and "bound < 2 ^ LENGTH(256)"
  shows "unat (x + y) = unat x + unat y"
proof -
  have "unat x + unat y < 2 ^ LENGTH(256)" using assms by linarith
  then show ?thesis by (rule unat_add_lem')
qed

lemma mask160_eq:
  "(word_rcat ([255,255,255,255,255,255,255,255,255,255,
                255,255,255,255,255,255,255,255,255,255] :: 8 word list) :: evm_word)
   = mask 160"
  by eval

lemma caller_mask_ucast_id:
  "ucast ((and (word_rcat ([255,255,255,255,255,255,255,255,255,255,
                            255,255,255,255,255,255,255,255,255,255] :: 8 word list))
               (ucast addr)) :: evm_word) = (addr :: address)"
  unfolding mask160_eq
  apply (rule word_eqI)
  apply (auto simp add: word_size bit_simps)
  done

lemma mask160_numeral:
  "(1461501637330902918203684832716283019655932542975 :: evm_word) = mask 160"
  by eval

lemma caller_mask_ucast_id_num:
  "UCAST(256 \<rightarrow> 160)
     (and (1461501637330902918203684832716283019655932542975 :: evm_word)
          (UCAST(160 \<rightarrow> 256) addr)) = addr"
  unfolding mask160_numeral
  apply (rule word_eqI)
  apply (auto simp add: word_size bit_simps)
  done

(* Storage sum helpers *)

lemma sum_storage_upd_zero_le:
  fixes s :: storage and slot :: "256 word"
  assumes no_overflow: "(\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i))) < 2 ^ LENGTH(256)"
  shows "sum_storage (fmupd slot 0 s) \<le> sum_storage s"
proof (cases "slot \<in> fmdom' s")
  case False
  have "sum_storage (fmupd slot 0 s) = (\<Sum>i \<in> insert slot (fmdom' s). the (fmlookup (fmupd slot 0 s) i))"
    by (simp add: sum_storage_def)
  also have "\<dots> = the (fmlookup (fmupd slot 0 s) slot) + (\<Sum>i \<in> fmdom' s. the (fmlookup (fmupd slot 0 s) i))"
    using False by (simp add: sum.insert_if)
  also have "\<dots> = (\<Sum>i \<in> fmdom' s. the (fmlookup s i))"
    using False by (auto intro: sum.cong)
  also have "\<dots> = sum_storage s"
    by (simp add: sum_storage_def)
  finally show ?thesis by simp
next
  case True
  have dom_eq: "fmdom' (fmupd slot 0 s) = fmdom' s"
    using True by (simp add: insert_absorb)
  have nat_sum_le: "(\<Sum>i \<in> fmdom' s. unat (the (fmlookup (fmupd slot 0 s) i)))
                  \<le> (\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i)))"
    by (rule sum_mono) simp
  have new_no_overflow: "(\<Sum>i \<in> fmdom' (fmupd slot 0 s). unat (the (fmlookup (fmupd slot 0 s) i))) < 2 ^ LENGTH(256)"
    unfolding dom_eq using nat_sum_le no_overflow by simp
  have "unat (sum_storage (fmupd slot 0 s)) = (\<Sum>i \<in> fmdom' (fmupd slot 0 s). unat (the (fmlookup (fmupd slot 0 s) i)))"
    unfolding sum_storage_def using unat_sum_eq[OF finite_fmdom' new_no_overflow] .
  also have "\<dots> \<le> (\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i)))"
    unfolding dom_eq using nat_sum_le .
  also have "\<dots> = unat (sum_storage s)"
    unfolding sum_storage_def using unat_sum_eq[OF finite_fmdom' no_overflow] by simp
  finally show ?thesis by (simp add: word_le_nat_alt)
qed

lemma sum_storage_upd_add_le:
  fixes s :: storage and slot v bal :: "256 word" and bound :: nat
  assumes no_overflow: "(\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i))) < 2 ^ LENGTH(256)"
      and bal_def: "bal = (case fmlookup s slot of None \<Rightarrow> 0 | Some val \<Rightarrow> val)"
      and no_wrap: "\<not> bal > bal + v"
      and bank_balance_includes_call_value: "unat (sum_storage s) + unat v \<le> bound"
      and bound_lt: "bound < 2 ^ LENGTH(256)"
  shows "unat (sum_storage (fmupd slot (bal + v) s)) \<le> bound"
proof (cases "slot \<in> fmdom' s")
  case False
  then have lookup_none: "fmlookup s slot = None"
    by (rule fmdom'_notD)
  then have bal0: "bal = 0" using bal_def by simp
  have dom_eq: "fmdom' (fmupd slot (bal + v) s) = insert slot (fmdom' s)"
    by simp
  have "sum_storage (fmupd slot (bal + v) s)
      = (\<Sum>i \<in> insert slot (fmdom' s). the (fmlookup (fmupd slot (bal + v) s) i))"
    unfolding sum_storage_def dom_eq ..
  also have "\<dots> = (bal + v) + (\<Sum>i \<in> fmdom' s. the (fmlookup (fmupd slot (bal + v) s) i))"
    using False by (simp add: sum.insert_if)
  also have "\<dots> = (bal + v) + (\<Sum>i \<in> fmdom' s. the (fmlookup s i))"
    using False by (auto intro: sum.cong)
  also have "\<dots> = v + sum_storage s"
    using bal0 by (simp add: sum_storage_def)
  finally have eq: "sum_storage (fmupd slot (bal + v) s) = v + sum_storage s" .
  have unat_eq: "unat (v + sum_storage s) = unat v + unat (sum_storage s)"
    using unat_add_bounded[of v "sum_storage s" bound] bank_balance_includes_call_value bound_lt
    by presburger
  show ?thesis
    unfolding eq unat_eq
    using bank_balance_includes_call_value by simp
next
  case True
  have dom_eq: "fmdom' (fmupd slot (bal + v) s) = fmdom' s"
    using True by (simp add: insert_absorb)
  have bal_eq: "bal = the (fmlookup s slot)"
    using True bal_def by (auto simp add: fmlookup_dom'_iff split: option.splits)
  have old_split: "(\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i)))
      = unat bal + (\<Sum>i \<in> fmdom' s - {slot}. unat (the (fmlookup s i)))"
    using True bal_eq by (simp add: sum.remove)
  have rest_eq: "(\<Sum>i \<in> fmdom' s - {slot}. unat (the (fmlookup (fmupd slot (bal+v) s) i)))
               = (\<Sum>i \<in> fmdom' s - {slot}. unat (the (fmlookup s i)))"
    by (rule sum.cong[OF refl]) auto
  have new_split: "(\<Sum>i \<in> fmdom' s. unat (the (fmlookup (fmupd slot (bal+v) s) i)))
      = unat (bal + v) + (\<Sum>i \<in> fmdom' s - {slot}. unat (the (fmlookup s i)))"
    using True rest_eq by (simp add: sum.remove)
  have unat_bv: "unat (bal + v) = unat bal + unat v"
    using no_wrap unat_no_overflow_add by simp
  have sum_eq: "(\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i))) + unat v
              = (\<Sum>i \<in> fmdom' s. unat (the (fmlookup (fmupd slot (bal+v) s) i)))"
    unfolding old_split new_split unat_bv by simp
  have sum_unfold: "unat (sum_storage s) = (\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i)))"
    unfolding sum_storage_def using unat_sum_eq[OF finite_fmdom' no_overflow] .
  have new_no_overflow: "(\<Sum>i \<in> fmdom' (fmupd slot (bal+v) s). unat (the (fmlookup (fmupd slot (bal+v) s) i))) < 2 ^ LENGTH(256)"
  proof -
    have step1: "(\<Sum>i \<in> fmdom' (fmupd slot (bal+v) s). unat (the (fmlookup (fmupd slot (bal+v) s) i)))
        = (\<Sum>i \<in> fmdom' s. unat (the (fmlookup (fmupd slot (bal+v) s) i)))"
      by (simp only: dom_eq)
    have step2: "(\<Sum>i \<in> fmdom' s. unat (the (fmlookup (fmupd slot (bal+v) s) i)))
        = (\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i))) + unat v"
      using sum_eq by (rule sym)
    show ?thesis
      unfolding step1 step2
      using sum_unfold bank_balance_includes_call_value bound_lt by linarith
  qed
  have final_eq: "unat (sum_storage (fmupd slot (bal + v) s))
      = (\<Sum>i \<in> fmdom' s. unat (the (fmlookup s i))) + unat v"
    unfolding sum_storage_def dom_eq
    using unat_sum_eq[OF finite_fmdom' new_no_overflow[unfolded dom_eq]] sum_eq
    by simp
  show ?thesis
    unfolding final_eq using sum_unfold bank_balance_includes_call_value by simp
qed

(* Gas-cost helpers *)

(* helper for "continues_to env A B" where A/B are the same state but not
   syntactically equal since their record updates are in a different order *)
lemma continues_refl_eq:
  assumes "\<sigma> = \<sigma>'"
  shows "continues_to env \<sigma> \<sigma>'"
  unfolding assms by (rule continues_refl)

lemma sload_cost_le [simp]:
  "(if is_storage_warm \<sigma> addr key then (G_warmaccess :: nat) else G_coldsload) \<le> G_coldsload"
  by (simp add: gas_cost_defs)

lemma sstore_cost_le [simp]:
  "gas_SSTORE_cost val current orig warm \<le> 22100"
  by (simp add: Let_def)

lemma call_cost_le [simp]:
  "address_access_cost \<sigma> addr
     + (if v = 0 then 0 else G_callvalue)
     + (if v \<noteq> 0 \<and> is_empty_account (get_account \<sigma> addr) then G_newaccount else 0)
     + memory_expansion_cost (Memory_size \<sigma>)
         (max (required_memory_size o1 (unat (0 :: evm_word)))
              (required_memory_size o2 (unat (0 :: evm_word))))
   \<le> 36600"
  by (simp add: gas_cost_defs)

lemma call_cost_le_mem0 [simp]:
  "address_access_cost \<sigma> addr
     + (if v = 0 then 0 else G_callvalue)
     + (if v \<noteq> 0 \<and> is_empty_account (get_account \<sigma> addr) then G_newaccount else 0)
     + memory_expansion_cost (Memory_size \<sigma>) 0
   \<le> 36600"
  using call_cost_le[of \<sigma> addr v 0 0] by simp

lemma call_cost_le_req0 [simp]:
  "address_access_cost \<sigma> addr
     + (if v = 0 then 0 else G_callvalue)
     + (if v \<noteq> 0 \<and> is_empty_account (get_account \<sigma> addr) then G_newaccount else 0)
     + memory_expansion_cost (Memory_size \<sigma>) (required_memory_size offset 0)
   \<le> 36600"
  using call_cost_le[of \<sigma> addr v offset offset] by simp

lemma gas_left_after_cost:
  fixes gas0 cost stipend margin :: nat
  assumes "cost \<le> 36600" and "36600 + margin \<le> gas0"
  shows "margin \<le> gas0 - cost + stipend"
  using assms by linarith

definition returndatacopy_extra_cost :: "8 word list \<Rightarrow> gas" where
  "returndatacopy_extra_cost rdata =
     G_copy * ((length rdata + 31) div 32) + memory_cost (required_memory_size 0 (length rdata))"

lemma returndatacopy_extra_cost_nil [simp]:
  "returndatacopy_extra_cost [] = 0"
  by (simp add: returndatacopy_extra_cost_def)

lemma returndatacopy_cost_general:
  fixes n :: nat
  shows "G_verylow + G_copy * ((n + 31) div 32) + memory_expansion_cost m (required_memory_size 0 n)
       \<le> G_verylow + G_copy * ((n + 31) div 32) + memory_cost (required_memory_size 0 n)"
  using memory_expansion_cost_bound[of m "required_memory_size 0 n"] by simp

(* State helpers *)
lemma set_nonce_gas_mem_indep:
  "set_nonce (\<sigma>\<lparr>Gas := g, Memory_size := m\<rparr>) addr n = (set_nonce \<sigma> addr n)\<lparr>Gas := g, Memory_size := m\<rparr>"
  by simp

lemma set_account_gas_mem_indep:
  "set_account (\<sigma>\<lparr>Gas := g, Memory_size := m\<rparr>) addr acc = (set_account \<sigma> addr acc)\<lparr>Gas := g, Memory_size := m\<rparr>"
  by simp

lemma set_balance_gas_mem_indep:
  "set_balance (\<sigma>\<lparr>Gas := g, Memory_size := m\<rparr>) addr bal = (set_balance \<sigma> addr bal)\<lparr>Gas := g, Memory_size := m\<rparr>"
  by simp

lemma get_storage_slot_Accounts_indep:
  "Accounts \<sigma>' = Accounts \<sigma> \<Longrightarrow> get_storage_slot \<sigma>' addr key = get_storage_slot \<sigma> addr key"
  by simp

lemma get_account_Accounts_indep:
  "Accounts \<sigma>' = Accounts \<sigma> \<Longrightarrow> get_account \<sigma>' addr = get_account \<sigma> addr"
  by simp

lemma get_account_balance_set_storage_slot_indep:
  "Balance (get_account (set_storage_slot \<sigma> addr slot val) addr2) = Balance (get_account \<sigma> addr2)"
  by (auto simp add: Let_def)

lemma set_storage_slot_memory_size_indep:
  "Memory_size (set_storage_slot \<sigma> addr slot val) = Memory_size \<sigma>"
  by (simp add: Let_def)

lemma set_storage_slot_call_depth_indep:
  "Call_depth (set_storage_slot \<sigma> addr slot val) = Call_depth \<sigma>"
  by (simp add: Let_def)

lemma set_storage_slot_accounts_eq:
  "Accounts (set_storage_slot \<sigma> addr slot val)
 = fmupd addr ((get_account \<sigma> addr)\<lparr>Storage := fmupd slot val (Storage (get_account \<sigma> addr))\<rparr>) (Accounts \<sigma>)"
  by (simp add: Let_def)



(* CREATE / CODECOPY helpers *)

lemma create_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0xf0"
      and stack_eq:  "Stack \<sigma> = value # offset # mlength # stk'"
      and off_def:   "off = unat offset"
      and len_def:   "len = unat mlength"
      and cost_def:  "cost = G_create + 2 * ((len + 31) div 32)
                            + memory_expansion_cost (Memory_size \<sigma>) (required_memory_size off len)"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and mem_size'_def: "mem_size' = max (Memory_size \<sigma>) (required_memory_size off len)"
      and init_code_def: "init_code = memory_read off len (Memory \<sigma>)"
      and caller_def:    "caller = Current_address env"
      and caller_account_def: "caller_account = get_account \<sigma> caller"
      and caller_nonce_def:   "caller_nonce = Nonce caller_account"
      and caller_balance_def: "caller_balance = Balance caller_account"
      and new_address_def: "new_address = compute_create_addr caller caller_nonce"
      and initcode_ok: "initcode_size_ok (Schedule env) len"
      and depth_ok:    "Call_depth \<sigma> < 1024"
      and balance_ok:  "value \<le> caller_balance"
      and target_account_def: "target_account = get_account \<sigma> new_address"
      and new_address_neq: "caller \<noteq> new_address"
      and no_collision: "\<not> (case Code target_account of Some c \<Rightarrow> length (IArray.list_of c) > 0 | None \<Rightarrow> False)"
      and no_nonce_collision: "Nonce target_account = 0"
      and not_static: "\<not> Static_call env"
      and \<sigma>_nonce_def: "\<sigma>_nonce = set_nonce (\<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>)
                                              caller (caller_nonce + 1)"
      and new_contract_account_def:
            "new_contract_account = empty_account\<lparr> Nonce := 1, Balance := value, Code := None \<rparr>"
      and \<sigma>_created_def: "\<sigma>_created = set_account \<sigma>_nonce new_address new_contract_account"
      and \<sigma>_bal_def: "\<sigma>_bal = set_balance (set_balance \<sigma>_created caller (caller_balance - value))
                                             new_address value"
      and new_env_def: "new_env = env\<lparr>
                           Current_address := new_address,
                           Code_address := new_address,
                           Caller_address := caller,
                           Call_value := value,
                           Call_data := [],
                           Executing_code := IArray init_code
                         \<rparr>"
      and forwarded_gas_def:   "forwarded_gas = (Gas \<sigma> - cost) - ((Gas \<sigma> - cost) div 64)"
      and caller_gas_after_def: "caller_gas_after = (Gas \<sigma> - cost) - forwarded_gas"
      and call_frame_def: "call_frame = \<lparr>
                              Saved_state = \<sigma>_bal\<lparr> Memory_size := mem_size', Stack := stk',
                                                    Gas := caller_gas_after \<rparr>,
                              Saved_env = env,
                              Return_offset = 0,
                              Return_size = 0,
                              Call_type = CreateOp new_address
                            \<rparr>"
      and callee_state_def: "callee_state = (Saved_state call_frame)\<lparr>
                                Pc := 0,
                                Stack := [],
                                Memory := fmempty,
                                Memory_size := 0,
                                Return_data := [],
                                Call_depth := Call_depth (Saved_state call_frame) + 1,
                                Gas := forwarded_gas,
                                Accessed_addresses :=
                                  insert caller (insert new_address
                                    (Accessed_addresses (Saved_state call_frame)))
                              \<rparr>"
  shows "step env \<sigma> = Call new_env callee_state call_frame"
proof -
  have decode: "get_current_instruction env \<sigma> = Some CREATE"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec CREATE env \<sigma> = cost"
    using stack_eq cost_def off_def len_def
    by (simp add: Let_def)

  have avail: "available (Schedule env) CREATE = True"
    by simp

  have warm_eq: "\<And>X :: exec_state. \<And>a b :: address. mark_address_warm (mark_address_warm X a) b
               = X\<lparr>Accessed_addresses := insert a (insert b (Accessed_addresses X))\<rparr>"
    by (simp add: insert_commute)

  have consume_eq: "CREATE_op env \<sigma> =
      (case Stack (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) of
         value # offset # mlength # rest_stack \<Rightarrow>
           let off = unat offset; len = unat mlength;
               init_code = memory_read off len (Memory (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>));
               new_memory_size = required_memory_size off len;
               updated_mem_size = max (Memory_size (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)) new_memory_size;
               \<sigma>_mem = (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)\<lparr>Memory_size := updated_mem_size\<rparr>;
               caller = Current_address env;
               caller_account = get_account \<sigma>_mem caller;
               caller_nonce = Nonce caller_account;
               caller_balance = Balance caller_account;
               new_address = compute_create_addr caller caller_nonce;
               depth_ok = call_depth_check \<sigma>_mem;
               initcode_ok = initcode_size_ok (Schedule env) len;
               balance_ok = caller_balance \<ge> value;
               target_account = get_account \<sigma>_mem new_address;
               has_code = (case Code target_account of
                             Some c \<Rightarrow> length (IArray.list_of c) > 0 | None \<Rightarrow> False);
               collision = has_code \<or> Nonce target_account \<noteq> 0;
               can_create = depth_ok \<and> balance_ok \<and> \<not>collision
           in if \<not>initcode_ok then invalid_result (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)
              else if \<not>can_create then
                let \<sigma>_nonce' = set_nonce \<sigma>_mem caller (caller_nonce + 1);
                    \<sigma>_warm = \<sigma>_nonce'\<lparr>Accessed_addresses :=
                                          insert new_address (Accessed_addresses \<sigma>_nonce')\<rparr>
                in Continue (\<sigma>_warm\<lparr>Stack := 0 # rest_stack, Pc := Pc \<sigma>_nonce' + 1,
                                     Return_data := []\<rparr>)
              else
                let \<sigma>_nonce' = set_nonce \<sigma>_mem caller (caller_nonce + 1);
                    new_contract_account = empty_account\<lparr> Nonce := 1, Balance := value, Code := None \<rparr>;
                    \<sigma>_created' = set_account \<sigma>_nonce' new_address new_contract_account;
                    \<sigma>_bal' = set_balance (set_balance \<sigma>_created' caller (caller_balance - value))
                               new_address value;
                    new_env' = env\<lparr> Current_address := new_address, Code_address := new_address,
                                     Caller_address := caller, Call_value := value,
                                     Call_data := [], Executing_code := IArray init_code \<rparr>;
                    available_gas = Gas \<sigma>_bal';
                    forwarded_gas' = available_gas - (available_gas div 64);
                    caller_gas_after' = available_gas - forwarded_gas';
                    call_frame' = \<lparr> Saved_state = \<sigma>_bal'\<lparr>Stack := rest_stack, Gas := caller_gas_after'\<rparr>,
                                     Saved_env = env, Return_offset = 0, Return_size = 0,
                                     Call_type = CreateOp new_address \<rparr>;
                    callee_state' = (Saved_state call_frame')\<lparr>
                                       Pc := 0, Stack := [], Memory := fmempty, Memory_size := 0,
                                       Return_data := [],
                                       Call_depth := Call_depth (Saved_state call_frame') + 1,
                                       Gas := forwarded_gas',
                                       Accessed_addresses :=
                                         insert caller (insert new_address
                                           (Accessed_addresses (Saved_state call_frame'))) \<rparr>
                in Call new_env' callee_state' call_frame'
       | _ \<Rightarrow> invalid_result (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>))"
    unfolding CREATE_op.simps consume_gas.simps avail
    apply (subst gas_eq)
    by (auto simp add: Let_def stack_eq gas_ok warm_eq insert_commute)

  have guards: "initcode_size_ok (Schedule env) len \<and> call_depth_check (\<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>)
                 \<and> Balance (get_account \<sigma> caller) \<ge> value
                 \<and> \<not> ((case Code (get_account \<sigma> new_address) of
                          Some c \<Rightarrow> length (IArray.list_of c) > 0 | None \<Rightarrow> False)
                        \<or> Nonce (get_account \<sigma> new_address) \<noteq> 0)"
    using initcode_ok depth_ok balance_ok no_collision no_nonce_collision
          caller_def caller_account_def caller_balance_def
          new_address_def target_account_def
    by simp

  have caller_fold: "Current_address env = caller"
    using caller_def by simp

  have get_account_gas_indep': "\<And>g x. get_account (\<sigma>\<lparr>Gas := g\<rparr>) x = get_account \<sigma> x"
    by simp

  have caller_account_fold: "get_account \<sigma> caller = caller_account"
    using caller_account_def by simp

  have caller_nonce_fold: "Nonce caller_account = caller_nonce"
    using caller_nonce_def by simp

  have caller_balance_fold: "Balance caller_account = caller_balance"
    using caller_balance_def by simp

  have new_address_fold: "compute_create_addr caller caller_nonce = new_address"
    using new_address_def by simp

  have off_fold: "unat offset = off"
    using off_def by simp

  have len_fold: "unat mlength = len"
    using len_def by simp

  have cost_fold: "G_create + 2 * ((len + 31) div 32)
                     + memory_expansion_cost (Memory_size \<sigma>) (required_memory_size off len) = cost"
    using cost_def by simp

  have mem_size'_fold: "max (Memory_size \<sigma>) (required_memory_size off len) = mem_size'"
    using mem_size'_def by simp

  have init_code_fold: "memory_read off len (Memory \<sigma>) = init_code"
    using init_code_def by simp
  have stack_split: "Stack (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) = value # offset # mlength # stk'"
    by (simp add: stack_eq)

  have case_branch: "CREATE_op env \<sigma> =
      (let \<sigma>_nonce' = set_nonce ((\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)\<lparr>Memory_size := mem_size'\<rparr>)
                                  caller (caller_nonce + 1);
           new_contract_account' = empty_account\<lparr> Nonce := 1, Balance := value, Code := None \<rparr>;
           \<sigma>_created' = set_account \<sigma>_nonce' new_address new_contract_account';
           \<sigma>_bal' = set_balance (set_balance \<sigma>_created' caller (caller_balance - value))
                      new_address value;
           new_env' = env\<lparr> Current_address := new_address, Code_address := new_address,
                            Caller_address := caller, Call_value := value,
                            Call_data := [], Executing_code := IArray init_code \<rparr>;
           forwarded_gas' = Gas \<sigma>_bal' - (Gas \<sigma>_bal' div 64);
           caller_gas_after' = Gas \<sigma>_bal' - forwarded_gas';
           call_frame' = \<lparr> Saved_state = \<sigma>_bal'\<lparr>Stack := stk', Gas := caller_gas_after'\<rparr>,
                            Saved_env = env, Return_offset = 0, Return_size = 0,
                            Call_type = CreateOp new_address \<rparr>;
           callee_state' = (Saved_state call_frame')\<lparr>
                              Pc := 0, Stack := [], Memory := fmempty, Memory_size := 0,
                              Return_data := [],
                              Call_depth := Call_depth (Saved_state call_frame') + 1,
                              Gas := forwarded_gas',
                              Accessed_addresses :=
                                insert caller (insert new_address
                                  (Accessed_addresses (Saved_state call_frame'))) \<rparr>
       in Call new_env' callee_state' call_frame')"
    apply (simp only: consume_eq)
    apply (simp only: stack_split list.case)
    using guards initcode_ok
    by (simp add: Let_def get_account_gas_indep' get_account_gas_mem_indep
        off_fold len_fold cost_fold mem_size'_fold init_code_fold
        caller_fold caller_account_fold caller_nonce_fold caller_balance_fold
        new_address_fold
        del: get_account.simps set_nonce.simps set_account.simps set_balance.simps
             required_memory_size.simps memory_expansion_cost.simps memory_cost.simps
             memory_read.simps)
  have s1: "set_nonce ((\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)\<lparr>Memory_size := mem_size'\<rparr>) caller (caller_nonce + 1)
          = \<sigma>_nonce"
    by (simp add: \<sigma>_nonce_def)

  have s2: "set_account \<sigma>_nonce new_address (empty_account\<lparr> Nonce := 1, Balance := value, Code := None \<rparr>)
          = \<sigma>_created"
    by (simp add: s1 \<sigma>_created_def new_contract_account_def)

  have s3: "set_balance (set_balance \<sigma>_created caller (caller_balance - value)) new_address value
          = \<sigma>_bal"
    by (simp add: s2 \<sigma>_bal_def)

  have s4: "env\<lparr> Current_address := new_address, Code_address := new_address,
                  Caller_address := caller, Call_value := value,
                  Call_data := [], Executing_code := IArray init_code \<rparr>
          = new_env"
    by (simp add: new_env_def)

  have gas_bal_eq: "Gas \<sigma>_bal = Gas \<sigma> - cost"
    by (simp add: \<sigma>_bal_def \<sigma>_created_def \<sigma>_nonce_def)

  have mem_bal_eq: "Memory_size \<sigma>_bal = mem_size'"
    by (simp add: \<sigma>_bal_def \<sigma>_created_def \<sigma>_nonce_def)

  have s5: "Gas \<sigma>_bal - (Gas \<sigma>_bal div 64) = forwarded_gas"
    by (simp add: forwarded_gas_def gas_bal_eq)

  have s6: "Gas \<sigma>_bal - forwarded_gas = caller_gas_after"
    by (simp add: caller_gas_after_def forwarded_gas_def gas_bal_eq)

  have s7: "\<lparr> Saved_state = \<sigma>_bal\<lparr>Stack := stk', Gas := caller_gas_after\<rparr>,
              Saved_env = env, Return_offset = 0, Return_size = 0,
              Call_type = CreateOp new_address \<rparr>
          = call_frame"
    by (simp add: call_frame_def mem_bal_eq)

  have s8: "(Saved_state call_frame)\<lparr>
               Pc := 0, Stack := [], Memory := fmempty, Memory_size := 0,
               Return_data := [],
               Call_depth := Call_depth (Saved_state call_frame) + 1,
               Gas := forwarded_gas,
               Accessed_addresses :=
                 insert caller (insert new_address
                   (Accessed_addresses (Saved_state call_frame))) \<rparr>
          = callee_state"
    by (simp add: callee_state_def)

  have result: "CREATE_op env \<sigma> = Call new_env callee_state call_frame"
    by (simp only: case_branch Let_def s1 s2 s3 s4 s5 s6 s7 s8)

  show ?thesis
    using code_eq pc_ok decode byte_eq result not_static
    by (simp add: Let_def)
qed

(* Failure case 1: initcode too large -> FInvalid *)
lemma create_step_invalid:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0xf0"
      and stack_eq:  "Stack \<sigma> = value # offset # mlength # stk'"
      and not_static: "\<not> Static_call env"
      and off_def:   "off = unat offset"
      and len_def:   "len = unat mlength"
      and cost_def:  "cost = G_create + 2 * ((len + 31) div 32)
                            + memory_expansion_cost (Memory_size \<sigma>) (required_memory_size off len)"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and not_initcode_ok: "\<not> initcode_size_ok (Schedule env) len"
  shows "step env \<sigma> = Done (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) FInvalid"
proof -
  have decode: "get_current_instruction env \<sigma> = Some CREATE"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec CREATE env \<sigma> = cost"
    using stack_eq cost_def off_def len_def
    by (simp add: Let_def)

  have result: "CREATE_op env \<sigma> = Done (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) FInvalid"
    using stack_eq gas_ok gas_eq off_def len_def not_initcode_ok
    by (simp add: Let_def)

  show ?thesis
    using code_eq pc_ok decode byte_eq result not_static
    by (simp add: Let_def)
qed

(* Failure case 2: initcode size is fine but because call depth limit,
   insufficient balance, or an address collision.
   Gas is still consumed, the nonce is still bumped, and the target address
   is warmed, but execution just Continue's with 0 pushed. *)
lemma create_step_fail:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0xf0"
      and stack_eq:  "Stack \<sigma> = value # offset # mlength # stk'"
      and not_static: "\<not> Static_call env"
      and off_def:   "off = unat offset"
      and len_def:   "len = unat mlength"
      and cost_def:  "cost = G_create + 2 * ((len + 31) div 32)
                            + memory_expansion_cost (Memory_size \<sigma>) (required_memory_size off len)"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
      and mem_size'_def: "mem_size' = max (Memory_size \<sigma>) (required_memory_size off len)"
      and initcode_ok: "initcode_size_ok (Schedule env) len"
      and caller_def:    "caller = Current_address env"
      and caller_account_def: "caller_account = get_account \<sigma> caller"
      and caller_nonce_def:   "caller_nonce = Nonce caller_account"
      and caller_balance_def: "caller_balance = Balance caller_account"
      and new_address_def: "new_address = compute_create_addr caller caller_nonce"
      and target_account_def: "target_account = get_account \<sigma> new_address"
      and fail_cond: "\<not> (Call_depth \<sigma> < 1024 \<and> value \<le> caller_balance
                          \<and> \<not> ((case Code target_account of Some c \<Rightarrow> length (IArray.list_of c) > 0 | None \<Rightarrow> False)
                                \<or> Nonce target_account \<noteq> 0))"
      and \<sigma>_nonce_def: "\<sigma>_nonce = set_nonce \<sigma> caller (caller_nonce + 1)"
  shows "step env \<sigma> =
           Continue (\<sigma>_nonce\<lparr>
                        Memory_size := mem_size',
                        Gas := Gas \<sigma> - cost,
                        Stack := 0 # stk',
                        Pc := Pc \<sigma> + 1,
                        Return_data := [],
                        Accessed_addresses := insert new_address (Accessed_addresses \<sigma>_nonce)
                      \<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some CREATE"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec CREATE env \<sigma> = cost"
    using stack_eq cost_def off_def len_def
    by (simp add: Let_def)

  have can_create_false: "\<not> (Call_depth (\<sigma>\<lparr>Gas := Gas \<sigma> - cost, Memory_size := mem_size'\<rparr>) < 1024
                              \<and> value \<le> Balance (get_account \<sigma> caller)
                              \<and> \<not> ((case Code (get_account \<sigma> new_address) of
                                       Some c \<Rightarrow> length (IArray.list_of c) > 0 | None \<Rightarrow> False)
                                     \<or> Nonce (get_account \<sigma> new_address) \<noteq> 0))"
    using fail_cond caller_def caller_account_def caller_balance_def
          new_address_def target_account_def
    by simp

  have avail: "available (Schedule env) CREATE = True"
    by simp

  have warm_eq: "\<And>X :: exec_state. \<And>a b :: address. mark_address_warm (mark_address_warm X a) b
               = X\<lparr>Accessed_addresses := insert a (insert b (Accessed_addresses X))\<rparr>"
    by (simp add: insert_commute)

  have consume_eq: "CREATE_op env \<sigma> =
      (case Stack (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) of
         value # offset # mlength # rest_stack \<Rightarrow>
           let off = unat offset; len = unat mlength;
               init_code = memory_read off len (Memory (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>));
               new_memory_size = required_memory_size off len;
               updated_mem_size = max (Memory_size (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)) new_memory_size;
               \<sigma>_mem = (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)\<lparr>Memory_size := updated_mem_size\<rparr>;
               caller = Current_address env;
               caller_account = get_account \<sigma>_mem caller;
               caller_nonce = Nonce caller_account;
               caller_balance = Balance caller_account;
               new_address = compute_create_addr caller caller_nonce;
               depth_ok = call_depth_check \<sigma>_mem;
               initcode_ok = initcode_size_ok (Schedule env) len;
               balance_ok = caller_balance \<ge> value;
               target_account = get_account \<sigma>_mem new_address;
               has_code = (case Code target_account of
                             Some c \<Rightarrow> length (IArray.list_of c) > 0 | None \<Rightarrow> False);
               collision = has_code \<or> Nonce target_account \<noteq> 0;
               can_create = depth_ok \<and> balance_ok \<and> \<not>collision
           in if \<not>initcode_ok then invalid_result (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)
              else if \<not>can_create then
                let \<sigma>_nonce' = set_nonce \<sigma>_mem caller (caller_nonce + 1);
                    \<sigma>_warm = \<sigma>_nonce'\<lparr>Accessed_addresses :=
                                          insert new_address (Accessed_addresses \<sigma>_nonce')\<rparr>
                in Continue (\<sigma>_warm\<lparr>Stack := 0 # rest_stack, Pc := Pc \<sigma>_nonce' + 1,
                                     Return_data := []\<rparr>)
              else
                let \<sigma>_nonce' = set_nonce \<sigma>_mem caller (caller_nonce + 1);
                    new_contract_account = empty_account\<lparr> Nonce := 1, Balance := value, Code := None \<rparr>;
                    \<sigma>_created' = set_account \<sigma>_nonce' new_address new_contract_account;
                    \<sigma>_bal' = set_balance (set_balance \<sigma>_created' caller (caller_balance - value))
                               new_address value;
                    new_env' = env\<lparr> Current_address := new_address, Code_address := new_address,
                                     Caller_address := caller, Call_value := value,
                                     Call_data := [], Executing_code := IArray init_code \<rparr>;
                    available_gas = Gas \<sigma>_bal';
                    forwarded_gas' = available_gas - (available_gas div 64);
                    caller_gas_after' = available_gas - forwarded_gas';
                    call_frame' = \<lparr> Saved_state = \<sigma>_bal'\<lparr>Stack := rest_stack, Gas := caller_gas_after'\<rparr>,
                                     Saved_env = env, Return_offset = 0, Return_size = 0,
                                     Call_type = CreateOp new_address \<rparr>;
                    callee_state' = (Saved_state call_frame')\<lparr>
                                       Pc := 0, Stack := [], Memory := fmempty, Memory_size := 0,
                                       Return_data := [],
                                       Call_depth := Call_depth (Saved_state call_frame') + 1,
                                       Gas := forwarded_gas',
                                       Accessed_addresses :=
                                         insert caller (insert new_address
                                           (Accessed_addresses (Saved_state call_frame'))) \<rparr>
                in Call new_env' callee_state' call_frame'
       | _ \<Rightarrow> invalid_result (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>))"
    unfolding CREATE_op.simps consume_gas.simps avail
    apply (subst gas_eq)
    by (auto simp add: Let_def stack_eq gas_ok warm_eq insert_commute)

  have get_account_gas_indep': "\<And>g x. get_account (\<sigma>\<lparr>Gas := g\<rparr>) x = get_account \<sigma> x"
    by simp

  have caller_fold: "Current_address env = caller"
    using caller_def by simp

  have caller_account_fold: "get_account \<sigma> caller = caller_account"
    using caller_account_def by simp

  have caller_nonce_fold: "Nonce caller_account = caller_nonce"
    using caller_nonce_def by simp

  have caller_balance_fold: "Balance caller_account = caller_balance"
    using caller_balance_def by simp

  have new_address_fold: "compute_create_addr caller caller_nonce = new_address"
    using new_address_def by simp

  have off_fold: "unat offset = off"
    using off_def by simp

  have len_fold: "unat mlength = len"
    using len_def by simp

  have cost_fold: "G_create + 2 * ((len + 31) div 32)
                     + memory_expansion_cost (Memory_size \<sigma>) (required_memory_size off len) = cost"
    using cost_def by simp

  have mem_size'_fold: "max (Memory_size \<sigma>) (required_memory_size off len) = mem_size'"
    using mem_size'_def by simp
  have stack_split: "Stack (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>) = value # offset # mlength # stk'"
    using stack_eq by simp

  have result: "CREATE_op env \<sigma> =
           Continue (\<sigma>_nonce\<lparr>
                        Memory_size := mem_size',
                        Gas := Gas \<sigma> - cost,
                        Stack := 0 # stk',
                        Pc := Pc \<sigma> + 1,
                        Return_data := [],
                        Accessed_addresses := insert new_address (Accessed_addresses \<sigma>_nonce)
                      \<rparr>)"
    unfolding consume_eq stack_split \<sigma>_nonce_def
    using initcode_ok can_create_false
    by (simp add: Let_def get_account_gas_indep' get_account_gas_mem_indep
        set_nonce_gas_mem_indep off_fold len_fold cost_fold mem_size'_fold
        caller_fold caller_account_fold caller_nonce_fold caller_balance_fold
        new_address_fold
        del: get_account.simps required_memory_size.simps memory_expansion_cost.simps
             memory_cost.simps memory_read.simps)

  show ?thesis
    using code_eq pc_ok decode byte_eq result not_static
    by (simp add: Let_def)
qed

lemma codecopy_step:
  assumes code_eq:  "get_current_code env \<sigma> = code"
      and pc_ok:     "\<not> IArray.length code \<le> Pc \<sigma>"
      and byte_eq:   "IArray.list_of code ! Pc \<sigma> = 0x39"
      and stack_eq:  "Stack \<sigma> = dest_offset # code_offset # sz # rest"
      and slice_def: "code_slice = take (unat sz) (drop (unat code_offset) (IArray.list_of code))"
      and enough_bytes: "unat code_offset + unat sz \<le> length (IArray.list_of code)"
      and cost_def:  "cost = G_verylow + G_copy * ((unat sz + 31) div 32)
                             + memory_expansion_cost (Memory_size \<sigma>)
                                 (required_memory_size (unat dest_offset) (unat sz))"
      and gas_ok:    "Gas \<sigma> \<ge> cost"
  shows "step env \<sigma> = Continue (\<sigma>\<lparr>Stack := rest,
                     Memory := memory_write (unat dest_offset) code_slice (Memory \<sigma>),
                     Memory_size := max (Memory_size \<sigma>) (required_memory_size (unat dest_offset) (unat sz)),
                     Gas := Gas \<sigma> - cost, Pc := Pc \<sigma> + 1\<rparr>)"
proof -
  have decode: "get_current_instruction env \<sigma> = Some CODECOPY"
    using code_eq pc_ok byte_eq
    unfolding get_current_instruction_def
    by simp

  have gas_eq: "gas_exec CODECOPY env \<sigma> = cost"
    using stack_eq cost_def
    by (simp add: Let_def)

  have exec_code_eq: "Executing_code env = code"
    using code_eq by simp

  have slice_len: "\<not> length code_slice < unat sz"
    using slice_def enough_bytes by simp

  have min_ge: "\<not> min (length (IArray.list_of code) - unat code_offset) (unat sz) < unat sz"
    using enough_bytes by simp

  have min_eq: "min (length (IArray.list_of code) - unat code_offset) (unat sz) = unat sz"
    using min_ge by linarith

  have stack_gas_indep: "\<And>\<tau> g. Stack (\<tau>\<lparr>Gas := g\<rparr>) = Stack \<tau>"
    by simp
  have result: "execute_mnemonic CODECOPY env \<sigma> =
        Continue (\<sigma>\<lparr>Stack := rest,
                     Memory := memory_write (unat dest_offset) code_slice (Memory \<sigma>),
                     Memory_size := max (Memory_size \<sigma>) (required_memory_size (unat dest_offset) (unat sz)),
                     Gas := Gas \<sigma> - cost\<rparr>)"
    apply (simp only: execute_mnemonic_def)
    apply (simp only: CODECOPY_op.simps consume_gas.simps available.simps gas_eq)
    apply (auto simp add: Let_def gas_ok stack_gas_indep stack_eq exec_code_eq slice_def slice_len min_eq)
    using enough_bytes
    apply linarith
    done

  show ?thesis
    using code_eq pc_ok decode result byte_eq
    by (simp add: Let_def)
qed

end
