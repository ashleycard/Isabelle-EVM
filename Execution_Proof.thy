theory Execution_Proof
imports EVM_Execution
begin
(* every opcode decreases gas, for termination of exec loop*)

section \<open>Basic gas lemmas\<close>

lemma Stack_update_gas: "Stack (\<sigma>\<lparr>Gas := g\<rparr>) = Stack \<sigma>"
  by (cases \<sigma>) simp

lemma Gas_update_simp:
  "evm_state.Gas (\<sigma>\<lparr>Gas := g, Stack := s, Memory := m, Memory_size := ms\<rparr>) = g"
  by(cases \<sigma>) simp


lemma memory_cost_nonneg: "memory_cost n \<ge> 0"
  by simp

lemma memory_expansion_cost_nonneg: "memory_expansion_cost old new \<ge> 0"
  by simp

lemma gas_CALLDATACOPY_nonneg:
  "gas_CALLDATACOPY env \<sigma> \<ge> 0"
  by (simp add: memory_expansion_cost_nonneg
               split: list.splits)

lemma memory_cost_mono:
  "a \<le> b \<Longrightarrow> memory_cost a \<le> memory_cost b"
  apply (auto simp add: Let_def)
  by (simp add: add_le_mono div_le_mono mult_le_mono)

lemma memory_expansion_cost_bound:
  "memory_expansion_cost old new \<le> memory_cost new"
  by (simp add: memory_cost_mono)

lemma gas_CALLDATACOPY_pos2:
  "Stack \<sigma> = a # b # len # c \<Longrightarrow> gas_CALLDATACOPY env \<sigma> \<ge> 3"
  by (simp add: G_verylow_def G_copy_def Let_def
               memory_expansion_cost_bound split: list.splits)
lemma memory_cost_sub_bound:
  "(if new \<le> old then 0 else memory_cost new - memory_cost old) \<ge> 0"
  by simp

lemma calldatacopy_cost_pos:
  "3 + 3 * ((unat len + 31) div 32) +
   (if new_mem \<le> old_mem then 0 else memory_cost new_mem - memory_cost old_mem) > 0"
  by simp
lemma gas_CALLDATACOPY_G_verylow_bound:
  "\<forall> dest src len rest. Stack \<sigma> = dest # src # len # rest \<Longrightarrow>
   gas_CALLDATACOPY env \<sigma> \<ge> G_verylow"
  by (auto simp add: G_verylow_def Let_def
               split: list.splits)
lemma list_case_3_rewrite:
  "(case xs of x1 # x2 # x3 # rest \<Rightarrow> f x1 x2 x3 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 3 then f (xs ! 0) (xs ! 1) (xs ! 2) (drop 3 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)") auto

lemma list_case_2_rewrite:
  "(case xs of x1 # x2 # rest \<Rightarrow> f x1 x2 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 2 then f (xs ! 0) (xs ! 1) (drop 2 xs) else g)"
  by (cases xs; cases "tl xs") auto

lemma list_case_1_rewrite:
  "(case xs of x1 # rest \<Rightarrow> f x1 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 1 then f (xs ! 0) (drop 1 xs) else g)"
  by (cases xs) auto

lemma list_case_4_rewrite:
  "(case xs of x1 # x2 # x3 # x4 # rest \<Rightarrow> f x1 x2 x3 x4 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 4 then f (xs ! 0) (xs ! 1) (xs ! 2) (xs ! 3) (drop 4 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))") auto

lemma length_ge_1_obtain:
  assumes "length xs \<ge> 1"
  obtains x1 rest where "xs = x1 # rest"
  using assms by (cases xs) auto

lemma length_ge_2_obtain:
  assumes "length xs \<ge> 2"
  obtains x1 x2 rest where "xs = x1 # x2 # rest"
  using assms by (cases xs; cases "tl xs") auto

lemma length_ge_4_obtain:
  assumes "length xs \<ge> 4"
  obtains x1 x2 x3 x4 rest where "xs = x1 # x2 # x3 # x4 # rest"
  using assms by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))") auto

lemma list_case_6_rewrite:
  "(case xs of x1 # x2 # x3 # x4 # x5 # x6 # rest \<Rightarrow> f x1 x2 x3 x4 x5 x6 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 6 then f (xs ! 0) (xs ! 1) (xs ! 2) (xs ! 3) (xs ! 4) (xs ! 5) (drop 6 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))";
      cases "tl (tl (tl (tl xs)))"; cases "tl (tl (tl (tl (tl xs))))") auto

lemma length_ge_6_obtain:
  assumes "length xs \<ge> 6"
  obtains x1 x2 x3 x4 x5 x6 rest where "xs = x1 # x2 # x3 # x4 # x5 # x6 # rest"
  using assms by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))";
      cases "tl (tl (tl (tl xs)))"; cases "tl (tl (tl (tl (tl xs))))") auto

lemma stack_gas_simps [simp]:
  "Stack (\<sigma>\<lparr>Gas := g\<rparr>) = Stack \<sigma>"
  "Memory (\<sigma>\<lparr>Gas := g\<rparr>) = Memory \<sigma>"
  "Memory_size (\<sigma>\<lparr>Gas := g\<rparr>) = Memory_size \<sigma>"
  by (cases \<sigma>; simp)+
lemma length_ge_3_obtain:
  assumes "length xs \<ge> 3"
  obtains x1 x2 x3 rest where "xs = x1 # x2 # x3 # rest"
  using assms by (cases xs; cases "tl xs"; cases "tl (tl xs)") auto

lemma gas_CALLDATACOPY_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 3"
  shows "gas_CALLDATACOPY env \<sigma> \<ge> 3"
proof -
  obtain a b len c where "Stack \<sigma> = a # b # len # c"
    using assms length_ge_3_obtain by blast
  then show ?thesis using gas_CALLDATACOPY_pos2 by simp
qed

section \<open>Dedicated per-opcode gas lemmas\<close>


lemma execute_mnemonic_CALLDATACOPY_gas_decreases:
  assumes "execute_mnemonic CALLDATACOPY env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> evm_state.Gas \<sigma>' < evm_state.Gas \<sigma>
         | Done exit_state fin \<Rightarrow> evm_state.Gas exit_state \<le> evm_state.Gas \<sigma>
         | exec_result.Call e \<sigma>' call_frame \<Rightarrow> evm_state.Gas \<sigma>' + evm_state.Gas (Saved_state call_frame) < evm_state.Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_3_rewrite
           del: gas_CALLDATACOPY.simps memory_write.simps mem_read_byte.simps
           split: if_splits)
  using gas_CALLDATACOPY_pos2_nth[of \<sigma> env]
  by auto

lemma MCOPY_cost_pos:
  "Stack \<sigma> = dst # src # sz # rest \<Longrightarrow> 0 < gas_MCOPY env \<sigma>"
  by (simp add: gas_cost_defs execute_mnemonic_def)

lemma memory_expansion_cost_nonneg2 [simp]:
  "0 \<le> memory_expansion_cost old_size new_size"
  by auto

lemma mcopy_gas_cost_pos [simp]:
  "0 < G_verylow + G_copy * ((unat len + 31) div 32) + memory_expansion_cost old_size new_size"
  using memory_expansion_cost_nonneg
  by (simp add: gas_cost_defs execute_mnemonic_def)

lemma gas_MCOPY_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 3"
  shows "gas_MCOPY env \<sigma> > 0"
proof -
  obtain a b len c where stk: "Stack \<sigma> = a # b # len # c"
    using assms length_ge_3_obtain by blast
  have "gas_MCOPY env \<sigma> = G_verylow + G_copy * ((unat len + 31) div 32) +
          memory_expansion_cost (Memory_size \<sigma>)
            (max (required_memory_size (unat a) (unat len))
                 (required_memory_size (unat b) (unat len)))"
    using stk by (simp
                    del: memory_expansion_cost.simps memory_cost.simps
                         required_memory_size.simps)
  then show ?thesis using mcopy_gas_cost_pos by metis
qed

lemma gas_CODECOPY_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 3"
  shows "gas_CODECOPY env \<sigma> \<ge> 3"
proof -
  obtain a b len c where "Stack \<sigma> = a # b # len # c"
    using assms length_ge_3_obtain by blast
  then show ?thesis by (simp add: Let_def G_verylow_def)
qed

lemma gas_EXTCODECOPY_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 4"
  shows "gas_EXTCODECOPY env \<sigma> \<ge> 100"
proof -
  obtain addr_word dest_offset src_offset len rest
    where stk: "Stack \<sigma> = addr_word # dest_offset # src_offset # len # rest"
    using assms length_ge_4_obtain by blast
  have h1: "gas_EXTCODECOPY env \<sigma> \<ge> address_access_cost \<sigma> (ucast addr_word)"
    using stk
    by (simp add: Let_def
             del: memory_expansion_cost.simps memory_cost.simps
                  required_memory_size.simps)
  have h2: "address_access_cost \<sigma> (ucast addr_word) \<ge> 100"
    by (simp add: G_warmaccess_def G_coldaccountaccess_def)
  from h1 h2 show ?thesis by simp
qed

lemma gas_KECCAK256_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 2"
  shows "gas_KECCAK256 env \<sigma> \<ge> 30"
proof -
  obtain a b c where "Stack \<sigma> = a # b # c"
    using assms length_ge_2_obtain by blast
  then show ?thesis by (simp add: Let_def G_keccak256_def)
qed

lemma mem_read_gas [simp]:
  "Gas (fst (mem_read off len \<sigma>)) = Gas \<sigma>"
  by (simp
           del: memory_read.simps mem_read_byte.simps)

lemma execute_mnemonic_MCOPY_gas_decreases:
  assumes "execute_mnemonic (StackOp Mcopy) env \<sigma> = res"
  shows "case res of
            Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
          | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
          | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_3_rewrite
           del: gas_MCOPY.simps memory_write.simps memory_read.simps mem_read_byte.simps
                required_memory_size.simps
           split: if_splits bool.splits)
  using gas_MCOPY_pos2_nth[of \<sigma> env]
  by auto

lemma gas_MLOAD_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 1"
  shows "gas_MLOAD env \<sigma> \<ge> 3"
proof -
  obtain a rest where "Stack \<sigma> = a # rest"
    using assms length_ge_1_obtain by blast
  then show ?thesis by (simp add: Let_def G_verylow_def)
qed

lemma gas_MSTORE_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 2"
  shows "gas_MSTORE env \<sigma> \<ge> 3"
proof -
  obtain a b rest where "Stack \<sigma> = a # b # rest"
    using assms length_ge_2_obtain by blast
  then show ?thesis by (simp add: Let_def G_verylow_def)
qed

lemma gas_MSTORE8_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 2"
  shows "gas_MSTORE8 env \<sigma> \<ge> 3"
proof -
  obtain a b rest where "Stack \<sigma> = a # b # rest"
    using assms length_ge_2_obtain by blast
  then show ?thesis by (simp add: Let_def G_verylow_def)
qed

lemma execute_mnemonic_MLOAD_gas_decreases:
  assumes "execute_mnemonic (StackOp Mload) env \<sigma> = res"
  shows "case res of
            Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
          | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
          | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_1_rewrite
           del: gas_MLOAD.simps memory_read.simps mem_read_byte.simps
                required_memory_size.simps
           split: if_splits bool.splits)
  using gas_MLOAD_pos2_nth[of \<sigma> env]
  apply auto
  done

lemma execute_mnemonic_MSTORE_gas_decreases:
  assumes "execute_mnemonic (StackOp Mstore) env \<sigma> = res"
  shows "case res of
            Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
          | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
          | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_2_rewrite
           del: gas_MSTORE.simps memory_write.simps
                required_memory_size.simps
           split: if_splits bool.splits)
  using gas_MSTORE_pos2_nth[of \<sigma> env]
  apply auto
  done

lemma execute_mnemonic_MSTORE8_gas_decreases:
  assumes "execute_mnemonic (StackOp Mstore8) env \<sigma> = res"
  shows "case res of
            Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
          | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
          | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_2_rewrite
           del: gas_MSTORE8.simps memory_write.simps
                required_memory_size.simps
           split: if_splits bool.splits)
  using gas_MSTORE8_pos2_nth[of \<sigma> env]
  apply auto
  done

lemma execute_mnemonic_EXTCODECOPY_gas_decreases:
  assumes "execute_mnemonic (EnvInfo Extcodecopy) env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_4_rewrite
           del: gas_EXTCODECOPY.simps get_account.simps set_account.simps
                address_access_cost.simps memory_write.simps memory_read.simps
                mem_read_byte.simps
           split: if_splits)
  using gas_EXTCODECOPY_pos2_nth[of \<sigma> env]
  by (auto simp add: gas_cost_defs execute_mnemonic_def)

lemma execute_mnemonic_CODECOPY_gas_decreases:
  assumes "execute_mnemonic (EnvInfo Codecopy) env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_3_rewrite
           del: gas_CODECOPY.simps memory_write.simps memory_read.simps mem_read_byte.simps
           split: if_splits)
  using gas_CODECOPY_pos2_nth[of \<sigma> env]
  by (auto simp add: gas_cost_defs execute_mnemonic_def)

lemma gas_RETURNDATACOPY_pos2_nth:
  assumes "length (Stack \<sigma>) \<ge> 3"
  shows "gas_RETURNDATACOPY env \<sigma> \<ge> 3"
proof -
  obtain a b len c where "Stack \<sigma> = a # b # len # c"
    using assms length_ge_3_obtain by blast
  then show ?thesis by (simp add: Let_def G_verylow_def)
qed

lemma execute_mnemonic_RETURNDATACOPY_gas_decreases:
  assumes "execute_mnemonic (EnvInfo Returndatacopy) env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_3_rewrite
           del: gas_RETURNDATACOPY.simps memory_write.simps memory_read.simps mem_read_byte.simps
           split: if_splits)
  using gas_RETURNDATACOPY_pos2_nth[of \<sigma> env]
  apply (auto simp add: gas_cost_defs execute_mnemonic_def)
  done

lemma execute_mnemonic_Keccak_gas_decreases:
  assumes "execute_mnemonic (Comparison Keccak256) env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_2_rewrite split_beta
           del: gas_KECCAK256.simps memory_read.simps mem_read_byte.simps
           split: if_splits)
  using gas_KECCAK256_pos2_nth[of \<sigma> env]
  by (auto simp add: gas_cost_defs execute_mnemonic_def)

lemma gas_upd: "\<And>x. evm_state.Gas (\<sigma>\<lparr>Gas := x\<rparr>) = x"
  by simp
lemma gas_upd2: "\<And>x y. evm_state.Gas (\<sigma>\<lparr>Gas := x, Memory_size := y\<rparr>) = x"
  by simp
lemma expand_memory_for_call_gas [simp]:
  "Gas (snd (expand_memory_for_call ao asz ro rsz \<sigma>)) = Gas \<sigma>"
  by (simp add: expand_memory_for_call_def Let_def del: memory_read.simps mem_read_byte.simps)

lemma expand_memory_for_call_gas':
  "expand_memory_for_call ao asz ro rsz \<sigma> = (a, b) \<Longrightarrow> Gas b = Gas \<sigma>"
  using expand_memory_for_call_gas[of ao asz ro rsz \<sigma>] by simp

lemma set_balance_gas [simp]:
  "Gas (set_balance \<sigma> addr v) = Gas \<sigma>"
  by (simp add: Let_def)

lemma init_call_state_gas [simp]:
  "Gas (init_call_state \<sigma> g caller target) = g"
  by (simp add: init_call_state_def)

lemma create_call_frame_saved_gas [simp]:
  "Gas (Saved_state (create_call_frame \<sigma> env g ro rs ct)) = g"
  by (simp add: create_call_frame_def)

lemma compute_call_gas_sum:
  "fst (compute_call_gas req rem v hs) + snd (compute_call_gas req rem v hs)
   = rem + (if hs \<and> v \<noteq> 0 then 2300 else 0)"
  by (simp add: compute_call_gas_def Let_def min_def)

lemma compute_call_gas_sum':
  "compute_call_gas req rem v hs = (g1, g2) \<Longrightarrow>
   g1 + g2 = rem + (if hs \<and> v \<noteq> 0 then 2300 else 0)"
  using compute_call_gas_sum[of req rem v hs] by simp

lemma address_access_cost_ge_warm:
  "address_access_cost \<sigma> addr \<ge> G_warmaccess"
  by (simp add: G_warmaccess_def G_coldaccountaccess_def)

lemma length_ge_7_obtain:
  assumes "length xs \<ge> 7"
  obtains x1 x2 x3 x4 x5 x6 x7 rest where "xs = x1#x2#x3#x4#x5#x6#x7#rest"
  using assms
  by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))";
      cases "tl (tl (tl (tl xs)))"; cases "tl (tl (tl (tl (tl xs))))";
      cases "tl (tl (tl (tl (tl (tl xs)))))") auto

lemma list_case_7_rewrite:
  "(case xs of x1#x2#x3#x4#x5#x6#x7#rest \<Rightarrow> f x1 x2 x3 x4 x5 x6 x7 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 7 then f (xs!0) (xs!1) (xs!2) (xs!3) (xs!4) (xs!5) (xs!6) (drop 7 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))";
      cases "tl (tl (tl (tl xs)))"; cases "tl (tl (tl (tl (tl xs))))";
      cases "tl (tl (tl (tl (tl (tl xs)))))") auto

lemma gas_CALL_gt_stipend:
  assumes "Stack \<sigma> = call_gas_val # target_addr_val # call_value # args_offset_val #
                       args_size_val # ret_offset_val # ret_size_val # rest"
  shows "gas_CALL env \<sigma> > (if call_value \<noteq> 0 then 2300 else 0)"
proof (cases "call_value = 0")
  case True
  have "gas_CALL env \<sigma> \<ge> address_access_cost \<sigma> (ucast target_addr_val)"
    using assms by (simp add: Let_def)
  moreover have "address_access_cost \<sigma> (ucast target_addr_val) \<ge> G_warmaccess"
    by (rule address_access_cost_ge_warm)
  ultimately show ?thesis using True by (simp add: G_warmaccess_def)
next
  case False
  have "gas_CALL env \<sigma> \<ge> G_callvalue"
    using assms False by (simp add: Let_def)
  then show ?thesis using False by (simp add: G_callvalue_def)
qed

lemma gas_CALL_gt_stipend_nth:
  assumes "length (Stack \<sigma>) \<ge> 7"
  shows "gas_CALL env \<sigma> > (if Stack \<sigma> ! 2 \<noteq> 0 then 2300 else 0)"
proof -
  obtain call_gas_val target_addr_val call_value args_offset_val args_size_val
         ret_offset_val ret_size_val rest
    where stk: "Stack \<sigma> = call_gas_val # target_addr_val # call_value # args_offset_val #
                            args_size_val # ret_offset_val # ret_size_val # rest"
    using assms length_ge_7_obtain by blast
  then have "Stack \<sigma> ! 2 = call_value" by simp
  with stk gas_CALL_gt_stipend[OF stk] show ?thesis by simp
qed

lemma gas_CALLCODE_gt_stipend:
  assumes "Stack \<sigma> = call_gas_val # target_addr_val # call_value # args_offset_val #
                       args_size_val # ret_offset_val # ret_size_val # rest"
  shows "gas_CALLCODE env \<sigma> > (if call_value \<noteq> 0 then 2300 else 0)"
proof (cases "call_value = 0")
  case True
  have "gas_CALLCODE env \<sigma> \<ge> address_access_cost \<sigma> (ucast target_addr_val)"
    using assms by (simp add: Let_def)
  moreover have "address_access_cost \<sigma> (ucast target_addr_val) \<ge> G_warmaccess"
    by (rule address_access_cost_ge_warm)
  ultimately show ?thesis using True by (simp add: G_warmaccess_def)
next
  case False
  have "gas_CALLCODE env \<sigma> \<ge> G_callvalue"
    using assms False by (simp add: Let_def)
  then show ?thesis using False by (simp add: G_callvalue_def)
qed

lemma gas_CALLCODE_gt_stipend_nth:
  assumes "length (Stack \<sigma>) \<ge> 7"
  shows "gas_CALLCODE env \<sigma> > (if Stack \<sigma> ! 2 \<noteq> 0 then 2300 else 0)"
proof -
  obtain call_gas_val target_addr_val call_value args_offset_val args_size_val
         ret_offset_val ret_size_val rest
    where stk: "Stack \<sigma> = call_gas_val # target_addr_val # call_value # args_offset_val #
                            args_size_val # ret_offset_val # ret_size_val # rest"
    using assms length_ge_7_obtain by blast
  then have "Stack \<sigma> ! 2 = call_value" by simp
  with stk gas_CALLCODE_gt_stipend[OF stk] show ?thesis by simp
qed

lemma execute_mnemonic_CALLCODE_gas_decreases:
  assumes "execute_mnemonic CALLCODE env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> evm_state.Gas \<sigma>' < evm_state.Gas \<sigma>
         | Done exit_state fin \<Rightarrow> evm_state.Gas exit_state \<le> evm_state.Gas \<sigma>
         | exec_result.Call e \<sigma>' call_frame \<Rightarrow> evm_state.Gas \<sigma>' + evm_state.Gas (Saved_state call_frame) < evm_state.Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_7_rewrite split_beta
                    compute_call_gas_sum
           del: gas_CALLCODE.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits)
  using gas_CALLCODE_gt_stipend_nth[of \<sigma> env]
  by auto

lemma execute_mnemonic_CALL_gas_decreases:
  assumes "execute_mnemonic CALL env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> evm_state.Gas \<sigma>' < evm_state.Gas \<sigma>
         | Done exit_state fin \<Rightarrow> evm_state.Gas exit_state \<le> evm_state.Gas \<sigma>
         | exec_result.Call e \<sigma>' call_frame \<Rightarrow> evm_state.Gas \<sigma>' + evm_state.Gas (Saved_state call_frame) < evm_state.Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_7_rewrite split_beta
                    compute_call_gas_sum
           del: gas_CALL.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits)
  using gas_CALL_gt_stipend_nth[of \<sigma> env]
  by auto


lemma gas_DELEGATECALL_ge100_nth:
  assumes "length (Stack \<sigma>) \<ge> 6"
  shows "gas_DELEGATECALL env \<sigma> \<ge> 100"
proof -
  obtain call_gas_val target_addr_val args_offset_val args_size_val ret_offset_val ret_size_val rest
    where stk: "Stack \<sigma> = call_gas_val # target_addr_val # args_offset_val # args_size_val # ret_offset_val # ret_size_val # rest"
    using assms length_ge_6_obtain by blast
  have "gas_DELEGATECALL env \<sigma> \<ge> address_access_cost \<sigma> (ucast target_addr_val)"
    using stk by (simp add: Let_def
                    del: memory_expansion_cost.simps memory_cost.simps
                         required_memory_size.simps)
  moreover have "address_access_cost \<sigma> (ucast target_addr_val) \<ge> 100"
    using address_access_cost_ge_warm by (simp add: G_warmaccess_def)
  ultimately show ?thesis by simp
qed

lemma execute_mnemonic_DELEGATECALL_gas_decreases:
  assumes "execute_mnemonic DELEGATECALL env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> evm_state.Gas \<sigma>' < evm_state.Gas \<sigma>
         | Done exit_state fin \<Rightarrow> evm_state.Gas exit_state \<le> evm_state.Gas \<sigma>
         | exec_result.Call e \<sigma>' call_frame \<Rightarrow> evm_state.Gas \<sigma>' + evm_state.Gas (Saved_state call_frame) < evm_state.Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def
                    Let_def list_case_6_rewrite split_beta
                    compute_call_gas_sum
           del: gas_DELEGATECALL.simps get_account.simps set_account.simps
                address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits)
  using gas_DELEGATECALL_ge100_nth[of \<sigma> env]
  by auto

lemma execute_mnemonic_SSTORE_gas_decreases: \<comment> \<open> EIP-2200 \<close>
  assumes "execute_mnemonic (StackOp Sstore) env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
  using assms
  apply (simp add: assms[symmetric] execute_mnemonic_def Let_def gas_cost_defs
           split: if_splits list.splits option.splits)
  done

(* some of these take a while *)
lemma execute_mnemonic_gas_decreases:
  assumes "execute_mnemonic m env \<sigma> = res"
  shows "case res of
           Continue \<sigma>' \<Rightarrow> Gas \<sigma>' < Gas \<sigma>
         | Done exit_state fin \<Rightarrow> Gas exit_state \<le> Gas \<sigma>
         | Call e \<sigma>' call_frame \<Rightarrow> Gas \<sigma>' + Gas (Saved_state call_frame) < Gas \<sigma>"
proof(cases m)
  case(Arithmetic op)
  then show ?thesis using assms
    apply (cases op)
    by (auto simp add: gas_cost_defs execute_mnemonic_def Let_def split: if_splits list.splits option.splits)
next
  case(Comparison op)
  then show ?thesis using assms
    apply (cases op)
    prefer 7 using execute_mnemonic_Keccak_gas_decreases apply fast
    by (auto simp add: gas_cost_defs execute_mnemonic_def Let_def split: if_splits list.splits option.splits)
next
  case(Bitwise op)
  then show ?thesis using assms
    apply (cases op)
    by (auto simp add: gas_cost_defs execute_mnemonic_def Let_def split: if_splits list.splits option.splits)
next
  case(EnvInfo op)
  then show ?thesis using assms
    apply (cases op)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_CALLDATACOPY_gas_decreases assms by fast
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_CODECOPY_gas_decreases assms by fast
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_EXTCODECOPY_gas_decreases assms by fast
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_RETURNDATACOPY_gas_decreases assms by fast
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    done
next
  case(BlockInfo op)
  then show ?thesis using assms
    apply (cases op)
    apply (auto simp add: all_opcodes_def gas_cost_defs execute_mnemonic_def split: if_splits)
     apply (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    apply (cases "CANCUN \<le> Schedule env")
     apply (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    apply (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    apply (cases "CANCUN \<le> Schedule env")
    by (auto simp add: all_opcodes_def gas_cost_defs execute_mnemonic_def Let_def split: option.splits if_splits list.splits)+
next
  case(StackOp op)
  then show ?thesis using assms
    apply(cases op)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_MLOAD_gas_decreases assms by fast
    subgoal
      using execute_mnemonic_MSTORE_gas_decreases assms by fast
    subgoal
      using execute_mnemonic_MSTORE8_gas_decreases assms by fast
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_MCOPY_gas_decreases assms by fast
    subgoal by (auto simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      using execute_mnemonic_SSTORE_gas_decreases assms by fast
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)
    subgoal
      apply (cases "CANCUN \<le> Schedule env")
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)+
    subgoal
      apply (cases "CANCUN \<le> Schedule env")
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: list.splits if_splits option.splits)+
    done
next
  case(PushOp op)
  then show ?thesis
  proof(cases op)
    case Push0
    then show ?thesis using assms PushOp
      by ((cases "SHANGHAI \<le> Schedule env"; auto simp add: all_opcodes_def Let_def gas_cost_defs execute_mnemonic_def split: list.splits option.splits)+)
  next
    case (Push x21 x22)
    then show ?thesis using assms PushOp
      by (auto simp add: all_opcodes_def gas_cost_defs execute_mnemonic_def Let_def split: option.splits if_splits list.splits)
  qed
next
  case(DupOp op)
  then show ?thesis using assms
    apply (cases op)
    by (auto simp add: all_opcodes_def gas_cost_defs execute_mnemonic_def Let_def split: option.splits if_splits list.splits)
next
  case(SwapOp op)
  then show ?thesis using assms
    apply (cases op)
    by (auto simp add: all_opcodes_def gas_cost_defs execute_mnemonic_def Let_def split: option.splits if_splits list.splits)
next
  case(LogOp op)
  then show ?thesis using assms
    apply (cases op)
    apply (simp_all only: execute_mnemonic_def)
    by (auto simp add: all_opcodes_def gas_cost_defs Let_def split: nat_diff_splits if_splits list.splits)+
next
  case(SystemOp op)
  then show ?thesis using assms
    apply (cases op)
    apply (clarsimp simp add: all_opcodes_def gas_cost_defs execute_mnemonic_def split: if_splits)
    subgoal
      by ((clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits if_splits list.splits) | linarith)+
    subgoal
      apply (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits)
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits if_splits list.splits)+
    subgoal using execute_mnemonic_CALL_gas_decreases by blast
    subgoal using execute_mnemonic_CALLCODE_gas_decreases by blast
    subgoal
      apply (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits)
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits if_splits list.splits)+
    subgoal
      using execute_mnemonic_DELEGATECALL_gas_decreases by fastforce
    subgoal
      apply (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits)
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits if_splits list.splits)+
    subgoal
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits if_splits list.splits)+
    subgoal
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits if_splits list.splits)+
    subgoal
      by (clarsimp simp add: Let_def gas_cost_defs execute_mnemonic_def split: nat_diff_splits if_splits list.splits)+
    done
next
  case(ControlFlow op)
  then show ?thesis using assms
    apply (cases op)
    by (auto simp add: all_opcodes_def gas_cost_defs execute_mnemonic_def Let_def split: option.splits if_splits list.splits)
qed



lemma restore_caller_state_gas_le:
  "Gas (restore_caller_state caller_state frame callee_state fin)
   \<le>  Gas callee_state + Gas (Saved_state frame) "
  unfolding restore_caller_state_def
  by(auto simp add: Let_def split: call_type.splits final_state.splits)

lemma restore_caller_state_gas_less_halted:
  assumes
    "Gas
       (restore_caller_state (Saved_state frame) frame \<sigma> FHalted)
     \<noteq> Gas \<sigma> + Gas (Saved_state frame)"
  shows
    "Gas
       (restore_caller_state (Saved_state frame) frame \<sigma> FHalted)
     < Gas \<sigma> + Gas (Saved_state frame)"
proof -
 have
    "Gas
       (restore_caller_state (Saved_state frame) frame \<sigma> FHalted)
     \<le> Gas \<sigma> + Gas (Saved_state frame)"
   using restore_caller_state_gas_le by blast
  with assms show ?thesis by linarith
qed

lemma restore_caller_state_gas_le_error:
  "Gas
     (restore_caller_state (Saved_state frame) frame \<sigma> FInvalid)
   \<le>   Gas \<sigma> + Gas (Saved_state frame) "
  using restore_caller_state_gas_le by blast

lemma restore_caller_state_gas_less_any3:
  assumes "Gas callee_state < Gas \<sigma>"
  shows "Gas (restore_caller_state (Saved_state frame) frame callee_state fin)
         < Gas \<sigma> + Gas (Saved_state frame)"
  using restore_caller_state_gas_le assms
  by (meson add_le_cancel_right le_def le_trans)

lemma execute_mnemonic_continue_decreases_gas:
  assumes "execute_mnemonic m env \<sigma> = Continue \<sigma>'"
  shows "Gas \<sigma>' < Gas \<sigma>"
  using assms execute_mnemonic_gas_decreases by fastforce

lemma execute_mnemonic_done_less:
  assumes "execute_mnemonic m env \<sigma> = Done \<sigma>' fin"
    and "Gas \<sigma>' \<noteq> Gas \<sigma>"
  shows "Gas \<sigma>' < Gas \<sigma>"
  using assms execute_mnemonic_gas_decreases by fastforce

lemma restore_caller_state_gas_le_trans:
  assumes "Gas callee_state \<le> Gas \<sigma>"
      and "Gas (restore_caller_state (Saved_state frame) frame callee_state fin)
             \<noteq> Gas \<sigma> + Gas (Saved_state frame)"
  shows "Gas (restore_caller_state (Saved_state frame) frame callee_state fin)
         < Gas \<sigma> + Gas (Saved_state frame)"
  using restore_caller_state_gas_le[of "Saved_state frame" frame callee_state fin] assms
  by linarith

lemma execute_mnemonic_done_le:
  assumes "execute_mnemonic m env \<sigma> = Done \<sigma>' fin"
  shows "Gas \<sigma>' \<le> Gas \<sigma>"
  using assms execute_mnemonic_gas_decreases by fastforce

section \<open>The execution loop and its termination\<close>

function exec_loop_exec :: "evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> (evm_state * final_state)" where
 "exec_loop_exec env \<sigma> call_stack =
      (case step env \<sigma> of
        Continue \<sigma>' \<Rightarrow>
           exec_loop_exec env \<sigma>' call_stack
      | Call new_env new_state frame \<Rightarrow>
           exec_loop_exec new_env new_state (frame # call_stack)
      | Done exit_state fin \<Rightarrow>
           (case call_stack of
              [] \<Rightarrow> top_level_cleanup env exit_state fin
            | frame # rest_stack \<Rightarrow>
                (let restored_state = restore_caller_state (Saved_state frame) frame exit_state fin
                 in exec_loop_exec (Saved_env frame) restored_state rest_stack)))"
  by pat_completeness auto

definition exec_loop :: "evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> (evm_state * final_state)" where
  "exec_loop env \<sigma> call_stack = exec_loop_exec env \<sigma> call_stack"

termination exec_loop_exec
apply (relation "measures [
    (\<lambda>(env, \<sigma>, call_stack). Gas \<sigma> + sum_list (map (Gas \<circ> Saved_state) call_stack)),
    (\<lambda>(env, \<sigma>, call_stack). length call_stack)
  ]")
  subgoal by simp
  subgoal using execute_mnemonic_gas_decreases
    apply(auto simp add: Let_def split: list.splits if_splits call_type.splits exec_result.splits option.splits)
      by (metis execute_mnemonic_continue_decreases_gas)+
    subgoal for a b c d e f
      apply (auto simp add: Let_def split: exec_result.splits if_splits option.splits)
      using execute_mnemonic_gas_decreases
      apply fastforce
      done
    subgoal for a b c d e f g h using execute_mnemonic_gas_decreases
      apply (auto simp add: Let_def split: if_splits)
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted apply simp
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted apply auto
      apply (auto simp add: split: option.splits)
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted
      using le_neq_implies_less restore_caller_state_gas_le apply presburger
      apply (rule restore_caller_state_gas_le_trans)
       apply (auto split: exec_result.splits)
      apply (auto simp: Let_def split: exec_result.splits)
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted
      using le_neq_implies_less restore_caller_state_gas_le
      apply (meson exec_result.distinct(3))
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted
      using le_neq_implies_less restore_caller_state_gas_le
        exec_result.distinct
      by (simp add: execute_mnemonic_done_le)
    done

function exec_loop_trace_exec :: "evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> evm_state list \<Rightarrow> (evm_state \<times> final_state \<times> evm_state list)" where
  "exec_loop_trace_exec env \<sigma> call_stack tr =
   (let current_tr = \<sigma> # tr
    in
      case step env \<sigma> of
        Continue \<sigma>' \<Rightarrow>
          exec_loop_trace_exec env \<sigma>' call_stack current_tr
      | Call new_env new_state frame \<Rightarrow>
          exec_loop_trace_exec new_env new_state (frame # call_stack) current_tr
      | Done exit_state fin \<Rightarrow>
          (case call_stack of
             [] \<Rightarrow>
               let (final_evm, final_fin) = top_level_cleanup env exit_state fin
               in (final_evm, final_fin, rev (final_evm # current_tr))
           | frame # rest_stack \<Rightarrow>
               let
                 restored_state = restore_caller_state (Saved_state frame) frame exit_state fin
               in exec_loop_trace_exec (Saved_env frame) restored_state rest_stack current_tr))"
  by pat_completeness auto

definition exec_loop_trace :: "evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> evm_state list \<Rightarrow> (evm_state \<times> final_state \<times> evm_state list)" where
  "exec_loop_trace env \<sigma> call_stack tr = exec_loop_trace_exec env \<sigma> call_stack tr"

termination exec_loop_trace_exec
  apply (relation "measures [
      (\<lambda>(env, \<sigma>, call_stack, tr). Gas \<sigma> + sum_list (map (Gas \<circ> Saved_state) call_stack)),
      (\<lambda>(env, \<sigma>, call_stack, tr). length call_stack)
    ]")
  subgoal by simp
  subgoal using execute_mnemonic_gas_decreases
    apply(auto simp add: Let_def split: list.splits if_splits call_type.splits exec_result.splits option.splits)
      by (metis execute_mnemonic_continue_decreases_gas)+
    subgoal for a b c d e f h j
      apply (auto simp add: Let_def split: exec_result.splits if_splits option.splits)
      using execute_mnemonic_gas_decreases
      apply fastforce
      done
    subgoal using execute_mnemonic_gas_decreases
      apply (auto simp add: Let_def split: if_splits)
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted apply simp
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted apply auto
      apply (auto simp add: split: option.splits)
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted
      using le_neq_implies_less restore_caller_state_gas_le apply presburger
      apply (rule restore_caller_state_gas_le_trans)
       apply (auto split: exec_result.splits)
      apply (auto simp: Let_def split: exec_result.splits)
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted
      using le_neq_implies_less restore_caller_state_gas_le
      apply (meson exec_result.distinct(3))
      using execute_mnemonic_gas_decreases restore_caller_state_gas_less_halted
      using le_neq_implies_less restore_caller_state_gas_le
        exec_result.distinct
      apply (simp add: execute_mnemonic_done_le)
      done
  done

end
