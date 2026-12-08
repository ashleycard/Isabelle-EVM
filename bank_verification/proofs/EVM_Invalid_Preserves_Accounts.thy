theory EVM_Invalid_Preserves_Accounts
  imports "EVM.EVM_Execution"
begin



lemma Accounts_other_updates [simp]:
  "Accounts (\<sigma>\<lparr>Stack := s\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Memory := m\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Memory_size := ms\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Accessed_addresses := aa\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Accessed_storage_keys := ask\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Pc := p\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Gas := g\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Logs := l\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Return_data := rd\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Call_depth := cd\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Gas_refund := gr\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>New_accounts := na\<rparr>) = Accounts \<sigma>"
  "Accounts (\<sigma>\<lparr>Selfdestruct_set := sd\<rparr>) = Accounts \<sigma>"
  by (cases \<sigma>; simp)+

lemma list_case_7_rewrite:
  "(case xs of x1#x2#x3#x4#x5#x6#x7#rest \<Rightarrow> f x1 x2 x3 x4 x5 x6 x7 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 7 then f (xs!0) (xs!1) (xs!2) (xs!3) (xs!4) (xs!5) (xs!6) (drop 7 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))";
      cases "tl (tl (tl (tl xs)))"; cases "tl (tl (tl (tl (tl xs))))";
      cases "tl (tl (tl (tl (tl (tl xs)))))") auto

lemma list_case_6_rewrite:
  "(case xs of x1#x2#x3#x4#x5#x6#rest \<Rightarrow> f x1 x2 x3 x4 x5 x6 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 6 then f (xs!0) (xs!1) (xs!2) (xs!3) (xs!4) (xs!5) (drop 6 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))";
      cases "tl (tl (tl (tl xs)))"; cases "tl (tl (tl (tl (tl xs))))") auto

lemma list_case_4_rewrite:
  "(case xs of x1#x2#x3#x4#rest \<Rightarrow> f x1 x2 x3 x4 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 4 then f (xs!0) (xs!1) (xs!2) (xs!3) (drop 4 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)"; cases "tl (tl (tl xs))") auto

lemma list_case_3_rewrite_ia:
  "(case xs of x1#x2#x3#rest \<Rightarrow> f x1 x2 x3 rest | _ \<Rightarrow> g) =
   (if length xs \<ge> 3 then f (xs!0) (xs!1) (xs!2) (drop 3 xs) else g)"
  by (cases xs; cases "tl xs"; cases "tl (tl xs)") auto


lemma STOP_invalid_Accounts:
  "STOP_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: STOP_op.simps consume_gas.simps Let_def split: if_splits)

lemma ADD_invalid_Accounts:
  "ADD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ADD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MUL_invalid_Accounts:
  "MUL_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MUL_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SUB_invalid_Accounts:
  "SUB_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SUB_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma DIV_invalid_Accounts:
  "DIV_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DIV_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SDIV_invalid_Accounts:
  "SDIV_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SDIV_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MOD_invalid_Accounts:
  "MOD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SMOD_invalid_Accounts:
  "SMOD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SMOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma ADDMOD_invalid_Accounts:
  "ADDMOD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ADDMOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MULMOD_invalid_Accounts:
  "MULMOD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MULMOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma EXP_invalid_Accounts:
  "EXP_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: EXP_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SIGNEXTEND_invalid_Accounts:
  "SIGNEXTEND_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SIGNEXTEND_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma LT_invalid_Accounts:
  "LT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: LT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma GT_invalid_Accounts:
  "GT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SLT_invalid_Accounts:
  "SLT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SLT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SGT_invalid_Accounts:
  "SGT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SGT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma EQ_invalid_Accounts:
  "EQ_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: EQ_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma ISZERO_invalid_Accounts:
  "ISZERO_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ISZERO_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma AND_invalid_Accounts:
  "AND_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: AND_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma OR_invalid_Accounts:
  "OR_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: OR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma XOR_invalid_Accounts:
  "XOR_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: XOR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma NOT_invalid_Accounts:
  "NOT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: NOT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma BYTE_invalid_Accounts:
  "BYTE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BYTE_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SHL_invalid_Accounts:
  "SHL_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SHL_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SHR_invalid_Accounts:
  "SHR_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SHR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SAR_invalid_Accounts:
  "SAR_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SAR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma KECCAK256_invalid_Accounts:
  "KECCAK256_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: KECCAK256_op.simps consume_gas.simps Let_def
           del: gas_exec.simps mem_read.simps
           split: if_splits list.splits)
  by auto

lemma ADDRESS_invalid_Accounts:
  "ADDRESS_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ADDRESS_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma BALANCE_invalid_Accounts:
  "BALANCE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: BALANCE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits)
  by auto

lemma ORIGIN_invalid_Accounts:
  "ORIGIN_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ORIGIN_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLER_invalid_Accounts:
  "CALLER_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLER_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLVALUE_invalid_Accounts:
  "CALLVALUE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLVALUE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLDATALOAD_invalid_Accounts:
  "CALLDATALOAD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLDATALOAD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma CALLDATASIZE_invalid_Accounts:
  "CALLDATASIZE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLDATASIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLDATACOPY_invalid_Accounts:
  "CALLDATACOPY_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: CALLDATACOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma CODESIZE_invalid_Accounts:
  "CODESIZE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: CODESIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           del: gas_exec.simps get_current_code.simps
           split: if_splits)
  by auto

lemma CODECOPY_invalid_Accounts:
  "CODECOPY_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: CODECOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_current_code.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma GASPRICE_invalid_Accounts:
  "GASPRICE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GASPRICE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma EXTCODESIZE_invalid_Accounts:
  "EXTCODESIZE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: EXTCODESIZE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits option.splits)
  by auto

lemma EXTCODECOPY_invalid_Accounts:
  "EXTCODECOPY_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: EXTCODECOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                required_memory_size.simps mem_write.simps warm_get_account.simps
           split: if_splits list.splits)
  by auto

lemma RETURNDATASIZE_invalid_Accounts:
  "RETURNDATASIZE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: RETURNDATASIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma RETURNDATACOPY_invalid_Accounts:
  "RETURNDATACOPY_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: RETURNDATACOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma EXTCODEHASH_invalid_Accounts:
  "EXTCODEHASH_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: EXTCODEHASH_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps is_empty_account.simps
           split: if_splits list.splits)
  by auto

lemma BLOCKHASH_invalid_Accounts:
  "BLOCKHASH_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BLOCKHASH_op.simps consume_gas.simps Let_def
           split: if_splits list.splits option.splits)

lemma COINBASE_invalid_Accounts:
  "COINBASE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: COINBASE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma TIMESTAMP_invalid_Accounts:
  "TIMESTAMP_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: TIMESTAMP_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma NUMBER_invalid_Accounts:
  "NUMBER_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: NUMBER_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma PREVRANDAO_invalid_Accounts:
  "PREVRANDAO_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PREVRANDAO_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma GASLIMIT_invalid_Accounts:
  "GASLIMIT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GASLIMIT_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CHAINID_invalid_Accounts:
  "CHAINID_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CHAINID_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma SELFBALANCE_invalid_Accounts:
  "SELFBALANCE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: SELFBALANCE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           del: gas_exec.simps get_current_account.simps
           split: if_splits)
  by auto

lemma BASEFEE_invalid_Accounts:
  "BASEFEE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BASEFEE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma BLOBHASH_invalid_Accounts:
  "BLOBHASH_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BLOBHASH_op.simps consume_gas.simps Let_def split: if_splits list.splits bool.splits)

lemma BLOBBASEFEE_invalid_Accounts:
  "BLOBBASEFEE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BLOBBASEFEE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits bool.splits)

lemma POP_invalid_Accounts:
  "POP_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: POP_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MLOAD_invalid_Accounts:
  "MLOAD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: MLOAD_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma MSTORE_invalid_Accounts:
  "MSTORE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: MSTORE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma MSTORE8_invalid_Accounts:
  "MSTORE8_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: MSTORE8_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma SLOAD_invalid_Accounts:
  "SLOAD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: SLOAD_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_storage_slot.simps mark_storage_warm.simps
           split: if_splits list.splits)
  by auto

lemma SSTORE_invalid_Accounts:
  "SSTORE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: SSTORE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps
                set_account.simps sstore_gas_refund.simps
           split: if_splits list.splits)
  by auto

lemma JUMP_invalid_Accounts:
  "JUMP_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: JUMP_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma JUMPI_invalid_Accounts:
  "JUMPI_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: JUMPI_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma PC_invalid_Accounts:
  "PC_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PC_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma MSIZE_invalid_Accounts:
  "MSIZE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MSIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma GAS_invalid_Accounts:
  "GAS_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GAS_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma JUMPDEST_invalid_Accounts:
  "JUMPDEST_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: JUMPDEST_op.simps consume_gas.simps Let_def split: if_splits)

lemma TLOAD_invalid_Accounts:
  "TLOAD_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: TLOAD_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_Tstorage_slot.simps
           split: if_splits list.splits bool.splits)
  by auto

lemma TSTORE_invalid_Accounts:
  "TSTORE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: TSTORE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps set_Tstorage_slot.simps get_account.simps set_account.simps
           split: if_splits list.splits bool.splits)
  by auto

lemma MCOPY_invalid_Accounts:
  "MCOPY_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: MCOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits bool.splits)
  by auto

lemma PUSH0_invalid_Accounts:
  "PUSH0_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PUSH0_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits bool.splits)

lemma PUSH_invalid_Accounts:
  "PUSH_op sz x env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PUSH_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma DUP1_invalid_Accounts:
  "DUP1_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP1_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP2_invalid_Accounts:
  "DUP2_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP2_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP3_invalid_Accounts:
  "DUP3_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP3_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP4_invalid_Accounts:
  "DUP4_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP4_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP5_invalid_Accounts:
  "DUP5_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP5_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP6_invalid_Accounts:
  "DUP6_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP6_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP7_invalid_Accounts:
  "DUP7_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP7_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP8_invalid_Accounts:
  "DUP8_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP8_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP9_invalid_Accounts:
  "DUP9_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP9_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP10_invalid_Accounts:
  "DUP10_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP10_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP11_invalid_Accounts:
  "DUP11_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP11_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP12_invalid_Accounts:
  "DUP12_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP12_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP13_invalid_Accounts:
  "DUP13_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP13_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP14_invalid_Accounts:
  "DUP14_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP14_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP15_invalid_Accounts:
  "DUP15_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP15_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP16_invalid_Accounts:
  "DUP16_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP16_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP1_invalid_Accounts:
  "SWAP1_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP1_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP2_invalid_Accounts:
  "SWAP2_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP2_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP3_invalid_Accounts:
  "SWAP3_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP3_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP4_invalid_Accounts:
  "SWAP4_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP4_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP5_invalid_Accounts:
  "SWAP5_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP5_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP6_invalid_Accounts:
  "SWAP6_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP6_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP7_invalid_Accounts:
  "SWAP7_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP7_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP8_invalid_Accounts:
  "SWAP8_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP8_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP9_invalid_Accounts:
  "SWAP9_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP9_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP10_invalid_Accounts:
  "SWAP10_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP10_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP11_invalid_Accounts:
  "SWAP11_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP11_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP12_invalid_Accounts:
  "SWAP12_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP12_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP13_invalid_Accounts:
  "SWAP13_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP13_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP14_invalid_Accounts:
  "SWAP14_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP14_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP15_invalid_Accounts:
  "SWAP15_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP15_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP16_invalid_Accounts:
  "SWAP16_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP16_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma LOG0_invalid_Accounts:
  "LOG0_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: LOG0_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma LOG1_invalid_Accounts:
  "LOG1_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: LOG1_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma LOG2_invalid_Accounts:
  "LOG2_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: LOG2_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma LOG3_invalid_Accounts:
  "LOG3_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: LOG3_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma LOG4_invalid_Accounts:
  "LOG4_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: LOG4_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma CREATE_invalid_Accounts:
  "CREATE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: CREATE_op.simps consume_gas.simps Let_def list_case_3_rewrite_ia
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  by auto

lemma CALL_invalid_Accounts:
  "CALL_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: CALL_op.simps consume_gas.simps Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits prod.splits)
  by auto

lemma CALLCODE_invalid_Accounts:
  "CALLCODE_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: CALLCODE_op.simps consume_gas.simps Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  by auto

lemma RETURN_invalid_Accounts:
  "RETURN_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: RETURN_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma DELEGATECALL_invalid_Accounts:
  "DELEGATECALL_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: DELEGATECALL_op.simps consume_gas.simps Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  by auto

lemma CREATE2_invalid_Accounts:
  "CREATE2_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: CREATE2_op.simps consume_gas.simps Let_def list_case_4_rewrite
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  by auto

lemma STATICCALL_invalid_Accounts:
  "STATICCALL_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: STATICCALL_op.simps consume_gas.simps Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits option.splits)
  by auto

lemma REVERT_invalid_Accounts:
  "REVERT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: REVERT_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto

lemma INVALID_invalid_Accounts:
  "INVALID_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: INVALID_op.simps)

lemma SELFDESTRUCT_invalid_Accounts:
  "SELFDESTRUCT_op env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: SELFDESTRUCT_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_balance.simps set_balance.simps mark_address_warm.simps
           split: if_splits list.splits)
  by auto




lemma execute_mnemonic_invalid_Accounts:
  "execute_mnemonic m env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (cases m)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: STOP_invalid_Accounts ADD_invalid_Accounts MUL_invalid_Accounts
                    SUB_invalid_Accounts DIV_invalid_Accounts SDIV_invalid_Accounts
                    MOD_invalid_Accounts SMOD_invalid_Accounts ADDMOD_invalid_Accounts
                    MULMOD_invalid_Accounts EXP_invalid_Accounts SIGNEXTEND_invalid_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: LT_invalid_Accounts GT_invalid_Accounts SLT_invalid_Accounts
                    SGT_invalid_Accounts EQ_invalid_Accounts ISZERO_invalid_Accounts
                    KECCAK256_invalid_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: AND_invalid_Accounts OR_invalid_Accounts XOR_invalid_Accounts
                    NOT_invalid_Accounts BYTE_invalid_Accounts SHL_invalid_Accounts
                    SHR_invalid_Accounts SAR_invalid_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: ADDRESS_invalid_Accounts BALANCE_invalid_Accounts
                    ORIGIN_invalid_Accounts CALLER_invalid_Accounts
                    CALLVALUE_invalid_Accounts CALLDATALOAD_invalid_Accounts
                    CALLDATASIZE_invalid_Accounts CALLDATACOPY_invalid_Accounts
                    CODESIZE_invalid_Accounts CODECOPY_invalid_Accounts
                    GASPRICE_invalid_Accounts EXTCODESIZE_invalid_Accounts
                    EXTCODECOPY_invalid_Accounts RETURNDATASIZE_invalid_Accounts
                    RETURNDATACOPY_invalid_Accounts EXTCODEHASH_invalid_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: BLOCKHASH_invalid_Accounts COINBASE_invalid_Accounts
                    TIMESTAMP_invalid_Accounts NUMBER_invalid_Accounts
                    PREVRANDAO_invalid_Accounts GASLIMIT_invalid_Accounts
                    CHAINID_invalid_Accounts SELFBALANCE_invalid_Accounts
                    BASEFEE_invalid_Accounts BLOBHASH_invalid_Accounts
                    BLOBBASEFEE_invalid_Accounts)
  subgoal for x
    apply (cases x; auto simp add: execute_mnemonic_def
             intro: POP_invalid_Accounts MLOAD_invalid_Accounts MSTORE_invalid_Accounts
                    MSTORE8_invalid_Accounts MSIZE_invalid_Accounts MCOPY_invalid_Accounts
                    SLOAD_invalid_Accounts SSTORE_invalid_Accounts PC_invalid_Accounts
                    GAS_invalid_Accounts TLOAD_invalid_Accounts TSTORE_invalid_Accounts)
    using SSTORE_invalid_Accounts TSTORE_invalid_Accounts
    by (metis exec_result.inject(3) invalid_result_def mnemonic.simps(150) stack_op.simps(140,144))+
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: PUSH0_invalid_Accounts PUSH_invalid_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: DUP1_invalid_Accounts DUP2_invalid_Accounts DUP3_invalid_Accounts
                    DUP4_invalid_Accounts DUP5_invalid_Accounts DUP6_invalid_Accounts
                    DUP7_invalid_Accounts DUP8_invalid_Accounts DUP9_invalid_Accounts
                    DUP10_invalid_Accounts DUP11_invalid_Accounts DUP12_invalid_Accounts
                    DUP13_invalid_Accounts DUP14_invalid_Accounts DUP15_invalid_Accounts
                    DUP16_invalid_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: SWAP1_invalid_Accounts SWAP2_invalid_Accounts SWAP3_invalid_Accounts
                    SWAP4_invalid_Accounts SWAP5_invalid_Accounts SWAP6_invalid_Accounts
                    SWAP7_invalid_Accounts SWAP8_invalid_Accounts SWAP9_invalid_Accounts
                    SWAP10_invalid_Accounts SWAP11_invalid_Accounts SWAP12_invalid_Accounts
                    SWAP13_invalid_Accounts SWAP14_invalid_Accounts SWAP15_invalid_Accounts
                    SWAP16_invalid_Accounts)
  subgoal for x
    apply (cases x; auto simp add: execute_mnemonic_def)
    using LOG0_invalid_Accounts LOG1_invalid_Accounts LOG2_invalid_Accounts LOG3_invalid_Accounts LOG4_invalid_Accounts
    by (metis exec_result.inject(3) invalid_result_def log_op.simps(21,22,23,24,25) mnemonic.simps(154))+
  subgoal for x
    apply (cases x; auto simp add: execute_mnemonic_def
             intro: CREATE2_invalid_Accounts CALL_invalid_Accounts
                    CALLCODE_invalid_Accounts RETURN_invalid_Accounts
                    DELEGATECALL_invalid_Accounts STATICCALL_invalid_Accounts
                    REVERT_invalid_Accounts INVALID_invalid_Accounts
                    SELFDESTRUCT_invalid_Accounts)
    using CREATE_invalid_Accounts CREATE2_invalid_Accounts SELFDESTRUCT_invalid_Accounts
    by (metis exec_result.inject(3) invalid_result_def mnemonic.simps(155) system_op.simps(91,92,100))+
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: JUMP_invalid_Accounts JUMPI_invalid_Accounts JUMPDEST_invalid_Accounts)
  done

lemma step_invalid_Accounts:
  "step env \<sigma> = Done \<sigma>' FInvalid \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: step.simps Let_def
           del: get_current_code.simps instruction_byte_size.simps
                opcode_modifies_pc.simps
           split: if_splits option.splits exec_result.splits)
  using execute_mnemonic_invalid_Accounts
  by (metis (no_types, lifting) execute_mnemonic_def)

end
