theory EVM_Reverts_Preserves_Accounts
  imports EVM_Invalid_Preserves_Accounts
begin


lemma STOP_reverts_Accounts:
  "STOP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: STOP_op.simps consume_gas.simps Let_def split: if_splits)

lemma ADD_reverts_Accounts:
  "ADD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ADD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MUL_reverts_Accounts:
  "MUL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MUL_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SUB_reverts_Accounts:
  "SUB_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SUB_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma DIV_reverts_Accounts:
  "DIV_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DIV_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SDIV_reverts_Accounts:
  "SDIV_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SDIV_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MOD_reverts_Accounts:
  "MOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SMOD_reverts_Accounts:
  "SMOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SMOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma ADDMOD_reverts_Accounts:
  "ADDMOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ADDMOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MULMOD_reverts_Accounts:
  "MULMOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MULMOD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma EXP_reverts_Accounts:
  "EXP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: EXP_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SIGNEXTEND_reverts_Accounts:
  "SIGNEXTEND_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SIGNEXTEND_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma LT_reverts_Accounts:
  "LT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: LT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma GT_reverts_Accounts:
  "GT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SLT_reverts_Accounts:
  "SLT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SLT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SGT_reverts_Accounts:
  "SGT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SGT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma EQ_reverts_Accounts:
  "EQ_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: EQ_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma ISZERO_reverts_Accounts:
  "ISZERO_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ISZERO_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma AND_reverts_Accounts:
  "AND_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: AND_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma OR_reverts_Accounts:
  "OR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: OR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma XOR_reverts_Accounts:
  "XOR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: XOR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma NOT_reverts_Accounts:
  "NOT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: NOT_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma BYTE_reverts_Accounts:
  "BYTE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BYTE_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SHL_reverts_Accounts:
  "SHL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SHL_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SHR_reverts_Accounts:
  "SHR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SHR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma SAR_reverts_Accounts:
  "SAR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SAR_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma KECCAK256_reverts_Accounts:
  "KECCAK256_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: KECCAK256_op.simps consume_gas.simps Let_def
           del: gas_exec.simps mem_read.simps
           split: if_splits list.splits)
  by auto

lemma ADDRESS_reverts_Accounts:
  "ADDRESS_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ADDRESS_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma BALANCE_reverts_Accounts:
  "BALANCE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: BALANCE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits)

lemma ORIGIN_reverts_Accounts:
  "ORIGIN_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: ORIGIN_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLER_reverts_Accounts:
  "CALLER_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLER_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLVALUE_reverts_Accounts:
  "CALLVALUE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLVALUE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLDATALOAD_reverts_Accounts:
  "CALLDATALOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLDATALOAD_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma CALLDATASIZE_reverts_Accounts:
  "CALLDATASIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CALLDATASIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CALLDATACOPY_reverts_Accounts:
  "CALLDATACOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: CALLDATACOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma CODESIZE_reverts_Accounts:
  "CODESIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: CODESIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           del: gas_exec.simps get_current_code.simps
           split: if_splits)

lemma CODECOPY_reverts_Accounts:
  "CODECOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: CODECOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_current_code.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits)

lemma GASPRICE_reverts_Accounts:
  "GASPRICE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GASPRICE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma EXTCODESIZE_reverts_Accounts:
  "EXTCODESIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: EXTCODESIZE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits option.splits)

lemma EXTCODECOPY_reverts_Accounts:
  "EXTCODECOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: EXTCODECOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits option.splits)

lemma RETURNDATASIZE_reverts_Accounts:
  "RETURNDATASIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: RETURNDATASIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma RETURNDATACOPY_reverts_Accounts:
  "RETURNDATACOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: RETURNDATACOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma EXTCODEHASH_reverts_Accounts:
  "EXTCODEHASH_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: EXTCODEHASH_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps is_empty_account.simps
           split: if_splits list.splits)

lemma BLOCKHASH_reverts_Accounts:
  "BLOCKHASH_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BLOCKHASH_op.simps consume_gas.simps Let_def
           split: if_splits list.splits option.splits)

lemma COINBASE_reverts_Accounts:
  "COINBASE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: COINBASE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma TIMESTAMP_reverts_Accounts:
  "TIMESTAMP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: TIMESTAMP_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma NUMBER_reverts_Accounts:
  "NUMBER_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: NUMBER_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma PREVRANDAO_reverts_Accounts:
  "PREVRANDAO_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PREVRANDAO_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma GASLIMIT_reverts_Accounts:
  "GASLIMIT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GASLIMIT_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma CHAINID_reverts_Accounts:
  "CHAINID_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: CHAINID_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma SELFBALANCE_reverts_Accounts:
  "SELFBALANCE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: SELFBALANCE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           del: gas_exec.simps get_current_account.simps
           split: if_splits)

lemma BASEFEE_reverts_Accounts:
  "BASEFEE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BASEFEE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma BLOBHASH_reverts_Accounts:
  "BLOBHASH_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BLOBHASH_op.simps consume_gas.simps Let_def split: if_splits list.splits bool.splits)

lemma BLOBBASEFEE_reverts_Accounts:
  "BLOBBASEFEE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: BLOBBASEFEE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits bool.splits)

lemma POP_reverts_Accounts:
  "POP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: POP_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma MLOAD_reverts_Accounts:
  "MLOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: MLOAD_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma MSTORE_reverts_Accounts:
  "MSTORE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: MSTORE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma MSTORE8_reverts_Accounts:
  "MSTORE8_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: MSTORE8_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma SLOAD_reverts_Accounts:
  "SLOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: SLOAD_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_storage_slot.simps mark_storage_warm.simps
           split: if_splits list.splits)

lemma SSTORE_reverts_Accounts:
  "SSTORE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: SSTORE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps
                set_account.simps sstore_gas_refund.simps
           split: if_splits list.splits)

lemma JUMP_reverts_Accounts:
  "JUMP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: JUMP_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma JUMPI_reverts_Accounts:
  "JUMPI_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: JUMPI_op.simps consume_gas.simps Let_def split: if_splits list.splits)

lemma PC_reverts_Accounts:
  "PC_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PC_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma MSIZE_reverts_Accounts:
  "MSIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: MSIZE_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma GAS_reverts_Accounts:
  "GAS_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: GAS_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma JUMPDEST_reverts_Accounts:
  "JUMPDEST_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: JUMPDEST_op.simps consume_gas.simps Let_def split: if_splits)

lemma TLOAD_reverts_Accounts:
  "TLOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: TLOAD_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_Tstorage_slot.simps
           split: if_splits list.splits bool.splits)

lemma TSTORE_reverts_Accounts:
  "TSTORE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: TSTORE_op.simps consume_gas.simps Let_def
           del: gas_exec.simps set_Tstorage_slot.simps get_account.simps set_account.simps
           split: if_splits list.splits bool.splits)

lemma MCOPY_reverts_Accounts:
  "MCOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: MCOPY_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits bool.splits)

lemma PUSH0_reverts_Accounts:
  "PUSH0_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PUSH0_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits bool.splits)

lemma PUSH_reverts_Accounts:
  "PUSH_op sz x env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: PUSH_op.simps consume_gas.simps safe_stack_update.simps Let_def
           split: if_splits)

lemma DUP1_reverts_Accounts:
  "DUP1_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP1_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP2_reverts_Accounts:
  "DUP2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP2_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP3_reverts_Accounts:
  "DUP3_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP3_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP4_reverts_Accounts:
  "DUP4_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP4_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP5_reverts_Accounts:
  "DUP5_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP5_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP6_reverts_Accounts:
  "DUP6_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP6_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP7_reverts_Accounts:
  "DUP7_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP7_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP8_reverts_Accounts:
  "DUP8_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP8_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP9_reverts_Accounts:
  "DUP9_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP9_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP10_reverts_Accounts:
  "DUP10_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP10_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP11_reverts_Accounts:
  "DUP11_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP11_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP12_reverts_Accounts:
  "DUP12_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP12_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP13_reverts_Accounts:
  "DUP13_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP13_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP14_reverts_Accounts:
  "DUP14_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP14_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP15_reverts_Accounts:
  "DUP15_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP15_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma DUP16_reverts_Accounts:
  "DUP16_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: DUP16_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP1_reverts_Accounts:
  "SWAP1_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP1_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP2_reverts_Accounts:
  "SWAP2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP2_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP3_reverts_Accounts:
  "SWAP3_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP3_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP4_reverts_Accounts:
  "SWAP4_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP4_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP5_reverts_Accounts:
  "SWAP5_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP5_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP6_reverts_Accounts:
  "SWAP6_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP6_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP7_reverts_Accounts:
  "SWAP7_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP7_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP8_reverts_Accounts:
  "SWAP8_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP8_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP9_reverts_Accounts:
  "SWAP9_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP9_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP10_reverts_Accounts:
  "SWAP10_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP10_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP11_reverts_Accounts:
  "SWAP11_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP11_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP12_reverts_Accounts:
  "SWAP12_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP12_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP13_reverts_Accounts:
  "SWAP13_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP13_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP14_reverts_Accounts:
  "SWAP14_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP14_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP15_reverts_Accounts:
  "SWAP15_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP15_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma SWAP16_reverts_Accounts:
  "SWAP16_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: SWAP16_op.simps consume_gas.simps Let_def split: if_splits option.splits)

lemma LOG0_reverts_Accounts:
  "LOG0_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: LOG0_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG1_reverts_Accounts:
  "LOG1_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: LOG1_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG2_reverts_Accounts:
  "LOG2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: LOG2_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG3_reverts_Accounts:
  "LOG3_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: LOG3_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG4_reverts_Accounts:
  "LOG4_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: LOG4_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma CREATE_reverts_Accounts:
  "CREATE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: CREATE_op.simps consume_gas.simps Let_def list_case_3_rewrite_ia
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)

lemma CALL_reverts_Accounts:
  "CALL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: CALL_op.simps consume_gas.simps Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits prod.splits)

lemma CALLCODE_reverts_Accounts:
  "CALLCODE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: CALLCODE_op.simps consume_gas.simps Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)

lemma RETURN_reverts_Accounts:
  "RETURN_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: RETURN_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma DELEGATECALL_reverts_Accounts:
  "DELEGATECALL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: DELEGATECALL_op.simps consume_gas.simps Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)

lemma CREATE2_reverts_Accounts:
  "CREATE2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: CREATE2_op.simps consume_gas.simps Let_def list_case_4_rewrite
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)

lemma STATICCALL_reverts_Accounts:
  "STATICCALL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: STATICCALL_op.simps consume_gas.simps Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits option.splits)

lemma REVERT_reverts_Accounts:
  "REVERT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: REVERT_op.simps consume_gas.simps Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
  by auto
lemma INVALID_reverts_Accounts:
  "INVALID_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (auto simp add: INVALID_op.simps)

lemma SELFDESTRUCT_reverts_Accounts:
  "SELFDESTRUCT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  by (simp add: SELFDESTRUCT_op.simps consume_gas.simps Let_def
           del: gas_exec.simps get_balance.simps set_balance.simps mark_address_warm.simps
           split: if_splits list.splits)




lemma execute_mnemonic_reverts_Accounts:
  "execute_mnemonic m env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (cases m)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: STOP_reverts_Accounts ADD_reverts_Accounts MUL_reverts_Accounts
                    SUB_reverts_Accounts DIV_reverts_Accounts SDIV_reverts_Accounts
                    MOD_reverts_Accounts SMOD_reverts_Accounts ADDMOD_reverts_Accounts
                    MULMOD_reverts_Accounts EXP_reverts_Accounts SIGNEXTEND_reverts_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: LT_reverts_Accounts GT_reverts_Accounts SLT_reverts_Accounts
                    SGT_reverts_Accounts EQ_reverts_Accounts ISZERO_reverts_Accounts
                    KECCAK256_reverts_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: AND_reverts_Accounts OR_reverts_Accounts XOR_reverts_Accounts
                    NOT_reverts_Accounts BYTE_reverts_Accounts SHL_reverts_Accounts
                    SHR_reverts_Accounts SAR_reverts_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: ADDRESS_reverts_Accounts BALANCE_reverts_Accounts
                    ORIGIN_reverts_Accounts CALLER_reverts_Accounts
                    CALLVALUE_reverts_Accounts CALLDATALOAD_reverts_Accounts
                    CALLDATASIZE_reverts_Accounts CALLDATACOPY_reverts_Accounts
                    CODESIZE_reverts_Accounts CODECOPY_reverts_Accounts
                    GASPRICE_reverts_Accounts EXTCODESIZE_reverts_Accounts
                    EXTCODECOPY_reverts_Accounts RETURNDATASIZE_reverts_Accounts
                    RETURNDATACOPY_reverts_Accounts EXTCODEHASH_reverts_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: BLOCKHASH_reverts_Accounts COINBASE_reverts_Accounts
                    TIMESTAMP_reverts_Accounts NUMBER_reverts_Accounts
                    PREVRANDAO_reverts_Accounts GASLIMIT_reverts_Accounts
                    CHAINID_reverts_Accounts SELFBALANCE_reverts_Accounts
                    BASEFEE_reverts_Accounts BLOBHASH_reverts_Accounts
                    BLOBBASEFEE_reverts_Accounts)
  subgoal for x
    apply (cases x; auto simp add: execute_mnemonic_def
             intro: POP_reverts_Accounts MLOAD_reverts_Accounts MSTORE_reverts_Accounts
                    MSTORE8_reverts_Accounts MSIZE_reverts_Accounts MCOPY_reverts_Accounts
                    SLOAD_reverts_Accounts SSTORE_reverts_Accounts PC_reverts_Accounts
                    GAS_reverts_Accounts TLOAD_reverts_Accounts TSTORE_reverts_Accounts)
    using SSTORE_reverts_Accounts TSTORE_reverts_Accounts
    by (metis exec_result.inject(3) invalid_result_def mnemonic.simps(150) stack_op.simps(140,144))+
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: PUSH0_reverts_Accounts PUSH_reverts_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: DUP1_reverts_Accounts DUP2_reverts_Accounts DUP3_reverts_Accounts
                    DUP4_reverts_Accounts DUP5_reverts_Accounts DUP6_reverts_Accounts
                    DUP7_reverts_Accounts DUP8_reverts_Accounts DUP9_reverts_Accounts
                    DUP10_reverts_Accounts DUP11_reverts_Accounts DUP12_reverts_Accounts
                    DUP13_reverts_Accounts DUP14_reverts_Accounts DUP15_reverts_Accounts
                    DUP16_reverts_Accounts)
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: SWAP1_reverts_Accounts SWAP2_reverts_Accounts SWAP3_reverts_Accounts
                    SWAP4_reverts_Accounts SWAP5_reverts_Accounts SWAP6_reverts_Accounts
                    SWAP7_reverts_Accounts SWAP8_reverts_Accounts SWAP9_reverts_Accounts
                    SWAP10_reverts_Accounts SWAP11_reverts_Accounts SWAP12_reverts_Accounts
                    SWAP13_reverts_Accounts SWAP14_reverts_Accounts SWAP15_reverts_Accounts
                    SWAP16_reverts_Accounts)
  subgoal for x
    apply (cases x; auto simp add: execute_mnemonic_def)
    using LOG0_reverts_Accounts LOG1_reverts_Accounts LOG2_reverts_Accounts LOG3_reverts_Accounts LOG4_reverts_Accounts
    by (metis exec_result.inject(3) invalid_result_def log_op.simps(21,22,23,24,25) mnemonic.simps(154))+
  subgoal for x
    apply (cases x; auto simp add: execute_mnemonic_def
             intro: CREATE2_reverts_Accounts CALL_reverts_Accounts
                    CALLCODE_reverts_Accounts RETURN_reverts_Accounts
                    DELEGATECALL_reverts_Accounts STATICCALL_reverts_Accounts
                    REVERT_reverts_Accounts INVALID_reverts_Accounts
                    SELFDESTRUCT_reverts_Accounts)
    using CREATE_reverts_Accounts CREATE2_reverts_Accounts SELFDESTRUCT_reverts_Accounts
    by (metis exec_result.inject(3) invalid_result_def mnemonic.simps(155) system_op.simps(91,92,100))+
  subgoal for x
    by (cases x; auto simp add: execute_mnemonic_def
             intro: JUMP_reverts_Accounts JUMPI_reverts_Accounts JUMPDEST_reverts_Accounts)
  done

lemma step_reverts_Accounts:
  "step env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> Accounts \<sigma>' = Accounts \<sigma>"
  apply (simp add: step.simps Let_def
           del: get_current_code.simps instruction_byte_size.simps
                opcode_modifies_pc.simps
           split: if_splits option.splits exec_result.splits)     
  using execute_mnemonic_reverts_Accounts by force

end
