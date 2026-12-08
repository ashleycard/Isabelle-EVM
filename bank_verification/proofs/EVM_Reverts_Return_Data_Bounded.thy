theory EVM_Reverts_Return_Data_Bounded
  imports EVM_Invalid_Preserves_Accounts "../Execution_Relations"
begin
(* this file takes REALLY long...*)

context
begin

lemma STOP_reverts_return_data_bounded:
  "STOP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits)

lemma ADD_reverts_return_data_bounded:
  "ADD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MUL_reverts_return_data_bounded:
  "MUL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SUB_reverts_return_data_bounded:
  "SUB_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma DIV_reverts_return_data_bounded:
  "DIV_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SDIV_reverts_return_data_bounded:
  "SDIV_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MOD_reverts_return_data_bounded:
  "MOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SMOD_reverts_return_data_bounded:
  "SMOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma ADDMOD_reverts_return_data_bounded:
  "ADDMOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MULMOD_reverts_return_data_bounded:
  "MULMOD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma EXP_reverts_return_data_bounded:
  "EXP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SIGNEXTEND_reverts_return_data_bounded:
  "SIGNEXTEND_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma LT_reverts_return_data_bounded:
  "LT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma GT_reverts_return_data_bounded:
  "GT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SLT_reverts_return_data_bounded:
  "SLT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SGT_reverts_return_data_bounded:
  "SGT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma EQ_reverts_return_data_bounded:
  "EQ_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma ISZERO_reverts_return_data_bounded:
  "ISZERO_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma AND_reverts_return_data_bounded:
  "AND_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma OR_reverts_return_data_bounded:
  "OR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma XOR_reverts_return_data_bounded:
  "XOR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma NOT_reverts_return_data_bounded:
  "NOT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma BYTE_reverts_return_data_bounded:
  "BYTE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SHL_reverts_return_data_bounded:
  "SHL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SHR_reverts_return_data_bounded:
  "SHR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SAR_reverts_return_data_bounded:
  "SAR_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma KECCAK256_reverts_return_data_bounded:
  "KECCAK256_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (simp add: Let_def
           del: gas_exec.simps mem_read.simps
           split: if_splits list.splits)
  by auto

lemma ADDRESS_reverts_return_data_bounded:
  "ADDRESS_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma BALANCE_reverts_return_data_bounded:
  "BALANCE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits)

lemma ORIGIN_reverts_return_data_bounded:
  "ORIGIN_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLER_reverts_return_data_bounded:
  "CALLER_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLVALUE_reverts_return_data_bounded:
  "CALLVALUE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLDATALOAD_reverts_return_data_bounded:
  "CALLDATALOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma CALLDATASIZE_reverts_return_data_bounded:
  "CALLDATASIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLDATACOPY_reverts_return_data_bounded:
  "CALLDATACOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma CODESIZE_reverts_return_data_bounded:
  "CODESIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_current_code.simps
           split: if_splits)

lemma CODECOPY_reverts_return_data_bounded:
  "CODECOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_current_code.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits)

lemma GASPRICE_reverts_return_data_bounded:
  "GASPRICE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma EXTCODESIZE_reverts_return_data_bounded:
  "EXTCODESIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits option.splits)

lemma EXTCODECOPY_reverts_return_data_bounded:
  "EXTCODECOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits option.splits)

lemma RETURNDATASIZE_reverts_return_data_bounded:
  "RETURNDATASIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma RETURNDATACOPY_reverts_return_data_bounded:
  "RETURNDATACOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma EXTCODEHASH_reverts_return_data_bounded:
  "EXTCODEHASH_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps is_empty_account.simps
           split: if_splits list.splits)

lemma BLOCKHASH_reverts_return_data_bounded:
  "BLOCKHASH_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits list.splits option.splits)

lemma COINBASE_reverts_return_data_bounded:
  "COINBASE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma TIMESTAMP_reverts_return_data_bounded:
  "TIMESTAMP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma NUMBER_reverts_return_data_bounded:
  "NUMBER_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma PREVRANDAO_reverts_return_data_bounded:
  "PREVRANDAO_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma GASLIMIT_reverts_return_data_bounded:
  "GASLIMIT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CHAINID_reverts_return_data_bounded:
  "CHAINID_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma SELFBALANCE_reverts_return_data_bounded:
  "SELFBALANCE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_current_account.simps
           split: if_splits)

lemma BASEFEE_reverts_return_data_bounded:
  "BASEFEE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma BLOBHASH_reverts_return_data_bounded:
  "BLOBHASH_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits bool.splits)

lemma BLOBBASEFEE_reverts_return_data_bounded:
  "BLOBBASEFEE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits bool.splits)

lemma POP_reverts_return_data_bounded:
  "POP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MLOAD_reverts_return_data_bounded:
  "MLOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma MSTORE_reverts_return_data_bounded:
  "MSTORE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma MSTORE8_reverts_return_data_bounded:
  "MSTORE8_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma SLOAD_reverts_return_data_bounded:
  "SLOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_storage_slot.simps mark_storage_warm.simps
           split: if_splits list.splits)

lemma SSTORE_reverts_return_data_bounded:
  "SSTORE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps
                set_account.simps sstore_gas_refund.simps
           split: if_splits list.splits)

lemma JUMP_reverts_return_data_bounded:
  "JUMP_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma JUMPI_reverts_return_data_bounded:
  "JUMPI_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma PC_reverts_return_data_bounded:
  "PC_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma MSIZE_reverts_return_data_bounded:
  "MSIZE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma GAS_reverts_return_data_bounded:
  "GAS_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma JUMPDEST_reverts_return_data_bounded:
  "JUMPDEST_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits)

lemma TLOAD_reverts_return_data_bounded:
  "TLOAD_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_Tstorage_slot.simps
           split: if_splits list.splits bool.splits)

lemma TSTORE_reverts_return_data_bounded:
  "TSTORE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps set_Tstorage_slot.simps get_account.simps set_account.simps
           split: if_splits list.splits bool.splits)

lemma MCOPY_reverts_return_data_bounded:
  "MCOPY_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits bool.splits)

lemma PUSH0_reverts_return_data_bounded:
  "PUSH0_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits bool.splits)

lemma PUSH_reverts_return_data_bounded:
  "PUSH_op sz x env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma DUP1_reverts_return_data_bounded:
  "DUP1_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP2_reverts_return_data_bounded:
  "DUP2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP3_reverts_return_data_bounded:
  "DUP3_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP4_reverts_return_data_bounded:
  "DUP4_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP5_reverts_return_data_bounded:
  "DUP5_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP6_reverts_return_data_bounded:
  "DUP6_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP7_reverts_return_data_bounded:
  "DUP7_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP8_reverts_return_data_bounded:
  "DUP8_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP9_reverts_return_data_bounded:
  "DUP9_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP10_reverts_return_data_bounded:
  "DUP10_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP11_reverts_return_data_bounded:
  "DUP11_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP12_reverts_return_data_bounded:
  "DUP12_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP13_reverts_return_data_bounded:
  "DUP13_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP14_reverts_return_data_bounded:
  "DUP14_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP15_reverts_return_data_bounded:
  "DUP15_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP16_reverts_return_data_bounded:
  "DUP16_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP1_reverts_return_data_bounded:
  "SWAP1_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP2_reverts_return_data_bounded:
  "SWAP2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP3_reverts_return_data_bounded:
  "SWAP3_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP4_reverts_return_data_bounded:
  "SWAP4_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP5_reverts_return_data_bounded:
  "SWAP5_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP6_reverts_return_data_bounded:
  "SWAP6_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP7_reverts_return_data_bounded:
  "SWAP7_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP8_reverts_return_data_bounded:
  "SWAP8_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP9_reverts_return_data_bounded:
  "SWAP9_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP10_reverts_return_data_bounded:
  "SWAP10_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP11_reverts_return_data_bounded:
  "SWAP11_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP12_reverts_return_data_bounded:
  "SWAP12_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP13_reverts_return_data_bounded:
  "SWAP13_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP14_reverts_return_data_bounded:
  "SWAP14_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP15_reverts_return_data_bounded:
  "SWAP15_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP16_reverts_return_data_bounded:
  "SWAP16_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma LOG0_reverts_return_data_bounded:
  "LOG0_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG1_reverts_return_data_bounded:
  "LOG1_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG2_reverts_return_data_bounded:
  "LOG2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG3_reverts_return_data_bounded:
  "LOG3_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG4_reverts_return_data_bounded:
  "LOG4_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma CREATE_reverts_return_data_bounded:
  "CREATE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_3_rewrite_ia
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)


lemma CALL_reverts_return_data_bounded:
  "CALL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits prod.splits)


lemma CALLCODE_reverts_return_data_bounded:
  "CALLCODE_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)

lemma RETURN_reverts_return_data_bounded:
  "RETURN_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)


lemma DELEGATECALL_reverts_return_data_bounded:
  "DELEGATECALL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)

lemma CREATE2_reverts_return_data_bounded:
  "CREATE2_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_4_rewrite
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)

lemma STATICCALL_reverts_return_data_bounded:
  "STATICCALL_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits option.splits)

lemma memory_read_length:
  "length (memory_read offset ret_size mem) = ret_size"
  by simp


lemma REVERT_reverts_return_data_bounded:
  "REVERT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (subgoal_tac "\<exists>w :: 256 word. length rd = unat w")
   apply (metis unat_lt2p)
  apply (unfold REVERT_op.simps consume_gas.simps Let_def)
  apply (clarsimp split: if_splits list.splits)
  apply fast
  done
lemma INVALID_reverts_return_data_bounded:
  "INVALID_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by auto


lemma SELFDESTRUCT_reverts_return_data_bounded:
  "SELFDESTRUCT_op env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_balance.simps set_balance.simps mark_address_warm.simps
           split: if_splits list.splits)


lemma Arithmetic_reverts_return_data_bounded:
  "execute_mnemonic (Arithmetic x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using STOP_reverts_return_data_bounded ADD_reverts_return_data_bounded MUL_reverts_return_data_bounded
        SUB_reverts_return_data_bounded DIV_reverts_return_data_bounded SDIV_reverts_return_data_bounded
        MOD_reverts_return_data_bounded SMOD_reverts_return_data_bounded ADDMOD_reverts_return_data_bounded
        MULMOD_reverts_return_data_bounded EXP_reverts_return_data_bounded SIGNEXTEND_reverts_return_data_bounded
  apply (simp_all
           del: STOP_op.simps ADD_op.simps MUL_op.simps SUB_op.simps DIV_op.simps SDIV_op.simps
                MOD_op.simps SMOD_op.simps ADDMOD_op.simps MULMOD_op.simps EXP_op.simps SIGNEXTEND_op.simps)
  done

lemma Comparison_reverts_return_data_bounded:
  "execute_mnemonic (Comparison x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using LT_reverts_return_data_bounded GT_reverts_return_data_bounded SLT_reverts_return_data_bounded
        SGT_reverts_return_data_bounded EQ_reverts_return_data_bounded ISZERO_reverts_return_data_bounded
        KECCAK256_reverts_return_data_bounded
  apply (simp_all del: gas_exec.simps mem_read.simps)
  done

lemma Bitwise_reverts_return_data_bounded:
  "execute_mnemonic (Bitwise x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using AND_reverts_return_data_bounded OR_reverts_return_data_bounded XOR_reverts_return_data_bounded
        NOT_reverts_return_data_bounded BYTE_reverts_return_data_bounded SHL_reverts_return_data_bounded
        SHR_reverts_return_data_bounded SAR_reverts_return_data_bounded
  apply (simp_all
           del: AND_op.simps OR_op.simps XOR_op.simps NOT_op.simps BYTE_op.simps SHL_op.simps SHR_op.simps SAR_op.simps)
  done

lemma EnvInfo_reverts_return_data_bounded:
  "execute_mnemonic (EnvInfo x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using ADDRESS_reverts_return_data_bounded BALANCE_reverts_return_data_bounded ORIGIN_reverts_return_data_bounded
        CALLER_reverts_return_data_bounded CALLVALUE_reverts_return_data_bounded CALLDATALOAD_reverts_return_data_bounded
        CALLDATASIZE_reverts_return_data_bounded CALLDATACOPY_reverts_return_data_bounded CODESIZE_reverts_return_data_bounded
        CODECOPY_reverts_return_data_bounded GASPRICE_reverts_return_data_bounded EXTCODESIZE_reverts_return_data_bounded
        EXTCODECOPY_reverts_return_data_bounded RETURNDATASIZE_reverts_return_data_bounded
        RETURNDATACOPY_reverts_return_data_bounded EXTCODEHASH_reverts_return_data_bounded
  apply (simp_all
           del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                required_memory_size.simps get_current_code.simps is_empty_account.simps)
  done

lemma BlockInfo_reverts_return_data_bounded:
  "execute_mnemonic (BlockInfo x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using BLOCKHASH_reverts_return_data_bounded COINBASE_reverts_return_data_bounded TIMESTAMP_reverts_return_data_bounded
        NUMBER_reverts_return_data_bounded PREVRANDAO_reverts_return_data_bounded GASLIMIT_reverts_return_data_bounded
        CHAINID_reverts_return_data_bounded SELFBALANCE_reverts_return_data_bounded BASEFEE_reverts_return_data_bounded
        BLOBHASH_reverts_return_data_bounded BLOBBASEFEE_reverts_return_data_bounded
  apply (simp_all del: gas_exec.simps get_current_account.simps)
  done

lemma StackOp_reverts_return_data_bounded:
  "execute_mnemonic (StackOp x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using POP_reverts_return_data_bounded MLOAD_reverts_return_data_bounded MSTORE_reverts_return_data_bounded
        MSTORE8_reverts_return_data_bounded MSIZE_reverts_return_data_bounded MCOPY_reverts_return_data_bounded
        SLOAD_reverts_return_data_bounded SSTORE_reverts_return_data_bounded PC_reverts_return_data_bounded
        GAS_reverts_return_data_bounded TLOAD_reverts_return_data_bounded TSTORE_reverts_return_data_bounded
  apply (simp_all
           del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
           split: if_splits)
  done

lemma PushOp_reverts_return_data_bounded:
  "execute_mnemonic (PushOp x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using PUSH0_reverts_return_data_bounded PUSH_reverts_return_data_bounded
  apply (simp_all del: PUSH0_op.simps PUSH_op.simps)
  done

lemma DupOp_reverts_return_data_bounded:
  "execute_mnemonic (DupOp x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using DUP1_reverts_return_data_bounded DUP2_reverts_return_data_bounded DUP3_reverts_return_data_bounded
        DUP4_reverts_return_data_bounded DUP5_reverts_return_data_bounded DUP6_reverts_return_data_bounded
        DUP7_reverts_return_data_bounded DUP8_reverts_return_data_bounded DUP9_reverts_return_data_bounded
        DUP10_reverts_return_data_bounded DUP11_reverts_return_data_bounded DUP12_reverts_return_data_bounded
        DUP13_reverts_return_data_bounded DUP14_reverts_return_data_bounded DUP15_reverts_return_data_bounded
        DUP16_reverts_return_data_bounded
  apply (simp_all
           del: DUP1_op.simps DUP2_op.simps DUP3_op.simps DUP4_op.simps DUP5_op.simps DUP6_op.simps
                DUP7_op.simps DUP8_op.simps DUP9_op.simps DUP10_op.simps DUP11_op.simps DUP12_op.simps
                DUP13_op.simps DUP14_op.simps DUP15_op.simps DUP16_op.simps)
  done

lemma SwapOp_reverts_return_data_bounded:
  "execute_mnemonic (SwapOp x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using SWAP1_reverts_return_data_bounded SWAP2_reverts_return_data_bounded SWAP3_reverts_return_data_bounded
        SWAP4_reverts_return_data_bounded SWAP5_reverts_return_data_bounded SWAP6_reverts_return_data_bounded
        SWAP7_reverts_return_data_bounded SWAP8_reverts_return_data_bounded SWAP9_reverts_return_data_bounded
        SWAP10_reverts_return_data_bounded SWAP11_reverts_return_data_bounded SWAP12_reverts_return_data_bounded
        SWAP13_reverts_return_data_bounded SWAP14_reverts_return_data_bounded SWAP15_reverts_return_data_bounded
        SWAP16_reverts_return_data_bounded
  apply (simp_all
           del: SWAP1_op.simps SWAP2_op.simps SWAP3_op.simps SWAP4_op.simps SWAP5_op.simps SWAP6_op.simps
                SWAP7_op.simps SWAP8_op.simps SWAP9_op.simps SWAP10_op.simps SWAP11_op.simps SWAP12_op.simps
                SWAP13_op.simps SWAP14_op.simps SWAP15_op.simps SWAP16_op.simps)
  done

lemma LogOp_reverts_return_data_bounded:
  "execute_mnemonic (LogOp x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using LOG0_reverts_return_data_bounded LOG1_reverts_return_data_bounded LOG2_reverts_return_data_bounded
        LOG3_reverts_return_data_bounded LOG4_reverts_return_data_bounded
  apply (simp_all del: gas_exec.simps memory_read.simps required_memory_size.simps split: if_splits)
  done

lemma SystemOp_reverts_return_data_bounded:
  "execute_mnemonic (SystemOp x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using CREATE_reverts_return_data_bounded CALL_reverts_return_data_bounded CALLCODE_reverts_return_data_bounded
        RETURN_reverts_return_data_bounded DELEGATECALL_reverts_return_data_bounded CREATE2_reverts_return_data_bounded
        STATICCALL_reverts_return_data_bounded REVERT_reverts_return_data_bounded INVALID_reverts_return_data_bounded
        SELFDESTRUCT_reverts_return_data_bounded
  apply (simp_all
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps set_balance.simps
                address_access_cost.simps call_depth_check.simps mark_address_warm.simps
                required_memory_size.simps memory_read.simps set_nonce.simps
           split: if_splits)
  done

lemma ControlFlow_reverts_return_data_bounded:
  "execute_mnemonic (ControlFlow x) env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using JUMP_reverts_return_data_bounded JUMPI_reverts_return_data_bounded JUMPDEST_reverts_return_data_bounded
  apply simp_all
  done


lemma execute_mnemonic_reverts_return_data_bounded:
  "execute_mnemonic m env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases m)
  subgoal using Arithmetic_reverts_return_data_bounded by blast
  subgoal using Comparison_reverts_return_data_bounded by blast
  subgoal using Bitwise_reverts_return_data_bounded by blast
  subgoal using EnvInfo_reverts_return_data_bounded by blast
  subgoal using BlockInfo_reverts_return_data_bounded by blast
  subgoal using StackOp_reverts_return_data_bounded by blast
  subgoal using PushOp_reverts_return_data_bounded by blast
  subgoal using DupOp_reverts_return_data_bounded by blast
  subgoal using SwapOp_reverts_return_data_bounded by blast
  subgoal using LogOp_reverts_return_data_bounded by blast
  subgoal using SystemOp_reverts_return_data_bounded by blast
  subgoal using ControlFlow_reverts_return_data_bounded by blast
  done



lemma ADD_return_data_pres:
  "case ADD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma Return_data_mark_address_warm [simp]:
  "Return_data (mark_address_warm \<sigma> a) = Return_data \<sigma>"
  by simp

lemma Return_data_mark_storage_warm [simp]:
  "Return_data (mark_storage_warm \<sigma> a k) = Return_data \<sigma>"
  by simp

lemma Return_data_set_account [simp]:
  "Return_data (set_account \<sigma> a acc) = Return_data \<sigma>"
  by simp

lemma Return_data_set_balance [simp]:
  "Return_data (set_balance \<sigma> a bal) = Return_data \<sigma>"
  by simp

lemma Return_data_set_nonce [simp]:
  "Return_data (set_nonce \<sigma> a n) = Return_data \<sigma>"
  by simp

lemma Return_data_init_call_state [simp]:
  "Return_data (init_call_state \<sigma> g a1 a2) = Return_data \<sigma>"
  by (simp add: init_call_state_def)

lemma Return_data_expand_memory_for_call:
  "expand_memory_for_call o1 s1 o2 s2 \<sigma> = (cd, \<sigma>') \<Longrightarrow> Return_data \<sigma>' = Return_data \<sigma>"
  by (auto simp add: expand_memory_for_call_def Let_def split: prod.splits)

lemma BALANCE_return_data_pres:
  "case BALANCE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits exec_result.splits)

lemma MSTORE_return_data_pres:
  "case MSTORE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma CALL_return_data_pres:
  "case CALL_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def list_case_7_rewrite Return_data_expand_memory_for_call
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits prod.splits exec_result.splits)

lemma Return_data_set_storage_slot [simp]:
  "Return_data (set_storage_slot \<sigma> addr slot val) = Return_data \<sigma>"
  by (simp add: Let_def)

lemma Return_data_set_Tstorage_slot [simp]:
  "Return_data (set_Tstorage_slot \<sigma> addr slot val) = Return_data \<sigma>"
  by (simp add: Let_def)

lemma Return_data_mem_read:
  "mem_read o1 s1 \<sigma> = (\<sigma>', bytes) \<Longrightarrow> Return_data \<sigma>' = Return_data \<sigma>"
  by (auto simp add: Let_def split: prod.splits)

lemma STOP_return_data_pres:
  "case STOP_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma MUL_return_data_pres:
  "case MUL_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SUB_return_data_pres:
  "case SUB_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma DIV_return_data_pres:
  "case DIV_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SDIV_return_data_pres:
  "case SDIV_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma MOD_return_data_pres:
  "case MOD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SMOD_return_data_pres:
  "case SMOD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps
           split: if_splits list.splits exec_result.splits)

lemma ADDMOD_return_data_pres:
  "case ADDMOD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps
           split: if_splits list.splits exec_result.splits)

lemma MULMOD_return_data_pres:
  "case MULMOD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps
           split: if_splits list.splits exec_result.splits)

lemma EXP_return_data_pres:
  "case EXP_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps
           split: if_splits list.splits exec_result.splits)

lemma SIGNEXTEND_return_data_pres:
  "case SIGNEXTEND_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps
           split: if_splits list.splits exec_result.splits)

lemma LT_return_data_pres:
  "case LT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma GT_return_data_pres:
  "case GT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SLT_return_data_pres:
  "case SLT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SGT_return_data_pres:
  "case SGT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma EQ_return_data_pres:
  "case EQ_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma ISZERO_return_data_pres:
  "case ISZERO_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma KECCAK256_return_data_pres:
  "case KECCAK256_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  apply (simp add: Let_def Return_data_mem_read
           del: gas_exec.simps mem_read.simps
           split: if_splits list.splits exec_result.splits)
  by auto

lemma AND_return_data_pres:
  "case AND_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma OR_return_data_pres:
  "case OR_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma XOR_return_data_pres:
  "case XOR_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma NOT_return_data_pres:
  "case NOT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma BYTE_return_data_pres:
  "case BYTE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SHL_return_data_pres:
  "case SHL_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SHR_return_data_pres:
  "case SHR_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma SAR_return_data_pres:
  "case SAR_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma ADDRESS_return_data_pres:
  "case ADDRESS_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma ORIGIN_return_data_pres:
  "case ORIGIN_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma CALLER_return_data_pres:
  "case CALLER_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma CALLVALUE_return_data_pres:
  "case CALLVALUE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma CALLDATALOAD_return_data_pres:
  "case CALLDATALOAD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma CALLDATASIZE_return_data_pres:
  "case CALLDATASIZE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma CALLDATACOPY_return_data_pres:
  "case CALLDATACOPY_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma CODESIZE_return_data_pres:
  "case CODESIZE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_current_code.simps
           split: if_splits exec_result.splits)

lemma CODECOPY_return_data_pres:
  "case CODECOPY_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_current_code.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma GASPRICE_return_data_pres:
  "case GASPRICE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma EXTCODESIZE_return_data_pres:
  "case EXTCODESIZE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits option.splits exec_result.splits)

lemma EXTCODECOPY_return_data_pres:
  "case EXTCODECOPY_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits option.splits exec_result.splits)

lemma RETURNDATASIZE_return_data_pres:
  "case RETURNDATASIZE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma RETURNDATACOPY_return_data_pres:
  "case RETURNDATACOPY_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma EXTCODEHASH_return_data_pres:
  "case EXTCODEHASH_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps is_empty_account.simps
           split: if_splits list.splits exec_result.splits)

lemma BLOCKHASH_return_data_pres:
  "case BLOCKHASH_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits option.splits exec_result.splits)

lemma COINBASE_return_data_pres:
  "case COINBASE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma TIMESTAMP_return_data_pres:
  "case TIMESTAMP_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma NUMBER_return_data_pres:
  "case NUMBER_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma PREVRANDAO_return_data_pres:
  "case PREVRANDAO_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma GASLIMIT_return_data_pres:
  "case GASLIMIT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma CHAINID_return_data_pres:
  "case CHAINID_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma SELFBALANCE_return_data_pres:
  "case SELFBALANCE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_current_account.simps
           split: if_splits exec_result.splits)

lemma BASEFEE_return_data_pres:
  "case BASEFEE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma BLOBHASH_return_data_pres:
  "case BLOBHASH_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits bool.splits exec_result.splits)

lemma BLOBBASEFEE_return_data_pres:
  "case BLOBBASEFEE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits bool.splits exec_result.splits)

lemma POP_return_data_pres:
  "case POP_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma MLOAD_return_data_pres:
  "case MLOAD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma MSTORE8_return_data_pres:
  "case MSTORE8_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma MSIZE_return_data_pres:
  "case MSIZE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma MCOPY_return_data_pres:
  "case MCOPY_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits bool.splits exec_result.splits)

lemma SLOAD_return_data_pres:
  "case SLOAD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_storage_slot.simps mark_storage_warm.simps
           split: if_splits list.splits exec_result.splits)

lemma SSTORE_return_data_pres:
  "case SSTORE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps
                set_account.simps sstore_gas_refund.simps
           split: if_splits list.splits exec_result.splits)

lemma PC_return_data_pres:
  "case PC_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma GAS_return_data_pres:
  "case GAS_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma JUMPDEST_return_data_pres:
  "case JUMPDEST_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma TLOAD_return_data_pres:
  "case TLOAD_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_Tstorage_slot.simps
           split: if_splits list.splits bool.splits exec_result.splits)

lemma TSTORE_return_data_pres:
  "case TSTORE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps set_Tstorage_slot.simps get_account.simps set_account.simps
           split: if_splits list.splits bool.splits exec_result.splits)

lemma PUSH0_return_data_pres:
  "case PUSH0_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits bool.splits exec_result.splits)

lemma PUSH_return_data_pres:
  "case PUSH_op sz x env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits exec_result.splits)

lemma DUP1_return_data_pres:
  "case DUP1_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP2_return_data_pres:
  "case DUP2_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP3_return_data_pres:
  "case DUP3_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP4_return_data_pres:
  "case DUP4_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP5_return_data_pres:
  "case DUP5_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP6_return_data_pres:
  "case DUP6_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP7_return_data_pres:
  "case DUP7_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP8_return_data_pres:
  "case DUP8_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP9_return_data_pres:
  "case DUP9_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP10_return_data_pres:
  "case DUP10_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP11_return_data_pres:
  "case DUP11_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP12_return_data_pres:
  "case DUP12_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP13_return_data_pres:
  "case DUP13_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP14_return_data_pres:
  "case DUP14_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP15_return_data_pres:
  "case DUP15_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma DUP16_return_data_pres:
  "case DUP16_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP1_return_data_pres:
  "case SWAP1_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP2_return_data_pres:
  "case SWAP2_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP3_return_data_pres:
  "case SWAP3_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP4_return_data_pres:
  "case SWAP4_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP5_return_data_pres:
  "case SWAP5_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP6_return_data_pres:
  "case SWAP6_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP7_return_data_pres:
  "case SWAP7_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP8_return_data_pres:
  "case SWAP8_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP9_return_data_pres:
  "case SWAP9_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP10_return_data_pres:
  "case SWAP10_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP11_return_data_pres:
  "case SWAP11_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP12_return_data_pres:
  "case SWAP12_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP13_return_data_pres:
  "case SWAP13_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP14_return_data_pres:
  "case SWAP14_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP15_return_data_pres:
  "case SWAP15_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma SWAP16_return_data_pres:
  "case SWAP16_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits option.splits exec_result.splits)

lemma LOG0_return_data_pres:
  "case LOG0_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma LOG1_return_data_pres:
  "case LOG1_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma LOG2_return_data_pres:
  "case LOG2_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma LOG3_return_data_pres:
  "case LOG3_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma LOG4_return_data_pres:
  "case LOG4_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits exec_result.splits)

lemma CREATE_op_done_return_data_pres:
  "CREATE_op env \<sigma> = Done \<sigma>' fin' \<Longrightarrow> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold CREATE_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_3_rewrite_ia
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  done

lemma CREATE_op_continue_return_data_pres:
  "CREATE_op env \<sigma> = Continue \<sigma>' \<Longrightarrow> Return_data \<sigma>' = [] \<or> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold CREATE_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_3_rewrite_ia
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  done

lemma CREATE_op_call_return_data_pres:
  "CREATE_op env \<sigma> = Call env' \<sigma>_call frame \<Longrightarrow> Return_data \<sigma>_call = [] \<or> Return_data \<sigma>_call = Return_data \<sigma>"
  apply (unfold CREATE_op.simps consume_gas.simps Let_def)
  apply (fastforce simp add: list_case_3_rewrite_ia
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  done

lemma CREATE_return_data_pres:
  "case CREATE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases "CREATE_op env \<sigma>")
  case (Done \<sigma>' fin')
  then show ?thesis using CREATE_op_done_return_data_pres by simp
next
  case (Continue \<sigma>')
  then show ?thesis using CREATE_op_continue_return_data_pres by fastforce
next
  case (Call env' \<sigma>_call frame)
  then show ?thesis using CREATE_op_call_return_data_pres by fastforce
qed

lemma CALLCODE_op_done_return_data_pres:
  "CALLCODE_op env \<sigma> = Done \<sigma>' fin' \<Longrightarrow> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold CALLCODE_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_7_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  done


lemma CALLCODE_op_continue_return_data_pres:
  "CALLCODE_op env \<sigma> = Continue \<sigma>' \<Longrightarrow> Return_data \<sigma>' = [] \<or> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold CALLCODE_op.simps consume_gas.simps Let_def)
  apply (fastforce simp add: list_case_7_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  done



lemma CALLCODE_op_call_return_data_pres:
  "CALLCODE_op env \<sigma> = Call env' \<sigma>_call frame \<Longrightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  apply (unfold CALLCODE_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_7_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  done

lemma CALLCODE_return_data_pres:
  "case CALLCODE_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
proof (cases "CALLCODE_op env \<sigma>")
  case (Done \<sigma>' fin')
  then show ?thesis using CALLCODE_op_done_return_data_pres by simp
next
  case (Continue \<sigma>')
  then show ?thesis using CALLCODE_op_continue_return_data_pres by fastforce
next
  case (Call env' \<sigma>_call frame)
  then show ?thesis using CALLCODE_op_call_return_data_pres by simp
qed

lemma RETURN_op_done_return_data_bounded:
  "RETURN_op env \<sigma> = Done \<sigma>' fin' \<Longrightarrow>
   Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)"
  apply (subgoal_tac "Return_data \<sigma>' = Return_data \<sigma> \<or> (\<exists>w :: 256 word. length (Return_data \<sigma>') = unat w)")
   apply (metis unat_lt2p)
  apply (unfold RETURN_op.simps consume_gas.simps Let_def)
  apply (auto split: if_splits list.splits)
  done

lemma RETURN_op_is_Done: "\<exists>\<sigma>' fin'. RETURN_op env \<sigma> = Done \<sigma>' fin'"
  by (auto simp add: Let_def split: if_splits list.splits prod.splits)

lemma RETURN_return_data_pres:
  "case RETURN_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
proof (cases "RETURN_op env \<sigma>")
  case (Done \<sigma>' fin')
  then show ?thesis using RETURN_op_done_return_data_bounded by simp
next
  case (Continue \<sigma>')
  obtain \<sigma>'' fin'' where "RETURN_op env \<sigma> = Done \<sigma>'' fin''" using RETURN_op_is_Done by blast
  with Continue have False by simp
  then show ?thesis ..
next
  case (Call env' \<sigma>_call frame)
  obtain \<sigma>'' fin'' where "RETURN_op env \<sigma> = Done \<sigma>'' fin''" using RETURN_op_is_Done by blast
  with Call have False by simp
  then show ?thesis ..
qed

lemma DELEGATECALL_op_done_return_data_pres:
  "DELEGATECALL_op env \<sigma> = Done \<sigma>' fin' \<Longrightarrow> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold DELEGATECALL_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_6_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  done

lemma DELEGATECALL_op_continue_return_data_pres:
  "DELEGATECALL_op env \<sigma> = Continue \<sigma>' \<Longrightarrow> Return_data \<sigma>' = [] \<or> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold DELEGATECALL_op.simps consume_gas.simps Let_def)
  apply (fastforce simp add: list_case_6_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  done

lemma DELEGATECALL_op_call_return_data_pres:
  "DELEGATECALL_op env \<sigma> = Call env' \<sigma>_call frame \<Longrightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  apply (unfold DELEGATECALL_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_6_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)
  done

lemma DELEGATECALL_return_data_pres:
  "case DELEGATECALL_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
proof (cases "DELEGATECALL_op env \<sigma>")
  case (Done \<sigma>' fin')
  then show ?thesis using DELEGATECALL_op_done_return_data_pres by simp
next
  case (Continue \<sigma>')
  then show ?thesis using DELEGATECALL_op_continue_return_data_pres by fastforce
next
  case (Call env' \<sigma>_call frame)
  then show ?thesis using DELEGATECALL_op_call_return_data_pres by simp
qed

lemma CREATE2_op_done_return_data_pres:
  "CREATE2_op env \<sigma> = Done \<sigma>' fin' \<Longrightarrow> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold CREATE2_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_4_rewrite
           del: get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  done

lemma CREATE2_op_continue_return_data_pres:
  "CREATE2_op env \<sigma> = Continue \<sigma>' \<Longrightarrow> Return_data \<sigma>' = [] \<or> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold CREATE2_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_4_rewrite
           del: get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  done

lemma CREATE2_op_call_return_data_pres:
  "CREATE2_op env \<sigma> = Call env' \<sigma>_call frame \<Longrightarrow> Return_data \<sigma>_call = [] \<or> Return_data \<sigma>_call = Return_data \<sigma>"
  apply (unfold CREATE2_op.simps consume_gas.simps Let_def)
  apply (fastforce simp add: list_case_4_rewrite
           del: get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)
  done

lemma CREATE2_return_data_pres:
  "case CREATE2_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases "CREATE2_op env \<sigma>")
  case (Done \<sigma>' fin')
  then show ?thesis using CREATE2_op_done_return_data_pres by simp
next
  case (Continue \<sigma>')
  then show ?thesis using CREATE2_op_continue_return_data_pres by fastforce
next
  case (Call env' \<sigma>_call frame)
  then show ?thesis using CREATE2_op_call_return_data_pres by fastforce
qed

lemma STATICCALL_op_done_return_data_pres:
  "STATICCALL_op env \<sigma> = Done \<sigma>' fin' \<Longrightarrow> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold STATICCALL_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_6_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits option.splits)
  done

lemma STATICCALL_op_continue_return_data_pres:
  "STATICCALL_op env \<sigma> = Continue \<sigma>' \<Longrightarrow> Return_data \<sigma>' = [] \<or> Return_data \<sigma>' = Return_data \<sigma>"
  apply (unfold STATICCALL_op.simps consume_gas.simps Let_def)
  apply (fastforce simp add: list_case_6_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits option.splits)
  done

lemma STATICCALL_op_call_return_data_pres:
  "STATICCALL_op env \<sigma> = Call env' \<sigma>_call frame \<Longrightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  apply (unfold STATICCALL_op.simps consume_gas.simps Let_def)
  apply (auto simp add: list_case_6_rewrite Return_data_expand_memory_for_call
           del: get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits option.splits)
  done

lemma STATICCALL_return_data_pres:
  "case STATICCALL_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
proof (cases "STATICCALL_op env \<sigma>")
  case (Done \<sigma>' fin')
  then show ?thesis using STATICCALL_op_done_return_data_pres by simp
next
  case (Continue \<sigma>')
  then show ?thesis using STATICCALL_op_continue_return_data_pres by fastforce
next
  case (Call env' \<sigma>_call frame)
  then show ?thesis using STATICCALL_op_call_return_data_pres by simp
qed

lemma REVERT_op_done_return_data_bounded:
  "REVERT_op env \<sigma> = Done \<sigma>' fin' \<Longrightarrow>
   Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)"
  apply (subgoal_tac "Return_data \<sigma>' = Return_data \<sigma> \<or> (\<exists>w :: 256 word. length (Return_data \<sigma>') = unat w)")
   apply (metis unat_lt2p)
  apply (unfold REVERT_op.simps consume_gas.simps Let_def)
  apply (auto split: if_splits list.splits)
  done

lemma REVERT_op_is_Done: "\<exists>\<sigma>' fin'. REVERT_op env \<sigma> = Done \<sigma>' fin'"
  by (auto simp add: Let_def split: if_splits list.splits prod.splits)

lemma REVERT_return_data_pres:
  "case REVERT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
proof (cases "REVERT_op env \<sigma>")
  case (Done \<sigma>' fin')
  then show ?thesis using REVERT_op_done_return_data_bounded by simp
next
  case (Continue \<sigma>')
  obtain \<sigma>'' fin'' where "REVERT_op env \<sigma> = Done \<sigma>'' fin''" using REVERT_op_is_Done by blast
  with Continue have False by simp
  then show ?thesis ..
next
  case (Call env' \<sigma>_call frame)
  obtain \<sigma>'' fin'' where "REVERT_op env \<sigma> = Done \<sigma>'' fin''" using REVERT_op_is_Done by blast
  with Call have False by simp
  then show ?thesis ..
qed

lemma INVALID_return_data_pres:
  "case INVALID_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: exec_result.splits)

lemma SELFDESTRUCT_return_data_pres:
  "case SELFDESTRUCT_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (simp add: Let_def
           del: gas_exec.simps get_balance.simps set_balance.simps mark_address_warm.simps
           split: if_splits list.splits exec_result.splits)

lemma JUMP_return_data_pres:
  "case JUMP_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma JUMPI_return_data_pres:
  "case JUMPI_op env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma>
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma>"
  by (auto simp add: Let_def split: if_splits list.splits exec_result.splits)

lemma step_reverts_return_data_bounded:
  "step env \<sigma> = Done \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (subgoal_tac "\<exists>m. execute_mnemonic m env \<sigma> = Done \<sigma>' (FReverts g rd)")
   apply (metis execute_mnemonic_reverts_return_data_bounded)
  apply (fastforce simp add: Let_def split: if_splits option.splits exec_result.splits)
  done


lemma executes_to_final_state_bounded_aux:
  "executes_to env \<sigma> \<sigma>' fin \<Longrightarrow>
   (\<forall>g rd. fin = FReverts g rd \<longrightarrow> length rd < 2 ^ LENGTH(256))"
  apply (induction rule: executes_to.induct)
  using step_reverts_return_data_bounded by auto

lemma executes_to_FReverts_return_data_bounded:
  "executes_to env \<sigma> \<sigma>' (FReverts g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  using executes_to_final_state_bounded_aux by blast
lemma STOP_returns_return_data_bounded:
  "STOP_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits)

lemma ADD_returns_return_data_bounded:
  "ADD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MUL_returns_return_data_bounded:
  "MUL_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SUB_returns_return_data_bounded:
  "SUB_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma DIV_returns_return_data_bounded:
  "DIV_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SDIV_returns_return_data_bounded:
  "SDIV_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MOD_returns_return_data_bounded:
  "MOD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SMOD_returns_return_data_bounded:
  "SMOD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma ADDMOD_returns_return_data_bounded:
  "ADDMOD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MULMOD_returns_return_data_bounded:
  "MULMOD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma EXP_returns_return_data_bounded:
  "EXP_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SIGNEXTEND_returns_return_data_bounded:
  "SIGNEXTEND_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma LT_returns_return_data_bounded:
  "LT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma GT_returns_return_data_bounded:
  "GT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SLT_returns_return_data_bounded:
  "SLT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SGT_returns_return_data_bounded:
  "SGT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma EQ_returns_return_data_bounded:
  "EQ_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma ISZERO_returns_return_data_bounded:
  "ISZERO_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma AND_returns_return_data_bounded:
  "AND_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma OR_returns_return_data_bounded:
  "OR_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma XOR_returns_return_data_bounded:
  "XOR_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma NOT_returns_return_data_bounded:
  "NOT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma BYTE_returns_return_data_bounded:
  "BYTE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SHL_returns_return_data_bounded:
  "SHL_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SHR_returns_return_data_bounded:
  "SHR_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma SAR_returns_return_data_bounded:
  "SAR_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma KECCAK256_returns_return_data_bounded:
  "KECCAK256_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (simp add: Let_def
           del: gas_exec.simps mem_read.simps
           split: if_splits list.splits)
  by auto

lemma ADDRESS_returns_return_data_bounded:
  "ADDRESS_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma BALANCE_returns_return_data_bounded:
  "BALANCE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits)

lemma ORIGIN_returns_return_data_bounded:
  "ORIGIN_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLER_returns_return_data_bounded:
  "CALLER_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLVALUE_returns_return_data_bounded:
  "CALLVALUE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLDATALOAD_returns_return_data_bounded:
  "CALLDATALOAD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma CALLDATASIZE_returns_return_data_bounded:
  "CALLDATASIZE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CALLDATACOPY_returns_return_data_bounded:
  "CALLDATACOPY_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma CODESIZE_returns_return_data_bounded:
  "CODESIZE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_current_code.simps
           split: if_splits)

lemma CODECOPY_returns_return_data_bounded:
  "CODECOPY_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_current_code.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits)

lemma GASPRICE_returns_return_data_bounded:
  "GASPRICE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma EXTCODESIZE_returns_return_data_bounded:
  "EXTCODESIZE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps
           split: if_splits list.splits option.splits)

lemma EXTCODECOPY_returns_return_data_bounded:
  "EXTCODECOPY_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                required_memory_size.simps
           split: if_splits list.splits option.splits)

lemma RETURNDATASIZE_returns_return_data_bounded:
  "RETURNDATASIZE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma RETURNDATACOPY_returns_return_data_bounded:
  "RETURNDATACOPY_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma EXTCODEHASH_returns_return_data_bounded:
  "EXTCODEHASH_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_account.simps mark_address_warm.simps is_empty_account.simps
           split: if_splits list.splits)

lemma BLOCKHASH_returns_return_data_bounded:
  "BLOCKHASH_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits list.splits option.splits)

lemma COINBASE_returns_return_data_bounded:
  "COINBASE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma TIMESTAMP_returns_return_data_bounded:
  "TIMESTAMP_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma NUMBER_returns_return_data_bounded:
  "NUMBER_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma PREVRANDAO_returns_return_data_bounded:
  "PREVRANDAO_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma GASLIMIT_returns_return_data_bounded:
  "GASLIMIT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma CHAINID_returns_return_data_bounded:
  "CHAINID_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma SELFBALANCE_returns_return_data_bounded:
  "SELFBALANCE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_current_account.simps
           split: if_splits)

lemma BASEFEE_returns_return_data_bounded:
  "BASEFEE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma BLOBHASH_returns_return_data_bounded:
  "BLOBHASH_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits bool.splits)

lemma BLOBBASEFEE_returns_return_data_bounded:
  "BLOBBASEFEE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits bool.splits)

lemma POP_returns_return_data_bounded:
  "POP_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma MLOAD_returns_return_data_bounded:
  "MLOAD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma MSTORE_returns_return_data_bounded:
  "MSTORE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma MSTORE8_returns_return_data_bounded:
  "MSTORE8_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits)

lemma SLOAD_returns_return_data_bounded:
  "SLOAD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_storage_slot.simps mark_storage_warm.simps
           split: if_splits list.splits)

lemma SSTORE_returns_return_data_bounded:
  "SSTORE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps
                set_account.simps sstore_gas_refund.simps
           split: if_splits list.splits)

lemma JUMP_returns_return_data_bounded:
  "JUMP_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma JUMPI_returns_return_data_bounded:
  "JUMPI_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits list.splits)

lemma PC_returns_return_data_bounded:
  "PC_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma MSIZE_returns_return_data_bounded:
  "MSIZE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma GAS_returns_return_data_bounded:
  "GAS_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma JUMPDEST_returns_return_data_bounded:
  "JUMPDEST_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits)

lemma TLOAD_returns_return_data_bounded:
  "TLOAD_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_Tstorage_slot.simps
           split: if_splits list.splits bool.splits)

lemma TSTORE_returns_return_data_bounded:
  "TSTORE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps set_Tstorage_slot.simps get_account.simps set_account.simps
           split: if_splits list.splits bool.splits)

lemma MCOPY_returns_return_data_bounded:
  "MCOPY_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps memory_write.simps required_memory_size.simps
           split: if_splits list.splits bool.splits)

lemma PUSH0_returns_return_data_bounded:
  "PUSH0_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits bool.splits)

lemma PUSH_returns_return_data_bounded:
  "PUSH_op sz x env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def
           split: if_splits)

lemma DUP1_returns_return_data_bounded:
  "DUP1_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP2_returns_return_data_bounded:
  "DUP2_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP3_returns_return_data_bounded:
  "DUP3_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP4_returns_return_data_bounded:
  "DUP4_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP5_returns_return_data_bounded:
  "DUP5_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP6_returns_return_data_bounded:
  "DUP6_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP7_returns_return_data_bounded:
  "DUP7_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP8_returns_return_data_bounded:
  "DUP8_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP9_returns_return_data_bounded:
  "DUP9_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP10_returns_return_data_bounded:
  "DUP10_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP11_returns_return_data_bounded:
  "DUP11_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP12_returns_return_data_bounded:
  "DUP12_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP13_returns_return_data_bounded:
  "DUP13_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP14_returns_return_data_bounded:
  "DUP14_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP15_returns_return_data_bounded:
  "DUP15_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma DUP16_returns_return_data_bounded:
  "DUP16_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP1_returns_return_data_bounded:
  "SWAP1_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP2_returns_return_data_bounded:
  "SWAP2_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP3_returns_return_data_bounded:
  "SWAP3_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP4_returns_return_data_bounded:
  "SWAP4_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP5_returns_return_data_bounded:
  "SWAP5_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP6_returns_return_data_bounded:
  "SWAP6_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP7_returns_return_data_bounded:
  "SWAP7_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP8_returns_return_data_bounded:
  "SWAP8_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP9_returns_return_data_bounded:
  "SWAP9_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP10_returns_return_data_bounded:
  "SWAP10_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP11_returns_return_data_bounded:
  "SWAP11_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP12_returns_return_data_bounded:
  "SWAP12_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP13_returns_return_data_bounded:
  "SWAP13_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP14_returns_return_data_bounded:
  "SWAP14_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP15_returns_return_data_bounded:
  "SWAP15_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma SWAP16_returns_return_data_bounded:
  "SWAP16_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (auto simp add: Let_def split: if_splits option.splits)

lemma LOG0_returns_return_data_bounded:
  "LOG0_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG1_returns_return_data_bounded:
  "LOG1_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG2_returns_return_data_bounded:
  "LOG2_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG3_returns_return_data_bounded:
  "LOG3_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma LOG4_returns_return_data_bounded:
  "LOG4_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)

lemma CREATE_returns_return_data_bounded:
  "CREATE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_3_rewrite_ia
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)


lemma CALL_returns_return_data_bounded:
  "CALL_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                required_memory_size.simps
           split: if_splits prod.splits)


lemma CALLCODE_returns_return_data_bounded:
  "CALLCODE_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_7_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)

lemma RETURN_returns_return_data_bounded:
  "RETURN_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (subgoal_tac "\<exists>w :: 256 word. length rd = unat w")
   apply (metis unat_lt2p)
  apply (unfold RETURN_op.simps consume_gas.simps Let_def)
  apply (clarsimp split: if_splits list.splits)
  apply fast
  done


lemma DELEGATECALL_returns_return_data_bounded:
  "DELEGATECALL_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits)

lemma CREATE2_returns_return_data_bounded:
  "CREATE2_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_4_rewrite
           del: gas_exec.simps get_account.simps set_account.simps set_balance.simps
                set_nonce.simps memory_read.simps required_memory_size.simps
           split: if_splits)

lemma STATICCALL_returns_return_data_bounded:
  "STATICCALL_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def list_case_6_rewrite
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps
                set_balance.simps address_access_cost.simps call_depth_check.simps
                mark_address_warm.simps required_memory_size.simps
           split: if_splits prod.splits option.splits)


lemma REVERT_returns_return_data_bounded:
  "REVERT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps memory_read.simps required_memory_size.simps
           split: if_splits list.splits)
lemma INVALID_returns_return_data_bounded:
  "INVALID_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by auto


lemma SELFDESTRUCT_returns_return_data_bounded:
  "SELFDESTRUCT_op env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  by (simp add: Let_def
           del: gas_exec.simps get_balance.simps set_balance.simps mark_address_warm.simps
           split: if_splits list.splits)


lemma Arithmetic_returns_return_data_bounded:
  "execute_mnemonic (Arithmetic x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using STOP_returns_return_data_bounded ADD_returns_return_data_bounded MUL_returns_return_data_bounded
        SUB_returns_return_data_bounded DIV_returns_return_data_bounded SDIV_returns_return_data_bounded
        MOD_returns_return_data_bounded SMOD_returns_return_data_bounded ADDMOD_returns_return_data_bounded
        MULMOD_returns_return_data_bounded EXP_returns_return_data_bounded SIGNEXTEND_returns_return_data_bounded
  apply (simp_all
           del: STOP_op.simps ADD_op.simps MUL_op.simps SUB_op.simps DIV_op.simps SDIV_op.simps
                MOD_op.simps SMOD_op.simps ADDMOD_op.simps MULMOD_op.simps EXP_op.simps SIGNEXTEND_op.simps)
  done

lemma Comparison_returns_return_data_bounded:
  "execute_mnemonic (Comparison x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using LT_returns_return_data_bounded GT_returns_return_data_bounded SLT_returns_return_data_bounded
        SGT_returns_return_data_bounded EQ_returns_return_data_bounded ISZERO_returns_return_data_bounded
        KECCAK256_returns_return_data_bounded
  apply (simp_all del: gas_exec.simps mem_read.simps)
  done

lemma Bitwise_returns_return_data_bounded:
  "execute_mnemonic (Bitwise x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using AND_returns_return_data_bounded OR_returns_return_data_bounded XOR_returns_return_data_bounded
        NOT_returns_return_data_bounded BYTE_returns_return_data_bounded SHL_returns_return_data_bounded
        SHR_returns_return_data_bounded SAR_returns_return_data_bounded
  apply (simp_all
           del: AND_op.simps OR_op.simps XOR_op.simps NOT_op.simps BYTE_op.simps SHL_op.simps SHR_op.simps SAR_op.simps)
  done

lemma EnvInfo_returns_return_data_bounded:
  "execute_mnemonic (EnvInfo x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using ADDRESS_returns_return_data_bounded BALANCE_returns_return_data_bounded ORIGIN_returns_return_data_bounded
        CALLER_returns_return_data_bounded CALLVALUE_returns_return_data_bounded CALLDATALOAD_returns_return_data_bounded
        CALLDATASIZE_returns_return_data_bounded CALLDATACOPY_returns_return_data_bounded CODESIZE_returns_return_data_bounded
        CODECOPY_returns_return_data_bounded GASPRICE_returns_return_data_bounded EXTCODESIZE_returns_return_data_bounded
        EXTCODECOPY_returns_return_data_bounded RETURNDATASIZE_returns_return_data_bounded
        RETURNDATACOPY_returns_return_data_bounded EXTCODEHASH_returns_return_data_bounded
  apply (simp_all
           del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                required_memory_size.simps get_current_code.simps is_empty_account.simps)
  done

lemma BlockInfo_returns_return_data_bounded:
  "execute_mnemonic (BlockInfo x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using BLOCKHASH_returns_return_data_bounded COINBASE_returns_return_data_bounded TIMESTAMP_returns_return_data_bounded
        NUMBER_returns_return_data_bounded PREVRANDAO_returns_return_data_bounded GASLIMIT_returns_return_data_bounded
        CHAINID_returns_return_data_bounded SELFBALANCE_returns_return_data_bounded BASEFEE_returns_return_data_bounded
        BLOBHASH_returns_return_data_bounded BLOBBASEFEE_returns_return_data_bounded
  apply (simp_all del: gas_exec.simps get_current_account.simps)
  done

lemma StackOp_returns_return_data_bounded:
  "execute_mnemonic (StackOp x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using POP_returns_return_data_bounded MLOAD_returns_return_data_bounded MSTORE_returns_return_data_bounded
        MSTORE8_returns_return_data_bounded MSIZE_returns_return_data_bounded MCOPY_returns_return_data_bounded
        SLOAD_returns_return_data_bounded SSTORE_returns_return_data_bounded PC_returns_return_data_bounded
        GAS_returns_return_data_bounded TLOAD_returns_return_data_bounded TSTORE_returns_return_data_bounded
  apply (simp_all
           del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
           split: if_splits)
  done

lemma PushOp_returns_return_data_bounded:
  "execute_mnemonic (PushOp x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using PUSH0_returns_return_data_bounded PUSH_returns_return_data_bounded
  apply (simp_all del: PUSH0_op.simps PUSH_op.simps)
  done

lemma DupOp_returns_return_data_bounded:
  "execute_mnemonic (DupOp x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using DUP1_returns_return_data_bounded DUP2_returns_return_data_bounded DUP3_returns_return_data_bounded
        DUP4_returns_return_data_bounded DUP5_returns_return_data_bounded DUP6_returns_return_data_bounded
        DUP7_returns_return_data_bounded DUP8_returns_return_data_bounded DUP9_returns_return_data_bounded
        DUP10_returns_return_data_bounded DUP11_returns_return_data_bounded DUP12_returns_return_data_bounded
        DUP13_returns_return_data_bounded DUP14_returns_return_data_bounded DUP15_returns_return_data_bounded
        DUP16_returns_return_data_bounded
  apply (simp_all
           del: DUP1_op.simps DUP2_op.simps DUP3_op.simps DUP4_op.simps DUP5_op.simps DUP6_op.simps
                DUP7_op.simps DUP8_op.simps DUP9_op.simps DUP10_op.simps DUP11_op.simps DUP12_op.simps
                DUP13_op.simps DUP14_op.simps DUP15_op.simps DUP16_op.simps)
  done

lemma SwapOp_returns_return_data_bounded:
  "execute_mnemonic (SwapOp x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using SWAP1_returns_return_data_bounded SWAP2_returns_return_data_bounded SWAP3_returns_return_data_bounded
        SWAP4_returns_return_data_bounded SWAP5_returns_return_data_bounded SWAP6_returns_return_data_bounded
        SWAP7_returns_return_data_bounded SWAP8_returns_return_data_bounded SWAP9_returns_return_data_bounded
        SWAP10_returns_return_data_bounded SWAP11_returns_return_data_bounded SWAP12_returns_return_data_bounded
        SWAP13_returns_return_data_bounded SWAP14_returns_return_data_bounded SWAP15_returns_return_data_bounded
        SWAP16_returns_return_data_bounded
  apply (simp_all
           del: SWAP1_op.simps SWAP2_op.simps SWAP3_op.simps SWAP4_op.simps SWAP5_op.simps SWAP6_op.simps
                SWAP7_op.simps SWAP8_op.simps SWAP9_op.simps SWAP10_op.simps SWAP11_op.simps SWAP12_op.simps
                SWAP13_op.simps SWAP14_op.simps SWAP15_op.simps SWAP16_op.simps)
  done

lemma LogOp_returns_return_data_bounded:
  "execute_mnemonic (LogOp x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using LOG0_returns_return_data_bounded LOG1_returns_return_data_bounded LOG2_returns_return_data_bounded
        LOG3_returns_return_data_bounded LOG4_returns_return_data_bounded
  apply (simp_all del: gas_exec.simps memory_read.simps required_memory_size.simps split: if_splits)
  done

lemma SystemOp_returns_return_data_bounded:
  "execute_mnemonic (SystemOp x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using CREATE_returns_return_data_bounded CALL_returns_return_data_bounded CALLCODE_returns_return_data_bounded
        RETURN_returns_return_data_bounded DELEGATECALL_returns_return_data_bounded CREATE2_returns_return_data_bounded
        STATICCALL_returns_return_data_bounded REVERT_returns_return_data_bounded INVALID_returns_return_data_bounded
        SELFDESTRUCT_returns_return_data_bounded
  apply (simp_all
           del: gas_exec.simps get_account.simps set_account.simps get_balance.simps set_balance.simps
                address_access_cost.simps call_depth_check.simps mark_address_warm.simps
                required_memory_size.simps memory_read.simps set_nonce.simps
           split: if_splits)
  done

lemma ControlFlow_returns_return_data_bounded:
  "execute_mnemonic (ControlFlow x) env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases x)
  using JUMP_returns_return_data_bounded JUMPI_returns_return_data_bounded JUMPDEST_returns_return_data_bounded
  apply simp_all
  done


lemma execute_mnemonic_returns_return_data_bounded:
  "execute_mnemonic m env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (cases m)
  subgoal using Arithmetic_returns_return_data_bounded by blast
  subgoal using Comparison_returns_return_data_bounded by blast
  subgoal using Bitwise_returns_return_data_bounded by blast
  subgoal using EnvInfo_returns_return_data_bounded by blast
  subgoal using BlockInfo_returns_return_data_bounded by blast
  subgoal using StackOp_returns_return_data_bounded by blast
  subgoal using PushOp_returns_return_data_bounded by blast
  subgoal using DupOp_returns_return_data_bounded by blast
  subgoal using SwapOp_returns_return_data_bounded by blast
  subgoal using LogOp_returns_return_data_bounded by blast
  subgoal using SystemOp_returns_return_data_bounded by blast
  subgoal using ControlFlow_returns_return_data_bounded by blast
  done


lemma step_returns_return_data_bounded:
  "step env \<sigma> = Done \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  apply (subgoal_tac "\<exists>m. execute_mnemonic m env \<sigma> = Done \<sigma>' (FReturns g rd)")
   apply (metis execute_mnemonic_returns_return_data_bounded)
  apply (fastforce simp add: Let_def split: if_splits option.splits exec_result.splits)
  done

lemma executes_to_final_state_returns_bounded_aux:
  "executes_to env \<sigma> \<sigma>' fin \<Longrightarrow>
   (\<forall>g rd. fin = FReturns g rd \<longrightarrow> length rd < 2 ^ LENGTH(256))"
  apply (induction rule: executes_to.induct)
  using step_returns_return_data_bounded by auto

lemma executes_to_FReturns_return_data_bounded:
  "executes_to env \<sigma> \<sigma>' (FReturns g rd) \<Longrightarrow> length rd < 2 ^ LENGTH(256)"
  using executes_to_final_state_returns_bounded_aux by blast


lemma Arithmetic_return_data_pres:
  "case execute_mnemonic (Arithmetic x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Stop show ?thesis unfolding Stop using STOP_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: STOP_op.simps split: exec_result.splits)
next
  case Add show ?thesis unfolding Add using ADD_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: ADD_op.simps split: exec_result.splits)
next
  case Mul show ?thesis unfolding Mul using MUL_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: MUL_op.simps split: exec_result.splits)
next
  case Sub show ?thesis unfolding Sub using SUB_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SUB_op.simps split: exec_result.splits)
next
  case Div show ?thesis unfolding Div using DIV_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DIV_op.simps split: exec_result.splits)
next
  case Sdiv show ?thesis unfolding Sdiv using SDIV_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SDIV_op.simps split: exec_result.splits)
next
  case Mod show ?thesis unfolding Mod using MOD_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: MOD_op.simps split: exec_result.splits)
next
  case Smod show ?thesis unfolding Smod using SMOD_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SMOD_op.simps split: exec_result.splits)
next
  case Addmod show ?thesis unfolding Addmod using ADDMOD_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: ADDMOD_op.simps split: exec_result.splits)
next
  case Mulmod show ?thesis unfolding Mulmod using MULMOD_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: MULMOD_op.simps split: exec_result.splits)
next
  case Exp show ?thesis unfolding Exp using EXP_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: EXP_op.simps split: exec_result.splits)
next
  case Signextend show ?thesis unfolding Signextend using SIGNEXTEND_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SIGNEXTEND_op.simps split: exec_result.splits)
qed

lemma Comparison_return_data_pres:
  "case execute_mnemonic (Comparison x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Lt show ?thesis unfolding Lt using LT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: LT_op.simps split: exec_result.splits)
next
  case Gt show ?thesis unfolding Gt using GT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: GT_op.simps split: exec_result.splits)
next
  case Slt show ?thesis unfolding Slt using SLT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SLT_op.simps split: exec_result.splits)
next
  case Sgt show ?thesis unfolding Sgt using SGT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SGT_op.simps split: exec_result.splits)
next
  case Eq show ?thesis unfolding Eq using EQ_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: EQ_op.simps split: exec_result.splits)
next
  case Iszero show ?thesis unfolding Iszero using ISZERO_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: ISZERO_op.simps split: exec_result.splits)
next
  case Keccak256 show ?thesis unfolding Keccak256 using KECCAK256_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps mem_read.simps split: exec_result.splits)
qed

lemma Bitwise_return_data_pres:
  "case execute_mnemonic (Bitwise x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case And show ?thesis unfolding And using AND_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: AND_op.simps split: exec_result.splits)
next
  case Or show ?thesis unfolding Or using OR_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: OR_op.simps split: exec_result.splits)
next
  case Xor show ?thesis unfolding Xor using XOR_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: XOR_op.simps split: exec_result.splits)
next
  case Not show ?thesis unfolding Not using NOT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: NOT_op.simps split: exec_result.splits)
next
  case Byte show ?thesis unfolding Byte using BYTE_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: BYTE_op.simps split: exec_result.splits)
next
  case Shl show ?thesis unfolding Shl using SHL_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SHL_op.simps split: exec_result.splits)
next
  case Shr show ?thesis unfolding Shr using SHR_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SHR_op.simps split: exec_result.splits)
next
  case Sar show ?thesis unfolding Sar using SAR_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SAR_op.simps split: exec_result.splits)
qed

lemma EnvInfo_return_data_pres:
  "case execute_mnemonic (EnvInfo x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Address show ?thesis unfolding Address using ADDRESS_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Balance show ?thesis unfolding Balance using BALANCE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Origin show ?thesis unfolding Origin using ORIGIN_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Caller show ?thesis unfolding Caller using CALLER_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Callvalue show ?thesis unfolding Callvalue using CALLVALUE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Calldataload show ?thesis unfolding Calldataload using CALLDATALOAD_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Calldatasize show ?thesis unfolding Calldatasize using CALLDATASIZE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Calldatacopy show ?thesis unfolding Calldatacopy using CALLDATACOPY_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Codesize show ?thesis unfolding Codesize using CODESIZE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Codecopy show ?thesis unfolding Codecopy using CODECOPY_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Gasprice show ?thesis unfolding Gasprice using GASPRICE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Extcodesize show ?thesis unfolding Extcodesize using EXTCODESIZE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Extcodecopy show ?thesis unfolding Extcodecopy using EXTCODECOPY_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Returndatasize show ?thesis unfolding Returndatasize using RETURNDATASIZE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Returndatacopy show ?thesis unfolding Returndatacopy using RETURNDATACOPY_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
next
  case Extcodehash show ?thesis unfolding Extcodehash using EXTCODEHASH_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_account.simps mark_address_warm.simps memory_write.simps
                  required_memory_size.simps get_current_code.simps is_empty_account.simps
             split: exec_result.splits)
qed

lemma BlockInfo_return_data_pres:
  "case execute_mnemonic (BlockInfo x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Blockhash show ?thesis unfolding Blockhash using BLOCKHASH_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Coinbase show ?thesis unfolding Coinbase using COINBASE_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Timestamp show ?thesis unfolding Timestamp using TIMESTAMP_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Number show ?thesis unfolding Number using NUMBER_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Prevrandao show ?thesis unfolding Prevrandao using PREVRANDAO_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Gaslimit show ?thesis unfolding Gaslimit using GASLIMIT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Chainid show ?thesis unfolding Chainid using CHAINID_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Selfbalance show ?thesis unfolding Selfbalance using SELFBALANCE_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Basefee show ?thesis unfolding Basefee using BASEFEE_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Blobhash show ?thesis unfolding Blobhash using BLOBHASH_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
next
  case Blobbasefee show ?thesis unfolding Blobbasefee using BLOBBASEFEE_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps get_current_account.simps split: exec_result.splits)
qed

lemma StackOp_return_data_pres:
  "case execute_mnemonic (StackOp x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Pop show ?thesis unfolding Pop using POP_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Mload show ?thesis unfolding Mload using MLOAD_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Mstore show ?thesis unfolding Mstore using MSTORE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Mstore8 show ?thesis unfolding Mstore8 using MSTORE8_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Msize show ?thesis unfolding Msize using MSIZE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Mcopy show ?thesis unfolding Mcopy using MCOPY_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Sload show ?thesis unfolding Sload using SLOAD_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Sstore show ?thesis unfolding Sstore using SSTORE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Pc show ?thesis unfolding Pc using PC_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Gas show ?thesis unfolding Gas using GAS_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Tload show ?thesis unfolding Tload using TLOAD_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
next
  case Tstore show ?thesis unfolding Tstore using TSTORE_return_data_pres[where env=env and \<sigma>=\<sigma>]
    by (simp del: gas_exec.simps get_storage_slot.simps set_storage_slot.simps get_account.simps set_account.simps
                  sstore_gas_refund.simps mark_storage_warm.simps memory_read.simps memory_write.simps
                  required_memory_size.simps get_Tstorage_slot.simps set_Tstorage_slot.simps
             split: if_splits exec_result.splits)
qed

lemma PushOp_return_data_pres:
  "case execute_mnemonic (PushOp x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Push0 show ?thesis unfolding Push0 using PUSH0_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: PUSH0_op.simps split: exec_result.splits)
next
  case (Push sz val) show ?thesis unfolding Push using PUSH_return_data_pres[where env=env and \<sigma>=\<sigma> and sz=sz and x=val] by (simp del: PUSH_op.simps split: exec_result.splits)
qed

lemma DupOp_return_data_pres:
  "case execute_mnemonic (DupOp x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Dup1 show ?thesis unfolding Dup1 using DUP1_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP1_op.simps split: exec_result.splits)
next
  case Dup2 show ?thesis unfolding Dup2 using DUP2_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP2_op.simps split: exec_result.splits)
next
  case Dup3 show ?thesis unfolding Dup3 using DUP3_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP3_op.simps split: exec_result.splits)
next
  case Dup4 show ?thesis unfolding Dup4 using DUP4_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP4_op.simps split: exec_result.splits)
next
  case Dup5 show ?thesis unfolding Dup5 using DUP5_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP5_op.simps split: exec_result.splits)
next
  case Dup6 show ?thesis unfolding Dup6 using DUP6_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP6_op.simps split: exec_result.splits)
next
  case Dup7 show ?thesis unfolding Dup7 using DUP7_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP7_op.simps split: exec_result.splits)
next
  case Dup8 show ?thesis unfolding Dup8 using DUP8_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP8_op.simps split: exec_result.splits)
next
  case Dup9 show ?thesis unfolding Dup9 using DUP9_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP9_op.simps split: exec_result.splits)
next
  case Dup10 show ?thesis unfolding Dup10 using DUP10_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP10_op.simps split: exec_result.splits)
next
  case Dup11 show ?thesis unfolding Dup11 using DUP11_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP11_op.simps split: exec_result.splits)
next
  case Dup12 show ?thesis unfolding Dup12 using DUP12_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP12_op.simps split: exec_result.splits)
next
  case Dup13 show ?thesis unfolding Dup13 using DUP13_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP13_op.simps split: exec_result.splits)
next
  case Dup14 show ?thesis unfolding Dup14 using DUP14_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP14_op.simps split: exec_result.splits)
next
  case Dup15 show ?thesis unfolding Dup15 using DUP15_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP15_op.simps split: exec_result.splits)
next
  case Dup16 show ?thesis unfolding Dup16 using DUP16_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DUP16_op.simps split: exec_result.splits)
qed

lemma SwapOp_return_data_pres:
  "case execute_mnemonic (SwapOp x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Swap1 show ?thesis unfolding Swap1 using SWAP1_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP1_op.simps split: exec_result.splits)
next
  case Swap2 show ?thesis unfolding Swap2 using SWAP2_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP2_op.simps split: exec_result.splits)
next
  case Swap3 show ?thesis unfolding Swap3 using SWAP3_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP3_op.simps split: exec_result.splits)
next
  case Swap4 show ?thesis unfolding Swap4 using SWAP4_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP4_op.simps split: exec_result.splits)
next
  case Swap5 show ?thesis unfolding Swap5 using SWAP5_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP5_op.simps split: exec_result.splits)
next
  case Swap6 show ?thesis unfolding Swap6 using SWAP6_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP6_op.simps split: exec_result.splits)
next
  case Swap7 show ?thesis unfolding Swap7 using SWAP7_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP7_op.simps split: exec_result.splits)
next
  case Swap8 show ?thesis unfolding Swap8 using SWAP8_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP8_op.simps split: exec_result.splits)
next
  case Swap9 show ?thesis unfolding Swap9 using SWAP9_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP9_op.simps split: exec_result.splits)
next
  case Swap10 show ?thesis unfolding Swap10 using SWAP10_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP10_op.simps split: exec_result.splits)
next
  case Swap11 show ?thesis unfolding Swap11 using SWAP11_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP11_op.simps split: exec_result.splits)
next
  case Swap12 show ?thesis unfolding Swap12 using SWAP12_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP12_op.simps split: exec_result.splits)
next
  case Swap13 show ?thesis unfolding Swap13 using SWAP13_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP13_op.simps split: exec_result.splits)
next
  case Swap14 show ?thesis unfolding Swap14 using SWAP14_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP14_op.simps split: exec_result.splits)
next
  case Swap15 show ?thesis unfolding Swap15 using SWAP15_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP15_op.simps split: exec_result.splits)
next
  case Swap16 show ?thesis unfolding Swap16 using SWAP16_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SWAP16_op.simps split: exec_result.splits)
qed

lemma LogOp_return_data_pres:
  "case execute_mnemonic (LogOp x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Log0 show ?thesis unfolding Log0 using LOG0_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps memory_read.simps required_memory_size.simps split: if_splits exec_result.splits)
next
  case Log1 show ?thesis unfolding Log1 using LOG1_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps memory_read.simps required_memory_size.simps split: if_splits exec_result.splits)
next
  case Log2 show ?thesis unfolding Log2 using LOG2_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps memory_read.simps required_memory_size.simps split: if_splits exec_result.splits)
next
  case Log3 show ?thesis unfolding Log3 using LOG3_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps memory_read.simps required_memory_size.simps split: if_splits exec_result.splits)
next
  case Log4 show ?thesis unfolding Log4 using LOG4_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: gas_exec.simps memory_read.simps required_memory_size.simps split: if_splits exec_result.splits)
qed

lemma SystemOp_return_data_pres:
  "case execute_mnemonic (SystemOp x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Create show ?thesis unfolding Create using CREATE_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: CREATE_op.simps split: exec_result.splits)
next
  case Call show ?thesis unfolding Call using CALL_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: CALL_op.simps split: exec_result.splits)
next
  case Callcode show ?thesis unfolding Callcode using CALLCODE_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: CALLCODE_op.simps split: exec_result.splits)
next
  case Return show ?thesis unfolding Return using RETURN_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: RETURN_op.simps split: exec_result.splits)
next
  case Delegatecall show ?thesis unfolding Delegatecall using DELEGATECALL_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: DELEGATECALL_op.simps split: exec_result.splits)
next
  case Create2 show ?thesis unfolding Create2 using CREATE2_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: CREATE2_op.simps split: exec_result.splits)
next
  case Staticcall show ?thesis unfolding Staticcall using STATICCALL_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: STATICCALL_op.simps split: exec_result.splits)
next
  case Revert show ?thesis unfolding Revert using REVERT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: REVERT_op.simps split: exec_result.splits)
next
  case Invalid show ?thesis unfolding Invalid using INVALID_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: INVALID_op.simps split: exec_result.splits)
next
  case Selfdestruct show ?thesis unfolding Selfdestruct using SELFDESTRUCT_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: SELFDESTRUCT_op.simps split: exec_result.splits)
qed

lemma ControlFlow_return_data_pres:
  "case execute_mnemonic (ControlFlow x) env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases x)
  case Jump show ?thesis unfolding Jump using JUMP_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: JUMP_op.simps split: exec_result.splits)
next
  case Jumpi show ?thesis unfolding Jumpi using JUMPI_return_data_pres[where env=env and \<sigma>=\<sigma>] by (simp del: JUMPI_op.simps split: exec_result.splits)
next
  case Jumpdest show ?thesis unfolding Jumpdest using JUMPDEST_return_data_pres[where env=env and \<sigma>=\<sigma>] by simp
qed

lemma execute_mnemonic_return_data_pres:
  "case execute_mnemonic m env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
  apply (cases m)
  subgoal using Arithmetic_return_data_pres by blast
  subgoal using Comparison_return_data_pres by blast
  subgoal using Bitwise_return_data_pres by blast
  subgoal using EnvInfo_return_data_pres by blast
  subgoal using BlockInfo_return_data_pres by blast
  subgoal using StackOp_return_data_pres by blast
  subgoal using PushOp_return_data_pres by blast
  subgoal using DupOp_return_data_pres by blast
  subgoal using SwapOp_return_data_pres by blast
  subgoal using LogOp_return_data_pres by blast
  subgoal using SystemOp_return_data_pres by blast
  subgoal using ControlFlow_return_data_pres by blast
  done

lemma step_return_data_pres:
  "case step env \<sigma> of
     Continue \<sigma>' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Done \<sigma>' fin' \<Rightarrow> Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)
   | Call env' \<sigma>_call frame \<Rightarrow> Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
proof (cases "Pc \<sigma> \<ge> IArray.length (get_current_code env \<sigma>)")
  case True
  then show ?thesis by (simp add: step.simps)
next
  case False
  show ?thesis
  proof (cases "get_current_instruction env \<sigma>")
    case None
    with False show ?thesis by (simp add: step.simps)
  next
    case (Some instr)
    show ?thesis
    proof (cases "execute_mnemonic instr env \<sigma>")
      case (Continue \<sigma>')
      have rd: "Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)"
        using execute_mnemonic_return_data_pres[where m = instr and env = env and \<sigma> = \<sigma>] Continue
        by simp
      with False Some Continue show ?thesis
        by (simp add: step.simps Let_def del: execute_mnemonic_def split: if_splits)
    next
      case (Done \<sigma>' fin')
      have rd: "Return_data \<sigma>' = Return_data \<sigma> \<or> length (Return_data \<sigma>') < 2 ^ LENGTH(256)"
        using execute_mnemonic_return_data_pres[where m = instr and env = env and \<sigma> = \<sigma>] Done
        by simp
      with False Some Done show ?thesis
        by (simp add: step.simps)
    next
      case (Call env' \<sigma>_call frame)
      have rd: "Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
        using execute_mnemonic_return_data_pres[where m = instr and env = env and \<sigma> = \<sigma>] Call
        by simp
      with False Some Call show ?thesis
        by (simp add: step.simps)
    qed
      qed
    qed

lemma Return_data_restore_caller_state:
  "Return_data (restore_caller_state caller_state frame callee_state fin) =
   (case fin of FReturns _ rd \<Rightarrow> rd | FReverts _ rd \<Rightarrow> rd | _ \<Rightarrow> Return_data callee_state)"
  by (simp add: restore_caller_state_def Let_def split: call_type.splits)

lemma executes_to_return_data_bound_aux:
  "executes_to env \<sigma> \<sigma>' fin \<Longrightarrow>
   length (Return_data \<sigma>) < 2 ^ LENGTH(256) \<longrightarrow> length (Return_data \<sigma>') < 2 ^ LENGTH(256)"
proof (induction rule: executes_to.induct)
  case (exec_done env \<sigma> \<sigma>' fin)
  then show ?case using step_return_data_pres
    by (metis (mono_tags, lifting) exec_result.simps(12))
next
  case (exec_step env \<sigma> \<sigma>1 \<sigma>' fin)
  then show ?case using step_return_data_pres
    by (metis (mono_tags, lifting) exec_result.simps(10))
next
  case (exec_call env \<sigma> env' \<sigma>_call frame \<sigma>_ret fin_call \<sigma>_final fin_final)
  show ?case
  proof (intro impI)
    assume h: "length (Return_data \<sigma>) < 2 ^ LENGTH(256)"
    have call_step: "step env \<sigma> = Call env' \<sigma>_call frame" using exec_call.hyps(1) .
    have "Return_data \<sigma>_call = Return_data \<sigma> \<or> length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)"
      using call_step step_return_data_pres
      by (metis (mono_tags, lifting) exec_result.simps(11))
    with h have h_call: "length (Return_data \<sigma>_call) < 2 ^ LENGTH(256)" by auto
    then have h_ret: "length (Return_data \<sigma>_ret) < 2 ^ LENGTH(256)"
      using exec_call.IH(1) by blast
    have restored_eq: "Return_data (restore_caller_state (Saved_state frame) frame \<sigma>_ret fin_call) =
      (case fin_call of FReturns _ rd \<Rightarrow> rd | FReverts _ rd \<Rightarrow> rd | _ \<Rightarrow> Return_data \<sigma>_ret)"
      using Return_data_restore_caller_state by blast
    have h_restored: "length (Return_data (restore_caller_state (Saved_state frame) frame \<sigma>_ret fin_call)) < 2 ^ LENGTH(256)"
    proof (cases fin_call)
      case (FReturns g rd)
      then show ?thesis
        using restored_eq executes_to_FReturns_return_data_bounded exec_call.hyps(2) by fastforce
    next
      case (FReverts g rd)
      then show ?thesis
        using restored_eq executes_to_FReverts_return_data_bounded exec_call.hyps(2) by fastforce
    next
      case FInvalid
      then show ?thesis using restored_eq h_ret by simp
    next
      case FHalted
      then show ?thesis using restored_eq h_ret by simp
    qed
    then show "length (Return_data \<sigma>_final) < 2 ^ LENGTH(256)"
      using exec_call.IH(2) by blast
  qed
qed

lemma executes_to_return_data_bound:
  "executes_to env \<sigma> \<sigma>' fin \<Longrightarrow> length (Return_data \<sigma>) < 2 ^ LENGTH(256) \<Longrightarrow>
   length (Return_data \<sigma>') < 2 ^ LENGTH(256)"
  using executes_to_return_data_bound_aux by blast


lemma continues_to_return_data_bound:
  "continues_to env \<sigma> \<sigma>' \<Longrightarrow> length (Return_data \<sigma>) < 2 ^ LENGTH(256) \<Longrightarrow>
   length (Return_data \<sigma>') < 2 ^ LENGTH(256)"
proof (induction rule: continues_to.induct)
  case (continues_refl env \<sigma>)
  then show ?case .
next
  case (continues_step env \<sigma> \<sigma>1 \<sigma>')
  then have "Return_data \<sigma>1 = Return_data \<sigma> \<or> length (Return_data \<sigma>1) < 2 ^ LENGTH(256)"
    using step_return_data_pres
    by (metis (mono_tags, lifting) exec_result.simps(10))
  with continues_step show ?case by auto
qed

end
end
