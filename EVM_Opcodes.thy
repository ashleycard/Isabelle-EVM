theory EVM_Opcodes
  imports EVM_State EVM_Mnemonic "HOL-Number_Theory.Mod_Exp" Word_Lib.More_Word_Operations Utils
begin

named_theorems gas_cost_defs

(* Base gas costs *)
definition G_zero where [gas_cost_defs]: "G_zero \<equiv> 0"
definition G_base where [gas_cost_defs]: "G_base \<equiv> 2" 
definition G_verylow where [gas_cost_defs]: "G_verylow \<equiv> 3"
definition G_low where [gas_cost_defs]: "G_low \<equiv> 5"
definition G_mid where [gas_cost_defs]: "G_mid \<equiv> 8"
definition G_high where [gas_cost_defs]: "G_high \<equiv> 10"
definition G_warmaccess where [gas_cost_defs]: "G_warmaccess \<equiv> 100"
definition G_accesslistaddress where [gas_cost_defs]: "G_accesslistaddress \<equiv> 2400"
definition G_accessliststorage where [gas_cost_defs]: "G_accessliststorage \<equiv> 1900"
definition G_coldaccountaccess where [gas_cost_defs]: "G_coldaccountaccess \<equiv> 2600"
definition G_coldsload where [gas_cost_defs]: "G_coldsload \<equiv> 2100"
definition G_sset where [gas_cost_defs]: "G_sset \<equiv> 20000"
definition G_sreset where [gas_cost_defs]: "G_sreset \<equiv> 2900"
definition G_selfdestruct where [gas_cost_defs]: "G_selfdestruct \<equiv> 5000"
definition G_create where [gas_cost_defs]: "G_create \<equiv> 32000"
definition G_callvalue where [gas_cost_defs]: "G_callvalue \<equiv> 9000"
definition G_newaccount where [gas_cost_defs]: "G_newaccount \<equiv> 25000"
definition G_exp where [gas_cost_defs]: "G_exp \<equiv> 10"
definition G_expbyte where [gas_cost_defs]: "G_expbyte \<equiv> 50"
definition G_memory where [gas_cost_defs]: "G_memory \<equiv> 3"
definition G_copy where [gas_cost_defs]: "G_copy \<equiv> 3"
definition G_blockhash where [gas_cost_defs]: "G_blockhash \<equiv> 20"
definition G_log where [gas_cost_defs]: "G_log \<equiv> 375"
definition G_logdata where [gas_cost_defs]: "G_logdata \<equiv> 8"
definition G_logtopic where [gas_cost_defs]: "G_logtopic \<equiv> 375"
definition G_jumpdest where [gas_cost_defs]: "G_jumpdest \<equiv> 1"
definition G_keccak256 where [gas_cost_defs]: "G_keccak256 = 30"
definition G_keccak256word where [gas_cost_defs]: "G_keccak256word = 6"
definition G_balance where [gas_cost_defs]: "G_balance = 0"

definition count_zero_bytes :: "call_data \<Rightarrow> nat" where
  "count_zero_bytes data = length (filter (\<lambda>b. b = 0) data)"

definition count_nonzero_bytes :: "call_data \<Rightarrow> nat" where
  "count_nonzero_bytes data = length (filter (\<lambda>b. b \<noteq> 0) data)"

definition intrinsic_gas :: "call_data \<Rightarrow> bool \<Rightarrow> nat" where
  "intrinsic_gas data is_creation = 
     21000 + 
     (if is_creation then 
        32000 + (2 * ((length data + 31) div 32))  \<comment> \<open>initcode word cost EIP-3860\<close>
      else 0) +
     (4 * count_zero_bytes data) +
     (16 * count_nonzero_bytes data)"

fun address_access_cost :: "evm_state \<Rightarrow> address \<Rightarrow> gas" where
  "address_access_cost \<sigma> addr =
     (if is_address_warm \<sigma> addr then G_warmaccess else G_coldaccountaccess)"

fun storage_access_cost :: "evm_state \<Rightarrow> address \<Rightarrow> 256 word \<Rightarrow> gas" where
  "storage_access_cost \<sigma> addr key =
     (if is_storage_warm \<sigma> addr key then G_warmaccess else G_coldsload)"

fun byte_length :: "256 word \<Rightarrow> nat" where
  "byte_length w = (if w = 0 then 0 else
    (256 - word_clz w + 7) div 8)"

fun memory_cost :: "nat \<Rightarrow> gas" where
  "memory_cost size_in_bytes = 
    (let size_in_words = (size_in_bytes + 31) div 32 in
     G_memory * size_in_words + (size_in_words * size_in_words) div 512)"

fun memory_expansion_cost :: "nat \<Rightarrow> nat \<Rightarrow> gas" where
  "memory_expansion_cost old_size_bytes new_size_bytes = 
    (if new_size_bytes \<le> old_size_bytes then 0 
     else memory_cost new_size_bytes - memory_cost old_size_bytes)"


type_synonym gas_instr = "evm_env \<Rightarrow> evm_state \<Rightarrow> gas"
fun gas_EXP :: gas_instr where
  "gas_EXP env \<sigma> = 
     (case Stack \<sigma> of
        a # e # _ \<Rightarrow> G_exp + G_expbyte * byte_length e
      | _ \<Rightarrow> 0)"

fun gas_KECCAK256 :: gas_instr where
  "gas_KECCAK256 env \<sigma> =
    (case Stack \<sigma> of
       offset # len # _ \<Rightarrow>
         let offset_nat = unat offset;    
             len_nat = unat len;          
             old_memory_size = Memory_size \<sigma>;
             new_memory_size = required_memory_size offset_nat len_nat;
             memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
             data_size_words = (len_nat + 31) div 32; 
             hash_cost = G_keccak256 + G_keccak256word * data_size_words
         in hash_cost + memory_expansion
     | _ \<Rightarrow> 0)"

fun gas_BALANCE :: gas_instr where
  "gas_BALANCE env \<sigma> = 
     (case Stack \<sigma> of
        addr_word # _ \<Rightarrow> 
          G_balance + address_access_cost \<sigma> (ucast addr_word)
      | _ \<Rightarrow> 0)"           

fun gas_CALLDATACOPY :: gas_instr where
  "gas_CALLDATACOPY env \<sigma> = 
     (case Stack \<sigma> of
        dest_offset # src_offset # len # _ \<Rightarrow> 
          let dest_offset_nat = unat dest_offset;
              len_nat = unat len;
              new_memory_size = required_memory_size dest_offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              copy_cost_words = (len_nat + 31) div 32;
              copy_cost = G_verylow + G_copy * copy_cost_words
          in copy_cost + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_CODECOPY :: gas_instr where
  "gas_CODECOPY env \<sigma> = 
     (case Stack \<sigma> of
        dest_offset # src_offset # len # _ \<Rightarrow> 
          let dest_offset_nat = unat dest_offset;
              len_nat = unat len;
              new_memory_size = required_memory_size dest_offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              copy_cost_words = (len_nat + 31) div 32;
              copy_cost = G_verylow + G_copy * copy_cost_words
          in copy_cost + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_EXTCODESIZE :: gas_instr where
  "gas_EXTCODESIZE env \<sigma> = 
     (case Stack \<sigma> of
        addr_word # _ \<Rightarrow> 
          address_access_cost \<sigma> (ucast addr_word)
      | _ \<Rightarrow> 0)"

fun gas_EXTCODECOPY :: gas_instr where
  "gas_EXTCODECOPY env \<sigma> = 
     (case Stack \<sigma> of
        addr_word # dest_offset # src_offset # len # _ \<Rightarrow> 
          let addr = ucast addr_word;
              dest_offset_nat = unat dest_offset;
              len_nat = unat len;
              new_memory_size = required_memory_size dest_offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              copy_cost_words = (len_nat + 31) div 32;
              address_access = address_access_cost \<sigma> addr;
              copy_cost = G_copy * copy_cost_words
          in address_access + copy_cost + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_RETURNDATACOPY :: gas_instr where
  "gas_RETURNDATACOPY env \<sigma> = 
     (case Stack \<sigma> of
        dest_offset # src_offset # len # _ \<Rightarrow> 
          let dest_offset_nat = unat dest_offset;
              len_nat = unat len;
              new_memory_size = required_memory_size dest_offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              copy_cost_words = (len_nat + 31) div 32;
              computation_cost = G_verylow + G_copy * copy_cost_words
          in computation_cost + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_EXTCODEHASH :: gas_instr where
  "gas_EXTCODEHASH env \<sigma> = 
     (case Stack \<sigma> of
        addr_word # _ \<Rightarrow> 
          address_access_cost \<sigma> (ucast addr_word)
      | _ \<Rightarrow> 0)"

fun gas_MLOAD :: gas_instr where
  "gas_MLOAD env \<sigma> = 
     (case Stack \<sigma> of
        offset # _ \<Rightarrow> 
          let offset_nat = unat offset;
              new_memory_size = required_memory_size offset_nat 32;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size
          in G_verylow + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_MSTORE :: gas_instr where
  "gas_MSTORE env \<sigma> = 
     (case Stack \<sigma> of
        offset # value # _ \<Rightarrow> 
          let offset_nat = unat offset;
              new_memory_size = required_memory_size offset_nat 32;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size
          in G_verylow + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_MSTORE8 :: gas_instr where
  "gas_MSTORE8 env \<sigma> = 
     (case Stack \<sigma> of
        offset # value # _ \<Rightarrow> 
          let offset_nat = unat offset;
              new_memory_size = required_memory_size offset_nat 1;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size
          in G_verylow + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_SLOAD :: gas_instr where
  "gas_SLOAD env \<sigma> = 
     (case Stack \<sigma> of
        key # _ \<Rightarrow> 
          storage_access_cost \<sigma> (Current_address env) key
      | _ \<Rightarrow> 0)"

fun gas_SSTORE_cost :: "evm_word \<Rightarrow> evm_word \<Rightarrow> evm_word \<Rightarrow> bool \<Rightarrow> gas" where
  "gas_SSTORE_cost val current orig warm =
    (let base =
      (if val = current then 100
       else if current = orig then
         (if orig = 0 then 20000 else 2900)
       else 100)
     in if warm then base else base + 2100)"

fun gas_SSTORE :: gas_instr where
  "gas_SSTORE env \<sigma> = 
     (case Stack \<sigma> of
        key # value # _ \<Rightarrow> 
          let addr = Current_address env;
              current_value = get_storage_slot \<sigma> addr key;
              original_value = get_original_storage_slot env addr key;
              warm = is_storage_warm \<sigma> addr key
          in gas_SSTORE_cost value current_value original_value warm
      | _ \<Rightarrow> 0)"

fun gas_MCOPY :: gas_instr where
  "gas_MCOPY env \<sigma> = 
     (case Stack \<sigma> of
        dest_offset # src_offset # len # _ \<Rightarrow> 
          G_verylow + G_copy * ((unat len + 31) div 32) +
          memory_expansion_cost 
            (Memory_size \<sigma>)
            (max (required_memory_size (unat dest_offset) (unat len))
                 (required_memory_size (unat src_offset) (unat len)))
      | _ \<Rightarrow> 0)"

fun gas_LOG :: "nat \<Rightarrow> gas_instr" where
  "gas_LOG num_topics env \<sigma> = 
     (case Stack \<sigma> of
        offset # len # _ \<Rightarrow> 
          let offset_nat = unat offset;
              len_nat = unat len;
              new_memory_size = required_memory_size offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              log_cost = G_log + G_logdata * len_nat + G_logtopic * num_topics
          in log_cost + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_LOG0 :: gas_instr where
  "gas_LOG0 env \<sigma> = gas_LOG 0 env \<sigma>"

fun gas_LOG1 :: gas_instr where
  "gas_LOG1 env \<sigma> = gas_LOG 1 env \<sigma>"

fun gas_LOG2 :: gas_instr where
  "gas_LOG2 env \<sigma> = gas_LOG 2 env \<sigma>"

fun gas_LOG3 :: gas_instr where
  "gas_LOG3 env \<sigma> = gas_LOG 3 env \<sigma>"

fun gas_LOG4 :: gas_instr where
  "gas_LOG4 env \<sigma> = gas_LOG 4 env \<sigma>"

fun gas_CREATE :: gas_instr where
  "gas_CREATE env \<sigma> = 
     (case Stack \<sigma> of
        value # offset # len # rest_stack \<Rightarrow> 
          let offset_nat = unat offset;
              len_nat = unat len;
              new_memory_size = required_memory_size offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              init_code_cost = 2 * ((len_nat + 31) div 32) \<comment> \<open>2 may be different in older gas schedules \<close>
          in G_create + init_code_cost + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_CALL :: gas_instr where
  "gas_CALL env \<sigma> = 
     (case Stack \<sigma> of
        gas_limit # addr_word # value # args_offset # args_len # ret_offset # ret_len # _ \<Rightarrow> 
          let addr = ucast addr_word;
              args_offset_nat = unat args_offset;
              args_len_nat = unat args_len;
              ret_offset_nat = unat ret_offset;
              ret_len_nat = unat ret_len;
              args_memory_size = required_memory_size args_offset_nat args_len_nat;
              ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
              new_memory_size = max args_memory_size ret_memory_size;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              address_access = address_access_cost \<sigma> addr;
              value_transfer = if value = 0 then 0 else (G_callvalue );
              new_account = if value \<noteq> 0 \<and> is_empty_account (get_account \<sigma> addr) then G_newaccount else 0
          in address_access + value_transfer + new_account + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_CALLCODE :: gas_instr where
  "gas_CALLCODE env \<sigma> = 
     (case Stack \<sigma> of
        gas_limit # addr_word # value # args_offset # args_len # ret_offset # ret_len # _ \<Rightarrow> 
          let addr = ucast addr_word;
              args_offset_nat = unat args_offset;
              args_len_nat = unat args_len;
              ret_offset_nat = unat ret_offset;
              ret_len_nat = unat ret_len;
              args_memory_size = required_memory_size args_offset_nat args_len_nat;
              ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
              new_memory_size = max args_memory_size ret_memory_size;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              address_access = address_access_cost \<sigma> addr;
              value_transfer = if value = 0 then 0 else G_callvalue
          in address_access + value_transfer + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_RETURN :: gas_instr where
  "gas_RETURN env \<sigma> = 
     (case Stack \<sigma> of
        offset # ret_size # rest_stack \<Rightarrow>  
          let offset_nat = unat offset;
              len_nat = unat ret_size;
              new_memory_size = required_memory_size offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size
          in memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_DELEGATECALL :: gas_instr where
  "gas_DELEGATECALL env \<sigma> = 
     (case Stack \<sigma> of
        gas_limit # addr_word # args_offset # args_len # ret_offset # ret_len # _ \<Rightarrow> 
          let addr = ucast addr_word;
              args_offset_nat = unat args_offset;
              args_len_nat = unat args_len;
              ret_offset_nat = unat ret_offset;
              ret_len_nat = unat ret_len;
              args_memory_size = required_memory_size args_offset_nat args_len_nat;
              ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
              new_memory_size = max args_memory_size ret_memory_size;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              address_access = address_access_cost \<sigma> addr
          in address_access + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_CREATE2 :: gas_instr where
  "gas_CREATE2 env \<sigma> = 
     (case Stack \<sigma> of
        value # offset # len # salt # _ \<Rightarrow> 
          let offset_nat = unat offset;
              len_nat = unat len;
              new_memory_size = required_memory_size offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              init_code_cost = 2 * ((len_nat + 31) div 32);
              hash_cost = G_keccak256word  * ((len_nat + 31) div 32)
          in G_create + init_code_cost + hash_cost + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_STATICCALL :: gas_instr where
  "gas_STATICCALL env \<sigma> = 
     (case Stack \<sigma> of
        gas_limit # addr_word # args_offset # args_len # ret_offset # ret_len # _ \<Rightarrow> 
          let addr = ucast addr_word;
              args_offset_nat = unat args_offset;
              args_len_nat = unat args_len;
              ret_offset_nat = unat ret_offset;
              ret_len_nat = unat ret_len;
              args_memory_size = required_memory_size args_offset_nat args_len_nat;
              ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
              new_memory_size = max args_memory_size ret_memory_size;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size;
              address_access = address_access_cost \<sigma> addr
          in address_access + memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_REVERT :: gas_instr where
  "gas_REVERT env \<sigma> = 
     (case Stack \<sigma> of
        offset # len # _ \<Rightarrow> 
          let offset_nat = unat offset;
              len_nat = unat len;
              new_memory_size = required_memory_size offset_nat len_nat;
              old_memory_size = Memory_size \<sigma>;
              memory_expansion = memory_expansion_cost old_memory_size new_memory_size
          in memory_expansion
      | _ \<Rightarrow> 0)"

fun gas_SELFDESTRUCT :: gas_instr where
  "gas_SELFDESTRUCT env \<sigma> = 
     (case Stack \<sigma> of
        recipient_word # _ \<Rightarrow> 
          let recipient = ucast recipient_word;
              current_addr = Current_address env;
              address_access = if is_address_warm \<sigma> recipient then 0 else G_coldaccountaccess; \<comment> \<open>different than address_access_cost\<close>
              transfer_cost = if Balance (get_account \<sigma> current_addr) = 0 then 0 else 
                             (if is_empty_account (get_account \<sigma> recipient) then G_newaccount else 0)
          in G_selfdestruct + address_access + transfer_cost
      | _ \<Rightarrow> 0)"


fun gas_exec :: "mnemonic \<Rightarrow> gas_instr" where
  (* Zero cost *)
  "gas_exec STOP env \<sigma> = G_zero" |
  "gas_exec INVALID env \<sigma> = G_zero" |
  
  (* Very low cost *)
  "gas_exec ADD env \<sigma> = G_verylow" |
  "gas_exec SUB env \<sigma> = G_verylow" |
  "gas_exec LT env \<sigma> = G_verylow" |
  "gas_exec GT env \<sigma> = G_verylow" |
  "gas_exec SLT env \<sigma> = G_verylow" |
  "gas_exec SGT env \<sigma> = G_verylow" |
  "gas_exec EQ env \<sigma> = G_verylow" |
  "gas_exec ISZERO env \<sigma> = G_verylow" |
  "gas_exec AND env \<sigma> = G_verylow" |
  "gas_exec OR env \<sigma> = G_verylow" |
  "gas_exec XOR env \<sigma> = G_verylow" |
  "gas_exec NOT env \<sigma> = G_verylow" |
  "gas_exec BYTE env \<sigma> = G_verylow" |
  "gas_exec SHL env \<sigma> = G_verylow" |
  "gas_exec SHR env \<sigma> = G_verylow" |
  "gas_exec SAR env \<sigma> = G_verylow" |
  "gas_exec CALLDATALOAD env \<sigma> = G_verylow" |
  "gas_exec (PUSH push_size val) env \<sigma> = G_verylow" |

  "gas_exec DUP1 env \<sigma> = G_verylow" |
  "gas_exec DUP2 env \<sigma> = G_verylow" |
  "gas_exec DUP3 env \<sigma> = G_verylow" |
  "gas_exec DUP4 env \<sigma> = G_verylow" |
  "gas_exec DUP5 env \<sigma> = G_verylow" |
  "gas_exec DUP6 env \<sigma> = G_verylow" |
  "gas_exec DUP7 env \<sigma> = G_verylow" |
  "gas_exec DUP8 env \<sigma> = G_verylow" |
  "gas_exec DUP9 env \<sigma> = G_verylow" |
  "gas_exec DUP10 env \<sigma> = G_verylow" |
  "gas_exec DUP11 env \<sigma> = G_verylow" |
  "gas_exec DUP12 env \<sigma> = G_verylow" |
  "gas_exec DUP13 env \<sigma> = G_verylow" |
  "gas_exec DUP14 env \<sigma> = G_verylow" |
  "gas_exec DUP15 env \<sigma> = G_verylow" |
  "gas_exec DUP16 env \<sigma> = G_verylow" |
  "gas_exec SWAP1 env \<sigma> = G_verylow" |
  "gas_exec SWAP2 env \<sigma> = G_verylow" |
  "gas_exec SWAP3 env \<sigma> = G_verylow" |
  "gas_exec SWAP4 env \<sigma> = G_verylow" |
  "gas_exec SWAP5 env \<sigma> = G_verylow" |
  "gas_exec SWAP6 env \<sigma> = G_verylow" |
  "gas_exec SWAP7 env \<sigma> = G_verylow" |
  "gas_exec SWAP8 env \<sigma> = G_verylow" |
  "gas_exec SWAP9 env \<sigma> = G_verylow" |
  "gas_exec SWAP10 env \<sigma> = G_verylow" |
  "gas_exec SWAP11 env \<sigma> = G_verylow" |
  "gas_exec SWAP12 env \<sigma> = G_verylow" |
  "gas_exec SWAP13 env \<sigma> = G_verylow" |
  "gas_exec SWAP14 env \<sigma> = G_verylow" |
  "gas_exec SWAP15 env \<sigma> = G_verylow" |
  "gas_exec SWAP16 env \<sigma> = G_verylow" |
  "gas_exec BLOBHASH env \<sigma> = G_verylow" |

  (* Base cost *)
  "gas_exec ADDRESS env \<sigma> = G_base" |
  "gas_exec ORIGIN env \<sigma> = G_base" |
  "gas_exec CALLER env \<sigma> = G_base" |
  "gas_exec CALLVALUE env \<sigma> = G_base" |
  "gas_exec CALLDATASIZE env \<sigma> = G_base" |
  "gas_exec CODESIZE env \<sigma> = G_base" |
  "gas_exec GASPRICE env \<sigma> = G_base" |
  "gas_exec RETURNDATASIZE env \<sigma> = G_base" |
  "gas_exec COINBASE env \<sigma> = G_base" |
  "gas_exec TIMESTAMP env \<sigma> = G_base" |
  "gas_exec NUMBER env \<sigma> = G_base" |
  "gas_exec PREVRANDAO env \<sigma> = G_base" |
  "gas_exec GASLIMIT env \<sigma> = G_base" |
  "gas_exec CHAINID env \<sigma> = G_base" |
  "gas_exec BASEFEE env \<sigma> = G_base" |
  "gas_exec BLOBBASEFEE env \<sigma> = G_base" |
  "gas_exec POP env \<sigma> = G_base" |
  "gas_exec PC env \<sigma> = G_base" |
  "gas_exec PUSH0 env \<sigma> = G_base" |
  "gas_exec MSIZE env \<sigma> = G_base" |
  "gas_exec GAS env \<sigma> = G_base" | 

  (* Low cost *)
  "gas_exec MUL env \<sigma> = G_low" |
  "gas_exec DIV env \<sigma> = G_low" |
  "gas_exec SDIV env \<sigma> = G_low" |
  "gas_exec MOD env \<sigma> = G_low" |
  "gas_exec SMOD env \<sigma> = G_low" |
  "gas_exec SIGNEXTEND env \<sigma> = G_low" |
  "gas_exec SELFBALANCE env \<sigma> = G_low" |

  (* Mid cost *)
  "gas_exec ADDMOD env \<sigma> = G_mid" |
  "gas_exec MULMOD env \<sigma> = G_mid" |
  "gas_exec JUMP env \<sigma> = G_mid" |

  (* High cost *)
  "gas_exec JUMPI env \<sigma> = G_high" |

  (* Special cost *)
  "gas_exec BLOCKHASH env \<sigma> = G_blockhash" |
  "gas_exec JUMPDEST env \<sigma> = G_jumpdest" |
  "gas_exec TLOAD env \<sigma> = G_warmaccess" |
  "gas_exec TSTORE env \<sigma> = G_warmaccess" |

  (* Dynamic cost *)
  "gas_exec EXP env \<sigma> = gas_EXP env \<sigma>" |
  "gas_exec KECCAK256 env \<sigma> = gas_KECCAK256 env \<sigma>" |
  "gas_exec BALANCE env \<sigma> = gas_BALANCE env \<sigma>" |
  "gas_exec CALLDATACOPY env \<sigma> = gas_CALLDATACOPY env \<sigma>" |
  "gas_exec CODECOPY env \<sigma> = gas_CODECOPY env \<sigma>" |
  "gas_exec EXTCODESIZE env \<sigma> = gas_EXTCODESIZE env \<sigma>" |
  "gas_exec EXTCODECOPY env \<sigma> = gas_EXTCODECOPY env \<sigma>" |
  "gas_exec RETURNDATACOPY env \<sigma> = gas_RETURNDATACOPY env \<sigma>" |
  "gas_exec EXTCODEHASH env \<sigma> = gas_EXTCODEHASH env \<sigma>" |
  "gas_exec MLOAD env \<sigma> = gas_MLOAD env \<sigma>" |
  "gas_exec MSTORE env \<sigma> = gas_MSTORE env \<sigma>" |
  "gas_exec MSTORE8 env \<sigma> = gas_MSTORE8 env \<sigma>" |
  "gas_exec SLOAD env \<sigma> = gas_SLOAD env \<sigma>" |
  "gas_exec SSTORE env \<sigma> = gas_SSTORE env \<sigma>" |
  "gas_exec MCOPY env \<sigma> = gas_MCOPY env \<sigma>" |
  "gas_exec LOG0 env \<sigma> = gas_LOG0 env \<sigma>" |
  "gas_exec LOG1 env \<sigma> = gas_LOG1 env \<sigma>" |
  "gas_exec LOG2 env \<sigma> = gas_LOG2 env \<sigma>" |
  "gas_exec LOG3 env \<sigma> = gas_LOG3 env \<sigma>" |
  "gas_exec LOG4 env \<sigma> = gas_LOG4 env \<sigma>" |
  "gas_exec CREATE env \<sigma> = gas_CREATE env \<sigma>" |
  "gas_exec CALL env \<sigma> = gas_CALL env \<sigma>" |
  "gas_exec CALLCODE env \<sigma> = gas_CALLCODE env \<sigma>" |
  "gas_exec RETURN env \<sigma> = gas_RETURN env \<sigma>" |
  "gas_exec DELEGATECALL env \<sigma> = gas_DELEGATECALL env \<sigma>" |
  "gas_exec CREATE2 env \<sigma> = gas_CREATE2 env \<sigma>" |
  "gas_exec STATICCALL env \<sigma> = gas_STATICCALL env \<sigma>" |
  "gas_exec REVERT env \<sigma> = gas_REVERT env \<sigma>" |
  "gas_exec SELFDESTRUCT env \<sigma> = gas_SELFDESTRUCT env \<sigma>" 

fun available :: "schedule \<Rightarrow> mnemonic \<Rightarrow> bool" where
  (* Shanghai+ *)
  "available s PUSH0 = (SHANGHAI \<le> s)" |

  (* Cancun+ *)
  "available s MCOPY = (CANCUN \<le> s)" |
  "available s TLOAD = (CANCUN \<le> s)" |
  "available s TSTORE = (CANCUN \<le> s)" |
  "available s BLOBHASH = (CANCUN \<le> s)" |
  "available s BLOBBASEFEE = (CANCUN \<le> s)" |

  (* fallback, others are always available *)
  "available _ _ = True"

fun consume_gas :: "mnemonic \<Rightarrow> evm_env \<Rightarrow> evm_state \<Rightarrow> (evm_state \<Rightarrow> exec_result) \<Rightarrow> exec_result" where
  "consume_gas mn env \<sigma> result =
    (case available (Schedule env) mn of
        False \<Rightarrow> CallExit (\<sigma>\<lparr>Error := True\<rparr>)
      | True \<Rightarrow> 
        let cost = gas_exec mn env \<sigma> in
        if Gas \<sigma> \<ge> cost then result (\<sigma>\<lparr>Gas := Gas \<sigma> - cost\<rparr>)
                        else CallExit (\<sigma>\<lparr>Error := True\<rparr>))"


(* 0s: Stop and Arithmetic Operations *)

fun STOP_op :: "instr" where
  "STOP_op env \<sigma> = 
     consume_gas STOP env \<sigma> (\<lambda>\<sigma>'.
       CallExit (\<sigma>'\<lparr>Halted := True\<rparr>))"

fun ADD_op :: "instr" where
  "ADD_op env \<sigma> = 
     consume_gas ADD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (x + y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun MUL_op :: "instr" where
  "MUL_op env \<sigma> =
     consume_gas MUL env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (x * y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SUB_op :: "instr" where
  "SUB_op env \<sigma> =
     consume_gas SUB env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (x - y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DIV_op :: "instr" where
  "DIV_op env \<sigma> =
     consume_gas DIV env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow>
           if y = 0 then Continue (\<sigma>'\<lparr>Stack := 0 # stk'\<rparr>)
           else Continue (\<sigma>'\<lparr>Stack := word_of_int (uint x div uint y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

\<comment>\<open> Isabelle's div truncates toward -\<infinity>, but EVM div truncates toward 0 \<close>
definition sdiv_trunc :: "int \<Rightarrow> int \<Rightarrow> int" where
  "sdiv_trunc x y = (if y = 0 then 0
                     else if x = -(2^255) \<and> y = -1 then -(2^255)
                     else if (x \<ge> 0) = (y \<ge> 0) then (abs x) div (abs y)
                     else -((abs x) div (abs y)))"

fun SDIV_op :: "instr" where
  "SDIV_op env \<sigma> =
     consume_gas SDIV env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow>
           if y = 0 then Continue (\<sigma>'\<lparr>Stack := 0 # stk'\<rparr>)
           else Continue (\<sigma>'\<lparr>Stack := word_of_int (sdiv_trunc (sint x) (sint y)) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun MOD_op :: "instr" where
  "MOD_op env \<sigma> =
     consume_gas MOD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow>
           if y = 0 then Continue (\<sigma>'\<lparr>Stack := 0 # stk'\<rparr>)
           else Continue (\<sigma>'\<lparr>Stack := word_of_int (uint x mod uint y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

\<comment>\<open> Isabelle's mod follows divisor sign, but EVM SMOD follows dividend sign 
    Isabelle: (-9) mod 5 = 1, EVM SMOD: (-9) mod 5 = -4 \<close>
definition smod_trunc :: "int \<Rightarrow> int \<Rightarrow> int" where
  "smod_trunc x y = (if y = 0 then 0
                     else x - (sdiv_trunc x y) * y)"

fun SMOD_op :: "instr" where
  "SMOD_op env \<sigma> =
     consume_gas SMOD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow>
           if y = 0 then Continue (\<sigma>'\<lparr>Stack := 0 # stk'\<rparr>)
           else Continue (\<sigma>'\<lparr>Stack := word_of_int (smod_trunc (sint x) (sint y)) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun ADDMOD_op :: "instr" where
  "ADDMOD_op env \<sigma> =
     consume_gas ADDMOD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         a # b # m # stk' \<Rightarrow>
           if m = 0 then Continue (\<sigma>'\<lparr>Stack := 0 # stk'\<rparr>)
           else Continue (\<sigma>'\<lparr>Stack := word_of_int ((uint a + uint b) mod uint m) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun MULMOD_op :: "instr" where
  "MULMOD_op env \<sigma> =
     consume_gas MULMOD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         a # b # m # stk' \<Rightarrow>
           if m = 0 then Continue (\<sigma>'\<lparr>Stack := 0 # stk'\<rparr>)
           else Continue (\<sigma>'\<lparr>Stack := word_of_int ((uint a * uint b) mod uint m) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun EXP_op :: "instr" where
  "EXP_op env \<sigma> =
     consume_gas EXP env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         a # e # stk' \<Rightarrow>
           let result = if e = 0 then 1 
                       else if a = 0 then 0
                       else mod_exp (uint a) (nat (uint e)) (2^256)
           in Continue (\<sigma>'\<lparr>Stack := word_of_int result # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SIGNEXTEND_op :: "instr" where
  "SIGNEXTEND_op env \<sigma> =
     consume_gas SIGNEXTEND env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         w_k # w_x # stk' \<Rightarrow>
           let k = nat (uint w_k) in
           if k \<ge> 32 then Continue (\<sigma>'\<lparr>Stack := w_x # stk'\<rparr>)
           else let
             bit_pos = 8 * k;
             byte_val = and (w_x >> bit_pos) (of_nat 0xFF);
             sign_bit = and byte_val (of_nat 0x80);
             sign_extend_bits = not (mask (bit_pos + 8));
             keep_bits = mask (bit_pos + 8);
             res = if sign_bit \<noteq> 0 
                   then or w_x sign_extend_bits
                   else and w_x keep_bits
           in Continue (\<sigma>'\<lparr>Stack := res # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

(* 10s: Comparison & Bitwise Logic Operations *)

fun LT_op :: "instr" where
  "LT_op env \<sigma> = 
     consume_gas LT env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (if x < y then 1 else 0) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun GT_op :: "instr" where
  "GT_op env \<sigma> = 
     consume_gas GT env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (if x > y then 1 else 0) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SLT_op :: "instr" where
  "SLT_op env \<sigma> = 
     consume_gas SLT env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (if sint x < sint y then 1 else 0) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SGT_op :: "instr" where
  "SGT_op env \<sigma> = 
     consume_gas SGT env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (if sint x > sint y then 1 else 0) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun EQ_op :: "instr" where
  "EQ_op env \<sigma> = 
     consume_gas EQ env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (if x = y then 1 else 0) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun ISZERO_op :: "instr" where
  "ISZERO_op env \<sigma> = 
     consume_gas ISZERO env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (if x = 0 then 1 else 0) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun AND_op :: "instr" where
  "AND_op env \<sigma> = 
     consume_gas AND env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (and x y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun OR_op :: "instr" where
  "OR_op env \<sigma> = 
     consume_gas OR env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (or x y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun XOR_op :: "instr" where
  "XOR_op env \<sigma> = 
     consume_gas XOR env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # y # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (xor x y) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun NOT_op :: "instr" where
  "NOT_op env \<sigma> = 
     consume_gas NOT env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         x # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := (not x) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun BYTE_op :: "instr" where
  "BYTE_op env \<sigma> = 
     consume_gas BYTE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         i # x # stk' \<Rightarrow>
           if uint i \<ge> 32 then
             Continue (\<sigma>'\<lparr>Stack := word_of_int 0 # stk'\<rparr>)
           else
             let bytes = (word_rsplit x :: 8 word list);
                 y = ucast (bytes ! nat (uint i))
             in Continue (\<sigma>'\<lparr>Stack := y # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SHL_op :: "instr" where
  "SHL_op env \<sigma> =
     consume_gas SHL env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         shift # value # stk' \<Rightarrow>
           let shift_amount = min (nat (uint shift)) 256
           in if shift_amount \<ge> 256 then 
             Continue (\<sigma>'\<lparr>Stack := 0 # stk'\<rparr>)
           else 
             Continue (\<sigma>'\<lparr>Stack := (value << shift_amount) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SHR_op :: "instr" where
  "SHR_op env \<sigma> = 
     consume_gas SHR env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         shift # value # stk' \<Rightarrow> 
           let shift_amount = min (unat shift) 256
           in if shift_amount \<ge> 256 then
             Continue (\<sigma>'\<lparr>Stack := (0 :: 256 word) # stk'\<rparr>)
           else
             Continue (\<sigma>'\<lparr>Stack := (value >> shift_amount) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SAR_op :: "instr" where
  "SAR_op env \<sigma> = 
     consume_gas SAR env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         shift # value # stk' \<Rightarrow>
           let shift_amount = min (nat (uint shift)) 255
           in Continue (\<sigma>'\<lparr>Stack := (value >>> shift_amount) # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"


(* 20s: KECCAK256 *)

locale keccak256 =
  fixes keccak256 :: "8 word list \<Rightarrow> 256 word"
 (* assumes injective: "\<And>x y. keccak256 x = keccak256 y \<Longrightarrow> x = y"
  assume this for proofs only *)
begin

fun KECCAK256_op :: "instr" where
  "KECCAK256_op env \<sigma> =
     consume_gas KECCAK256 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         mem_offset # mem_size # stk' \<Rightarrow>
           let
             (\<sigma>'', bytes) = mem_read (unat mem_offset) (unat mem_size) \<sigma>';
             hash = keccak256 bytes
           in
             Continue (\<sigma>''\<lparr> Stack := hash # stk' \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

end


(* 30s: Environmental Information *)

fun ADDRESS_op :: "instr" where
  "ADDRESS_op env \<sigma> =
     consume_gas ADDRESS env \<sigma> (\<lambda>\<sigma>'.
       safe_stack_update (ucast (Current_address env) # Stack \<sigma>') \<sigma>')"

fun BALANCE_op :: "instr" where
  "BALANCE_op env \<sigma> =
     consume_gas BALANCE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         addr_word # stk' \<Rightarrow>
           let
             addr = ucast addr_word;
             \<sigma>'' = mark_address_warm \<sigma>' addr;
             bal = Balance (get_account \<sigma>'' addr)
           in
             Continue (\<sigma>''\<lparr>Stack := bal # stk'\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun ORIGIN_op :: "instr" where
  "ORIGIN_op env \<sigma> =
     consume_gas ORIGIN env \<sigma> (\<lambda>\<sigma>'.
       safe_stack_update (ucast (Origin_address env) # Stack \<sigma>') \<sigma>')"

fun CALLER_op :: "instr" where
  "CALLER_op env \<sigma> =
     consume_gas CALLER env \<sigma> (\<lambda>\<sigma>'.
       safe_stack_update (ucast (Caller_address env) # Stack \<sigma>') \<sigma>')"

fun CALLVALUE_op :: "instr" where
  "CALLVALUE_op env \<sigma> =
     consume_gas CALLVALUE env \<sigma> (\<lambda>\<sigma>'.
       safe_stack_update (Call_value env # Stack \<sigma>') \<sigma>')"

fun CALLDATALOAD_op :: "instr" where
  "CALLDATALOAD_op env \<sigma> =
     consume_gas CALLDATALOAD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         offset # stk' \<Rightarrow>
           let
             off = unat offset;
             calldata = Call_data env;
             slice = take 32 (drop off calldata @ replicate 32 0);
             value = word_rcat slice
           in
             Continue (\<sigma>'\<lparr> Stack := value # stk' \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True\<rparr>))"

fun CALLDATASIZE_op :: "instr" where
  "CALLDATASIZE_op env \<sigma> =
    consume_gas CALLDATASIZE env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update (of_nat (length (Call_data env)) # Stack \<sigma>') \<sigma>')"

fun CALLDATACOPY_op :: "instr" where
  "CALLDATACOPY_op env \<sigma> =
     consume_gas CALLDATACOPY env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         mem_offset # data_offset # sz # stk' \<Rightarrow>
           let
             off_mem = unat mem_offset;
             off_data = unat data_offset;
             size_val = unat sz;
             calldata = Call_data env;
             calldata_len = length calldata;
             read_calldata_byte = \<lambda>i. if off_data + i < calldata_len 
                                      then calldata ! (off_data + i)
                                      else 0;
             data_bytes = map read_calldata_byte [0..<size_val];
             old_mem = Memory \<sigma>';
             updated_mem = memory_write off_mem data_bytes old_mem;
             new_memory_size = required_memory_size off_mem size_val;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Memory := updated_mem, Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

fun CODESIZE_op :: "instr" where
  "CODESIZE_op env \<sigma> = 
     consume_gas CODESIZE env \<sigma> (\<lambda>\<sigma>'.
       let code_array = get_current_code env \<sigma>';
           code_len = IArray.length code_array
       in
         safe_stack_update (of_nat code_len # Stack \<sigma>') \<sigma>'
     )"

fun CODECOPY_op :: "instr" where
  "CODECOPY_op env \<sigma> =
     consume_gas CODECOPY env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         dest_offset_val # code_offset_val # size_val # stk' \<Rightarrow>
           let
             dest_offset = unat dest_offset_val;
             code_offset = unat code_offset_val;
             size_nat = unat size_val;
             code_array = get_current_code env \<sigma>';
             code_bytes = IArray.list_of code_array;
             slice = take size_nat (drop code_offset code_bytes);
             slice_len = length slice;
             padded_slice = if slice_len < size_nat 
                           then slice @ replicate (size_nat - slice_len) 0
                           else slice;
             write_end = dest_offset + size_nat;
             old_mem = Memory \<sigma>';
             updated_mem = memory_write dest_offset padded_slice old_mem;
             new_memory_size = required_memory_size dest_offset size_nat;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Memory := updated_mem, Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True\<rparr>))"

fun GASPRICE_op :: "instr" where
  "GASPRICE_op env \<sigma> =
    consume_gas GASPRICE env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update ((Gas_price env) # Stack \<sigma>') \<sigma>'
    )"

fun EXTCODESIZE_op :: "instr" where
  "EXTCODESIZE_op env \<sigma> =
     consume_gas EXTCODESIZE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         addr_word # rest_stack \<Rightarrow>
           let
             addr = ucast addr_word;
             \<sigma>'' = mark_address_warm \<sigma>' addr;
             acc = get_account \<sigma>'' addr;
             code_len =
               (case Code acc of
                  None \<Rightarrow> 0
                | Some c \<Rightarrow> IArray.length c)
           in
             Continue (\<sigma>''\<lparr>Stack := (of_nat code_len) # rest_stack\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun EXTCODECOPY_op :: "instr" where
  "EXTCODECOPY_op env \<sigma> =
     consume_gas EXTCODECOPY env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         addr_word # dest_offset_val # code_offset_val # size_val # stk' \<Rightarrow>
           let
             addr = ucast addr_word;
             dest_offset = unat dest_offset_val;
             code_offset = unat code_offset_val;
             size_nat = unat size_val;
             \<sigma>'' = mark_address_warm \<sigma>' addr;
             code_bytes =
               (case Code (get_account \<sigma>'' addr) of
                  None \<Rightarrow> []
                | Some ms \<Rightarrow> IArray.list_of ms);
             slice = take size_nat (drop code_offset code_bytes);
             slice_len = length slice;
             padded_slice = if slice_len < size_nat 
                           then slice @ replicate (size_nat - slice_len) 0
                           else slice;
             old_mem = Memory \<sigma>'';
             updated_mem = memory_write dest_offset padded_slice old_mem;
             new_memory_size = required_memory_size dest_offset size_nat;
             updated_mem_size = max (Memory_size \<sigma>'') new_memory_size
           in
             Continue (\<sigma>''\<lparr> Stack := stk', Memory := updated_mem, Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun RETURNDATASIZE_op :: "instr" where
  "RETURNDATASIZE_op env \<sigma> = (
    consume_gas RETURNDATASIZE env \<sigma> (\<lambda>\<sigma>'.
      let
        size = length (Return_data \<sigma>');
        word_size = word_of_nat size;
        stk = Stack \<sigma>'
      in
        safe_stack_update (word_size # stk) \<sigma>'
    )
  )"

fun RETURNDATACOPY_op :: "instr" where
  "RETURNDATACOPY_op env \<sigma> =
     consume_gas RETURNDATACOPY env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         dest_offset_val # data_offset_val # size_val # stk' \<Rightarrow>
           let
             dest_offset = unat dest_offset_val;
             data_offset = unat data_offset_val;
             size = unat size_val;
             ret_data = Return_data \<sigma>';
             \<sigma>'' = if data_offset + size > length ret_data then \<sigma>'\<lparr>Error := True\<rparr> else \<sigma>';
             to_copy = take size (drop data_offset ret_data);
             old_mem = Memory \<sigma>'';
             updated_mem = memory_write dest_offset to_copy old_mem;
             new_memory_size = required_memory_size dest_offset size;
             updated_mem_size = max (Memory_size \<sigma>'') new_memory_size
           in
             if Error \<sigma>'' then CallExit \<sigma>'' else Continue (\<sigma>''\<lparr>Stack := stk', Memory := updated_mem, Memory_size := updated_mem_size\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

context keccak256
begin

fun EXTCODEHASH_op :: "instr" where
  "EXTCODEHASH_op env \<sigma> =
     consume_gas EXTCODEHASH env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         address_val # stk' \<Rightarrow>
           let
             address = ucast address_val;
             \<sigma>'' = mark_address_warm \<sigma>' address;
             account = get_account \<sigma>'' address;
             hash =
               (if is_empty_account account then 0
                else (case Code account of
                        Some code_array \<Rightarrow> keccak256 (IArray.list_of code_array)
                      | None \<Rightarrow> keccak256 []))
           in
             Continue (\<sigma>''\<lparr> Stack := hash # stk' \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True\<rparr>))"

end

(* 40s: Block Information *)

fun BLOCKHASH_op :: "instr" where 
"BLOCKHASH_op env \<sigma> = consume_gas BLOCKHASH env \<sigma> (\<lambda>\<sigma>'. 
  case Stack \<sigma>' of 
    block_num # stk' \<Rightarrow> 
      let block_hash = case Block_hashes env (unat block_num) of
                        Some hash \<Rightarrow> hash
                      | None \<Rightarrow> 0
      in Continue (\<sigma>'\<lparr>Stack := block_hash # stk'\<rparr>)
  | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun COINBASE_op :: "instr" where
  "COINBASE_op env \<sigma> =
    consume_gas COINBASE env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update (ucast (Coinbase env) # Stack \<sigma>') \<sigma>'
    )"

fun TIMESTAMP_op :: "instr" where
  "TIMESTAMP_op env \<sigma> =
    consume_gas TIMESTAMP env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update ((Timestamp env) # Stack \<sigma>') \<sigma>'
    )"

fun NUMBER_op :: "instr" where
  "NUMBER_op env \<sigma> =
    consume_gas NUMBER env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update ((Number env) # Stack \<sigma>') \<sigma>'
    )"

fun PREVRANDAO_op :: "instr" where
  "PREVRANDAO_op env \<sigma> =
    consume_gas PREVRANDAO env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update ((Prevrandao env) # Stack \<sigma>') \<sigma>'
    )"

fun GASLIMIT_op :: "instr" where
  "GASLIMIT_op env \<sigma> =
    consume_gas GASLIMIT env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update ((Gas_limit env) # Stack \<sigma>') \<sigma>'
    )"

fun CHAINID_op :: "instr" where
  "CHAINID_op env \<sigma> =
    consume_gas CHAINID env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update ((Chain_id env) # Stack \<sigma>') \<sigma>'
    )"

fun SELFBALANCE_op :: "instr" where
  "SELFBALANCE_op env \<sigma> =
    consume_gas SELFBALANCE env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update (Balance (get_current_account env \<sigma>) # Stack \<sigma>') \<sigma>'
    )"

fun BASEFEE_op :: "instr" where
  "BASEFEE_op env \<sigma> =
    consume_gas BASEFEE env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update ((Base_fee env) # Stack \<sigma>') \<sigma>'
    )"

fun BLOBHASH_op :: "instr" where
  "BLOBHASH_op env \<sigma> =
     consume_gas BLOBHASH env \<sigma> (\<lambda>\<sigma>'.
       (case Stack \<sigma>' of
          idx_word # stk' \<Rightarrow>
            let
              idx = unat idx_word;
              hashes = Blob_hashes env;
              value = (if idx < length hashes then hashes ! idx else 0)
            in
              Continue (\<sigma>'\<lparr>Stack := value # stk'\<rparr>)
        | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>)
       )
     )"

fun BLOBBASEFEE_op :: "instr" where
  "BLOBBASEFEE_op env \<sigma> =
     consume_gas BLOBBASEFEE env \<sigma> (\<lambda>\<sigma>'. 
       safe_stack_update (Blob_base_fee env # Stack \<sigma>') \<sigma>')"


(* 50s: Stack, Memory, Storage and Flow Operations *)

fun POP_op :: "instr" where
  "POP_op env \<sigma> =
     consume_gas POP env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         _ # stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | [] \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun MLOAD_op :: "instr" where
  "MLOAD_op env \<sigma> =
     consume_gas MLOAD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         offset # stk' \<Rightarrow>
           let
             off = unat offset;
             old_mem = Memory \<sigma>';
             bytes = memory_read off 32 old_mem;
             value = word_rcat bytes;
             new_memory_size = required_memory_size off 32;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr>Stack := value # stk', Memory := old_mem, Memory_size := updated_mem_size\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun MSTORE_op :: "instr" where
  "MSTORE_op env \<sigma> =
     consume_gas MSTORE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         offset # value # stk' \<Rightarrow>
           let
             off = unat offset;
             bytes = word_rsplit value;
             old_mem = Memory \<sigma>';
             updated_mem = memory_write off bytes old_mem;
             new_memory_size = required_memory_size off 32;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr>Stack := stk', Memory := updated_mem, Memory_size := updated_mem_size\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun MSTORE8_op :: "instr" where
  "MSTORE8_op env \<sigma> =
     consume_gas MSTORE8 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         offset # value # stk' \<Rightarrow>
           let
             off = unat offset;
             byte_val = ucast (and value 0xff);
             old_mem = Memory \<sigma>';
             updated_mem = memory_write off [byte_val] old_mem;
             new_memory_size = required_memory_size off 1;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr>Stack := stk', Memory := updated_mem, Memory_size := updated_mem_size\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SLOAD_op :: "instr" where
  "SLOAD_op env \<sigma> =
     consume_gas SLOAD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         key # stk' \<Rightarrow>
           let
             addr = Current_address env;
             val = get_storage_slot \<sigma>' addr key;
             \<sigma>'' = mark_storage_warm \<sigma>' addr key
           in
             Continue (\<sigma>''\<lparr>Stack := val # stk', Error := False\<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

(* gas refund function for sstore *)
fun sstore_gas_refund :: "evm_word \<Rightarrow> evm_word \<Rightarrow> evm_word \<Rightarrow> int" where
  "sstore_gas_refund val current orig =
    (if val \<noteq> current then
       (if current = orig then
          (if orig \<noteq> 0 \<and> val = 0 then 4800 else 0)
        else (
          (if orig \<noteq> 0 then
             (if current = 0 then -4800 else if val = 0 then 4800 else 0)
           else 0)
          +
          (if val = orig then
             (if orig = 0 then 19900 else 2800)
           else 0)
        ))
     else 0)"

(* gas refund depends on original storage *)
fun SSTORE_op :: "instr" where
  "SSTORE_op env \<sigma> =
     consume_gas SSTORE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         key # val # stk' \<Rightarrow>
           let
             addr = Current_address env;
             current = get_storage_slot \<sigma>' addr key;
             orig = get_original_storage_slot env addr key;
             warm = is_storage_warm \<sigma>' addr key;
             refund = sstore_gas_refund val current orig;
             \<sigma>'' = set_storage_slot \<sigma>' addr key val;
             
             \<comment> \<open> make sure refund isnt negative \<close>
             current_refund = int (Gas_refund \<sigma>'');
             new_refund_int = current_refund + refund;
             new_refund = (if new_refund_int < 0 then 0 else nat new_refund_int);
             
             \<sigma>''' = \<sigma>''\<lparr> Stack := stk',
                        Gas_refund := new_refund,
                        Accessed_storage_keys := finsert (addr, key) (Accessed_storage_keys \<sigma>''),
                        Error := False \<rparr>
           in
             Continue \<sigma>''' 
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

(* use a set, because it could point to push data with same code as JUMPDEST*)
fun JUMP_op :: "instr" where
  "JUMP_op env \<sigma> = 
     consume_gas JUMP env \<sigma> (\<lambda>\<sigma>'.
       (case Stack \<sigma>' of
          x # stk' \<Rightarrow> 
            let pc' = unat x
            in if pc' \<in> Valid_jumpdests env then
                  Continue (\<sigma>'\<lparr>Stack := stk', Pc := pc'\<rparr>)
               else
                  CallExit (\<sigma>'\<lparr>Stack := stk', Error := True\<rparr>)
        | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>)
       )
  )"

fun JUMPI_op :: "instr" where
  "JUMPI_op env \<sigma> = 
     consume_gas JUMPI env \<sigma> (\<lambda>\<sigma>'.
       (case Stack \<sigma>' of
          dest # cond # stk' \<Rightarrow> 
            let pc' = unat dest
            in if cond \<noteq> 0 then
                 if pc' \<in> Valid_jumpdests env then
                   Continue (\<sigma>'\<lparr>Stack := stk', Pc := pc'\<rparr>)
                 else
                   CallExit (\<sigma>'\<lparr>Stack := stk', Error := True\<rparr>)
               else
                 Continue (\<sigma>'\<lparr>Stack := stk', Pc := Pc \<sigma>' + 1\<rparr>)
         | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>)
       )
  )"

fun PC_op :: "instr" where
  "PC_op env \<sigma> = consume_gas PC env \<sigma> (\<lambda>\<sigma>'.
     safe_stack_update (of_nat (Pc \<sigma>') # Stack \<sigma>') \<sigma>')"

fun MSIZE_op :: "instr" where
  "MSIZE_op env \<sigma> =
     consume_gas MSIZE env \<sigma> (\<lambda>\<sigma>'.
       let
         mem_size_bytes = Memory_size \<sigma>'
       in
         safe_stack_update (of_nat mem_size_bytes # Stack \<sigma>') \<sigma>'
     )"

fun GAS_op :: "instr" where
  "GAS_op env \<sigma> = consume_gas GAS env \<sigma> (\<lambda>\<sigma>'.
      safe_stack_update (of_nat (Gas \<sigma>') # Stack \<sigma>') \<sigma>')"

fun JUMPDEST_op :: "instr" where
  "JUMPDEST_op env \<sigma> = consume_gas JUMPDEST env \<sigma> (\<lambda>\<sigma>'. Continue \<sigma>')"

fun TLOAD_op :: "instr" where
  "TLOAD_op env \<sigma> =
     consume_gas TLOAD env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         key # stk' \<Rightarrow>
           let
             addr = Current_address env;
             val  = get_Tstorage_slot \<sigma>' addr key
           in
             Continue (\<sigma>'\<lparr> Stack := val # stk' \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

fun TSTORE_op :: "instr" where
  "TSTORE_op env \<sigma> =
     consume_gas TSTORE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         key # val # stk' \<Rightarrow>
           let
             addr = Current_address env;
             \<sigma>''  = set_Tstorage_slot \<sigma>' addr key val
           in
             Continue (\<sigma>''\<lparr> Stack := stk' \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

fun MCOPY_op :: "instr" where
  "MCOPY_op env \<sigma> =
     consume_gas MCOPY env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         dst_offset # src_offset # sz # stk' \<Rightarrow>
           let d = unat dst_offset;
               s = unat src_offset;
               n = unat sz;
               old_mem = Memory \<sigma>';
               src_bytes = memory_read s n old_mem;
               updated_mem = memory_write d src_bytes old_mem;
               new_memory_size = max (required_memory_size d n) (required_memory_size s n);
               updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Memory := updated_mem, Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

(* 5f, 60s & 70s: Push Operations *)

(* PUSH opcode 
   PUSH1 to PUSH32 is implemented in decoding the mnemonic language
   PUSH_op is used for all of them*)

fun PUSH0_op :: "instr" where
  "PUSH0_op env \<sigma> =
     consume_gas PUSH0 env \<sigma> (\<lambda>\<sigma>'. 
       safe_stack_update (0 # Stack \<sigma>') \<sigma>')"

fun PUSH_op :: "push_size \<Rightarrow> evm_word \<Rightarrow> instr" where
  "PUSH_op sz x env \<sigma> =
     consume_gas (PUSH sz x) env \<sigma> (\<lambda>\<sigma>'. 
       safe_stack_update (ucast x # Stack \<sigma>') \<sigma>')"


(* 80s: Duplication Operations *)

fun dup_n :: "nat \<Rightarrow> stack \<Rightarrow> stack option" where
  "dup_n n stk =
     (if length stk \<ge> n \<and> length stk < max_stack_height then
        let x = stk ! (n - 1)
        in Some (x # stk)
      else None)"

fun DUP1_op :: "instr" where
  "DUP1_op env \<sigma> =
     consume_gas DUP1 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 1 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP2_op :: "instr" where
  "DUP2_op env \<sigma> =
     consume_gas DUP2 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 2 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP3_op :: "instr" where
  "DUP3_op env \<sigma> =
     consume_gas DUP3 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 3 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP4_op :: "instr" where
  "DUP4_op env \<sigma> =
     consume_gas DUP4 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 4 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP5_op :: "instr" where
  "DUP5_op env \<sigma> =
     consume_gas DUP5 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 5 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP6_op :: "instr" where
  "DUP6_op env \<sigma> =
     consume_gas DUP6 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 6 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP7_op :: "instr" where
  "DUP7_op env \<sigma> =
     consume_gas DUP7 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 7 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP8_op :: "instr" where
  "DUP8_op env \<sigma> =
     consume_gas DUP8 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 8 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP9_op :: "instr" where
  "DUP9_op env \<sigma> =
     consume_gas DUP9 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 9 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP10_op :: "instr" where
  "DUP10_op env \<sigma> =
     consume_gas DUP10 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 10 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP11_op :: "instr" where
  "DUP11_op env \<sigma> =
     consume_gas DUP11 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 11 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP12_op :: "instr" where
  "DUP12_op env \<sigma> =
     consume_gas DUP12 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 12 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP13_op :: "instr" where
  "DUP13_op env \<sigma> =
     consume_gas DUP13 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 13 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP14_op :: "instr" where
  "DUP14_op env \<sigma> =
     consume_gas DUP14 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 14 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP15_op :: "instr" where
  "DUP15_op env \<sigma> =
     consume_gas DUP15 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 15 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun DUP16_op :: "instr" where
  "DUP16_op env \<sigma> =
     consume_gas DUP16 env \<sigma> (\<lambda>\<sigma>'.
       case dup_n 16 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"


(* 90s: Exchange Operations *)
fun swap_n :: "nat \<Rightarrow> stack \<Rightarrow> stack option" where
  "swap_n n stk =
     (if length stk > n then
        let x = hd stk;
            y = stk ! n;
            stk' = list_update stk 0 y;
            stk'' = list_update stk' n x
        in Some stk''
      else None)"

fun SWAP1_op :: "instr" where
  "SWAP1_op env \<sigma> =
     consume_gas SWAP1 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 1 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP2_op :: "instr" where
  "SWAP2_op env \<sigma> =
     consume_gas SWAP2 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 2 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP3_op :: "instr" where
  "SWAP3_op env \<sigma> =
     consume_gas SWAP3 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 3 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP4_op :: "instr" where
  "SWAP4_op env \<sigma> =
     consume_gas SWAP4 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 4 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP5_op :: "instr" where
  "SWAP5_op env \<sigma> =
     consume_gas SWAP5 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 5 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP6_op :: "instr" where
  "SWAP6_op env \<sigma> =
     consume_gas SWAP6 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 6 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP7_op :: "instr" where
  "SWAP7_op env \<sigma> =
     consume_gas SWAP7 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 7 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP8_op :: "instr" where
  "SWAP8_op env \<sigma> =
     consume_gas SWAP8 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 8 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP9_op :: "instr" where
  "SWAP9_op env \<sigma> =
     consume_gas SWAP9 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 9 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP10_op :: "instr" where
  "SWAP10_op env \<sigma> =
     consume_gas SWAP10 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 10 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP11_op :: "instr" where
  "SWAP11_op env \<sigma> =
     consume_gas SWAP11 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 11 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP12_op :: "instr" where
  "SWAP12_op env \<sigma> =
     consume_gas SWAP12 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 12 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP13_op :: "instr" where
  "SWAP13_op env \<sigma> =
     consume_gas SWAP13 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 13 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP14_op :: "instr" where
  "SWAP14_op env \<sigma> =
     consume_gas SWAP14 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 14 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP15_op :: "instr" where
  "SWAP15_op env \<sigma> =
     consume_gas SWAP15 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 15 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun SWAP16_op :: "instr" where
  "SWAP16_op env \<sigma> =
     consume_gas SWAP16 env \<sigma> (\<lambda>\<sigma>'.
       case swap_n 16 (Stack \<sigma>') of
         Some stk' \<Rightarrow> Continue (\<sigma>'\<lparr>Stack := stk'\<rparr>)
       | None \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"


(* a0s: Logging Operations *)
fun LOG0_op :: "instr" where
  "LOG0_op env \<sigma> =
     consume_gas LOG0 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         mem_offset # sz # stk' \<Rightarrow>
           let
             off_mem = unat mem_offset;
             size_val = unat sz;
             data_bytes = memory_read off_mem size_val (Memory \<sigma>');
             new_log = (Current_address env, [], data_bytes);
             new_memory_size = required_memory_size off_mem size_val;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Logs := Logs \<sigma>' @ [new_log], Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

fun LOG1_op :: "instr" where
  "LOG1_op env \<sigma> =
     consume_gas LOG1 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         topic1 # mem_offset # sz # stk' \<Rightarrow>
           let
             off_mem = unat mem_offset;
             size_val = unat sz;
             data_bytes = memory_read off_mem size_val (Memory \<sigma>');
             new_log = (Current_address env, [topic1], data_bytes);
             new_memory_size = required_memory_size off_mem size_val;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Logs := Logs \<sigma>' @ [new_log], Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

fun LOG2_op :: "instr" where
  "LOG2_op env \<sigma> =
     consume_gas LOG2 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         topic2 # topic1 # mem_offset # sz # stk' \<Rightarrow>
           let
             off_mem = unat mem_offset;
             size_val = unat sz;
             data_bytes = memory_read off_mem size_val (Memory \<sigma>');
             new_log = (Current_address env, [topic1, topic2], data_bytes);
             new_memory_size = required_memory_size off_mem size_val;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Logs := Logs \<sigma>' @ [new_log], Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

fun LOG3_op :: "instr" where
  "LOG3_op env \<sigma> =
     consume_gas LOG3 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         topic3 # topic2 # topic1 # mem_offset # sz # stk' \<Rightarrow>
           let
             off_mem = unat mem_offset;
             size_val = unat sz;
             data_bytes = memory_read off_mem size_val (Memory \<sigma>');
             new_log = (Current_address env, [topic1, topic2, topic3], data_bytes);
             new_memory_size = required_memory_size off_mem size_val;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Logs := Logs \<sigma>' @ [new_log], Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"

fun LOG4_op :: "instr" where
  "LOG4_op env \<sigma> =
     consume_gas LOG4 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         topic4 # topic3 # topic2 # topic1 # mem_offset # sz # stk' \<Rightarrow>
           let
             off_mem = unat mem_offset;
             size_val = unat sz;
             data_bytes = memory_read off_mem size_val (Memory \<sigma>');
             new_log = (Current_address env, [topic1, topic2, topic3, topic4], data_bytes);
             new_memory_size = required_memory_size off_mem size_val;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size
           in
             Continue (\<sigma>'\<lparr> Stack := stk', Logs := Logs \<sigma>' @ [new_log], Memory_size := updated_mem_size \<rparr>)
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr> Error := True \<rparr>))"


(* f0s: System operations *)

fun call_depth_check :: "evm_state \<Rightarrow> bool" where
  "call_depth_check \<sigma> = (Call_depth \<sigma> < 1024)"


(* rlp encode isn’t complicated, but having a concrete Isabelle version is pointless
   if we don’t have a concrete keccak so we use the Haskell one in code gen *)

locale address_generator = keccak256 +
  fixes rlp_encode :: "8 word list list \<Rightarrow> 8 word list"
    and used_addrs :: "address \<Rightarrow> 256 word \<Rightarrow> address set"
  assumes fresh: "\<forall>caller nonce. compute_create_address caller nonce \<notin> used_addrs caller nonce"
begin

definition address_to_rlp_bytes :: "160 word \<Rightarrow> 8 word list" where
  "address_to_rlp_bytes addr = word_to_bytes addr"

definition take_160_bits :: "256 word \<Rightarrow> 160 word" where
  "take_160_bits w = ucast (w mod 2^160)"

definition compute_create_addr :: "address \<Rightarrow> 256 word \<Rightarrow> address" where
  "compute_create_addr sender nonce =
     take_160_bits (keccak256 (rlp_encode [address_to_rlp_bytes sender, word_to_bytes nonce]))"

definition MAX_INITCODE_SIZE :: nat where
  "MAX_INITCODE_SIZE = 49152"

(* only has a max for Shanghai+, EIP-3860*)
definition initcode_size_ok :: "schedule \<Rightarrow> nat \<Rightarrow> bool" where
  "initcode_size_ok sched len \<equiv>
     (sched < SHANGHAI) \<or> len \<le> MAX_INITCODE_SIZE"


fun CREATE_op :: "instr" where
  "CREATE_op env \<sigma> =
     consume_gas CREATE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         value # offset # mlength # rest_stack \<Rightarrow>
           let
             off = unat offset;
             len = unat mlength;
             init_code = memory_read off len (Memory \<sigma>');
             new_memory_size = required_memory_size off len;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size;
             \<sigma>_mem = \<sigma>'\<lparr>Memory_size := updated_mem_size\<rparr>;
             
             caller_addr = Current_address env;
             caller_account = get_account \<sigma>_mem caller_addr;
             caller_nonce = Nonce caller_account;
             caller_balance = Balance caller_account;
             new_address = compute_create_addr caller_addr caller_nonce;
             
             depth_ok = call_depth_check \<sigma>_mem;
             initcode_ok = initcode_size_ok (Schedule env) len;
             balance_ok = caller_balance \<ge> value;
             
             \<comment> \<open> address collision \<close>
             target_account = get_account \<sigma>_mem new_address;
             has_code = (case Code target_account of 
                          Some c \<Rightarrow> length (IArray.list_of c) > 0 
                        | None \<Rightarrow> False);
             collision = has_code \<or> Nonce target_account \<noteq> 0;
             
             can_create = depth_ok \<and> balance_ok \<and> \<not>collision
           in
             if \<not>initcode_ok then
                CallExit (\<sigma>'\<lparr>Error := True\<rparr>)
             else if \<not>can_create then
               \<comment> \<open> Increment nonce and warm address even on failure \<close>
               let \<sigma>_nonce = set_nonce \<sigma>_mem caller_addr (caller_nonce + 1);
                   \<sigma>_warm = \<sigma>_nonce\<lparr>Accessed_addresses := insert new_address (Accessed_addresses \<sigma>_nonce)\<rparr>
               in Continue (\<sigma>_warm\<lparr>Stack := 0 # rest_stack, Pc := Pc \<sigma>_nonce + 1, Return_data := []\<rparr>)
             else
               let
                 \<sigma>_nonce = set_nonce \<sigma>_mem caller_addr (caller_nonce + 1);
                 
                 \<comment> \<open> Create the new account with the initcode as its code temporarily \<close>
                 new_contract_account =
                   empty_account\<lparr>
                     Nonce := 1, 
                     Balance := value,
                     Code := None
                   \<rparr>;
                 \<sigma>_created = set_account \<sigma>_nonce new_address new_contract_account;
                 
                 \<comment> \<open> Transfer value from caller to new contract \<close>
                 \<sigma>_bal =
                   set_balance
                     (set_balance \<sigma>_created caller_addr (caller_balance - value))
                     new_address
                     value;
                 
                 \<comment> \<open> Set up execution environment \<close>
                 new_env = env\<lparr>
                   Current_address := new_address,
                   Code_address := new_address,  
                   Caller_address := caller_addr,
                   Call_value := value,
                   Call_data := [],
                   Executing_code := IArray init_code
                 \<rparr>;
                 
                 \<comment> \<open> Gas forwarding (63/64 rule) \<close>
                 available_gas = Gas \<sigma>_bal;
                 forwarded_gas = available_gas - (available_gas div 64);
                 caller_gas_after = available_gas - forwarded_gas;
                 
                 call_frame = \<lparr>
                   Saved_state = \<sigma>_bal\<lparr>Stack := rest_stack, Gas := caller_gas_after\<rparr>,
                   Saved_env = env,
                   Return_offset = 0,
                   Return_size = 0,
                   Call_type = CreateOp new_address
                 \<rparr>;
                 
                 callee_state = (Saved_state call_frame)\<lparr>
                   Pc := 0,
                   Stack := [],
                   Memory := fmempty,           
                   Memory_size := 0,            
                   Return_data := [],
                   Call_depth := Call_depth (Saved_state call_frame) + 1,
                   Gas := forwarded_gas,
                   Halted := False,
                   Error := False,
                   Accessed_addresses := insert caller_addr (insert new_address (Accessed_addresses (Saved_state call_frame)))
                 \<rparr>
               in
                 Call new_env callee_state call_frame
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"


end

(* Call opcode helpers *)

(* Create call environment for CALL and STATICCALL *)
definition create_call_env :: "address \<Rightarrow> address \<Rightarrow> evm_word \<Rightarrow> call_data \<Rightarrow> evm_env \<Rightarrow> evm_state \<Rightarrow> evm_env" where
  "create_call_env caller target value input_data current_env \<sigma> = 
    (let
       target_account = get_account \<sigma> target;
       target_code = (case Code target_account of
                        Some code \<Rightarrow> code
                      | None \<Rightarrow> IArray []);
       jumpdests = compute_valid_jumpdests target_code
     in
       current_env\<lparr>
         Caller_address := caller,
         Current_address := target,
         Code_address := target,
         Call_value := value,
         Call_data := input_data,
         Valid_jumpdests := jumpdests,
         Executing_code := target_code
       \<rparr>)"


definition expand_memory_for_call :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> evm_state \<Rightarrow> (call_data \<times> evm_state)" where [gas_cost_defs]:
  "expand_memory_for_call args_offset args_size ret_offset ret_size \<sigma> =
    (let
       call_data = memory_read args_offset args_size (Memory \<sigma>);
       args_memory_size = required_memory_size args_offset args_size;
       ret_memory_size = required_memory_size ret_offset ret_size;
       new_memory_size = max args_memory_size ret_memory_size;
       updated_mem_size = max (Memory_size \<sigma>) new_memory_size;
       \<sigma>_expanded = \<sigma>\<lparr>Memory_size := updated_mem_size\<rparr>
     in (call_data, \<sigma>_expanded))"

definition compute_call_gas :: "gas \<Rightarrow> gas \<Rightarrow> evm_word \<Rightarrow> bool \<Rightarrow> (gas \<times> gas)" where [gas_cost_defs]:
  "compute_call_gas requested_gas remaining_gas value has_stipend =
    (let
       stipend = (if has_stipend \<and> value \<noteq> 0 then 2300 else 0);
       gas_cap = remaining_gas - (remaining_gas div 64);
       sent_gas = min requested_gas gas_cap;
       gas_for_call = sent_gas + stipend;
       gas_after_call = remaining_gas - sent_gas
     in (gas_for_call, gas_after_call))"

definition get_target_code_and_jumpdests :: "evm_state \<Rightarrow> 160 word \<Rightarrow> code \<times> nat set" where [gas_cost_defs]:
  "get_target_code_and_jumpdests \<sigma> target_addr =
    (let
       target_account = get_account \<sigma> target_addr;
       target_code = (case Code target_account of
                        Some code \<Rightarrow> code
                      | None \<Rightarrow> IArray []);
       jumpdests = compute_valid_jumpdests target_code
     in (target_code, jumpdests))"

definition init_call_state :: "evm_state \<Rightarrow> gas \<Rightarrow> address \<Rightarrow> address \<Rightarrow> evm_state" where [gas_cost_defs]:
  "init_call_state \<sigma> gas_for_call caller_addr target_addr =
    \<sigma> \<lparr> Stack := [] \<rparr>
      \<lparr> Memory := fmempty \<rparr>
      \<lparr> Memory_size := 0 \<rparr>
      \<lparr> Pc := 0 \<rparr>
      \<lparr> Gas := gas_for_call \<rparr>
      \<lparr> Call_depth := Call_depth \<sigma> + 1 \<rparr>
      \<lparr> Halted := False \<rparr>
      \<lparr> Error := False \<rparr>
      \<lparr> Accessed_addresses := insert caller_addr (insert target_addr (Accessed_addresses \<sigma>)) \<rparr>" 

definition create_call_frame :: "evm_state \<Rightarrow> evm_env \<Rightarrow> gas \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> call_type \<Rightarrow> call_frame" where [gas_cost_defs]:
  "create_call_frame \<sigma>_saved env gas_after_call ret_offset ret_size call_type_tag  =
    \<lparr> Saved_state = \<sigma>_saved\<lparr>Gas := gas_after_call\<rparr>,
      Saved_env = env,
      Return_offset = ret_offset,
      Return_size = ret_size,
      Call_type = call_type_tag
 \<rparr>"


(* CALL: transfers value, uses target context *)
fun CALL_op :: "instr" where
  "CALL_op env \<sigma> =
     consume_gas CALL env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         call_gas_val # target_addr_val # call_value # args_offset_val # args_size_val # ret_offset_val # ret_size_val # stk' \<Rightarrow>
           \<comment> \<open>Static context cannot transfer value\<close>
           if Static_call env \<and> call_value > 0 then
             CallExit (\<sigma>'\<lparr>Error := True\<rparr>)
           else
           let
             call_gas = unat call_gas_val;
             target_addr = ucast target_addr_val;
             args_offset = unat args_offset_val;
             args_size = unat args_size_val;
             ret_offset = unat ret_offset_val;
             ret_size = unat ret_size_val;

             (call_data, \<sigma>'_mem) = expand_memory_for_call args_offset args_size ret_offset ret_size \<sigma>';
             
             \<comment> \<open>Check balance and depth before transfer\<close>
             caller_addr = Current_address env;
             caller_balance = get_balance \<sigma>'_mem caller_addr;
             has_sufficient_balance = caller_balance >= call_value;
             depth_ok = call_depth_check \<sigma>'_mem;
             stipend = (if call_value > 0 then 2300::nat else 0)

           in
if \<not>depth_ok \<or> \<not>has_sufficient_balance then
    Continue (\<sigma>'_mem\<lparr>Stack := 0 # stk', Pc := Pc \<sigma>'_mem + 1, Return_data := [], Gas := Gas \<sigma>'_mem + stipend\<rparr>)

          else
               let
                 \<comment> \<open>Transfer value from caller to callee\<close>
                 callee_balance = get_balance \<sigma>'_mem target_addr;
                 \<sigma>'_after_caller_bal = set_balance \<sigma>'_mem caller_addr (caller_balance - call_value);
                 \<sigma>'_transferred = set_balance \<sigma>'_after_caller_bal target_addr (callee_balance + call_value);
                 
                 
                 (gas_for_call, gas_after_call) = compute_call_gas call_gas (Gas \<sigma>'_transferred) call_value (call_value > 0) ;
                 
                 \<comment> \<open>CALL uses target's context\<close>
                 new_env = create_call_env caller_addr target_addr call_value call_data env \<sigma>'_transferred;
                 
                 new_state = init_call_state \<sigma>'_transferred gas_for_call caller_addr target_addr;
                 
                 call_frame = create_call_frame \<sigma>'_mem env gas_after_call ret_offset ret_size CallOp
               in
                 Call new_env new_state call_frame
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

(* CALLCODE: checks balance, executes target's code in current context *)
fun CALLCODE_op :: "instr" where
  "CALLCODE_op env \<sigma> =
     consume_gas CALLCODE env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         call_gas_val # target_addr_val # call_value # args_offset_val # args_size_val # ret_offset_val # ret_size_val # stk' \<Rightarrow>
           let
             call_gas = unat call_gas_val;
             target_addr = ucast target_addr_val;
             args_offset = unat args_offset_val;
             args_size = unat args_size_val;
             ret_offset = unat ret_offset_val;
             ret_size = unat ret_size_val;
             
             (call_data, \<sigma>'_mem) = expand_memory_for_call args_offset args_size ret_offset ret_size \<sigma>';
             
             \<sigma>'_accessed = \<sigma>'_mem\<lparr>Accessed_addresses := insert target_addr (Accessed_addresses \<sigma>'_mem)\<rparr>;
             
             \<comment> \<open>CALLCODE transfers to self, verify sufficient funds\<close>
             current_addr = Current_address env;
             current_balance = get_balance \<sigma>'_accessed current_addr;
             has_sufficient_balance = current_balance \<ge> call_value;
             
             (target_code, jumpdests) = get_target_code_and_jumpdests \<sigma>'_accessed target_addr;
             
             stipend = if call_value > 0 then 2300::nat else 0;
             
             (gas_for_call, gas_after_call) = compute_call_gas call_gas (Gas \<sigma>'_accessed) call_value True;
             
             \<comment> \<open>CALLCODE: execute target's code in current context\<close>
             new_env = env\<lparr>
               Caller_address := Current_address env,
               Current_address := Current_address env,
               Code_address := target_addr,
               Call_value := call_value,
               Call_data := call_data,
               Valid_jumpdests := jumpdests,
               Executing_code := target_code
             \<rparr>;
             
             new_state = init_call_state \<sigma>'_accessed gas_for_call current_addr target_addr;
             
             call_frame = create_call_frame \<sigma>'_accessed env gas_after_call ret_offset ret_size (CallCodeOp target_addr)  
           in
             if \<not> call_depth_check \<sigma>'_accessed \<or> \<not> has_sufficient_balance then
               Continue (\<sigma>'_accessed\<lparr>Stack := 0 # stk', Pc := Pc \<sigma>'_accessed + 1, Return_data := [], Gas := Gas \<sigma>'_accessed + stipend\<rparr>)
             else
               Call new_env new_state call_frame
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun RETURN_op :: "instr" where
  "RETURN_op env \<sigma> =
     consume_gas RETURN env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         offset # ret_size # rest_stack \<Rightarrow>
           let
             off = unat offset;
             sz = unat ret_size;
             return_data = memory_read off sz (Memory \<sigma>');
             new_memory_size = required_memory_size off sz;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size;
             return_state = \<sigma>'\<lparr> Return_data := return_data, Halted := True, Memory_size := updated_mem_size \<rparr>
           in
             CallExit return_state
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

(* DELEGATECALL: keeps caller and value, executes target's code in current context *)
fun DELEGATECALL_op :: "instr" where
  "DELEGATECALL_op env \<sigma> =
     consume_gas DELEGATECALL env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         call_gas_val # target_addr_val # args_offset_val # args_size_val # ret_offset_val # ret_size_val # stk' \<Rightarrow>
           let
             call_gas = unat call_gas_val;
             target_addr = ucast target_addr_val;
             args_offset = unat args_offset_val;
             args_size = unat args_size_val;
             ret_offset = unat ret_offset_val;
             ret_size = unat ret_size_val;
             
             (call_data, \<sigma>'_mem) = expand_memory_for_call args_offset args_size ret_offset ret_size \<sigma>';
             
             (target_code, jumpdests) = get_target_code_and_jumpdests \<sigma>'_mem target_addr;
             
             \<comment> \<open>Compute gas, false as no stipend\<close>
             (gas_for_call, gas_after_call) = compute_call_gas call_gas (Gas \<sigma>'_mem) 0 False;
             
             \<comment> \<open>DELEGATECALL: execute target's code with caller's value\<close>
             new_env = env\<lparr>
               Caller_address := Caller_address env,  \<comment> \<open>preserve original caller\<close>
               Current_address := Current_address env,  \<comment> \<open>keep current address\<close>
               Code_address := target_addr, \<comment> \<open>get code from target address\<close>
               Call_value := Call_value env,  \<comment> \<open>use original caller's value, no transfer\<close>
               Call_data := call_data,
               Valid_jumpdests := jumpdests,
               Executing_code := target_code
             \<rparr>;
             
             new_state = init_call_state \<sigma>'_mem gas_for_call (Current_address env) target_addr;
             
             call_frame = create_call_frame \<sigma>'_mem env gas_after_call ret_offset ret_size (DelegateCallOp target_addr) 
           in
             if \<not> call_depth_check \<sigma>'_mem then
               Continue (\<sigma>'_mem\<lparr>Stack := 0 # stk', Pc := Pc \<sigma>'_mem + 1, Return_data := []\<rparr>)
             else
               Call new_env new_state call_frame
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

(* CREATE2 *)
context address_generator
begin

definition word_to_bytes :: "('a::len) word \<Rightarrow> 8 word list" where
  "word_to_bytes w = map (\<lambda>i. ucast (and (w >> (i*8)) 0xff)) (rev [0..<LENGTH('a) div 8])"
definition compute_create2_addr :: "address \<Rightarrow> 256 word \<Rightarrow> 8 word list \<Rightarrow> address" where
  "compute_create2_addr sender salt init_code =
     take_160_bits (keccak256 (
       0xff # word_to_bytes sender @ word_to_bytes salt @ word_to_bytes (keccak256 init_code)))"

fun CREATE2_op :: "instr" where
  "CREATE2_op env \<sigma> =
     consume_gas CREATE2 env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         value # offset # mlength # salt # rest_stack \<Rightarrow>
           let
             off = unat offset;
             len = unat mlength;
             init_code = memory_read off len (Memory \<sigma>');
             new_memory_size = required_memory_size off len;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size;
             \<sigma>_mem = \<sigma>'\<lparr>Memory_size := updated_mem_size\<rparr>;
             
             caller_addr = Current_address env;
             caller_account = get_account \<sigma>_mem caller_addr;
             caller_nonce = Nonce caller_account;
             caller_balance = Balance caller_account;
             new_address = compute_create2_addr caller_addr salt init_code;
             
             depth_ok = call_depth_check \<sigma>_mem;
             initcode_ok = initcode_size_ok (Schedule env) len;
             balance_ok = caller_balance \<ge> value;

             
             \<comment> \<open> address collision \<close>
             target_account = get_account \<sigma>_mem new_address;
             has_code = (case Code target_account of 
                          Some c \<Rightarrow> length (IArray.list_of c) > 0 
                        | None \<Rightarrow> False);
             collision = has_code \<or> Nonce target_account \<noteq> 0;
             
             can_create = depth_ok \<and> balance_ok \<and> \<not>collision
           in
             if \<not>initcode_ok then
                CallExit (\<sigma>'\<lparr>Error := True\<rparr>)
             else if \<not>can_create then
               \<comment> \<open> Increment nonce and warm address even on failure \<close>
               let \<sigma>_nonce = set_nonce \<sigma>_mem caller_addr (caller_nonce + 1);
                   \<sigma>_warm = \<sigma>_nonce\<lparr>Accessed_addresses := insert new_address (Accessed_addresses \<sigma>_nonce)\<rparr>
               in Continue (\<sigma>_warm\<lparr>Stack := 0 # rest_stack, Pc := Pc \<sigma>_nonce + 1, Return_data := []\<rparr>)
             else
               let
                 \<sigma>_nonce = set_nonce \<sigma>_mem caller_addr (caller_nonce + 1);
                 
                 \<comment> \<open> Create new contract account with initcode \<close>
                 new_contract_account = empty_account\<lparr>
                   Nonce := 1, 
                   Balance := value,
                   Code := None
                 \<rparr>;
                 \<sigma>_created = set_account \<sigma>_nonce new_address new_contract_account;
                 
                 \<comment> \<open> Transfer value from caller to new contract \<close>
                 \<sigma>_bal =
                   set_balance
                     (set_balance \<sigma>_created caller_addr (caller_balance - value))
                     new_address
                     value;
                 
                 \<comment> \<open> Set up execution environment \<close>
                 new_env = env\<lparr>
                   Current_address := new_address,
                   Code_address := new_address,
                   Caller_address := caller_addr,
                   Call_value := value,
                   Call_data := [],
                   Executing_code := IArray init_code
                 \<rparr>;
                 
                 \<comment> \<open> Gas forwarding (63/64 rule) \<close>
                 available_gas = Gas \<sigma>_bal;
                 forwarded_gas = available_gas - (available_gas div 64);
                 caller_gas_after = available_gas - forwarded_gas;
                 
                 call_frame = \<lparr>
                   Saved_state =
                     \<sigma>_bal\<lparr>
                       Stack := rest_stack,
                       Gas := caller_gas_after
                     \<rparr>,
                   Saved_env = env,
                   Return_offset = 0,
                   Return_size = 0,
                   Call_type = CreateOp new_address
                 \<rparr>;
                 
                 callee_state =
                   (Saved_state call_frame)\<lparr>
                     Pc := 0,
                     Stack := [],
                     Memory := fmempty,           
                     Memory_size := 0,      
                     Return_data := [],
                     Call_depth := Call_depth (Saved_state call_frame) + 1,
                     Gas := forwarded_gas,
                     Halted := False,
                     Error := False,
                     Accessed_addresses := insert caller_addr (insert new_address (Accessed_addresses (Saved_state call_frame)))
                   \<rparr>
               in
                 Call new_env callee_state call_frame
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

end

(* STATICCALL: no value transfer, sets static flag, uses target context *)
fun STATICCALL_op :: "instr" where
  "STATICCALL_op env \<sigma> =
     consume_gas STATICCALL env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         call_gas_val # target_addr_val # args_offset_val # args_size_val # ret_offset_val # ret_size_val # stk' \<Rightarrow>
           let
             call_gas = unat call_gas_val;
             target_addr = ucast target_addr_val;
             args_offset = unat args_offset_val;
             args_size = unat args_size_val;
             ret_offset = unat ret_offset_val;
             ret_size = unat ret_size_val;
             
             (call_data, \<sigma>'_mem) = expand_memory_for_call args_offset args_size ret_offset ret_size \<sigma>';
             
             \<comment> \<open>Compute gas, false as no stipend\<close>
             (gas_for_call, gas_after_call) = compute_call_gas call_gas (Gas \<sigma>'_mem) 0 False;
             
             \<comment> \<open>STATICCALL: execute target's code with static flag set\<close>
             new_env = create_call_env (Current_address env) target_addr 0 call_data env \<sigma>'_mem
                        \<lparr> Static_call := True, Executing_code := (case Code (get_account \<sigma>'_mem target_addr) of Some c \<Rightarrow> c | None \<Rightarrow> IArray []) \<rparr>; \<comment> \<open>value is always 0 in static calls\<close>
             
             new_state = init_call_state \<sigma>'_mem gas_for_call (Current_address env) target_addr;
             
             call_frame = create_call_frame \<sigma>'_mem env gas_after_call ret_offset ret_size StaticCallOp
           in
             if \<not> call_depth_check \<sigma>'_mem then
               Continue (\<sigma>'_mem\<lparr>Stack := 0 # stk', Pc := Pc \<sigma>'_mem + 1, Return_data := []\<rparr>)
             else
               Call new_env new_state call_frame
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun REVERT_op :: "instr" where
  "REVERT_op env \<sigma> =
     consume_gas REVERT env \<sigma> (\<lambda>\<sigma>'.
       case Stack \<sigma>' of
         offset # ret_size # stk' \<Rightarrow>
           let
             off = unat offset;
             sz = unat ret_size;
             revert_data = memory_read off sz (Memory \<sigma>');
             new_memory_size = required_memory_size off sz;
             updated_mem_size = max (Memory_size \<sigma>') new_memory_size;
             revert_state = \<sigma>'\<lparr>Return_data := revert_data, Halted := True, Reverted := True, Memory_size := updated_mem_size\<rparr>
           in
             CallExit revert_state
       | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>))"

fun INVALID_op :: "instr" where
  "INVALID_op _ \<sigma> = CallExit (\<sigma>\<lparr>Error := True\<rparr>)"

definition account_exists :: "evm_state \<Rightarrow> address \<Rightarrow> bool" where
  "account_exists \<sigma> addr =
    (let acc = get_account \<sigma> addr in
       (get_balance \<sigma> addr > 0 \<or> Nonce acc > 0 \<or> Code acc \<noteq> None) \<or>
       addr |\<in>| New_accounts \<sigma>)"

definition creates_account :: "evm_env \<Rightarrow> evm_state \<Rightarrow> address \<Rightarrow> bool" where
  "creates_account env \<sigma> target = (\<not> account_exists \<sigma> target \<and> 
                                   Balance (get_current_account env \<sigma>) > 0)"

(* Before Cancun
- SELFDESTRUCT immediately removes the contract
- Can be called by any contract at any time
- Refunds 24,000 gas when destroying a contract
  
  After Cancun
- SELFDESTRUCT only destroys the contract if called in the same transaction that created it (New_accounts \<sigma>)
- If called on a contract created in a previous transaction, it only sends the contract's balance to the target address


 *)
fun SELFDESTRUCT_op :: "instr" where
"SELFDESTRUCT_op env \<sigma> =
  consume_gas SELFDESTRUCT env \<sigma> (\<lambda>\<sigma>'.
    (case Stack \<sigma>' of
       target_word # stk' \<Rightarrow>
         let
           \<comment> \<open>Determine addresses\<close>
           target = ucast target_word;
           current = Current_address env;
           is_cancun = CANCUN \<le> Schedule env;

           \<comment> \<open>Mark target warm\<close>
           \<sigma>'' = mark_address_warm \<sigma>' target;

           \<comment> \<open>Get current balance\<close>
           current_balance = get_balance \<sigma>'' current;

           \<comment> \<open>Transfer balance to target if not sending to self\<close>
           \<sigma>''' =
             (if current_balance > 0 \<and> current \<noteq> target then
                 let
                   target_balance = get_balance \<sigma>'' target;
                   \<sigma>tmp = set_balance \<sigma>'' target (target_balance + current_balance);
                   \<sigma>tmp' = set_balance \<sigma>tmp current 0
                 in \<sigma>tmp'
              else \<sigma>'');  \<comment> \<open>If target = self, do nothing\<close>

           \<comment> \<open>Handle selfdestruct set based on schedule\<close>
           should_destroy = if is_cancun then current |\<in>| New_accounts \<sigma> else True;

           \<sigma>'''' = (if should_destroy then
                       \<sigma>'''\<lparr> Selfdestruct_set := finsert current (Selfdestruct_set \<sigma>''') \<rparr>
                    else \<sigma>''');

           \<comment> \<open>Cancun has no gas refund\<close>
           \<sigma>_final = \<sigma>''''
         in CallExit \<sigma>_final
     | _ \<Rightarrow> CallExit (\<sigma>'\<lparr>Error := True\<rparr>)
    )
  )"





end