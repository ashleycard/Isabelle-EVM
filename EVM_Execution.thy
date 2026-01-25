theory EVM_Execution
  imports EVM_State EVM_Opcodes Utils EVM_Mnemonic 
begin

record opcode_entry =
  hex :: "8 word"
  op  :: mnemonic
  fn :: "instr"

fun bytes_to_word :: "8 word list \<Rightarrow> 'a::len word" where
  "bytes_to_word [] = 0"
| "bytes_to_word bs = 
    foldr (\<lambda>b acc. (ucast b) + (acc << 8)) bs 0"

fun val_to_bytes :: "evm_word \<Rightarrow> nat \<Rightarrow> 8 word list" where
  "val_to_bytes _ 0 = []" |
  "val_to_bytes v n = 
    val_to_bytes (v div 256) (n - 1) @ [ucast (v mod 256)]"

fun code_at :: "8 word list \<Rightarrow> nat \<Rightarrow> 8 word option" where
  "code_at code pc = (if pc < length code then Some (code ! pc) else None)"

fun combine_bytes :: "8 word list \<Rightarrow> evm_word" where
  "combine_bytes [] = 0" |
  "combine_bytes (b # bs) = (ucast b) * (256 ^ length bs) + combine_bytes bs"

fun extract_push_bytes :: "8 word list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 8 word list option" where
  "extract_push_bytes code pos n = (
     let available = drop pos code;
         taken = take n available;
         needed = n - length taken;
         padding = replicate needed (0::8 word)
     in Some (taken @ padding)
   )"

(* opcodes that are not allowed in a static call *) \<comment> \<open>CALL only fails if call_value > 0\<close>
fun nonstatic_opcode :: "mnemonic \<Rightarrow> bool" where
  "nonstatic_opcode SSTORE = True"
| "nonstatic_opcode CREATE = True"
| "nonstatic_opcode CREATE2 = True"
| "nonstatic_opcode SELFDESTRUCT = True"
| "nonstatic_opcode LOG0 = True"
| "nonstatic_opcode LOG1 = True"
| "nonstatic_opcode LOG2 = True"
| "nonstatic_opcode LOG3 = True"
| "nonstatic_opcode LOG4 = True"
| "nonstatic_opcode _ = False"


locale evm = address_generator 
begin

definition all_opcodes :: "opcode_entry list" where
"all_opcodes = [
  \<comment>\<open> Stop / Arithmetic \<close>
  \<lparr>hex = 0x00, op = STOP, fn = STOP_op\<rparr>,
  \<lparr>hex = 0x01, op = ADD, fn = ADD_op\<rparr>,
  \<lparr>hex = 0x02, op = MUL, fn = MUL_op\<rparr>,
  \<lparr>hex = 0x03, op = SUB, fn = SUB_op\<rparr>,
  \<lparr>hex = 0x04, op = DIV, fn = DIV_op\<rparr>,
  \<lparr>hex = 0x05, op = SDIV, fn = SDIV_op\<rparr>,
  \<lparr>hex = 0x06, op = MOD, fn = MOD_op\<rparr>,
  \<lparr>hex = 0x07, op = SMOD, fn = SMOD_op\<rparr>,
  \<lparr>hex = 0x08, op = ADDMOD, fn = ADDMOD_op\<rparr>,
  \<lparr>hex = 0x09, op = MULMOD, fn = MULMOD_op\<rparr>,
  \<lparr>hex = 0x0a, op = EXP, fn = EXP_op\<rparr>,
  \<lparr>hex = 0x0b, op = SIGNEXTEND, fn = SIGNEXTEND_op\<rparr>,

  \<comment>\<open> Comparison\<close>
  \<lparr>hex = 0x10, op = LT, fn = LT_op\<rparr>,
  \<lparr>hex = 0x11, op = GT, fn = GT_op\<rparr>,
  \<lparr>hex = 0x12, op = SLT, fn = SLT_op\<rparr>,
  \<lparr>hex = 0x13, op = SGT, fn = SGT_op\<rparr>,
  \<lparr>hex = 0x14, op = EQ, fn = EQ_op\<rparr>,
  \<lparr>hex = 0x15, op = ISZERO, fn = ISZERO_op\<rparr>,

  \<comment>\<open> Bitwise\<close>
  \<lparr>hex = 0x16, op = AND, fn = AND_op\<rparr>,
  \<lparr>hex = 0x17, op = OR, fn = OR_op\<rparr>,
  \<lparr>hex = 0x18, op = XOR, fn = XOR_op\<rparr>,
  \<lparr>hex = 0x19, op = NOT, fn = NOT_op\<rparr>,
  \<lparr>hex = 0x1a, op = BYTE, fn = BYTE_op\<rparr>,
  \<lparr>hex = 0x1b, op = SHL, fn = SHL_op\<rparr>,
  \<lparr>hex = 0x1c, op = SHR, fn = SHR_op\<rparr>,
  \<lparr>hex = 0x1d, op = SAR, fn = SAR_op\<rparr>,

  \<lparr>hex = 0x20, op = KECCAK256, fn = KECCAK256_op\<rparr>,

  \<comment>\<open> Environmental info\<close>
  \<lparr>hex = 0x30, op = ADDRESS, fn = ADDRESS_op\<rparr>,
  \<lparr>hex = 0x31, op = BALANCE, fn = BALANCE_op\<rparr>,
  \<lparr>hex = 0x32, op = ORIGIN, fn = ORIGIN_op\<rparr>,
  \<lparr>hex = 0x33, op = CALLER, fn = CALLER_op\<rparr>,
  \<lparr>hex = 0x34, op = CALLVALUE, fn = CALLVALUE_op\<rparr>,
  \<lparr>hex = 0x35, op = CALLDATALOAD, fn = CALLDATALOAD_op\<rparr>,
  \<lparr>hex = 0x36, op = CALLDATASIZE, fn = CALLDATASIZE_op\<rparr>,
  \<lparr>hex = 0x37, op = CALLDATACOPY, fn = CALLDATACOPY_op\<rparr>,
  \<lparr>hex = 0x38, op = CODESIZE, fn = CODESIZE_op\<rparr>,
  \<lparr>hex = 0x39, op = CODECOPY, fn = CODECOPY_op\<rparr>,
  \<lparr>hex = 0x3a, op = GASPRICE, fn = GASPRICE_op\<rparr>,
  \<lparr>hex = 0x3b, op = EXTCODESIZE, fn = EXTCODESIZE_op\<rparr>,
  \<lparr>hex = 0x3c, op = EXTCODECOPY, fn = EXTCODECOPY_op\<rparr>,
  \<lparr>hex = 0x3d, op = RETURNDATASIZE, fn = RETURNDATASIZE_op\<rparr>,
  \<lparr>hex = 0x3e, op = RETURNDATACOPY, fn = RETURNDATACOPY_op\<rparr>,
  \<lparr>hex = 0x3f, op = EXTCODEHASH, fn = EXTCODEHASH_op\<rparr>,

  \<comment>\<open> Block info\<close>
  \<lparr>hex = 0x40, op = BLOCKHASH, fn = BLOCKHASH_op\<rparr>,
  \<lparr>hex = 0x41, op = COINBASE, fn = COINBASE_op\<rparr>,
  \<lparr>hex = 0x42, op = TIMESTAMP, fn = TIMESTAMP_op\<rparr>,
  \<lparr>hex = 0x43, op = NUMBER, fn = NUMBER_op\<rparr>,
  \<lparr>hex = 0x44, op = PREVRANDAO, fn = PREVRANDAO_op\<rparr>,
  \<lparr>hex = 0x45, op = GASLIMIT, fn = GASLIMIT_op\<rparr>,
  \<lparr>hex = 0x46, op = CHAINID, fn = CHAINID_op\<rparr>,
  \<lparr>hex = 0x47, op = SELFBALANCE, fn = SELFBALANCE_op\<rparr>,
  \<lparr>hex = 0x48, op = BASEFEE, fn = BASEFEE_op\<rparr>,
  \<lparr>hex = 0x49, op = BLOBHASH, fn = BLOBHASH_op\<rparr>,
  \<lparr>hex = 0x4a, op = BLOBBASEFEE, fn = BLOBBASEFEE_op\<rparr>,

  \<comment>\<open> Stack / Memory\<close>
  \<lparr>hex = 0x50, op = POP, fn = POP_op\<rparr>,
  \<lparr>hex = 0x51, op = MLOAD, fn = MLOAD_op\<rparr>,
  \<lparr>hex = 0x52, op = MSTORE, fn = MSTORE_op\<rparr>,
  \<lparr>hex = 0x53, op = MSTORE8, fn = MSTORE8_op\<rparr>,
  \<lparr>hex = 0x54, op = SLOAD, fn = SLOAD_op\<rparr>,
  \<lparr>hex = 0x55, op = SSTORE, fn = SSTORE_op\<rparr>,

  \<comment>\<open> Control flow \<close>
  \<lparr>hex = 0x56, op = JUMP, fn = JUMP_op\<rparr>,
  \<lparr>hex = 0x57, op = JUMPI, fn = JUMPI_op\<rparr>,
  \<lparr>hex = 0x58, op = PC, fn = PC_op\<rparr>,
  \<lparr>hex = 0x59, op = MSIZE, fn = MSIZE_op\<rparr>,
  \<lparr>hex = 0x5a, op = GAS, fn = GAS_op\<rparr>,
  \<lparr>hex = 0x5b, op = JUMPDEST, fn = JUMPDEST_op\<rparr>,
  \<lparr>hex = 0x5c, op = TLOAD, fn = TLOAD_op\<rparr>,
  \<lparr>hex = 0x5d, op = TSTORE, fn = TSTORE_op\<rparr>,
  \<lparr>hex = 0x5e, op = MCOPY, fn = MCOPY_op\<rparr>,

  \<comment>\<open>  Push / Dup / Swap / Log \<close>
  \<lparr>hex = 0x5f, op = PUSH0, fn = PUSH0_op\<rparr>,
  \<lparr>hex = 0x80, op = DUP1, fn = DUP1_op\<rparr>,
  \<lparr>hex = 0x81, op = DUP2, fn = DUP2_op\<rparr>,
  \<lparr>hex = 0x82, op = DUP3, fn = DUP3_op\<rparr>,
  \<lparr>hex = 0x83, op = DUP4, fn = DUP4_op\<rparr>,
  \<lparr>hex = 0x84, op = DUP5, fn = DUP5_op\<rparr>,
  \<lparr>hex = 0x85, op = DUP6, fn = DUP6_op\<rparr>,
  \<lparr>hex = 0x86, op = DUP7, fn = DUP7_op\<rparr>,
  \<lparr>hex = 0x87, op = DUP8, fn = DUP8_op\<rparr>,
  \<lparr>hex = 0x88, op = DUP9, fn = DUP9_op\<rparr>,
  \<lparr>hex = 0x89, op = DUP10, fn = DUP10_op\<rparr>,
  \<lparr>hex = 0x8a, op = DUP11, fn = DUP11_op\<rparr>,
  \<lparr>hex = 0x8b, op = DUP12, fn = DUP12_op\<rparr>,
  \<lparr>hex = 0x8c, op = DUP13, fn = DUP13_op\<rparr>,
  \<lparr>hex = 0x8d, op = DUP14, fn = DUP14_op\<rparr>,
  \<lparr>hex = 0x8e, op = DUP15, fn = DUP15_op\<rparr>,
  \<lparr>hex = 0x8f, op = DUP16, fn = DUP16_op\<rparr>,
  \<lparr>hex = 0x90, op = SWAP1, fn = SWAP1_op\<rparr>,
  \<lparr>hex = 0x91, op = SWAP2, fn = SWAP2_op\<rparr>,
  \<lparr>hex = 0x92, op = SWAP3, fn = SWAP3_op\<rparr>,
  \<lparr>hex = 0x93, op = SWAP4, fn = SWAP4_op\<rparr>,
  \<lparr>hex = 0x94, op = SWAP5, fn = SWAP5_op\<rparr>,
  \<lparr>hex = 0x95, op = SWAP6, fn = SWAP6_op\<rparr>,
  \<lparr>hex = 0x96, op = SWAP7, fn = SWAP7_op\<rparr>,
  \<lparr>hex = 0x97, op = SWAP8, fn = SWAP8_op\<rparr>,
  \<lparr>hex = 0x98, op = SWAP9, fn = SWAP9_op\<rparr>,
  \<lparr>hex = 0x99, op = SWAP10, fn = SWAP10_op\<rparr>,
  \<lparr>hex = 0x9a, op = SWAP11, fn = SWAP11_op\<rparr>,
  \<lparr>hex = 0x9b, op = SWAP12, fn = SWAP12_op\<rparr>,
  \<lparr>hex = 0x9c, op = SWAP13, fn = SWAP13_op\<rparr>,
  \<lparr>hex = 0x9d, op = SWAP14, fn = SWAP14_op\<rparr>,
  \<lparr>hex = 0x9e, op = SWAP15, fn = SWAP15_op\<rparr>,
  \<lparr>hex = 0x9f, op = SWAP16, fn = SWAP16_op\<rparr>,
  \<lparr>hex = 0xa0, op = LOG0, fn = LOG0_op\<rparr>,
  \<lparr>hex = 0xa1, op = LOG1, fn = LOG1_op\<rparr>,
  \<lparr>hex = 0xa2, op = LOG2, fn = LOG2_op\<rparr>,
  \<lparr>hex = 0xa3, op = LOG3, fn = LOG3_op\<rparr>,
  \<lparr>hex = 0xa4, op = LOG4, fn = LOG4_op\<rparr>,

 \<comment>\<open> System \<close>
  \<lparr>hex = 0xf0, op = CREATE, fn = CREATE_op\<rparr>,
  \<lparr>hex = 0xf1, op = CALL, fn = CALL_op\<rparr>,
  \<lparr>hex = 0xf2, op = CALLCODE, fn = CALLCODE_op\<rparr>,
  \<lparr>hex = 0xf3, op = RETURN, fn = RETURN_op\<rparr>,
  \<lparr>hex = 0xf4, op = DELEGATECALL, fn = DELEGATECALL_op\<rparr>,
  \<lparr>hex = 0xf5, op = CREATE2, fn = CREATE2_op\<rparr>,
  \<lparr>hex = 0xfa, op = STATICCALL, fn = STATICCALL_op\<rparr>,
  \<lparr>hex = 0xfd, op = REVERT, fn = REVERT_op\<rparr>,
  \<lparr>hex = 0xfe, op = INVALID, fn = INVALID_op\<rparr>,
  \<lparr>hex = 0xff, op = SELFDESTRUCT, fn = SELFDESTRUCT_op\<rparr>
]"

definition opcode_to_byte :: "opcode_entry \<Rightarrow> 8 word" where
  "opcode_to_byte entry = hex entry"

fun byte_to_opcode :: "8 word \<Rightarrow> opcode_entry option" where
  "byte_to_opcode code = List.find (\<lambda>entry. hex entry = code) all_opcodes"

fun mnemonic_to_opcode_entry :: "mnemonic \<Rightarrow> opcode_entry option" where
  "mnemonic_to_opcode_entry m = List.find (\<lambda>entry. op entry = m) all_opcodes"

fun bytes_to_mnemonics :: "8 word list \<Rightarrow> mnemonic list" where
  "bytes_to_mnemonics [] = []"
| "bytes_to_mnemonics (b # bs) =
    (if 0x60 \<le> b \<and> b \<le> 0x7f then
       \<comment>\<open> PUSH1..PUSH32 \<close>
       let n = unat (b - 0x5f);  \<comment>\<open> 1..32 \<close>
           val_bytes_raw = take n bs;
           \<comment>\<open> Pad with zeros on the RIGHT if not enough bytes \<close>
           padding = replicate (n - length val_bytes_raw) (0::8 word);
           val_bytes = val_bytes_raw @ padding;
           rest = drop n bs;
           val = word_rcat val_bytes
       in (PUSH (mk_push_size n) val) # bytes_to_mnemonics rest
     else
       (case byte_to_opcode b of
          Some entry \<Rightarrow> op entry # bytes_to_mnemonics bs
        | None \<Rightarrow> bytes_to_mnemonics bs))"

fun str_to_mnemonics where
  "str_to_mnemonics blah = IArray(bytes_to_mnemonics(hex_chars_to_bytes(blah)))"

fun mnemonics_to_bytes :: "mnemonic list \<Rightarrow> 8 word list" where
  "mnemonics_to_bytes [] = []"
| "mnemonics_to_bytes (PUSH sz val # ms) =
     (let n = nat_of_push_size sz;
          prefix = (of_nat (0x5f + n) :: 8 word);
          bytes_all = (word_rsplit (val :: 256 word) :: 8 word list);
          bytes = drop (length bytes_all - n) bytes_all
      in (prefix # bytes) @ mnemonics_to_bytes ms)"
| "mnemonics_to_bytes (m # ms) =
     (case mnemonic_to_opcode_entry m of
        Some entry \<Rightarrow> (hex entry) # mnemonics_to_bytes ms
      | None \<Rightarrow> mnemonics_to_bytes ms)"

definition get_current_instruction :: "evm_env \<Rightarrow> evm_state \<Rightarrow> mnemonic option" where
  "get_current_instruction env \<sigma> = (
    let current_code = get_current_code env \<sigma>;
        pc = Pc \<sigma> in
    if pc < IArray.length current_code then
      let b = current_code !! pc in
      if 0x60 \<le> b \<and> b \<le> 0x7f then
        let n = unat (b - 0x5f) in  \<comment> \<open>1 to 32\<close>
        (case extract_push_bytes (IArray.list_of current_code) (pc + 1) n of
           Some val_bytes \<Rightarrow> 
             let val = word_rcat val_bytes in
             Some (PUSH (mk_push_size n) val)
         | None \<Rightarrow> None)  
      else
        (case byte_to_opcode b of
           Some entry \<Rightarrow> Some (op entry)
         | None \<Rightarrow> None)
    else None
  )"

fun execute_mnemonic :: "mnemonic \<Rightarrow> instr" where
  "execute_mnemonic (PUSH sz x) env \<sigma> = PUSH_op sz x env \<sigma>"
| "execute_mnemonic m env \<sigma> = (
     if nonstatic_opcode m \<and> Static_call env then
       CallExit (\<sigma>\<lparr>Error := True\<rparr>)
     else
       (case mnemonic_to_opcode_entry m of
          Some entry \<Rightarrow> fn entry env \<sigma>
        | None \<Rightarrow> CallExit (\<sigma>\<lparr>Error := True\<rparr>))
   )"

fun opcode_modifies_pc :: "mnemonic \<Rightarrow> bool" where
 "opcode_modifies_pc JUMP = True" |
 "opcode_modifies_pc JUMPI = True" |
 "opcode_modifies_pc _ = False"

fun instruction_byte_size :: "8 word \<Rightarrow> nat" where
  "instruction_byte_size b = (
    if 0x60 \<le> b \<and> b \<le> 0x7f then
      unat (b - 0x5f) + 1 
    else 1
  )"

fun step :: "evm_env \<Rightarrow> evm_state \<Rightarrow> exec_result" where
"step env \<sigma> =
  (let current_code = get_current_code env \<sigma>;
       pc = Pc \<sigma>
   in
   if pc \<ge> IArray.length current_code then
     CallExit (\<sigma>\<lparr>Halted := True\<rparr>)
   else
     (case get_current_instruction env \<sigma> of
        None \<Rightarrow>
          CallExit (\<sigma>\<lparr>Error := True\<rparr>)
      | Some instr \<Rightarrow>
          (let opcode_byte = current_code !! pc;
               instr_byte_size = instruction_byte_size opcode_byte;
               result = execute_mnemonic instr env \<sigma>
           in
           (case result of
              Continue \<sigma>' \<Rightarrow>
                (if Halted \<sigma>' \<or> Error \<sigma>' then
                   CallExit \<sigma>'
                 else if opcode_modifies_pc instr then
                   Continue \<sigma>'
                 else
                   Continue (\<sigma>'\<lparr>Pc := Pc \<sigma> + instr_byte_size\<rparr>))
            | r \<Rightarrow> r))))" (*r catches others: call, create, callexit *)


definition restore_caller_state :: "evm_state \<Rightarrow> call_frame \<Rightarrow> evm_state \<Rightarrow> bool \<Rightarrow> evm_state" where
"restore_caller_state caller_state frame callee_state success_flag =
  (let
    ret_data = Return_data callee_state;
    ret_offset = Return_offset frame;
    ret_size = Return_size frame;
    
    \<comment> \<open>Common revert handling logic\<close>
    is_reverted = Reverted callee_state;
    should_refund_gas = success_flag \<or> is_reverted;
    should_keep_state = success_flag \<and> \<not>is_reverted;
    stack_value = if should_keep_state then 1 else 0;
    
    \<comment> \<open>Common memory handling for CALL variants\<close>
    actual_ret_size = min ret_size (length ret_data);
    old_mem = Memory caller_state;
    old_mem_size = Memory_size caller_state;
    
    updated_mem = memory_write ret_offset (take actual_ret_size ret_data) old_mem;
    
    new_mem_size = max old_mem_size (ret_offset + ret_size);

  saved_pc = Pc (Saved_state frame);
  saved_gas = Gas (Saved_state frame)
  in
  (case Call_type frame of
    CallOp \<Rightarrow>
      caller_state\<lparr>
        Pc := saved_pc + 1,
        Gas := saved_gas + (if should_refund_gas then Gas callee_state else 0),
        Call_depth := Call_depth callee_state - 1,
        Halted := False,
        Error := False,
        Reverted := False,
        Stack := stack_value # drop 7 (Stack caller_state),
        Memory := updated_mem,
        Memory_size := new_mem_size,
        Return_data := ret_data,
        Accessed_addresses := Accessed_addresses callee_state,
        Accessed_storage_keys := Accessed_storage_keys callee_state,
        Gas_refund := (if should_keep_state then Gas_refund callee_state else Gas_refund (Saved_state frame)),
        New_accounts := (if should_keep_state then New_accounts callee_state else New_accounts (Saved_state frame)),
        Selfdestruct_set := (if should_keep_state then Selfdestruct_set callee_state else Selfdestruct_set (Saved_state frame)),
        Logs := (if should_keep_state then Logs callee_state else Logs (Saved_state frame)),
        Accounts := (if should_keep_state then Accounts callee_state else Accounts (Saved_state frame))
      \<rparr>
    | StaticCallOp \<Rightarrow>
      caller_state\<lparr>
        Pc := saved_pc + 1,
        Gas := saved_gas + (if should_refund_gas then Gas callee_state else 0),
        Call_depth := Call_depth callee_state - 1,
        Halted := False,
        Error := False,
        Reverted := False,
        Stack := stack_value # drop 6 (Stack caller_state),
        Memory := updated_mem,
        Memory_size := new_mem_size,
        Return_data := ret_data,
        Accessed_addresses := Accessed_addresses callee_state,
        Accessed_storage_keys := Accessed_storage_keys callee_state,
        Gas_refund := (if should_keep_state then Gas_refund callee_state else Gas_refund (Saved_state frame)),
        New_accounts := (if should_keep_state then New_accounts callee_state else New_accounts (Saved_state frame)),
        Selfdestruct_set := (if should_keep_state then Selfdestruct_set callee_state else Selfdestruct_set (Saved_state frame)),
        Logs := (if should_keep_state then Logs callee_state else Logs (Saved_state frame)),
        Accounts := (if should_keep_state then Accounts callee_state else Accounts (Saved_state frame))
      \<rparr>
    | CallCodeOp addr \<Rightarrow>
      caller_state\<lparr>
        Pc := saved_pc + 1,
        Gas := saved_gas + (if should_refund_gas then Gas callee_state else 0),
        Call_depth := Call_depth callee_state - 1,
        Halted := False,
        Error := False,
        Reverted := False,
        Stack := stack_value # drop 7 (Stack caller_state),
        Memory := updated_mem,
        Memory_size := new_mem_size,
        Return_data := ret_data,
        Accessed_addresses := Accessed_addresses callee_state,
        Accessed_storage_keys := Accessed_storage_keys callee_state,
        Gas_refund := (if should_keep_state then Gas_refund callee_state else Gas_refund (Saved_state frame)),
        New_accounts := (if should_keep_state then New_accounts callee_state else New_accounts (Saved_state frame)),
        Selfdestruct_set := (if should_keep_state then Selfdestruct_set callee_state else Selfdestruct_set (Saved_state frame)),
        Logs := (if should_keep_state then Logs callee_state else Logs (Saved_state frame)),
        Accounts := (if should_keep_state then Accounts callee_state else Accounts caller_state)
      \<rparr>
    | DelegateCallOp addr \<Rightarrow>
      caller_state\<lparr>
        Pc := saved_pc + 1,
        Gas := saved_gas + (if should_refund_gas then Gas callee_state else 0),
        Call_depth := Call_depth callee_state - 1,
        Halted := False,
        Error := False,
        Reverted := False,
        Stack := stack_value # drop 6 (Stack caller_state),
        Memory := updated_mem,
        Memory_size := new_mem_size,
        Return_data := ret_data,
        Accessed_addresses := Accessed_addresses callee_state,
        Accessed_storage_keys := Accessed_storage_keys callee_state,
        Gas_refund := (if should_keep_state then Gas_refund callee_state else Gas_refund (Saved_state frame)),
        New_accounts := (if should_keep_state then New_accounts callee_state else New_accounts (Saved_state frame)),
        Selfdestruct_set := (if should_keep_state then Selfdestruct_set callee_state else Selfdestruct_set (Saved_state frame)),
        Logs := (if should_keep_state then Logs callee_state else Logs (Saved_state frame)),
        Accounts := (if should_keep_state then Accounts callee_state else Accounts caller_state)
      \<rparr>
| CreateOp new_addr \<Rightarrow>
  (let
    existing_account = get_account callee_state new_addr;
    return_data_bytes = Return_data callee_state;
    code_size = length return_data_bytes;
    deposit_cost = 200 * code_size;
    callee_gas = Gas callee_state;
    
    \<comment> \<open> EIP-3541: Check if code starts with 0xEF for London+ \<close>
    is_london_or_later = LONDON \<le> Schedule (Saved_env frame);
    starts_with_ef = (return_data_bytes \<noteq> [] \<and> hd return_data_bytes = 0xEF);
    rejected_by_eip3541 = is_london_or_later \<and> starts_with_ef;
    
    can_afford_deposit = should_keep_state \<and> (callee_gas \<ge> deposit_cost) \<and> \<not>rejected_by_eip3541;
    gas_after_deposit = if can_afford_deposit then callee_gas - deposit_cost else callee_gas;
    
    updated_account = 
      if can_afford_deposit then 
        existing_account\<lparr> Code := Some (IArray return_data_bytes) \<rparr>
      else 
        existing_account;
    
    callee_state_with_code = 
      if can_afford_deposit then set_account callee_state new_addr updated_account
      else callee_state;
    
    stack_result = (if can_afford_deposit then ucast new_addr else 0);
    
    gas_to_return = if can_afford_deposit then gas_after_deposit 
                   else if should_refund_gas then callee_gas 
                   else 0;
    
    \<comment> \<open> If CREATE failed, revert to caller's accounts \<close>
    final_accounts = 
      if can_afford_deposit then
        Accounts callee_state_with_code
      else
        Accounts caller_state
  in
    (Saved_state frame)\<lparr>
      Pc := saved_pc + 1,
      Gas := saved_gas + gas_to_return,
      Stack := stack_result # Stack (Saved_state frame),
      Return_data := return_data_bytes,
      Accounts := final_accounts,
      Accessed_addresses := Accessed_addresses callee_state,
      Accessed_storage_keys := Accessed_storage_keys callee_state,
      Gas_refund := (if can_afford_deposit then Gas_refund callee_state else Gas_refund (Saved_state frame)),
      New_accounts := (if can_afford_deposit then New_accounts callee_state else New_accounts (Saved_state frame)),
      Selfdestruct_set := (if can_afford_deposit then Selfdestruct_set callee_state else Selfdestruct_set (Saved_state frame)),
      Logs := (if can_afford_deposit then Logs callee_state else Logs (Saved_state frame))
    \<rparr>))
  )"




definition clear_all_transient_storage :: "accounts \<Rightarrow> accounts" where
  "clear_all_transient_storage acc_map \<equiv>
     fold
       (\<lambda>addr acc_map'.
          case Mapping.lookup acc_map' addr of
            None \<Rightarrow> acc_map'
          | Some acc \<Rightarrow>
              Mapping.update addr
                (acc\<lparr>Transient_storage := Mapping.empty\<rparr>)
                acc_map')
       (sorted_list_of_set (Mapping.keys acc_map))
       acc_map"

definition cleanup_selfdestructed :: "evm_state \<Rightarrow> evm_state" where
  "cleanup_selfdestructed \<sigma> \<equiv>
     let removed_accounts =
           fold (\<lambda>addr acc_map. Mapping.update addr empty_account acc_map)
                (sorted_list_of_fset (ffilter (\<lambda>addr. addr |\<notin>| New_accounts \<sigma>) (Selfdestruct_set \<sigma>)))
                (Accounts \<sigma>)
     in \<sigma> \<lparr> Accounts := removed_accounts,
           Selfdestruct_set := {||} \<rparr>"

(* gas refund cannot exceed 50% of the total gas consumed in the transaction*)
definition apply_gas_refund :: "evm_env \<Rightarrow> evm_state \<Rightarrow> evm_state" where
  "apply_gas_refund env \<sigma> \<equiv>
    let
      gas_consumed = Initial_gas env - Gas \<sigma>;
      max_refund = gas_consumed div 5; 
      actual_refund = min (Gas_refund \<sigma>) max_refund
    in
      \<sigma>\<lparr>Gas := Gas \<sigma> + actual_refund, Gas_refund := 0\<rparr>"

(* stepwise function for testing, real function is called exec_loop *)
fun exec_loop_stepwise :: "nat \<Rightarrow> evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> evm_state" where
  "exec_loop_stepwise 0 _ \<sigma> _ = \<sigma>" |
  "exec_loop_stepwise (Suc n) env \<sigma> call_stack = (
     let
       handle_call_exit = (\<lambda>exit_state.
         case call_stack of
           [] \<Rightarrow>
             let
               cleared_state =
                 exit_state\<lparr>Accounts := clear_all_transient_storage (Accounts exit_state)\<rparr>;
               \<sigma>'' = cleanup_selfdestructed cleared_state;
               \<sigma>''' = apply_gas_refund env \<sigma>''
             in
                \<sigma>'''
         | frame # rest_stack \<Rightarrow>
             let
               success = \<not> Error exit_state;
               restored_state =
                 restore_caller_state (Saved_state frame) frame exit_state success
             in
               exec_loop_stepwise n (Saved_env frame) restored_state rest_stack
       )
     in
       case step env \<sigma> of
         Continue \<sigma>' \<Rightarrow>
           exec_loop_stepwise n env \<sigma>' call_stack
       | Call new_env new_state frame \<Rightarrow>
           exec_loop_stepwise n new_env new_state (frame # call_stack)
       | CallExit exit_state \<Rightarrow>
           handle_call_exit exit_state
     )"

fun exec_loop_old :: "nat \<Rightarrow> evm_env \<Rightarrow> evm_state \<Rightarrow> evm_state" where
  "exec_loop_old n env \<sigma> = exec_loop_stepwise n env \<sigma> []"


fun top_level_cleanup :: "evm_env \<Rightarrow> evm_state \<Rightarrow> evm_state" where
  "top_level_cleanup env \<sigma> =
     (let
        \<comment> \<open> clean the state \<close>
        \<sigma>1 = cleanup_selfdestructed
               (\<sigma>\<lparr>Accounts := clear_all_transient_storage (Accounts \<sigma>)\<rparr>);

        \<comment> \<open> error consumes all remaining gas and refunds\<close>
        \<sigma>2 =
          (if Error \<sigma>1 then
             \<sigma>1\<lparr>Gas := 0, Gas_refund := 0\<rparr>
           else
             \<sigma>1)
      in
        \<comment> \<open>Only deploy code on successful contract creation\<close>
        if Tx_creates_contract env \<and> \<not> Error \<sigma>2 then
          let
            contract_addr = Current_address env;
            returned_code = Return_data \<sigma>2;
                                 
            \<comment> \<open> EIP-3541: Reject code starting with 0xEF for London+ \<close>
            is_london_or_later = LONDON \<le> Schedule env;
            starts_with_ef = (returned_code \<noteq> [] \<and> hd returned_code = 0xEF);

            \<comment> \<open> Fail if code starts with 0xEF \<close>
            \<sigma>2_checked = 
              if is_london_or_later \<and> starts_with_ef then
                \<sigma>2\<lparr>Error := True, Gas := 0, Gas_refund := 0\<rparr>
              else
                \<sigma>2;

            \<comment> \<open>code deposit gas: 200 gas per byte\<close>
            code_deposit_cost = 200 * length returned_code;

            \<comment> \<open>Fail creation if not enough gas to deposit code\<close>
            \<sigma>3 =
              (if Gas \<sigma>2_checked < code_deposit_cost \<or> Error \<sigma>2_checked then
                 \<sigma>2_checked\<lparr>Gas := 0, Gas_refund := 0, Error := True, Return_data := []\<rparr>
               else
                 \<sigma>2_checked\<lparr>Gas := Gas \<sigma>2_checked - code_deposit_cost\<rparr>);

            account = get_account \<sigma>3 contract_addr;
            final_account = 
              if Error \<sigma>3 then
                account\<lparr> Code := None \<rparr>
              else
                account\<lparr> Code := Some (IArray returned_code) \<rparr>
          in
            set_account \<sigma>3 contract_addr final_account
        else
          \<sigma>2)"


(* real exec loop function is in Execution_Proof.thy (after the proof) *)



end

end


