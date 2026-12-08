theory EVM_Execution
  imports EVM_State EVM_Opcodes Utils EVM_Mnemonic
begin

record opcode_entry =
  hex :: "8 word"
  op  :: mnemonic
  fn :: "instr"

fun code_at :: "8 word list \<Rightarrow> nat \<Rightarrow> 8 word option" where
  "code_at code pc = (if pc < length code then Some (code ! pc) else None)"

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
| "nonstatic_opcode TSTORE = True"
| "nonstatic_opcode CREATE = True"
| "nonstatic_opcode CREATE2 = True"
| "nonstatic_opcode SELFDESTRUCT = True"
| "nonstatic_opcode LOG0 = True"
| "nonstatic_opcode LOG1 = True"
| "nonstatic_opcode LOG2 = True"
| "nonstatic_opcode LOG3 = True"
| "nonstatic_opcode LOG4 = True"
| "nonstatic_opcode _ = False"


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

fun byte_to_mnemonic :: "8 word \<Rightarrow> mnemonic option" where
  "byte_to_mnemonic b =
     (if b = 0x00 then Some STOP
      else if b = 0x01 then Some ADD
      else if b = 0x02 then Some MUL
      else if b = 0x03 then Some SUB
      else if b = 0x04 then Some DIV
      else if b = 0x05 then Some SDIV
      else if b = 0x06 then Some MOD
      else if b = 0x07 then Some SMOD
      else if b = 0x08 then Some ADDMOD
      else if b = 0x09 then Some MULMOD
      else if b = 0x0a then Some EXP
      else if b = 0x0b then Some SIGNEXTEND

      else if b = 0x10 then Some LT
      else if b = 0x11 then Some GT
      else if b = 0x12 then Some SLT
      else if b = 0x13 then Some SGT
      else if b = 0x14 then Some EQ
      else if b = 0x15 then Some ISZERO

      else if b = 0x16 then Some AND
      else if b = 0x17 then Some OR
      else if b = 0x18 then Some XOR
      else if b = 0x19 then Some NOT
      else if b = 0x1a then Some BYTE
      else if b = 0x1b then Some SHL
      else if b = 0x1c then Some SHR
      else if b = 0x1d then Some SAR

      else if b = 0x20 then Some KECCAK256

      else if b = 0x30 then Some ADDRESS
      else if b = 0x31 then Some BALANCE
      else if b = 0x32 then Some ORIGIN
      else if b = 0x33 then Some CALLER
      else if b = 0x34 then Some CALLVALUE
      else if b = 0x35 then Some CALLDATALOAD
      else if b = 0x36 then Some CALLDATASIZE
      else if b = 0x37 then Some CALLDATACOPY
      else if b = 0x38 then Some CODESIZE
      else if b = 0x39 then Some CODECOPY
      else if b = 0x3a then Some GASPRICE
      else if b = 0x3b then Some EXTCODESIZE
      else if b = 0x3c then Some EXTCODECOPY
      else if b = 0x3d then Some RETURNDATASIZE
      else if b = 0x3e then Some RETURNDATACOPY
      else if b = 0x3f then Some EXTCODEHASH

      else if b = 0x40 then Some BLOCKHASH
      else if b = 0x41 then Some COINBASE
      else if b = 0x42 then Some TIMESTAMP
      else if b = 0x43 then Some NUMBER
      else if b = 0x44 then Some PREVRANDAO
      else if b = 0x45 then Some GASLIMIT
      else if b = 0x46 then Some CHAINID
      else if b = 0x47 then Some SELFBALANCE
      else if b = 0x48 then Some BASEFEE
      else if b = 0x49 then Some BLOBHASH
      else if b = 0x4a then Some BLOBBASEFEE

      else if b = 0x50 then Some POP
      else if b = 0x51 then Some MLOAD
      else if b = 0x52 then Some MSTORE
      else if b = 0x53 then Some MSTORE8
      else if b = 0x54 then Some SLOAD
      else if b = 0x55 then Some SSTORE

      else if b = 0x56 then Some JUMP
      else if b = 0x57 then Some JUMPI
      else if b = 0x58 then Some PC
      else if b = 0x59 then Some MSIZE
      else if b = 0x5a then Some GAS
      else if b = 0x5b then Some JUMPDEST
      else if b = 0x5c then Some TLOAD
      else if b = 0x5d then Some TSTORE
      else if b = 0x5e then Some MCOPY

      \<comment> \<open>0x5f = PUSH0 (no immediate bytes, so it's not part of the 0x60-0x7f PUSH range)\<close>
      else if b = 0x5f then Some PUSH0

      \<comment> \<open>0x60-0x7f are PUSH1..PUSH32, handled by the caller before this fn is reached\<close>

      else if b = 0x80 then Some DUP1
      else if b = 0x81 then Some DUP2
      else if b = 0x82 then Some DUP3
      else if b = 0x83 then Some DUP4
      else if b = 0x84 then Some DUP5
      else if b = 0x85 then Some DUP6
      else if b = 0x86 then Some DUP7
      else if b = 0x87 then Some DUP8
      else if b = 0x88 then Some DUP9
      else if b = 0x89 then Some DUP10
      else if b = 0x8a then Some DUP11
      else if b = 0x8b then Some DUP12
      else if b = 0x8c then Some DUP13
      else if b = 0x8d then Some DUP14
      else if b = 0x8e then Some DUP15
      else if b = 0x8f then Some DUP16

      else if b = 0x90 then Some SWAP1
      else if b = 0x91 then Some SWAP2
      else if b = 0x92 then Some SWAP3
      else if b = 0x93 then Some SWAP4
      else if b = 0x94 then Some SWAP5
      else if b = 0x95 then Some SWAP6
      else if b = 0x96 then Some SWAP7
      else if b = 0x97 then Some SWAP8
      else if b = 0x98 then Some SWAP9
      else if b = 0x99 then Some SWAP10
      else if b = 0x9a then Some SWAP11
      else if b = 0x9b then Some SWAP12
      else if b = 0x9c then Some SWAP13
      else if b = 0x9d then Some SWAP14
      else if b = 0x9e then Some SWAP15
      else if b = 0x9f then Some SWAP16

      else if b = 0xa0 then Some LOG0
      else if b = 0xa1 then Some LOG1
      else if b = 0xa2 then Some LOG2
      else if b = 0xa3 then Some LOG3
      else if b = 0xa4 then Some LOG4

      else if b = 0xf0 then Some CREATE
      else if b = 0xf1 then Some CALL
      else if b = 0xf2 then Some CALLCODE
      else if b = 0xf3 then Some RETURN
      else if b = 0xf4 then Some DELEGATECALL
      else if b = 0xf5 then Some CREATE2
      else if b = 0xfa then Some STATICCALL
      else if b = 0xfd then Some REVERT
      else if b = 0xfe then Some INVALID
      else if b = 0xff then Some SELFDESTRUCT

      else None)"

definition get_current_instruction :: "evm_env \<Rightarrow> exec_state \<Rightarrow> mnemonic option" where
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
        byte_to_mnemonic b
    else None
  )"

definition execute_mnemonic :: "mnemonic \<Rightarrow> instr" where
  \<comment> \<open> Static call check first for state-modifying opcodes \<close>
  "execute_mnemonic m env \<sigma> = (
    if nonstatic_opcode m \<and> Static_call env then invalid_result \<sigma>
    else case m of
      Arithmetic Stop        \<Rightarrow> STOP_op env \<sigma>
    | Arithmetic Add         \<Rightarrow> ADD_op env \<sigma>
    | Arithmetic Mul         \<Rightarrow> MUL_op env \<sigma>
    | Arithmetic Sub         \<Rightarrow> SUB_op env \<sigma>
    | Arithmetic Div         \<Rightarrow> DIV_op env \<sigma>
    | Arithmetic Sdiv        \<Rightarrow> SDIV_op env \<sigma>
    | Arithmetic Mod         \<Rightarrow> MOD_op env \<sigma>
    | Arithmetic Smod        \<Rightarrow> SMOD_op env \<sigma>
    | Arithmetic Addmod      \<Rightarrow> ADDMOD_op env \<sigma>
    | Arithmetic Mulmod      \<Rightarrow> MULMOD_op env \<sigma>
    | Arithmetic Exp         \<Rightarrow> EXP_op env \<sigma>
    | Arithmetic Signextend  \<Rightarrow> SIGNEXTEND_op env \<sigma>

    | Comparison Lt          \<Rightarrow> LT_op env \<sigma>
    | Comparison Gt          \<Rightarrow> GT_op env \<sigma>
    | Comparison Slt         \<Rightarrow> SLT_op env \<sigma>
    | Comparison Sgt         \<Rightarrow> SGT_op env \<sigma>
    | Comparison Eq          \<Rightarrow> EQ_op env \<sigma>
    | Comparison Iszero      \<Rightarrow> ISZERO_op env \<sigma>
    | Comparison Keccak256   \<Rightarrow> KECCAK256_op env \<sigma>

    | Bitwise And            \<Rightarrow> AND_op env \<sigma>
    | Bitwise Or             \<Rightarrow> OR_op env \<sigma>
    | Bitwise Xor            \<Rightarrow> XOR_op env \<sigma>
    | Bitwise Not            \<Rightarrow> NOT_op env \<sigma>
    | Bitwise Byte           \<Rightarrow> BYTE_op env \<sigma>
    | Bitwise Shl            \<Rightarrow> SHL_op env \<sigma>
    | Bitwise Shr            \<Rightarrow> SHR_op env \<sigma>
    | Bitwise Sar            \<Rightarrow> SAR_op env \<sigma>

    | EnvInfo Address        \<Rightarrow> ADDRESS_op env \<sigma>
    | EnvInfo EVM_Mnemonic.Balance        \<Rightarrow> BALANCE_op env \<sigma>
    | EnvInfo Origin         \<Rightarrow> ORIGIN_op env \<sigma>
    | EnvInfo Caller         \<Rightarrow> CALLER_op env \<sigma>
    | EnvInfo Callvalue      \<Rightarrow> CALLVALUE_op env \<sigma>
    | EnvInfo Calldataload   \<Rightarrow> CALLDATALOAD_op env \<sigma>
    | EnvInfo Calldatasize   \<Rightarrow> CALLDATASIZE_op env \<sigma>
    | EnvInfo Calldatacopy   \<Rightarrow> CALLDATACOPY_op env \<sigma>
    | EnvInfo Codesize       \<Rightarrow> CODESIZE_op env \<sigma>
    | EnvInfo Codecopy       \<Rightarrow> CODECOPY_op env \<sigma>
    | EnvInfo Gasprice       \<Rightarrow> GASPRICE_op env \<sigma>
    | EnvInfo Extcodesize    \<Rightarrow> EXTCODESIZE_op env \<sigma>
    | EnvInfo Extcodecopy    \<Rightarrow> EXTCODECOPY_op env \<sigma>
    | EnvInfo Returndatasize \<Rightarrow> RETURNDATASIZE_op env \<sigma>
    | EnvInfo Returndatacopy \<Rightarrow> RETURNDATACOPY_op env \<sigma>
    | EnvInfo Extcodehash    \<Rightarrow> EXTCODEHASH_op env \<sigma>

    | BlockInfo Blockhash    \<Rightarrow> BLOCKHASH_op env \<sigma>
    | BlockInfo EVM_Mnemonic.Coinbase     \<Rightarrow> COINBASE_op env \<sigma>
    | BlockInfo EVM_Mnemonic.Timestamp    \<Rightarrow> TIMESTAMP_op env \<sigma>
    | BlockInfo EVM_Mnemonic.Number       \<Rightarrow> NUMBER_op env \<sigma>
    | BlockInfo EVM_Mnemonic.Prevrandao   \<Rightarrow> PREVRANDAO_op env \<sigma>
    | BlockInfo Gaslimit     \<Rightarrow> GASLIMIT_op env \<sigma>
    | BlockInfo Chainid      \<Rightarrow> CHAINID_op env \<sigma>
    | BlockInfo Selfbalance  \<Rightarrow> SELFBALANCE_op env \<sigma>
    | BlockInfo Basefee      \<Rightarrow> BASEFEE_op env \<sigma>
    | BlockInfo Blobhash     \<Rightarrow> BLOBHASH_op env \<sigma>
    | BlockInfo Blobbasefee  \<Rightarrow> BLOBBASEFEE_op env \<sigma>

    | StackOp Pop            \<Rightarrow> POP_op env \<sigma>
    | StackOp Mload          \<Rightarrow> MLOAD_op env \<sigma>
    | StackOp Mstore         \<Rightarrow> MSTORE_op env \<sigma>
    | StackOp Mstore8        \<Rightarrow> MSTORE8_op env \<sigma>
    | StackOp Msize          \<Rightarrow> MSIZE_op env \<sigma>
    | StackOp Mcopy          \<Rightarrow> MCOPY_op env \<sigma>
    | StackOp Sload          \<Rightarrow> SLOAD_op env \<sigma>
    | StackOp Sstore         \<Rightarrow> SSTORE_op env \<sigma>
    | StackOp EVM_Mnemonic.Pc             \<Rightarrow> PC_op env \<sigma>
    | StackOp EVM_Mnemonic.Gas            \<Rightarrow> GAS_op env \<sigma>
    | StackOp Tload          \<Rightarrow> TLOAD_op env \<sigma>
    | StackOp Tstore         \<Rightarrow> TSTORE_op env \<sigma>

    | PushOp Push0           \<Rightarrow> PUSH0_op env \<sigma>
    | PushOp (Push sz x)     \<Rightarrow> PUSH_op sz x env \<sigma>

    | DupOp Dup1             \<Rightarrow> DUP1_op env \<sigma>
    | DupOp Dup2             \<Rightarrow> DUP2_op env \<sigma>
    | DupOp Dup3             \<Rightarrow> DUP3_op env \<sigma>
    | DupOp Dup4             \<Rightarrow> DUP4_op env \<sigma>
    | DupOp Dup5             \<Rightarrow> DUP5_op env \<sigma>
    | DupOp Dup6             \<Rightarrow> DUP6_op env \<sigma>
    | DupOp Dup7             \<Rightarrow> DUP7_op env \<sigma>
    | DupOp Dup8             \<Rightarrow> DUP8_op env \<sigma>
    | DupOp Dup9             \<Rightarrow> DUP9_op env \<sigma>
    | DupOp Dup10            \<Rightarrow> DUP10_op env \<sigma>
    | DupOp Dup11            \<Rightarrow> DUP11_op env \<sigma>
    | DupOp Dup12            \<Rightarrow> DUP12_op env \<sigma>
    | DupOp Dup13            \<Rightarrow> DUP13_op env \<sigma>
    | DupOp Dup14            \<Rightarrow> DUP14_op env \<sigma>
    | DupOp Dup15            \<Rightarrow> DUP15_op env \<sigma>
    | DupOp Dup16            \<Rightarrow> DUP16_op env \<sigma>

    | SwapOp Swap1           \<Rightarrow> SWAP1_op env \<sigma>
    | SwapOp Swap2           \<Rightarrow> SWAP2_op env \<sigma>
    | SwapOp Swap3           \<Rightarrow> SWAP3_op env \<sigma>
    | SwapOp Swap4           \<Rightarrow> SWAP4_op env \<sigma>
    | SwapOp Swap5           \<Rightarrow> SWAP5_op env \<sigma>
    | SwapOp Swap6           \<Rightarrow> SWAP6_op env \<sigma>
    | SwapOp Swap7           \<Rightarrow> SWAP7_op env \<sigma>
    | SwapOp Swap8           \<Rightarrow> SWAP8_op env \<sigma>
    | SwapOp Swap9           \<Rightarrow> SWAP9_op env \<sigma>
    | SwapOp Swap10          \<Rightarrow> SWAP10_op env \<sigma>
    | SwapOp Swap11          \<Rightarrow> SWAP11_op env \<sigma>
    | SwapOp Swap12          \<Rightarrow> SWAP12_op env \<sigma>
    | SwapOp Swap13          \<Rightarrow> SWAP13_op env \<sigma>
    | SwapOp Swap14          \<Rightarrow> SWAP14_op env \<sigma>
    | SwapOp Swap15          \<Rightarrow> SWAP15_op env \<sigma>
    | SwapOp Swap16          \<Rightarrow> SWAP16_op env \<sigma>

    | LogOp Log0             \<Rightarrow> LOG0_op env \<sigma>
    | LogOp Log1             \<Rightarrow> LOG1_op env \<sigma>
    | LogOp Log2             \<Rightarrow> LOG2_op env \<sigma>
    | LogOp Log3             \<Rightarrow> LOG3_op env \<sigma>
    | LogOp Log4             \<Rightarrow> LOG4_op env \<sigma>

    | SystemOp Create        \<Rightarrow> CREATE_op env \<sigma>
    | SystemOp Create2       \<Rightarrow> CREATE2_op env \<sigma>
    | SystemOp EVM_Mnemonic.Call          \<Rightarrow> CALL_op env \<sigma>
    | SystemOp Callcode      \<Rightarrow> CALLCODE_op env \<sigma>
    | SystemOp Return        \<Rightarrow> RETURN_op env \<sigma>
    | SystemOp Delegatecall  \<Rightarrow> DELEGATECALL_op env \<sigma>
    | SystemOp Staticcall    \<Rightarrow> STATICCALL_op env \<sigma>
    | SystemOp Revert        \<Rightarrow> REVERT_op env \<sigma>
    | SystemOp Invalid       \<Rightarrow> INVALID_op env \<sigma>
    | SystemOp Selfdestruct  \<Rightarrow> SELFDESTRUCT_op env \<sigma>

    | ControlFlow Jump       \<Rightarrow> JUMP_op env \<sigma>
    | ControlFlow Jumpi      \<Rightarrow> JUMPI_op env \<sigma>
    | ControlFlow Jumpdest   \<Rightarrow> JUMPDEST_op env \<sigma>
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

fun step :: "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_result" where
"step env \<sigma> =
  (let current_code = get_current_code env \<sigma>;
       pc = Pc \<sigma>
   in
   if pc \<ge> IArray.length current_code then
     Done \<sigma> FHalted
   else
     (case get_current_instruction env \<sigma> of
        None \<Rightarrow>
          invalid_result \<sigma>
      | Some instr \<Rightarrow>
          (let opcode_byte = current_code !! pc;
               instr_byte_size = instruction_byte_size opcode_byte;
               result = execute_mnemonic instr env \<sigma>
           in
           (case result of
              Continue \<sigma>' \<Rightarrow>
                (if opcode_modifies_pc instr then
                   Continue \<sigma>'
                 else
                   Continue (\<sigma>'\<lparr>Pc := Pc \<sigma> + instr_byte_size\<rparr>))
            | r \<Rightarrow> r))))" (*r catches others: call, create, callexit *)



definition restore_caller_state ::
  "exec_state \<Rightarrow> call_frame \<Rightarrow> exec_state \<Rightarrow> final_state \<Rightarrow> exec_state"
where
"restore_caller_state caller_state frame callee_state fin =
  (let
    ret_data = (case fin of
                  FReturns _ rd \<Rightarrow> rd
                | FReverts _ rd \<Rightarrow> rd
                | _ \<Rightarrow> Return_data callee_state);
    should_refund_gas = (case fin of
                           FInvalid \<Rightarrow> False
                         | _ \<Rightarrow> True);
	should_keep_state = (case fin of
						   FReturns _ _ \<Rightarrow> True
						 | FHalted \<Rightarrow> True
						 | _ \<Rightarrow> False);
    stack_value = (if should_keep_state then 1 else 0);
    ret_offset = Return_offset frame;
    ret_size = Return_size frame;
    actual_ret_size = min ret_size (length ret_data);
    old_mem = Memory caller_state;
    old_mem_size = Memory_size caller_state;
    updated_mem = memory_write ret_offset (take actual_ret_size ret_data) old_mem;
    new_mem_size = max old_mem_size (ret_offset + ret_size);
    saved_pc = Pc (Saved_state frame);
    saved_gas = Gas (Saved_state frame)
  in
  (case Call_type frame of
    CreateOp new_addr \<Rightarrow>
      (let
        existing_account = get_account callee_state new_addr;
        return_data_bytes = ret_data;
        code_size = length return_data_bytes;
        deposit_cost = 200 * code_size;
        callee_gas = Gas callee_state;
        is_london_or_later = LONDON \<le> Schedule (Saved_env frame);
        starts_with_ef = (return_data_bytes \<noteq> [] \<and> hd return_data_bytes = 0xEF);
        rejected_by_eip3541 = is_london_or_later \<and> starts_with_ef;
        can_afford_deposit = should_keep_state \<and> (callee_gas \<ge> deposit_cost) \<and> \<not>rejected_by_eip3541;
        gas_after_deposit = if can_afford_deposit then callee_gas - deposit_cost else callee_gas;
        updated_account =
          if can_afford_deposit then
            existing_account\<lparr> Code := Some (IArray return_data_bytes) \<rparr>
          else existing_account;
        callee_state_with_code =
          if can_afford_deposit then set_account callee_state new_addr updated_account
          else callee_state;
        stack_result = (if can_afford_deposit then ucast new_addr else 0);
        gas_to_return = if can_afford_deposit then gas_after_deposit
                        else if should_refund_gas then callee_gas
                        else 0;
        final_accounts =
          if can_afford_deposit then Accounts callee_state_with_code
          else Accounts caller_state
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
        \<rparr>)
  | call_variant \<Rightarrow>
      (let
        drop_amt = (case call_variant of CallOp \<Rightarrow> 7 | CallCodeOp _ \<Rightarrow> 7 | _ \<Rightarrow> 6);
        fallback_accounts = (case call_variant of
                               CallOp \<Rightarrow> Accounts (Saved_state frame)
                             | StaticCallOp \<Rightarrow> Accounts (Saved_state frame)
                             | _ \<Rightarrow> Accounts caller_state)
      in
        caller_state\<lparr>
          Pc := saved_pc + 1,
          Gas := saved_gas + (if should_refund_gas then Gas callee_state else 0),
          Call_depth := Call_depth callee_state - 1,
          Stack := stack_value # drop drop_amt (Stack caller_state),
          Memory := updated_mem,
          Memory_size := new_mem_size,
          Return_data := ret_data,
          Accessed_addresses := Accessed_addresses callee_state,
          Accessed_storage_keys := Accessed_storage_keys callee_state,
          Gas_refund := (if should_keep_state then Gas_refund callee_state else Gas_refund (Saved_state frame)),
          New_accounts := (if should_keep_state then New_accounts callee_state else New_accounts (Saved_state frame)),
          Selfdestruct_set := (if should_keep_state then Selfdestruct_set callee_state else Selfdestruct_set (Saved_state frame)),
          Logs := (if should_keep_state then Logs callee_state else Logs (Saved_state frame)),
          Accounts := (if should_keep_state then Accounts callee_state else fallback_accounts)
        \<rparr>)))"






definition clear_all_transient_storage :: "accounts \<Rightarrow> accounts" where
  "clear_all_transient_storage acc_map \<equiv>
     fold
       (\<lambda>addr acc_map'.
          case fmlookup acc_map' addr of
            None \<Rightarrow> acc_map'
          | Some acc \<Rightarrow>
              fmupd addr
                (acc\<lparr>Transient_storage := fmempty\<rparr>)
                acc_map')
       (sorted_list_of_fset (fmdom acc_map))
       acc_map"

definition cleanup_selfdestructed :: "exec_state \<Rightarrow> exec_state" where
  "cleanup_selfdestructed \<sigma> \<equiv>
     let removed_accounts =
           fold (\<lambda>addr acc_map. fmupd addr empty_account acc_map)
                (sorted_list_of_fset (ffilter (\<lambda>addr. addr |\<notin>| New_accounts \<sigma>) (Selfdestruct_set \<sigma>)))
                (Accounts \<sigma>)
     in \<sigma> \<lparr> Accounts := removed_accounts,
           Selfdestruct_set := {||} \<rparr>"

definition apply_gas_refund :: "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state" where
  "apply_gas_refund env \<sigma> \<equiv>
    let
      gas_consumed = Initial_gas env - Gas \<sigma>;
      max_refund = gas_consumed div 5;
      actual_refund = min (Gas_refund \<sigma>) max_refund
    in
      \<sigma>\<lparr>Gas := Gas \<sigma> + actual_refund, Gas_refund := 0\<rparr>"

fun top_level_cleanup :: "evm_env \<Rightarrow> evm_state \<Rightarrow> final_state \<Rightarrow> (evm_state \<times> final_state)" where
  "top_level_cleanup env \<sigma> fin =
     (let
        cleaned_exec =
          cleanup_selfdestructed
            (\<sigma>\<lparr>Accounts := clear_all_transient_storage (Accounts \<sigma>)\<rparr>);
        is_error = (case fin of FInvalid \<Rightarrow> True | _ \<Rightarrow> False);
        is_revert = (case fin of FReverts _ _ \<Rightarrow> True | _ \<Rightarrow> False);

        \<sigma>_gas_adjusted =
          (if is_error then
             cleaned_exec\<lparr>Gas := 0, Gas_refund := 0\<rparr>
           else
             cleaned_exec);

        ret_fin = (if Tx_creates_contract env \<and> \<not> is_error then
                     let
                       contract_addr = Current_address env;
                       returned_code = (case fin of FReturns _ rd \<Rightarrow> rd | _ \<Rightarrow> []);
                       is_london_or_later = LONDON \<le> Schedule env;
                       starts_with_ef = (returned_code \<noteq> [] \<and> hd returned_code = 0xEF);
                       rejected_by_eip3541 = is_london_or_later \<and> starts_with_ef;

                       code_deposit_cost = 200 * length returned_code;
                       deposit_failed = rejected_by_eip3541 \<or> Gas \<sigma>_gas_adjusted < code_deposit_cost;

                       \<sigma>3 = (if deposit_failed then
                               \<sigma>_gas_adjusted\<lparr>Gas := 0, Gas_refund := 0, Return_data := []\<rparr>
                             else
                               \<sigma>_gas_adjusted\<lparr>Gas := Gas \<sigma>_gas_adjusted - code_deposit_cost\<rparr>);

                       account = get_account \<sigma>3 contract_addr;
                       final_account = (if deposit_failed then account\<lparr> Code := None \<rparr> else account\<lparr> Code := Some (IArray returned_code) \<rparr>);
                       \<sigma>4 = set_account \<sigma>3 contract_addr final_account
                     in
                       if deposit_failed then (\<sigma>4, FInvalid) else (\<sigma>4, FHalted)
                   else
                     if is_error then
                       (\<sigma>_gas_adjusted, FInvalid)
                     else if is_revert then
                       (case fin of FReverts g rd \<Rightarrow> (\<sigma>_gas_adjusted, FReverts g rd) | _ \<Rightarrow> (\<sigma>_gas_adjusted, FReverts 0 []))
                     else
                       (case fin of FReturns g rd \<Rightarrow> (\<sigma>_gas_adjusted, FReturns g rd) | _ \<Rightarrow> (\<sigma>_gas_adjusted, FHalted)))
      in
        ret_fin)"

fun exec_loop_stepwise :: "nat \<Rightarrow> evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> (evm_state \<times> final_state)" where
  "exec_loop_stepwise 0 _ \<sigma> _ = (\<sigma>, FHalted)" |
  "exec_loop_stepwise (Suc n) env \<sigma> call_stack = (
     let
       handle_call_exit = (\<lambda>exit_state fin.
         case call_stack of
           [] \<Rightarrow>
             let
               cleared_exec =
                 exit_state\<lparr>Accounts := clear_all_transient_storage (Accounts exit_state)\<rparr>;
               refunded_exec = apply_gas_refund env (cleanup_selfdestructed cleared_exec)
             in
               top_level_cleanup env refunded_exec fin
         | frame # rest_stack \<Rightarrow>
             let
               restored_state =
                 restore_caller_state (Saved_state frame) frame exit_state fin
             in
               exec_loop_stepwise n (Saved_env frame) restored_state rest_stack
       )
     in
       case step env \<sigma> of
         Continue \<sigma>' \<Rightarrow>
           exec_loop_stepwise n env \<sigma>' call_stack
       | Call new_env new_state frame \<Rightarrow>
           exec_loop_stepwise n new_env new_state (frame # call_stack)
       | Done exit_state fin \<Rightarrow>
           handle_call_exit exit_state fin
     )"

fun exec_loop_old :: "nat \<Rightarrow> evm_env \<Rightarrow> evm_state \<Rightarrow> (evm_state \<times> final_state)" where
  "exec_loop_old n env \<sigma> = exec_loop_stepwise n env \<sigma> []"


(* real exec loop function is in Execution_Proof.thy (after the proof) *)

end
