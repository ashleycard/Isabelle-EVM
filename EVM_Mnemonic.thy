theory EVM_Mnemonic
  imports Main "HOL-Library.Word" Word_Lib.Rsplit  "HOL-Library.Code_Target_Numeral"
"HOL-Library.IArray"

begin
\<comment>\<open>a custom type is created for push1-32\<close>
typedef push_size = "{n::nat. 1 \<le> n \<and> n \<le> 32}"
  morphisms nat_of_push_size Push_size
  by auto 

setup_lifting type_definition_push_size

code_datatype Push_size

lemma [code abstype]: 
"Push_size (nat_of_push_size f) = f" 
  by (rule nat_of_push_size_inverse)

instantiation push_size :: equal
begin

definition equal_push_size :: "push_size \<Rightarrow> push_size \<Rightarrow> bool" where
  "equal_push_size p1 p2 \<equiv> (nat_of_push_size p1 = nat_of_push_size p2)"

instance
  by (standard, simp add: equal_push_size_def nat_of_push_size_inject)

end

definition force_range :: "nat \<Rightarrow> nat" where
  "force_range n = (if n < 1 then 1 else if n > 32 then 32 else n)"
lift_definition mk_push_size :: "nat \<Rightarrow> push_size" is
  "force_range"
  by (auto simp add: force_range_def)

datatype arith_op =
  Stop | Add | Mul | Sub | Div | Sdiv | Mod | Smod | Addmod | Mulmod |
  Exp | Signextend

(* there is no fitting datatype for keccak, so i leave it here in order of its hex code*)
datatype comparison_op =
  Lt | Gt | Slt | Sgt | Eq | Iszero  | Keccak256 

datatype bitwise_op =
  And | Or | Xor | Not | Byte | Shl | Shr | Sar

datatype env_info_op =
  Address | Balance | Origin | Caller | Callvalue | Calldataload |
  Calldatasize | Calldatacopy | Codesize | Codecopy | Gasprice |
  Extcodesize | Extcodecopy | Returndatasize | Returndatacopy |
  Extcodehash

datatype block_op =
  Blockhash | Coinbase | Timestamp | Number | Prevrandao | Gaslimit |
  Chainid | Selfbalance | Basefee | Blobhash | Blobbasefee

datatype stack_op =
  Pop | 
  Mload | Mstore | Mstore8 | Msize | Mcopy |
  Sload | Sstore |
  Pc | Gas | Tload | Tstore

(* create a general push for push1-32 using nat32 typedef*)
datatype push_op = Push0 | Push push_size "256 word" 

datatype dup_op =
  Dup1 | Dup2 | Dup3 | Dup4 | Dup5 | Dup6 | Dup7 | Dup8 |
  Dup9 | Dup10 | Dup11 | Dup12 | Dup13 | Dup14 | Dup15 | Dup16

datatype swap_op =
  Swap1 | Swap2 | Swap3 | Swap4 | Swap5 | Swap6 | Swap7 | Swap8 |
  Swap9 | Swap10 | Swap11 | Swap12 | Swap13 | Swap14 | Swap15 | Swap16

datatype log_op =
  Log0 | Log1 | Log2 | Log3 | Log4

datatype system_op =
  Create | Create2 | Call | Callcode | Return | Delegatecall |
  Staticcall | Revert | Invalid | Selfdestruct

datatype control_op =
  Jump | Jumpi | Jumpdest

(* Main mnemonic type*)
datatype mnemonic =
  Arithmetic arith_op |
  Comparison comparison_op |
  Bitwise bitwise_op |
  EnvInfo env_info_op |
  BlockInfo block_op |
  StackOp stack_op |
  PushOp push_op |
  DupOp dup_op |
  SwapOp swap_op |
  LogOp log_op |
  SystemOp system_op |
  ControlFlow control_op

(* syntax translations so they can be written as just the opcode itself*)
syntax
  "_stop" :: "mnemonic" ("STOP")
  "_add" :: "mnemonic" ("ADD")
  "_mul" :: "mnemonic" ("MUL")
  "_sub" :: "mnemonic" ("SUB")
  "_div" :: "mnemonic" ("DIV")
  "_sdiv" :: "mnemonic" ("SDIV")
  "_mod" :: "mnemonic" ("MOD")
  "_smod" :: "mnemonic" ("SMOD")
  "_addmod" :: "mnemonic" ("ADDMOD")
  "_mulmod" :: "mnemonic" ("MULMOD")
  "_exp" :: "mnemonic" ("EXP")
  "_signextend" :: "mnemonic" ("SIGNEXTEND")

  "_lt"     :: "mnemonic" ("LT")
  "_gt"     :: "mnemonic" ("GT")
  "_slt"    :: "mnemonic" ("SLT")
  "_sgt"    :: "mnemonic" ("SGT")
  "_eq"     :: "mnemonic" ("EQ")
  "_iszero" :: "mnemonic" ("ISZERO")
  "_keccak256" :: "mnemonic" ("KECCAK256")


  "_and"  :: "mnemonic" ("AND")
  "_or"   :: "mnemonic" ("OR")
  "_xor"  :: "mnemonic" ("XOR")
  "_not"  :: "mnemonic" ("NOT")
  "_byte" :: "mnemonic" ("BYTE")
  "_shl"  :: "mnemonic" ("SHL")
  "_shr"  :: "mnemonic" ("SHR")
  "_sar"  :: "mnemonic" ("SAR")

  "_address"        :: "mnemonic" ("ADDRESS")
  "_balance"        :: "mnemonic" ("BALANCE")
  "_origin"         :: "mnemonic" ("ORIGIN")
  "_caller"         :: "mnemonic" ("CALLER")
  "_callvalue"      :: "mnemonic" ("CALLVALUE")
  "_calldataload"   :: "mnemonic" ("CALLDATALOAD")
  "_calldatasize"   :: "mnemonic" ("CALLDATASIZE")
  "_calldatacopy"   :: "mnemonic" ("CALLDATACOPY")
  "_codesize"       :: "mnemonic" ("CODESIZE")
  "_codecopy"       :: "mnemonic" ("CODECOPY")
  "_gasprice"       :: "mnemonic" ("GASPRICE")
  "_extcodesize"    :: "mnemonic" ("EXTCODESIZE")
  "_extcodecopy"    :: "mnemonic" ("EXTCODECOPY")
  "_returndatasize" :: "mnemonic" ("RETURNDATASIZE")
  "_returndatacopy" :: "mnemonic" ("RETURNDATACOPY")
  "_extcodehash"    :: "mnemonic" ("EXTCODEHASH")

  "_blockhash"   :: "mnemonic" ("BLOCKHASH")
  "_coinbase"    :: "mnemonic" ("COINBASE")
  "_timestamp"   :: "mnemonic" ("TIMESTAMP")
  "_number"      :: "mnemonic" ("NUMBER")
  "_prevrandao"  :: "mnemonic" ("PREVRANDAO")
  "_gaslimit"    :: "mnemonic" ("GASLIMIT")
  "_chainid"     :: "mnemonic" ("CHAINID")
  "_selfbalance" :: "mnemonic" ("SELFBALANCE")
  "_basefee"     :: "mnemonic" ("BASEFEE")
  "_blobhash"    :: "mnemonic" ("BLOBHASH")
  "_blobbasefee" :: "mnemonic" ("BLOBBASEFEE")

  "_pop"     :: "mnemonic" ("POP")
  "_mload"   :: "mnemonic" ("MLOAD")
  "_mstore"  :: "mnemonic" ("MSTORE")
  "_mstore8" :: "mnemonic" ("MSTORE8")
  "_msize"   :: "mnemonic" ("MSIZE")
  "_mcopy"   :: "mnemonic" ("MCOPY")
  "_sload"   :: "mnemonic" ("SLOAD")
  "_sstore"  :: "mnemonic" ("SSTORE")
  "_pc"      :: "mnemonic" ("PC")
  "_gas"     :: "mnemonic" ("GAS")
  "_tload"   :: "mnemonic" ("TLOAD")
  "_tstore"  :: "mnemonic" ("TSTORE")
  
  "_push0" :: "mnemonic" ("PUSH0")
  "_push"  :: "push_size \<Rightarrow> 256 word \<Rightarrow> mnemonic" ("PUSH _ _")

  "_dup1"  :: "mnemonic" ("DUP1")
  "_dup2"  :: "mnemonic" ("DUP2")
  "_dup3"  :: "mnemonic" ("DUP3")
  "_dup4"  :: "mnemonic" ("DUP4")
  "_dup5"  :: "mnemonic" ("DUP5")
  "_dup6"  :: "mnemonic" ("DUP6")
  "_dup7"  :: "mnemonic" ("DUP7")
  "_dup8"  :: "mnemonic" ("DUP8")
  "_dup9"  :: "mnemonic" ("DUP9")
  "_dup10" :: "mnemonic" ("DUP10")
  "_dup11" :: "mnemonic" ("DUP11")
  "_dup12" :: "mnemonic" ("DUP12")
  "_dup13" :: "mnemonic" ("DUP13")
  "_dup14" :: "mnemonic" ("DUP14")
  "_dup15" :: "mnemonic" ("DUP15")
  "_dup16" :: "mnemonic" ("DUP16")

  "_swap1"  :: "mnemonic" ("SWAP1")
  "_swap2"  :: "mnemonic" ("SWAP2")
  "_swap3"  :: "mnemonic" ("SWAP3")
  "_swap4"  :: "mnemonic" ("SWAP4")
  "_swap5"  :: "mnemonic" ("SWAP5")
  "_swap6"  :: "mnemonic" ("SWAP6")
  "_swap7"  :: "mnemonic" ("SWAP7")
  "_swap8"  :: "mnemonic" ("SWAP8")
  "_swap9"  :: "mnemonic" ("SWAP9")
  "_swap10" :: "mnemonic" ("SWAP10")
  "_swap11" :: "mnemonic" ("SWAP11")
  "_swap12" :: "mnemonic" ("SWAP12")
  "_swap13" :: "mnemonic" ("SWAP13")
  "_swap14" :: "mnemonic" ("SWAP14")
  "_swap15" :: "mnemonic" ("SWAP15")
  "_swap16" :: "mnemonic" ("SWAP16")

  "_log0" :: "mnemonic" ("LOG0")
  "_log1" :: "mnemonic" ("LOG1")
  "_log2" :: "mnemonic" ("LOG2")
  "_log3" :: "mnemonic" ("LOG3")
  "_log4" :: "mnemonic" ("LOG4")
  
  "_create"       :: "mnemonic" ("CREATE")
  "_create2"      :: "mnemonic" ("CREATE2")
  "_call"         :: "mnemonic" ("CALL")
  "_callcode"     :: "mnemonic" ("CALLCODE")
  "_return"       :: "mnemonic" ("RETURN")
  "_delegatecall" :: "mnemonic" ("DELEGATECALL")
  "_staticcall"   :: "mnemonic" ("STATICCALL")
  "_revert"       :: "mnemonic" ("REVERT")
  "_invalid"      :: "mnemonic" ("INVALID")
  "_selfdestruct" :: "mnemonic" ("SELFDESTRUCT")
  
  "_jump"     :: "mnemonic" ("JUMP")
  "_jumpi"    :: "mnemonic" ("JUMPI")
  "_jumpdest" :: "mnemonic" ("JUMPDEST")


translations
  "STOP"       == "CONST Arithmetic (CONST Stop)"
  "ADD"        == "CONST Arithmetic (CONST Add)"
  "MUL"        == "CONST Arithmetic (CONST Mul)"
  "SUB"        == "CONST Arithmetic (CONST Sub)"
  "DIV"        == "CONST Arithmetic (CONST Div)"
  "SDIV"       == "CONST Arithmetic (CONST Sdiv)"
  "MOD"        == "CONST Arithmetic (CONST Mod)"
  "SMOD"       == "CONST Arithmetic (CONST Smod)"
  "ADDMOD"     == "CONST Arithmetic (CONST Addmod)"
  "MULMOD"     == "CONST Arithmetic (CONST Mulmod)"
  "EXP"        == "CONST Arithmetic (CONST Exp)"
  "SIGNEXTEND" == "CONST Arithmetic (CONST Signextend)"

  "LT"        == "CONST Comparison (CONST Lt)"
  "GT"        == "CONST Comparison (CONST Gt)"
  "SLT"       == "CONST Comparison (CONST Slt)"
  "SGT"       == "CONST Comparison (CONST Sgt)"
  "EQ"        == "CONST Comparison (CONST Eq)"
  "ISZERO"    == "CONST Comparison (CONST Iszero)"
  "KECCAK256" == "CONST Comparison (CONST Keccak256)"


  "AND"   == "CONST Bitwise (CONST And)"
  "OR"    == "CONST Bitwise (CONST Or)"
  "XOR"   == "CONST Bitwise (CONST Xor)"
  "NOT"   == "CONST Bitwise (CONST Not)"
  "BYTE"  == "CONST Bitwise (CONST Byte)"
  "SHL"   == "CONST Bitwise (CONST Shl)"
  "SHR"   == "CONST Bitwise (CONST Shr)"
  "SAR"   == "CONST Bitwise (CONST Sar)"

  "ADDRESS"        == "CONST EnvInfo (CONST Address)"
  "BALANCE"        == "CONST EnvInfo (CONST Balance)"
  "ORIGIN"         == "CONST EnvInfo (CONST Origin)"
  "CALLER"         == "CONST EnvInfo (CONST Caller)"
  "CALLVALUE"      == "CONST EnvInfo (CONST Callvalue)"
  "CALLDATALOAD"   == "CONST EnvInfo (CONST Calldataload)"
  "CALLDATASIZE"   == "CONST EnvInfo (CONST Calldatasize)"
  "CALLDATACOPY"   == "CONST EnvInfo (CONST Calldatacopy)"
  "CODESIZE"       == "CONST EnvInfo (CONST Codesize)"
  "CODECOPY"       == "CONST EnvInfo (CONST Codecopy)"
  "GASPRICE"       == "CONST EnvInfo (CONST Gasprice)"
  "EXTCODESIZE"    == "CONST EnvInfo (CONST Extcodesize)"
  "EXTCODECOPY"    == "CONST EnvInfo (CONST Extcodecopy)"
  "RETURNDATASIZE" == "CONST EnvInfo (CONST Returndatasize)"
  "RETURNDATACOPY" == "CONST EnvInfo (CONST Returndatacopy)"
  "EXTCODEHASH"    == "CONST EnvInfo (CONST Extcodehash)"

  "BLOCKHASH"   == "CONST BlockInfo (CONST Blockhash)"
  "COINBASE"    == "CONST BlockInfo (CONST Coinbase)"
  "TIMESTAMP"   == "CONST BlockInfo (CONST Timestamp)"
  "NUMBER"      == "CONST BlockInfo (CONST Number)"
  "PREVRANDAO"  == "CONST BlockInfo (CONST Prevrandao)"
  "GASLIMIT"    == "CONST BlockInfo (CONST Gaslimit)"
  "CHAINID"     == "CONST BlockInfo (CONST Chainid)"
  "SELFBALANCE" == "CONST BlockInfo (CONST Selfbalance)"
  "BASEFEE"     == "CONST BlockInfo (CONST Basefee)"
  "BLOBHASH"    == "CONST BlockInfo (CONST Blobhash)"
  "BLOBBASEFEE" == "CONST BlockInfo (CONST Blobbasefee)"

  "POP"     == "CONST StackOp (CONST Pop)"
  "MLOAD"   == "CONST StackOp (CONST Mload)"
  "MSTORE"  == "CONST StackOp (CONST Mstore)"
  "MSTORE8" == "CONST StackOp (CONST Mstore8)"
  "MSIZE"   == "CONST StackOp (CONST Msize)"
  "MCOPY"   == "CONST StackOp (CONST Mcopy)"
  "SLOAD"   == "CONST StackOp (CONST Sload)"
  "SSTORE"  == "CONST StackOp (CONST Sstore)"
  "PC"      == "CONST StackOp (CONST Pc)"
  "GAS"     == "CONST StackOp (CONST Gas)"
  "TLOAD"   == "CONST StackOp (CONST Tload)"
  "TSTORE"  == "CONST StackOp (CONST Tstore)"

  "PUSH0"    == "CONST PushOp (CONST Push0)"
  "PUSH n w" == "CONST PushOp (CONST Push n w)"

  "DUP1"  == "CONST DupOp (CONST Dup1)"
  "DUP2"  == "CONST DupOp (CONST Dup2)"
  "DUP3"  == "CONST DupOp (CONST Dup3)"
  "DUP4"  == "CONST DupOp (CONST Dup4)"
  "DUP5"  == "CONST DupOp (CONST Dup5)"
  "DUP6"  == "CONST DupOp (CONST Dup6)"
  "DUP7"  == "CONST DupOp (CONST Dup7)"
  "DUP8"  == "CONST DupOp (CONST Dup8)"
  "DUP9"  == "CONST DupOp (CONST Dup9)"
  "DUP10" == "CONST DupOp (CONST Dup10)"
  "DUP11" == "CONST DupOp (CONST Dup11)"
  "DUP12" == "CONST DupOp (CONST Dup12)"
  "DUP13" == "CONST DupOp (CONST Dup13)"
  "DUP14" == "CONST DupOp (CONST Dup14)"
  "DUP15" == "CONST DupOp (CONST Dup15)"
  "DUP16" == "CONST DupOp (CONST Dup16)"

  "SWAP1"  == "CONST SwapOp (CONST Swap1)"
  "SWAP2"  == "CONST SwapOp (CONST Swap2)"
  "SWAP3"  == "CONST SwapOp (CONST Swap3)"
  "SWAP4"  == "CONST SwapOp (CONST Swap4)"
  "SWAP5"  == "CONST SwapOp (CONST Swap5)"
  "SWAP6"  == "CONST SwapOp (CONST Swap6)"
  "SWAP7"  == "CONST SwapOp (CONST Swap7)"
  "SWAP8"  == "CONST SwapOp (CONST Swap8)"
  "SWAP9"  == "CONST SwapOp (CONST Swap9)"
  "SWAP10" == "CONST SwapOp (CONST Swap10)"
  "SWAP11" == "CONST SwapOp (CONST Swap11)"
  "SWAP12" == "CONST SwapOp (CONST Swap12)"
  "SWAP13" == "CONST SwapOp (CONST Swap13)"
  "SWAP14" == "CONST SwapOp (CONST Swap14)"
  "SWAP15" == "CONST SwapOp (CONST Swap15)"
  "SWAP16" == "CONST SwapOp (CONST Swap16)"

  "LOG0" == "CONST LogOp (CONST Log0)"
  "LOG1" == "CONST LogOp (CONST Log1)"
  "LOG2" == "CONST LogOp (CONST Log2)"
  "LOG3" == "CONST LogOp (CONST Log3)"
  "LOG4" == "CONST LogOp (CONST Log4)"
  
  "CREATE"       == "CONST SystemOp (CONST Create)"
  "CREATE2"      == "CONST SystemOp (CONST Create2)"
  "CALL"         == "CONST SystemOp (CONST Call)"
  "CALLCODE"     == "CONST SystemOp (CONST Callcode)"
  "RETURN"       == "CONST SystemOp (CONST Return)"
  "DELEGATECALL" == "CONST SystemOp (CONST Delegatecall)"
  "STATICCALL"   == "CONST SystemOp (CONST Staticcall)"
  "REVERT"       == "CONST SystemOp (CONST Revert)"
  "INVALID"      == "CONST SystemOp (CONST Invalid)"
  "SELFDESTRUCT" == "CONST SystemOp (CONST Selfdestruct)"
  
  "JUMP"     == "CONST ControlFlow (CONST Jump)"
  "JUMPI"    == "CONST ControlFlow (CONST Jumpi)"
  "JUMPDEST" == "CONST ControlFlow (CONST Jumpdest)"



abbreviation PUSH1  :: "256 word \<Rightarrow> mnemonic" where "PUSH1  v \<equiv> PUSH (mk_push_size 1) v"
abbreviation PUSH2  :: "256 word \<Rightarrow> mnemonic" where "PUSH2  v \<equiv> PUSH (mk_push_size 2) v"
abbreviation PUSH3  :: "256 word \<Rightarrow> mnemonic" where "PUSH3  v \<equiv> PUSH (mk_push_size 3) v"
abbreviation PUSH4  :: "256 word \<Rightarrow> mnemonic" where "PUSH4  v \<equiv> PUSH (mk_push_size 4) v"
abbreviation PUSH5  :: "256 word \<Rightarrow> mnemonic" where "PUSH5  v \<equiv> PUSH (mk_push_size 5) v"
abbreviation PUSH6  :: "256 word \<Rightarrow> mnemonic" where "PUSH6  v \<equiv> PUSH (mk_push_size 6) v"
abbreviation PUSH7  :: "256 word \<Rightarrow> mnemonic" where "PUSH7  v \<equiv> PUSH (mk_push_size 7) v"
abbreviation PUSH8  :: "256 word \<Rightarrow> mnemonic" where "PUSH8  v \<equiv> PUSH (mk_push_size 8) v"
abbreviation PUSH9  :: "256 word \<Rightarrow> mnemonic" where "PUSH9  v \<equiv> PUSH (mk_push_size 9) v"
abbreviation PUSH10 :: "256 word \<Rightarrow> mnemonic" where "PUSH10 v \<equiv> PUSH (mk_push_size 10) v"
abbreviation PUSH11 :: "256 word \<Rightarrow> mnemonic" where "PUSH11 v \<equiv> PUSH (mk_push_size 11) v"
abbreviation PUSH12 :: "256 word \<Rightarrow> mnemonic" where "PUSH12 v \<equiv> PUSH (mk_push_size 12) v"
abbreviation PUSH13 :: "256 word \<Rightarrow> mnemonic" where "PUSH13 v \<equiv> PUSH (mk_push_size 13) v"
abbreviation PUSH14 :: "256 word \<Rightarrow> mnemonic" where "PUSH14 v \<equiv> PUSH (mk_push_size 14) v"
abbreviation PUSH15 :: "256 word \<Rightarrow> mnemonic" where "PUSH15 v \<equiv> PUSH (mk_push_size 15) v"
abbreviation PUSH16 :: "256 word \<Rightarrow> mnemonic" where "PUSH16 v \<equiv> PUSH (mk_push_size 16) v"
abbreviation PUSH17 :: "256 word \<Rightarrow> mnemonic" where "PUSH17 v \<equiv> PUSH (mk_push_size 17) v"
abbreviation PUSH18 :: "256 word \<Rightarrow> mnemonic" where "PUSH18 v \<equiv> PUSH (mk_push_size 18) v"
abbreviation PUSH19 :: "256 word \<Rightarrow> mnemonic" where "PUSH19 v \<equiv> PUSH (mk_push_size 19) v"
abbreviation PUSH20 :: "256 word \<Rightarrow> mnemonic" where "PUSH20 v \<equiv> PUSH (mk_push_size 20) v"
abbreviation PUSH21 :: "256 word \<Rightarrow> mnemonic" where "PUSH21 v \<equiv> PUSH (mk_push_size 21) v"
abbreviation PUSH22 :: "256 word \<Rightarrow> mnemonic" where "PUSH22 v \<equiv> PUSH (mk_push_size 22) v"
abbreviation PUSH23 :: "256 word \<Rightarrow> mnemonic" where "PUSH23 v \<equiv> PUSH (mk_push_size 23) v"
abbreviation PUSH24 :: "256 word \<Rightarrow> mnemonic" where "PUSH24 v \<equiv> PUSH (mk_push_size 24) v"
abbreviation PUSH25 :: "256 word \<Rightarrow> mnemonic" where "PUSH25 v \<equiv> PUSH (mk_push_size 25) v"
abbreviation PUSH26 :: "256 word \<Rightarrow> mnemonic" where "PUSH26 v \<equiv> PUSH (mk_push_size 26) v"
abbreviation PUSH27 :: "256 word \<Rightarrow> mnemonic" where "PUSH27 v \<equiv> PUSH (mk_push_size 27) v"
abbreviation PUSH28 :: "256 word \<Rightarrow> mnemonic" where "PUSH28 v \<equiv> PUSH (mk_push_size 28) v"
abbreviation PUSH29 :: "256 word \<Rightarrow> mnemonic" where "PUSH29 v \<equiv> PUSH (mk_push_size 29) v"
abbreviation PUSH30 :: "256 word \<Rightarrow> mnemonic" where "PUSH30 v \<equiv> PUSH (mk_push_size 30) v"
abbreviation PUSH31 :: "256 word \<Rightarrow> mnemonic" where "PUSH31 v \<equiv> PUSH (mk_push_size 31) v"
abbreviation PUSH32 :: "256 word \<Rightarrow> mnemonic" where "PUSH32 v \<equiv> PUSH (mk_push_size 32) v"


(* codecopy opcode requires this
and execution requires a mapping including the fun
 *)
record opcode_entry =
  hex :: "8 word"
  op  :: mnemonic

definition opcode_mapping :: "opcode_entry list" where
  "opcode_mapping = [
    \<lparr>hex = 0x00, op = STOP\<rparr>,
    \<lparr>hex = 0x01, op = ADD\<rparr>,
    \<lparr>hex = 0x02, op = MUL\<rparr>,
    \<lparr>hex = 0x03, op = SUB\<rparr>,
    \<lparr>hex = 0x04, op = DIV\<rparr>,
    \<lparr>hex = 0x05, op = SDIV\<rparr>,
    \<lparr>hex = 0x06, op = MOD\<rparr>,
    \<lparr>hex = 0x07, op = SMOD\<rparr>,
    \<lparr>hex = 0x08, op = ADDMOD\<rparr>,
    \<lparr>hex = 0x09, op = MULMOD\<rparr>,
    \<lparr>hex = 0x0a, op = EXP\<rparr>,
    \<lparr>hex = 0x0b, op = SIGNEXTEND\<rparr>,
    \<lparr>hex = 0x10, op = LT\<rparr>,
    \<lparr>hex = 0x11, op = GT\<rparr>,
    \<lparr>hex = 0x12, op = SLT\<rparr>,
    \<lparr>hex = 0x13, op = SGT\<rparr>,
    \<lparr>hex = 0x14, op = EQ\<rparr>,
    \<lparr>hex = 0x15, op = ISZERO\<rparr>,
    \<lparr>hex = 0x16, op = AND\<rparr>,
    \<lparr>hex = 0x17, op = OR\<rparr>,
    \<lparr>hex = 0x18, op = XOR\<rparr>,
    \<lparr>hex = 0x19, op = NOT\<rparr>,
    \<lparr>hex = 0x1a, op = BYTE\<rparr>,
    \<lparr>hex = 0x1b, op = SHL\<rparr>,
    \<lparr>hex = 0x1c, op = SHR\<rparr>,
    \<lparr>hex = 0x1d, op = SAR\<rparr>,
    \<lparr>hex = 0x20, op = KECCAK256\<rparr>,
    \<lparr>hex = 0x30, op = ADDRESS\<rparr>,
    \<lparr>hex = 0x31, op = BALANCE\<rparr>,
    \<lparr>hex = 0x32, op = ORIGIN\<rparr>,
    \<lparr>hex = 0x33, op = CALLER\<rparr>,
    \<lparr>hex = 0x34, op = CALLVALUE\<rparr>,
    \<lparr>hex = 0x35, op = CALLDATALOAD\<rparr>,
    \<lparr>hex = 0x36, op = CALLDATASIZE\<rparr>,
    \<lparr>hex = 0x37, op = CALLDATACOPY\<rparr>,
    \<lparr>hex = 0x38, op = CODESIZE\<rparr>,
    \<lparr>hex = 0x39, op = CODECOPY\<rparr>,
    \<lparr>hex = 0x3a, op = GASPRICE\<rparr>,
    \<lparr>hex = 0x3b, op = EXTCODESIZE\<rparr>,
    \<lparr>hex = 0x3c, op = EXTCODECOPY\<rparr>,
    \<lparr>hex = 0x3d, op = RETURNDATASIZE\<rparr>,
    \<lparr>hex = 0x3e, op = RETURNDATACOPY\<rparr>,
    \<lparr>hex = 0x3f, op = EXTCODEHASH\<rparr>,
    \<lparr>hex = 0x40, op = BLOCKHASH\<rparr>,
    \<lparr>hex = 0x41, op = COINBASE\<rparr>,
    \<lparr>hex = 0x42, op = TIMESTAMP\<rparr>,
    \<lparr>hex = 0x43, op = NUMBER\<rparr>,
    \<lparr>hex = 0x44, op = PREVRANDAO\<rparr>,
    \<lparr>hex = 0x45, op = GASLIMIT\<rparr>,
    \<lparr>hex = 0x46, op = CHAINID\<rparr>,
    \<lparr>hex = 0x47, op = SELFBALANCE\<rparr>,
    \<lparr>hex = 0x48, op = BASEFEE\<rparr>,
    \<lparr>hex = 0x49, op = BLOBHASH\<rparr>,
    \<lparr>hex = 0x4a, op = BLOBBASEFEE\<rparr>,
    \<lparr>hex = 0x50, op = POP\<rparr>,
    \<lparr>hex = 0x51, op = MLOAD\<rparr>,
    \<lparr>hex = 0x52, op = MSTORE\<rparr>,
    \<lparr>hex = 0x53, op = MSTORE8\<rparr>,
    \<lparr>hex = 0x54, op = SLOAD\<rparr>,
    \<lparr>hex = 0x55, op = SSTORE\<rparr>,
    \<lparr>hex = 0x56, op = JUMP\<rparr>,
    \<lparr>hex = 0x57, op = JUMPI\<rparr>,
    \<lparr>hex = 0x58, op = PC\<rparr>,
    \<lparr>hex = 0x59, op = MSIZE\<rparr>,
    \<lparr>hex = 0x5a, op = GAS\<rparr>,
    \<lparr>hex = 0x5b, op = JUMPDEST\<rparr>,
    \<lparr>hex = 0x5c, op = TLOAD\<rparr>,
    \<lparr>hex = 0x5d, op = TSTORE\<rparr>,
    \<lparr>hex = 0x5e, op = MCOPY\<rparr>,
    \<lparr>hex = 0x5f, op = PUSH0\<rparr>,
     \<comment>\<open>0x60-0x7f push1-32\<close>
    \<lparr>hex = 0x80, op = DUP1\<rparr>,
    \<lparr>hex = 0x81, op = DUP2\<rparr>,
    \<lparr>hex = 0x82, op = DUP3\<rparr>,
    \<lparr>hex = 0x83, op = DUP4\<rparr>,
    \<lparr>hex = 0x84, op = DUP5\<rparr>,
    \<lparr>hex = 0x85, op = DUP6\<rparr>,
    \<lparr>hex = 0x86, op = DUP7\<rparr>,
    \<lparr>hex = 0x87, op = DUP8\<rparr>,
    \<lparr>hex = 0x88, op = DUP9\<rparr>,
    \<lparr>hex = 0x89, op = DUP10\<rparr>,
    \<lparr>hex = 0x8a, op = DUP11\<rparr>,
    \<lparr>hex = 0x8b, op = DUP12\<rparr>,
    \<lparr>hex = 0x8c, op = DUP13\<rparr>,
    \<lparr>hex = 0x8d, op = DUP14\<rparr>,
    \<lparr>hex = 0x8e, op = DUP15\<rparr>,
    \<lparr>hex = 0x8f, op = DUP16\<rparr>,
    \<lparr>hex = 0x90, op = SWAP1\<rparr>,
    \<lparr>hex = 0x91, op = SWAP2\<rparr>,
    \<lparr>hex = 0x92, op = SWAP3\<rparr>,
    \<lparr>hex = 0x93, op = SWAP4\<rparr>,
    \<lparr>hex = 0x94, op = SWAP5\<rparr>,
    \<lparr>hex = 0x95, op = SWAP6\<rparr>,
    \<lparr>hex = 0x96, op = SWAP7\<rparr>,
    \<lparr>hex = 0x97, op = SWAP8\<rparr>,
    \<lparr>hex = 0x98, op = SWAP9\<rparr>,
    \<lparr>hex = 0x99, op = SWAP10\<rparr>,
    \<lparr>hex = 0x9a, op = SWAP11\<rparr>,
    \<lparr>hex = 0x9b, op = SWAP12\<rparr>,
    \<lparr>hex = 0x9c, op = SWAP13\<rparr>,
    \<lparr>hex = 0x9d, op = SWAP14\<rparr>,
    \<lparr>hex = 0x9e, op = SWAP15\<rparr>,
    \<lparr>hex = 0x9f, op = SWAP16\<rparr>,
    \<lparr>hex = 0xa0, op = LOG0\<rparr>,
    \<lparr>hex = 0xa1, op = LOG1\<rparr>,
    \<lparr>hex = 0xa2, op = LOG2\<rparr>,
    \<lparr>hex = 0xa3, op = LOG3\<rparr>,
    \<lparr>hex = 0xa4, op = LOG4\<rparr>,
    \<lparr>hex = 0xf0, op = CREATE\<rparr>,
    \<lparr>hex = 0xf1, op = CALL\<rparr>,
    \<lparr>hex = 0xf2, op = CALLCODE\<rparr>,
    \<lparr>hex = 0xf3, op = RETURN\<rparr>,
    \<lparr>hex = 0xf4, op = DELEGATECALL\<rparr>,
    \<lparr>hex = 0xf5, op = CREATE2\<rparr>,
    \<lparr>hex = 0xfa, op = STATICCALL\<rparr>,
    \<lparr>hex = 0xfd, op = REVERT\<rparr>,
    \<lparr>hex = 0xfe, op = INVALID\<rparr>,
    \<lparr>hex = 0xff, op = SELFDESTRUCT\<rparr>]"

fun mnemonic_to_opcode_entry :: "mnemonic \<Rightarrow> opcode_entry option" where
  "mnemonic_to_opcode_entry m = List.find (\<lambda>entry. op entry = m) opcode_mapping"

(* for codecopy_op and extcodehash_op *)
fun word_rsplit_n :: "nat \<Rightarrow> 256 word \<Rightarrow> 8 word list" where
  "word_rsplit_n n w = take n (word_rsplit w @ replicate n 0)"
fun mnemonics_to_hex :: "mnemonic list \<Rightarrow> 8 word list" where
  "mnemonics_to_hex [] = []"
| "mnemonics_to_hex ((PUSH sz val) # ms) = (
     let n = nat_of_push_size sz;
         prefix = 0x5f + of_nat n;
         bytes = word_rsplit_n n val
     in prefix # bytes @ mnemonics_to_hex ms
   )"
| "mnemonics_to_hex (m # ms) = (
     case mnemonic_to_opcode_entry m of
       Some entry \<Rightarrow> hex entry # mnemonics_to_hex ms
     | None \<Rightarrow> mnemonics_to_hex ms
   )"



end