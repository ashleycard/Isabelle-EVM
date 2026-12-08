theory EVM_CFG_AbstractStack
  imports EVM_CFG_Blocks
begin

definition instruction_stack_delta :: "8 word \<Rightarrow> nat \<times> nat" where
  "instruction_stack_delta b \<equiv>
     if b \<in> {0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x10,0x11,0x12,0x13,0x14,0x16,0x17,0x18,0x1a,0x1b,0x1c,0x1d,0x20} then (2,1)
     else if b \<in> {0x08,0x09} then (3,1)
     else if b \<in> {0x15,0x19,0x31,0x35,0x41,0x43,0x44,0x45,0x46,0x51,0x54} then (1,1)
     else if b \<in> {0x30,0x32,0x33,0x34,0x36,0x38,0x3a,0x3d,0x47,0x48,0x58,0x59,0x5a} then (0,1)
     else if b = 0x52 \<or> b = 0x53 \<or> b = 0x55 then (2,0)
     else if b \<in> {0x37,0x39,0x3c,0x3e} then (3,0)
     else if b = 0xa0 then (2,0)
     else if b = 0xa1 then (3,0)
     else if b = 0xa2 then (4,0)
     else if b = 0xa3 then (5,0)
     else if b = 0xa4 then (6,0)
     else if b = 0x00 \<or> b = 0xfd \<or> b = 0xfe \<or> b = 0xff \<or> b = 0xf3 then (0,0)
     else if b = 0xf1 \<or> b = 0xf2 then (7,1)
     else if b = 0xf4 \<or> b = 0xfa then (6,1)
     else if b = 0xf0 then (3,1)
     else if b = 0xf5 then (4,1)
     else (0,1)  \<comment> \<open> default \<close>
"


datatype abstract_word = Known nat | Unknown

type_synonym abstract_stack = "abstract_word list"

(*
  abstract_step takes an opcode at a given PC and the current abstract stack,
  and returns every (next_pc, next_stack) pair that execution could reach.
  instructions have 1 successor other than
  jump has 1 if target known, zero if not
  jumpi has two if known for taken and not taken, one if unknown, not taken.

  dynamic jump targets are ignored, dropped.

  Values on the abstract stack are either Known,
  or Unknown when the value depends on runtime data eg sload value.
*)
fun abstract_step :: "code \<Rightarrow> nat \<Rightarrow> abstract_stack \<Rightarrow> (nat \<times> abstract_stack) set" where
  "abstract_step code pc stk =
     (if pc \<ge> IArray.length code then {}
      else
        let b = IArray.sub code pc in
        let size = instruction_byte_size b in
        let next_pc = pc + size in

        if 0x60 \<le> b \<and> b \<le> 0x7f then
          \<comment> \<open> PUSH1..PUSH32:  the exact value being pushed, so track it as Known \<close>
          (case extract_push_bytes (IArray.list_of code) (pc+1) (unat (b - 0x5f)) of
             Some bytes \<Rightarrow> {(next_pc, Known (unat (word_rcat bytes :: 256 word)) # stk)}
           | None \<Rightarrow> {})

        else if b = 0x5f then
          \<comment> \<open> PUSH0 \<close>
          {(next_pc, Known 0 # stk)}

        else if b = 0x56 then
          \<comment> \<open> JUMP: pop the target and jump to it.
              If the target is Unknown, can't resolve,
              so return no successors \<close>
          (case stk of
             Known t # rest \<Rightarrow> {(t, rest)}
           | _ \<Rightarrow> {})

        else if b = 0x57 then
          \<comment> \<open> JUMPI: pops a target and a condition.
              If the target is Known return both possible outcomes:
                - jump taken: go to target
                - jump not taken: continue to next_pc
              If the target is Unknown only return the not-taken branch. \<close>
          (case stk of
             Known t # _ # rest \<Rightarrow> {(t, rest), (next_pc, rest)}
           | _ # _ # rest \<Rightarrow> {(next_pc, rest)}
           | _ \<Rightarrow> {})

        else if b = 0x50 then
          \<comment> \<open> POP: discard the top of the stack \<close>
          (case stk of _ # rest \<Rightarrow> {(next_pc, rest)} | [] \<Rightarrow> {})

        else if 0x80 \<le> b \<and> b \<le> 0x8f then
          \<comment> \<open> DUPn: copy the nth element to the top of the stack,
              preserving whether that element was Known or Unknown. \<close>
          let n = unat (b - 0x7f) in
          if length stk \<ge> n then {(next_pc, (stk ! (n-1)) # stk)} else {}

        else if 0x90 \<le> b \<and> b \<le> 0x9f then
          \<comment> \<open> SWAPn: exchange the top element with the nth element below it.
              Known/Unknown is preserved for both elements. \<close>
          let n = unat (b - 0x8f) in
          if length stk > n then
            {(next_pc, (stk ! n) # (take (n-1) (tl stk)) @ [hd stk] @ drop n (tl stk))}
          else {}

        else if b = 0x5b then
          \<comment> \<open> JUMPDEST: does nothing to the stack \<close>
          {(next_pc, stk)}

        else if b = 0x00 \<or> b = 0xf3 \<or> b = 0xfd \<or> b = 0xfe \<or> b = 0xff then
          \<comment> \<open> STOP/RETURN/REVERT/INVALID/SELFDESTRUCT halts. \<close>
          {}

        else
          \<comment> \<open> Everything else: use the known pop/push counts from instruction_stack_delta.
              drop the popped values and push Unknown for each result,
              Returns nothing on stack underflow.

              some things are possible to add here, like add
              but most code works by having a PUSH then a JUMP so not necessary for now
\<close>
          (case instruction_stack_delta b of
             (popn, pushn) \<Rightarrow>
               if length stk \<ge> popn then
                 {(next_pc, replicate pushn Unknown @ drop popn stk)}
               else {}))"


(*
  Runs abstract execution over a basic block until its end or a terminator.
  Returns all possible successor (pc, stack) states.
*)
function abstract_run_segment :: "code \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> abstract_stack \<Rightarrow> (nat \<times> abstract_stack) set" where
  "abstract_run_segment code pc seg_end stk =
     (if pc > seg_end then {(pc, stk)}
      else
        let b = (if pc < IArray.length code then IArray.sub code pc else 0) in
        if pc = seg_end \<or> b = 0x56 \<or> b = 0x57 \<or> is_terminator_byte b then
          \<comment> \<open> final instruction: run it and return whatever successors it produces \<close>
          abstract_step code pc stk
        else
          \<Union> ((\<lambda>(pc', stk'). abstract_run_segment code pc' seg_end stk')
                 ` abstract_step code pc stk))"
  by pat_completeness auto
termination
  apply (relation "measure (\<lambda>(code, pc, seg_end, stk). seg_end - pc)")
   apply (auto simp add: Let_def split: if_splits)
  apply(auto simp add: split: list.splits)
  done
fun find_block_at :: "basic_block list \<Rightarrow> nat \<Rightarrow> basic_block option" where
  "find_block_at blocks pc = List.find (\<lambda>b. start_pc b = pc) blocks"

fun trace_function_stack :: "code \<Rightarrow> basic_block list \<Rightarrow> nat \<Rightarrow> abstract_stack \<Rightarrow> nat \<Rightarrow>
                              (nat \<times> abstract_stack) list set" where
  "trace_function_stack code blocks pc stk 0 = {[(pc, stk)]}"
| "trace_function_stack code blocks pc stk (Suc fuel) =
     (case find_block_at blocks pc of
        None \<Rightarrow> {[(pc, stk)]}
      | Some b \<Rightarrow>
          (\<lambda>path. (pc, stk) # path) `
            (let nexts = abstract_run_segment code (start_pc b) (end_pc b) stk in
             if nexts = {} then {[]}
             else \<Union> ((\<lambda>(pc', stk').
                     case block_type b of
                       KindTerminal \<Rightarrow> {[]}
                     | _ \<Rightarrow> trace_function_stack code blocks pc' stk' fuel) ` nexts)))"


value "generate_blocks (IArray explicit_runtime_code)"

definition reachable_blocks ::
    "basic_block list set \<Rightarrow> basic_block set" where
  "reachable_blocks traces \<equiv> \<Union> (set ` traces)"

function decode_block_bytes ::
  "code \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> 8 word) list"
where
  "decode_block_bytes code pc stop =
     (if pc > stop then []
      else
        let op = IArray.sub code pc;
            size = instruction_byte_size op
        in (pc, op) # decode_block_bytes code (pc + size) stop)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(code, pc, stop). stop + 1 - pc)") auto
value "map (\<lambda>pc. (pc, IArray.sub (IArray explicit_runtime_code) pc))
        [40,41,42,43,44,45,46,47,48,49,50]"




function trace_blocks_stack ::
  "code \<Rightarrow> basic_block list \<Rightarrow> nat \<Rightarrow> abstract_stack \<Rightarrow> nat \<Rightarrow> basic_block list set"
where
  "trace_blocks_stack code blocks pc stk 0 = {[]}"
| "trace_blocks_stack code blocks pc stk (Suc fuel) =
     (case find_block_at blocks pc of
        None \<Rightarrow> {[]}
      | Some b \<Rightarrow>
          (\<lambda>path. b # path) `
          (case block_type b of
             KindTerminal \<Rightarrow> {[]}
           | _ \<Rightarrow>
               let nexts = abstract_run_segment code (start_pc b) (end_pc b) stk in
               if nexts = {} then {[]}
               else \<Union> ((\<lambda>(pc', stk'). trace_blocks_stack code blocks pc' stk' fuel)
                          ` nexts)))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(code, blocks, pc, stk, fuel). fuel)") auto
definition cfg_traces ::
    "code \<Rightarrow> basic_block list \<Rightarrow> nat \<Rightarrow> basic_block list set" where
  "cfg_traces code blocks fuel \<equiv> trace_blocks_stack code blocks 0 [] fuel"

definition trace_summary ::
    "basic_block list set \<Rightarrow> nat list set" where
  "trace_summary traces \<equiv> (map start_pc) ` traces"




fun word_matches :: "abstract_word \<Rightarrow> evm_word \<Rightarrow> bool" where
  "word_matches (Known n) w = (unat w = n)"
| "word_matches Unknown   w = True"

definition stack_matches :: "abstract_stack \<Rightarrow> evm_word list \<Rightarrow> bool" where
  "stack_matches astk cstk \<equiv> list_all2 word_matches astk cstk"

lemma stack_matches_Cons [simp]:
  "stack_matches (aw # arest) cstk \<longleftrightarrow>
     (\<exists>w rest. cstk = w # rest \<and> word_matches aw w \<and> stack_matches arest rest)"
  by (cases cstk) (auto simp add: stack_matches_def)




definition bank_code_bytes :: "8 word list" where
  bank_code_bytes_simp [simp]: "bank_code_bytes = [
      96, 128, 96, 64, 82, 96, 4, 54, 16, 97, 0, 40, 87, 95, 53,
      96, 224, 28, 128, 99, 60, 207, 214, 11, 20, 97, 0, 44, 87,
      128, 99, 208, 227, 13, 176, 20, 97, 0, 66, 87, 91, 95, 128,
      253, 91, 52, 128, 21, 97, 0, 55, 87, 95, 128, 253, 91, 80,
      97, 0, 64, 97, 0, 76, 86, 91, 0, 91, 97, 0, 74, 97, 1, 20,
      86, 91, 0, 91, 95, 128, 95, 51, 115, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 22, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 129, 82, 96, 32, 1, 144, 129, 82, 96, 32, 1, 95, 32,
      84, 144, 80, 95, 128, 95, 51, 115, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 22, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 129, 82, 96, 32, 1, 144, 129, 82, 96, 32, 1, 95, 32,
      129, 144, 85, 80, 51, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 97, 8, 252, 130, 144, 129, 21, 2, 144, 96, 64, 81,
      95, 96, 64, 81, 128, 131, 3, 129, 133, 136, 136, 241, 147,
      80, 80, 80, 80, 21, 128, 21, 97, 1, 16, 87, 61, 95, 128, 62,
      61, 95, 253, 91, 80, 80, 86, 91, 52, 95, 128, 51, 115, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 22, 115, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 22, 129, 82, 96, 32, 1, 144, 129,
      82, 96, 32, 1, 95, 32, 84, 97, 1, 92, 145, 144, 97, 1, 212,
      86, 91, 95, 128, 51, 115, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 22, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 22,
      129, 82, 96, 32, 1, 144, 129, 82, 96, 32, 1, 95, 32, 129,
      144, 85, 80, 86, 91, 95, 129, 144, 80, 145, 144, 80, 86, 91,
      127, 78, 72, 123, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 82, 96, 17,
      96, 4, 82, 96, 36, 95, 253, 91, 95, 97, 1, 222, 130, 97, 1,
      158, 86, 91, 145, 80, 97, 1, 233, 131, 97, 1, 158, 86, 91,
      146, 80, 130, 130, 1, 144, 80, 128, 130, 17, 21, 97, 2, 1,
      87, 97, 2, 0, 97, 1, 167, 86, 91, 91, 146, 145, 80, 80, 86,
      254, 162, 100, 105, 112, 102, 115, 88, 34, 18, 32, 245, 34,
      102, 223, 106, 177, 147, 136, 238, 123, 229, 203, 244, 224,
      201, 134, 155, 26, 169, 184, 126, 72, 203, 248, 119, 212, 21,
      30, 211, 111, 15, 218, 100, 115, 111, 108, 99, 67, 0, 8, 25,
      0, 51]"

value "generate_blocks (IArray bank_code_bytes)"
value "cfg_traces (IArray bank_code_bytes) (generate_blocks (IArray bank_code_bytes)) 50"

definition bank_constructor :: "8 word list" where
  \<open>bank_constructor = hex_chars_to_bytes ''6080604052348015600e575f80fd5b5061023d8061001c5f395ff3fe608060405260043610610028575f3560e01c80633ccfd60b1461002c578063d0e30db014610042575b5f80fd5b348015610037575f80fd5b5061004061004c565b005b61004a610114565b005b5f805f3373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f205490505f805f3373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f20819055503373ffffffffffffffffffffffffffffffffffffffff166108fc8290811502906040515f60405180830381858888f19350505050158015610110573d5f803e3d5ffd5b5050565b345f803373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f205461015c91906101d4565b5f803373ffffffffffffffffffffffffffffffffffffffff1673ffffffffffffffffffffffffffffffffffffffff1681526020019081526020015f2081905550565b5f819050919050565b7f4e487b71000000000000000000000000000000000000000000000000000000005f52601160045260245ffd5b5f6101de8261019e565b91506101e98361019e565b9250828201905080821115610201576102006101a7565b5b9291505056fea2646970667358221220f52266df6ab19388ee7be5cbf4e0c9869b1aa9b87e48cbf877d4151ed36f0fda64736f6c63430008190033''\<close>

value "cfg_traces (IArray bank_constructor) (generate_blocks (IArray bank_constructor)) 50"
value "bank_constructor"
definition bank_constructor_bytes :: "8 word list" where
  "bank_constructor_bytes = [96, 128, 96, 64, 82, 52, 128, 21, 96, 14, 87, 95, 128, 253, 91, 80, 97, 2, 61, 128,
  97, 0, 28, 95, 57, 95, 243, 254, 96, 128, 96, 64, 82, 96, 4, 54, 16, 97, 0, 40, 87,
  95, 53, 96, 224, 28, 128, 99, 60, 207, 214, 11, 20, 97, 0, 44, 87, 128, 99, 208, 227,
  13, 176, 20, 97, 0, 66, 87, 91, 95, 128, 253, 91, 52, 128, 21, 97, 0, 55, 87, 95,
  128, 253, 91, 80, 97, 0, 64, 97, 0, 76, 86, 91, 0, 91, 97, 0, 74, 97, 1, 20, 86, 91,
  0, 91, 95, 128, 95, 51, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 22, 115, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 22, 129, 82,
  96, 32, 1, 144, 129, 82, 96, 32, 1, 95, 32, 84, 144, 80, 95, 128, 95, 51, 115, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 22, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 22, 129, 82, 96, 32, 1, 144, 129, 82, 96, 32, 1,
  95, 32, 129, 144, 85, 80, 51, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 22, 97, 8, 252, 130, 144, 129, 21,
  2, 144, 96, 64, 81, 95, 96, 64, 81, 128, 131, 3, 129, 133, 136, 136, 241, 147, 80,
  80, 80, 80, 21, 128, 21, 97, 1, 16, 87, 61, 95, 128, 62, 61, 95, 253, 91, 80, 80, 86,
  91, 52, 95, 128, 51, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 22, 115, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 22, 129, 82, 96, 32,
  1, 144, 129, 82, 96, 32, 1, 95, 32, 84, 97, 1, 92, 145, 144, 97, 1, 212, 86, 91, 95,
  128, 51, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 22, 115, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 22, 129, 82, 96, 32, 1, 144,
  129, 82, 96, 32, 1, 95, 32, 129, 144, 85, 80, 86, 91, 95, 129, 144, 80, 145, 144, 80,
  86, 91, 127, 78, 72, 123, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 82, 96, 17, 96, 4, 82, 96, 36, 95, 253, 91, 95, 97,
  1, 222, 130, 97, 1, 158, 86, 91, 145, 80, 97, 1, 233, 131, 97, 1, 158, 86, 91, 146,
  80, 130, 130, 1, 144, 80, 128, 130, 17, 21, 97, 2, 1, 87, 97, 2, 0, 97, 1, 167, 86,
  91, 91, 146, 145, 80, 80, 86, 254, 162, 100, 105, 112, 102, 115, 88, 34, 18, 32, 245,
  34, 102, 223, 106, 177, 147, 136, 238, 123, 229, 203, 244, 224, 201, 134, 155, 26,
  169, 184, 126, 72, 203, 248, 119, 212, 21, 30, 211, 111, 15, 218, 100, 115, 111, 108,
  99, 67, 0, 8, 25, 0, 51]"
end
