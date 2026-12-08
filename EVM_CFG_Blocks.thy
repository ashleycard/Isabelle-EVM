theory EVM_CFG_Blocks
  imports "HOL-Eisbach.Eisbach"
     EVM_Execution Execution_Proof "HOL-Library.Code_Target_Numeral"
    "HOL-Library.Code_Abstract_Char" "HOL-Library.RBT_Mapping" Keccak
begin



datatype block_kind = 
    KindTerminal      \<comment>\<open> STOP, REVERT, INVALID, SELFDESTRUCT \<close>
  | KindJump          \<comment> \<open> unconditional JUMP, one successor (the target) \<close>
  | KindJumpi         \<comment> \<open> conditional JUMPI, two successors (target if true, fallthrough if false) \<close>
  | KindExternalCall  \<comment>\<open> CALL, STATICCALL, DELEGATECALL, CALLCODE \<close>
  | KindFallThrough   \<comment>\<open> Hit a JUMPDEST or the end of the bytes \<close>

record basic_block =
  start_pc   :: nat
  end_pc     :: nat  \<comment>\<open> The PC of the last instruction in the block \<close>
  block_type :: block_kind

definition is_terminator_byte :: "8 word \<Rightarrow> bool" where
  "is_terminator_byte b \<equiv> 
    (b = 0x00 \<or> b = 0x56 \<or> b = 0x57 \<or> b = 0xf3 \<or> b = 0xfd \<or> b = 0xfe \<or> b = 0xff \<or>
     b = 0xf1 \<or> b = 0xf2 \<or> b = 0xf4 \<or> b = 0xfa)"
  \<comment>\<open> 0x00=STOP, 0x56=JUMP, 0x57=JUMPI, 0xf3=RETURN, 0xfd=REVERT, 0xfe=INVALID, 0xff=SELFDESTRUCT \<close>
  \<comment>\<open> 0xf1=CALL, 0xf2=CALLCODE, 0xf4=DELEGATECALL, 0xfa=STATICCALL \<close>

definition byte_to_kind :: "8 word \<Rightarrow> block_kind" where
  "byte_to_kind b \<equiv>
     if b = 0x56 then KindJump
     else if b = 0x57 then KindJumpi
     else if b = 0xf1 \<or> b = 0xf2 \<or> b = 0xf4 \<or> b = 0xfa then KindExternalCall
     else KindTerminal"

function build_cfg_blocks :: "code \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> basic_block list" where
  "build_cfg_blocks code pc block_start = (
     if pc \<ge> IArray.length code then
       (if block_start < pc then [\<lparr> start_pc = block_start, end_pc = pc - 1, block_type = KindFallThrough \<rparr>] else [])
     else
       let b = code !! pc in
       let size = instruction_byte_size b in
       let next_pc = pc + size in
       
       if is_terminator_byte b then
         \<comment>\<open> Case A: Hit a terminator or a CALL. End the block. \<close>
         \<lparr> start_pc = block_start, end_pc = pc, block_type = byte_to_kind b \<rparr> # 
         build_cfg_blocks code next_pc next_pc
         
       else if next_pc < IArray.length code \<and> code !! next_pc = 0x5b then
         \<comment>\<open> Case B: Next instruction is a JUMPDEST. End the block so next one starts on the  JUMPDEST. \<close>
         \<lparr> start_pc = block_start, end_pc = pc, block_type = KindFallThrough \<rparr> #
         build_cfg_blocks code next_pc next_pc
         
       else
         \<comment>\<open> Case C: Continue. \<close>
         build_cfg_blocks code next_pc block_start
  )"
by pat_completeness auto
termination by (relation "measure (\<lambda>(code, pc, block_start). IArray.length code - pc)") auto

(*
  marks valid instruction boundaries reachable from a starting program counter.
  since push data is not an instruction
*)
inductive is_insn_ptr :: "code \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for code where
  "is_insn_ptr code start start"
| "is_insn_ptr code start pc \<Longrightarrow> pc < IArray.length code \<Longrightarrow> 
   is_insn_ptr code start (pc + instruction_byte_size (code !! pc))"

lemma is_insn_ptr_geq:
  assumes "is_insn_ptr code start p"
  shows "p \<ge> start"
  using assms by (induct) auto

lemma is_insn_ptr_trans:
  assumes "is_insn_ptr code b c"
  shows "is_insn_ptr code a b \<Longrightarrow> is_insn_ptr code a c"
using assms proof (induct rule: is_insn_ptr.induct)
  case (1 start)
  then show ?case by simp
next
  case (2 start pc)
  then show ?case
    using is_insn_ptr.intros(2) by auto
qed

lemma is_insn_ptr_step_reach:
  assumes "is_insn_ptr code start p"
  shows "start < p \<Longrightarrow> is_insn_ptr code (start + instruction_byte_size (code !! start)) p"
using assms proof (induct rule: is_insn_ptr.induct)
  case (1 start)
  then show ?case by simp
next
  case (2 start pc)
  then show ?case
    by (metis is_insn_ptr.simps is_insn_ptr_geq nless_le)
qed

lemma is_insn_ptr_totality:
  assumes "is_insn_ptr code start p1"
  shows "\<And>p2. is_insn_ptr code start p2 \<Longrightarrow> is_insn_ptr code p1 p2 \<or> is_insn_ptr code p2 p1"
using assms proof (induct rule: is_insn_ptr.induct)
  case (1 start)
  then show ?case by blast
next
  case (2 start pc)
  then show ?case 
    by (metis dual_order.order_iff_strict is_insn_ptr.intros(2) is_insn_ptr_geq
        is_insn_ptr_step_reach)
qed

lemma is_insn_ptr_unique_path:
  assumes "is_insn_ptr code start p1"
    and "is_insn_ptr code start p2"
    and "p1 < p2"
  shows "p1 + instruction_byte_size (code !! p1) \<le> p2"
  by (meson assms(1,2,3) is_insn_ptr_geq is_insn_ptr_step_reach is_insn_ptr_totality
      linorder_not_less)

lemma is_insn_ptr_linear_limits:
  assumes "is_insn_ptr code start p'"
    and "is_insn_ptr code start pc"
    and "p' < pc + instruction_byte_size (code !! pc)"
  shows "p' \<le> pc"
using assms proof (induct rule: is_insn_ptr.induct)
  case (1 start)
  then show ?case 
    by (simp add: is_insn_ptr_geq)
next
  case (2 start pc)
  then show ?case 
    by (metis add_lessD1 is_insn_ptr_unique_path less_imp_neq
        order_le_imp_less_or_eq)
qed

lemma is_insn_ptr_no_gap:
  assumes "is_insn_ptr code start pc"
    and "is_insn_ptr code start p'"
    and "pc \<le> p'"
    and "p' < pc + instruction_byte_size (code !! pc)"
  shows "p' = pc"
  using assms
  by (meson is_insn_ptr_linear_limits le_antisym)


(* never creates a block on a bad position *)
lemma build_cfg_blocks_start_pc_insn_ptr:
  assumes "is_insn_ptr code s pc"
  assumes "b \<in> set (build_cfg_blocks code pc s)"
  shows "is_insn_ptr code s (start_pc b)"
using assms
proof (induct code pc s arbitrary: b rule: build_cfg_blocks.induct)
  case (1 code pc block_start b)
  note IH_term = 1(1) note IH_jump = 1(2) note IH_seq = 1(3) note prems = 1(4,5)
  show ?case
  proof (cases "pc \<ge> IArray.length code")
    case True 
    then show ?thesis 
      using prems by (auto split: if_splits simp: is_insn_ptr.intros(1))
  next
    case False
    let ?b = "code !! pc"
    let ?next_pc = "pc + instruction_byte_size ?b"
    have step_ptr: "is_insn_ptr code block_start ?next_pc"
      using prems(1) False is_insn_ptr.intros(2) by simp
    
    consider (Term) "is_terminator_byte ?b"
           | (JumpDest) "\<not> is_terminator_byte ?b" "?next_pc < IArray.length code" "code !! ?next_pc = 0x5b"
           | (Seq) "\<not> is_terminator_byte ?b" "\<not> (?next_pc < IArray.length code \<and> code !! ?next_pc = 0x5b)"
      by blast
    then show ?thesis
    proof cases
      case Term
      hence eq: "build_cfg_blocks code pc block_start = 
                   \<lparr> start_pc = block_start, end_pc = pc, block_type = byte_to_kind ?b \<rparr> # 
                   build_cfg_blocks code ?next_pc ?next_pc"
        using False by (simp add: Let_def)
      from prems(2) this consider (head) "b = \<lparr> start_pc = block_start, end_pc = pc, block_type = byte_to_kind ?b \<rparr>"
        | (tail) "b \<in> set (build_cfg_blocks code ?next_pc ?next_pc)" by auto
      then show ?thesis
        by (metis False IH_term Term basic_block.select_convs(1) is_insn_ptr.intros(1)
            is_insn_ptr_trans step_ptr)
    next
      case JumpDest
      hence eq: "build_cfg_blocks code pc block_start = 
                   \<lparr> start_pc = block_start, end_pc = pc, block_type = KindFallThrough \<rparr> # 
                   build_cfg_blocks code ?next_pc ?next_pc"
        using False by (simp add: Let_def)
      from prems(2) this consider (head) "b = \<lparr> start_pc = block_start, end_pc = pc, block_type = KindFallThrough \<rparr>"
        | (tail) "b \<in> set (build_cfg_blocks code ?next_pc ?next_pc)" by auto
      then show ?thesis
        by (metis False IH_jump JumpDest(1,2,3) basic_block.select_convs(1) is_insn_ptr.simps
            is_insn_ptr_trans step_ptr)
    next
      case Seq
      hence eq: "build_cfg_blocks code pc block_start = build_cfg_blocks code ?next_pc block_start"
        using False by (simp add: Let_def)
      then show ?thesis
        using IH_seq False Seq step_ptr 
        by (metis Seq(1) False step_ptr eq prems(2))
    qed
  qed
qed

lemma block_is_insn_ptr:
  assumes "is_insn_ptr code s pc"
    and "b \<in> set (build_cfg_blocks code pc s)"
    and "is_insn_ptr code (start_pc b) p"
  shows "is_insn_ptr code s p"
  using assms build_cfg_blocks_start_pc_insn_ptr is_insn_ptr_trans by blast

(* terminators only at end of non fall through blocks *)
lemma build_cfg_blocks_terminator_invariant:
  assumes "b \<in> set (build_cfg_blocks code pc block_start)"
    and "is_insn_ptr code block_start pc"
    and "block_type b \<noteq> KindFallThrough"
    and "p \<ge> start_pc b"
    and "p < end_pc b"
    and "p < IArray.length code"
    and "is_insn_ptr code (start_pc b) p"
    and "\<forall>p'. is_insn_ptr code block_start p' \<and> p' < pc \<longrightarrow> \<not> is_terminator_byte (code !! p')"
  shows "\<not> is_terminator_byte (code !! p)"
using assms
proof (induct code pc block_start arbitrary: b p rule: build_cfg_blocks.induct)
  case (1 code pc block_start b p)
  note IH_Term = 1(1) note IH_Jump = 1(2) note IH_Seq  = 1(3) note prems   = 1(4-)
  show ?case
  proof (cases "pc \<ge> IArray.length code")
    case True then show ?thesis using prems by auto
  next
    case False
    let ?b_byte = "code !! pc"
    let ?size = "instruction_byte_size ?b_byte"
    let ?next_pc = "pc + ?size"

    consider (HitTerminator) "is_terminator_byte ?b_byte"
         | (HitJumpdest) "\<not> is_terminator_byte ?b_byte" "?next_pc < IArray.length code" "code !! ?next_pc = 0x5b"
         | (Sequential) "\<not> is_terminator_byte ?b_byte" "\<not> (?next_pc < IArray.length code \<and> code !! ?next_pc = 0x5b)"
      by blast
    then show ?thesis
    proof cases
      case HitTerminator
      hence BlockEquiv: "build_cfg_blocks code pc block_start = 
                           \<lparr> start_pc = block_start, end_pc = pc, block_type = byte_to_kind ?b_byte \<rparr> # 
                           build_cfg_blocks code ?next_pc ?next_pc"
        using False by (simp add: Let_def)
      from prems(1) BlockEquiv consider 
        (head) "b = \<lparr> start_pc = block_start, end_pc = pc, block_type = byte_to_kind ?b_byte \<rparr>"
      | (tail) "b \<in> set (build_cfg_blocks code ?next_pc ?next_pc)" by auto
      then show ?thesis
      proof cases
        case head
        then have "p < pc" using prems(5) by simp
        have "is_insn_ptr code block_start p" using prems(7) head by simp
        thus ?thesis using prems(8) `p < pc` by blast
      next
        case tail
        have vacuously_true: "\<forall>p'. is_insn_ptr code ?next_pc p' \<and> p' < ?next_pc \<longrightarrow> \<not> is_terminator_byte (code !! p')"
          using is_insn_ptr_geq by fastforce
        show ?thesis
          using IH_Term False HitTerminator tail is_insn_ptr.intros(1) prems
          by (meson vacuously_true)
      qed
    next
      case HitJumpdest
      hence BlockEquiv: "build_cfg_blocks code pc block_start = 
                           \<lparr> start_pc = block_start, end_pc = pc, block_type = KindFallThrough \<rparr> # 
                           build_cfg_blocks code ?next_pc ?next_pc"
        using False by (simp add: Let_def)
      from prems(1) BlockEquiv consider 
        (head) "b = \<lparr> start_pc = block_start, end_pc = pc, block_type = KindFallThrough \<rparr>"
      | (tail) "b \<in> set (build_cfg_blocks code ?next_pc ?next_pc)" by auto
      then show ?thesis
      proof cases
        case head
        then show ?thesis using prems(3) by simp
      next
        case tail
        have vacuously_true: "\<forall>p'. is_insn_ptr code ?next_pc p' \<and> p' < ?next_pc \<longrightarrow> \<not> is_terminator_byte (code !! p')"
          using is_insn_ptr_geq by fastforce
        show ?thesis
          using IH_Jump False HitJumpdest tail is_insn_ptr.intros(1) prems vacuously_true by presburger
      qed
    next
      case Sequential
      hence BlockEquiv: "build_cfg_blocks code pc block_start = build_cfg_blocks code ?next_pc block_start"
        using False by (simp add: Let_def)
      have b_in: "b \<in> set (build_cfg_blocks code ?next_pc block_start)" using prems(1) BlockEquiv by simp
      have next_ptr: "is_insn_ptr code block_start ?next_pc" 
        using prems(2) False is_insn_ptr.intros(2) by simp
      
      have extend_invariant: "\<forall>p'. is_insn_ptr code block_start p' \<and> p' < ?next_pc \<longrightarrow> \<not> is_terminator_byte (code !! p')"
      proof (intro allI impI, elim conjE)
        fix p' assume p'_ptr: "is_insn_ptr code block_start p'" and p'_lt: "p' < ?next_pc"
        have "p' \<le> pc" using is_insn_ptr_linear_limits[OF p'_ptr prems(2) p'_lt] .
        then show "\<not> is_terminator_byte (code !! p')"
        proof (cases "p' = pc")
          case True thus ?thesis using Sequential(1) by simp
        next
          case False 
          hence "p' < pc" using `p' \<le> pc` by simp
          thus ?thesis using prems(8) p'_ptr by fast
      qed
    qed
    show ?thesis
      using IH_Seq False Sequential b_in next_ptr prems extend_invariant by blast
    qed
  qed
qed

(* A block is KindExternalCall only when its last byte is a call opcode. *)

lemma block_external_call_iff_last_byte:
  assumes "b \<in> set (build_cfg_blocks code pc block_start)"
    and "end_pc b < IArray.length code"
  shows "(block_type b = KindExternalCall) = 
         (block_type b \<noteq> KindFallThrough \<and> 
          (let last = code !! (end_pc b) in 
           last = 0xf1 \<or> last = 0xf2 \<or> last = 0xf4 \<or> last = 0xfa))"
using assms
proof (induct code pc block_start arbitrary: b rule: build_cfg_blocks.induct)
  case (1 code pc block_start b)
  note IH_term = 1(1) note IH_jump = 1(2) note IH_seq = 1(3) note prems = 1(4-)
  show ?case
  proof (cases "pc \<ge> IArray.length code")
    case True
    hence eq: "build_cfg_blocks code pc block_start = 
                 (if block_start < pc then [\<lparr> start_pc = block_start, end_pc = pc - 1, block_type = KindFallThrough \<rparr>] else [])"
      by (simp add: Let_def)
    with prems(1) have "b = \<lparr> start_pc = block_start, end_pc = pc - 1, block_type = KindFallThrough \<rparr>"
      by (auto split: if_splits)
    then show ?thesis by simp
  next
    case False
    let ?b = "code !! pc"
    let ?next_pc = "pc + instruction_byte_size ?b"
    consider (Term) "is_terminator_byte ?b"
           | (JumpDest) "\<not> is_terminator_byte ?b" "?next_pc < IArray.length code" "code !! ?next_pc = 0x5b"
           | (Seq) "\<not> is_terminator_byte ?b" "\<not> (?next_pc < IArray.length code \<and> code !! ?next_pc = 0x5b)"
      by blast
    then show ?thesis
    proof cases
      case Term
      hence eq: "build_cfg_blocks code pc block_start = 
                   \<lparr> start_pc = block_start, end_pc = pc, block_type = byte_to_kind ?b \<rparr> # 
                   build_cfg_blocks code ?next_pc ?next_pc"
        using False by (simp add: Let_def)
      from prems(1) this consider (head) "b = \<lparr> start_pc = block_start, end_pc = pc, block_type = byte_to_kind ?b \<rparr>"
        | (tail) "b \<in> set (build_cfg_blocks code ?next_pc ?next_pc)" by auto
      then show ?thesis
      proof cases
        case head
        show ?thesis 
          unfolding head Let_def byte_to_kind_def
          using Term unfolding is_terminator_byte_def by auto
      next
        case tail
        show ?thesis
          using IH_term False Term tail prems by blast
      qed
    next
      case JumpDest
      hence eq: "build_cfg_blocks code pc block_start = 
                   \<lparr> start_pc = block_start, end_pc = pc, block_type = KindFallThrough \<rparr> # 
                   build_cfg_blocks code ?next_pc ?next_pc"
        using False by (simp add: Let_def)
      from prems(1) this consider (head) "b = \<lparr> start_pc = block_start, end_pc = pc, block_type = KindFallThrough \<rparr>"
        | (tail) "b \<in> set (build_cfg_blocks code ?next_pc ?next_pc)" by auto
      then show ?thesis
      proof cases
        case head then show ?thesis by simp
      next
        case tail
        show ?thesis
          using IH_jump False JumpDest tail prems by blast
      qed
    next
      case Seq
      hence eq: "build_cfg_blocks code pc block_start = build_cfg_blocks code ?next_pc block_start"
        using False by (simp add: Let_def)
      show ?thesis 
        using IH_seq False Seq prems eq by force
    qed
  qed
qed

definition generate_blocks :: "code \<Rightarrow> basic_block list" where
  "generate_blocks code \<equiv> build_cfg_blocks code 0 0"


function exec_straight_block :: "evm_env \<Rightarrow> basic_block \<Rightarrow> exec_state \<Rightarrow> exec_result" where
  "exec_straight_block env b \<sigma> = (
     if Pc \<sigma> > end_pc b then 
       Continue \<sigma>
     else 
       case step env \<sigma> of
         Continue \<sigma>' \<Rightarrow> exec_straight_block env b \<sigma>'
       | any_exit \<Rightarrow> any_exit
  )"
  by pat_completeness auto

termination
  apply (relation "measure (\<lambda>(env, b, \<sigma>). Gas \<sigma>)")
  apply auto
  subgoal for env b \<sigma> \<sigma>'
    using execute_mnemonic_gas_decreases [of _ env \<sigma> "Continue \<sigma>'"]
    unfolding step.simps 
      using execute_mnemonic_continue_decreases_gas le_add_diff_inverse 
le_add_diff_inverse2 nat_add_left_cancel_le nat_add_left_cancel_less add_Suc_right Suc_le_mono lessI
      by (auto simp add: Let_def split: exec_result.splits option.splits if_splits)
    done


(* deal with jump jumpi *)
fun exec_transition :: "evm_env \<Rightarrow> exec_result \<Rightarrow> exec_result" where
  "exec_transition env (Continue \<sigma>) = (
     if IArray.length (Executing_code env) \<le> Pc \<sigma> then 
       step env \<sigma>
     else
       let b = IArray.sub (Executing_code env) (Pc \<sigma>) in
       
       if b = 86 then \<comment>\<open> JUMP \<close>
         (if 1 \<le> length (Stack \<sigma>) then
            let 
              target = unat (Stack \<sigma> ! 0);
              \<sigma>' = \<sigma>\<lparr> Stack := tl (Stack \<sigma>) \<rparr>
            in
              if target < IArray.length (Executing_code env) \<and> 
                 IArray.sub (Executing_code env) target = 91 then 
                Continue (\<sigma>'\<lparr>Pc := target\<rparr>)
              else 
                step env \<sigma>
          else 
            step env \<sigma>)
          
       else if b = 87 then \<comment>\<open> JUMPI \<close>
         (if 2 \<le> length (Stack \<sigma>) then
            let 
              target = unat (Stack \<sigma> ! 0);
              condition = Stack \<sigma> ! 1;
              \<sigma>' = \<sigma>\<lparr> Stack := drop 2 (Stack \<sigma>) \<rparr>
            in
              if condition \<noteq> 0 then
                if target < IArray.length (Executing_code env) \<and> 
                   IArray.sub (Executing_code env) target = 91 then 
                  Continue (\<sigma>'\<lparr>Pc := target\<rparr>)
                else 
                  step env \<sigma>
              else 
                Continue (\<sigma>'\<lparr>Pc := Pc \<sigma> + 1\<rparr>)
          else 
            step env \<sigma>)
          
       else
         step env \<sigma>
  )"
| "exec_transition env any_exit = any_exit"


definition lookup_current_block :: "evm_state \<Rightarrow> basic_block list \<Rightarrow> basic_block" where
  "lookup_current_block \<sigma> blocks \<equiv> 
     case List.find (\<lambda>b. evm_state.Pc \<sigma> \<ge> start_pc b \<and> evm_state.Pc \<sigma> \<le> end_pc b) blocks of
       Some b \<Rightarrow> b
     | None \<Rightarrow> \<lparr> start_pc = evm_state.Pc \<sigma>, end_pc = evm_state.Pc \<sigma>, block_type = KindTerminal \<rparr>"

fun exec_compositional_loop :: "evm_env \<Rightarrow> evm_state \<Rightarrow> call_frame list \<Rightarrow> basic_block list \<Rightarrow> nat \<Rightarrow> (evm_state \<times> final_state)" where
  "exec_compositional_loop env \<sigma> call_stack blocks 0 = (\<sigma>, FHalted)"
| "exec_compositional_loop env \<sigma> call_stack blocks (Suc fuel) = (
     let current_block = lookup_current_block \<sigma> blocks in
     let block_res = exec_straight_block env current_block \<sigma> in
     
     case exec_transition env block_res of
       Continue \<sigma>' \<Rightarrow>
         exec_compositional_loop env \<sigma>' call_stack blocks fuel
         
     | Call new_env new_state frame \<Rightarrow>
         exec_compositional_loop new_env new_state (frame # call_stack) blocks fuel
         
     | Done exit_state fin \<Rightarrow>
         (case call_stack of
            [] \<Rightarrow> top_level_cleanup env exit_state fin
          | frame # rest_stack \<Rightarrow>
              let
                restored_state = restore_caller_state (Saved_state frame) frame exit_state fin
              in exec_compositional_loop (Saved_env frame) restored_state rest_stack blocks fuel)
  )"

lemma exec_straight_block_invariant:
  fixes env :: evm_env
  assumes "P env \<sigma>"
  assumes "\<And>e s1 s2. P e s1 \<Longrightarrow> step e s1 = Continue s2 \<Longrightarrow> P e s2"
  assumes "exec_straight_block env b \<sigma> = Continue \<sigma>'"
  shows "P env \<sigma>'"
using assms(3) assms(1)
proof (induct env b \<sigma> rule: exec_straight_block.induct)
  case (1 env b \<sigma>)

  then show ?case     proof (cases "step env \<sigma>")
    case (Continue x1)
    then show ?thesis 
      by (metis "1.hyps" "1.prems"(1,2) assms(2) exec_result.simps(10)
          exec_straight_block.elims)
  next
    case (Call x21 x22 x23)
    then show ?thesis 
      by (metis "1.prems"(1,2) exec_result.distinct(1) exec_result.inject(1)
          exec_result.simps(11) exec_straight_block.simps)
  next
    case (Done x31 x32)
    then show ?thesis 
      by (metis "1.prems"(1,2) exec_result.distinct(3) exec_result.inject(1)
          exec_result.simps(12) exec_straight_block.simps)
  qed
qed



end
