theory Bank_Deploy_Success
  imports Bank
begin

(*
"{[\<lparr>start_pc = 0, end_pc = 10, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 14, end_pc = 26, block_type = KindTerminal\<rparr>],
  [\<lparr>start_pc = 0, end_pc = 10, block_type = KindJumpi\<rparr>,
   \<lparr>start_pc = 11, end_pc = 13, block_type = KindTerminal\<rparr>]}"
  :: "basic_block list set"
*)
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

lemma bank_constructor_bytes_length [simp]: "length bank_constructor_bytes = 601"
  by eval

lemma bank_constructor_byte_25: "bank_constructor_bytes ! 25 = 95"
  by eval
lemma bank_constructor_byte_26: "bank_constructor_bytes ! 26 = 243"
  by eval




lemma bank_constructor_eq_bytes: "bank_constructor = bank_constructor_bytes"
  by eval

(* the CODECOPY in the deploy block copies exactly the runtime code out of
   the tail of the constructor bytes *)
lemma bank_constructor_runtime_slice:
  "take 573 (drop 28 bank_constructor_bytes) = bank_code_bytes"
  by eval

lemma bank_constructor_runtime_slice_full:
  "drop 28 bank_constructor_bytes = bank_code_bytes"
  by eval

(* Block 1 (pc 0-10, KindJumpi): free memory pointer setup + the
   nonpayable-constructor guard (CALLVALUE ISZERO PUSH1 JUMPI). This is the
   deploy-succeeds branch: Call_value env = 0, so the JUMPI is taken to 14. *)
lemma bank_constructor_prologue_deploy:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc0: "Pc \<sigma> = 0" and stk0: "Stack \<sigma> = []"
      and mem0: "Memory_size \<sigma> = 0"
      and gas0: "Gas \<sigma> \<ge> 39"
      and cval0: "Call_value env = 0"
      and jd14: "14 \<in> Valid_jumpdests env"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Memory :=
                   fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                    (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                    (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                    (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                    (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                    (fmupd 65 0 (fmupd 64 0 (Memory \<sigma>)))))))))))))))))))))))))))))))),
              Memory_size := 96, Stack := [0], Gas := Gas \<sigma> - 39, Pc := 14\<rparr>)"
  apply (rule continues_step)
   apply (rule push1_step)
         apply (auto simp add: exec_code bank_constructor_bytes_def pc0 stk0 max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule push1_step)
       apply (auto simp add: exec_code bank_constructor_bytes_def max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule mstore_step)
       apply (auto simp add: exec_code bank_constructor_bytes_def mem0 gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule callvalue_step)
       apply (auto simp add: exec_code bank_constructor_bytes_def max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule dup1_step)
       apply (auto simp add: exec_code bank_constructor_bytes_def max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule iszero_step)
       apply (auto simp add: exec_code bank_constructor_bytes_def cval0 gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
   apply (rule push1_step)
       apply (auto simp add: exec_code bank_constructor_bytes_def max_stack_height_def gas_cost_defs)
  subgoal using gas0 by simp
  apply (rule continues_step)
  apply (rule jumpi_taken_step)
       apply (auto simp add: exec_code bank_constructor_bytes_def cval0 jd14 gas_cost_defs continues_refl)
  subgoal using gas0 by simp
  done

(* abstract lemma to stop large record updates *)
lemma bank_constructor_return_step:
  fixes env :: evm_env and t :: exec_state
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc26: "Pc t = 26"
      and stk26: "Stack t = [0, 573]"
      and mem26: "(576::nat) \<le> Memory_size t"
      and mem_content: "memory_read 0 573 (Memory t) = bank_code_bytes"
  shows "\<exists>t' g. executes_to env t t' (FReturns g bank_code_bytes) \<and> Accounts t' = Accounts t"
  apply (rule exI, rule exI, rule conjI)
   apply (rule exec_done)
   apply (rule return_step)
          apply (simp add: exec_code)
         apply (simp add: pc26)
        apply (simp add: bank_constructor_byte_26 pc26)
       apply (simp add: stk26)
      apply simp
     apply (simp add: mem26)
    apply (simp add: mem_content del: memory_read.simps)
   apply simp
  by simp


(* pc 14-24 *)
lemma bank_constructor_deploy_pre_codecopy:
  fixes env :: evm_env and \<sigma> :: exec_state and v :: evm_word
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc14: "Pc \<sigma> = 14" and stk14: "Stack \<sigma> = [v]"
      and gas14: "Gas \<sigma> \<ge> 14"
      and available: "SHANGHAI \<le> Schedule env"
  shows "continues_to env \<sigma> (\<sigma>\<lparr>Stack := [0, 28, 573, 573], Gas := Gas \<sigma> - 14, Pc := 24\<rparr>)"
  apply (rule continues_step)
   apply (rule jumpdest_step)
      apply (auto simp add: exec_code bank_constructor_bytes_def pc14 gas_cost_defs)
  subgoal using gas14 by simp
  apply (rule continues_step)
   apply (rule pop_step)
      apply (auto simp add: exec_code bank_constructor_bytes_def stk14 gas_cost_defs)
  subgoal using gas14 by simp
  apply (rule continues_step)
   apply (rule push2_step)
      apply (auto simp add: exec_code bank_constructor_bytes_def max_stack_height_def gas_cost_defs)
  subgoal using gas14 by simp
  apply (rule continues_step)
   apply (rule dup1_step)
      apply (auto simp add: exec_code bank_constructor_bytes_def max_stack_height_def gas_cost_defs)
  subgoal using gas14 by simp
  apply (rule continues_step)
   apply (rule push2_step)
      apply (auto simp add: exec_code bank_constructor_bytes_def max_stack_height_def gas_cost_defs)
  subgoal using gas14 by simp
  apply (rule continues_step)
   apply (rule push0_step)
      apply (auto simp add: exec_code bank_constructor_bytes_def available max_stack_height_def gas_cost_defs)
  subgoal using gas14 by simp
  by (rule continues_refl)

(* pc 24-25: CODECOPY, copying the 573-byte deployment code out of the
   constructor. own lemma since its writes over constructor list *)
lemma bank_constructor_deploy_codecopy:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc24: "Pc \<sigma> = 24" and stk24: "Stack \<sigma> = [0, 28, 573, 573]"
      and mem24: "Memory_size \<sigma> = 96"
      and gas24: "Gas \<sigma> \<ge> 102"
  shows "continues_to env \<sigma>
           (\<sigma>\<lparr>Stack := [573],
                Memory := memory_write 0 (drop 28 bank_constructor_bytes) (Memory \<sigma>),
                Memory_size := max 96 (required_memory_size 0 573),
                Gas := Gas \<sigma> - (G_verylow + G_copy * 18 + (memory_cost 576 - memory_cost 96)),
                Pc := 25\<rparr>)"
  apply (rule continues_step)
   apply (rule codecopy_step)
              apply (simp add: exec_code)
             apply (simp add: bank_constructor_bytes_def pc24)
            apply (simp add: bank_constructor_bytes_def pc24)
           apply (simp add: stk24)
          apply simp
         apply simp
        apply simp
        apply (simp add: gas_cost_defs)
   apply (simp add: mem24)
   using gas24 apply linarith
  apply (simp add: mem24 pc24
              del: memory_write.simps memory_cost.simps memory_expansion_cost.simps
                   required_memory_size.simps gas_exec.simps gas_CODECOPY.simps memory_read.simps)
  by (rule continues_refl)

(* pc 25-26 *)
lemma bank_constructor_deploy_final_push0:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc25: "Pc \<sigma> = 25"
      and gas25: "Gas \<sigma> \<ge> 2"
      and stk25: "length (Stack \<sigma>) < 1023"
      and available: "SHANGHAI \<le> Schedule env"
  shows "continues_to env \<sigma> (\<sigma>\<lparr>Stack := 0 # Stack \<sigma>, Gas := Gas \<sigma> - G_base, Pc := 26\<rparr>)"
  apply (rule continues_step)
   apply (rule push0_step)
      apply (simp add: exec_code)
     apply (simp add: pc25)
    apply (simp add: bank_constructor_byte_25 pc25)
   apply (simp add: available)
  apply (simp add: gas_cost_defs)
   using gas25 apply linarith
  apply (simp add: max_stack_height_def)
   using stk25 apply simp
  apply (simp add: pc25)
   by (rule continues_refl)

lemma bank_constructor_deploy_continues:
  fixes env :: evm_env and \<sigma> :: exec_state and v :: evm_word
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc14: "Pc \<sigma> = 14" and stk14: "Stack \<sigma> = [v]"
      and mem14: "Memory_size \<sigma> = 96"
      and gas14: "Gas \<sigma> \<ge> 118"
      and available: "SHANGHAI \<le> Schedule env"
  shows "\<exists>\<sigma>'. continues_to env \<sigma> \<sigma>' \<and> Pc \<sigma>' = 26 \<and> Stack \<sigma>' = [0, 573] \<and>
               (576::nat) \<le> Memory_size \<sigma>' \<and> memory_read 0 573 (Memory \<sigma>') = bank_code_bytes \<and>
               Accounts \<sigma>' = Accounts \<sigma>"
proof -
  define sA where "sA = \<sigma>\<lparr>Stack := [0, 28, 573, 573], Gas := Gas \<sigma> - 14, Pc := 24\<rparr>"
  have contA: "continues_to env \<sigma> sA"
    unfolding sA_def
    apply (rule bank_constructor_deploy_pre_codecopy)
        apply (simp add: exec_code)
       apply (simp add: pc14)
      apply (simp add: stk14)
     using gas14 apply simp
    by (simp add: available)

  define sB where "sB = sA\<lparr>Stack := [573],
                Memory := memory_write 0 (drop 28 bank_constructor_bytes) (Memory sA),
                Memory_size := max 96 (required_memory_size 0 573),
                Gas := Gas sA - (G_verylow + G_copy * 18 + (memory_cost 576 - memory_cost 96)),
                Pc := 25\<rparr>"
  have contB: "continues_to env sA sB"
    unfolding sB_def
    apply (rule bank_constructor_deploy_codecopy)
        apply (simp add: exec_code)
       apply (simp add: sA_def)
      apply (simp add: sA_def)
     apply (simp add: sA_def mem14)
    using gas14 by (simp add: sA_def)

  define sC where "sC = sB\<lparr>Stack := 0 # Stack sB, Gas := Gas sB - G_base, Pc := 26\<rparr>"
  have contC: "continues_to env sB sC"
    unfolding sC_def
    apply (rule bank_constructor_deploy_final_push0)
        apply (simp add: exec_code)
       apply (simp add: sB_def sA_def)
      apply (simp add: sB_def sA_def gas_cost_defs)
      using gas14 apply linarith
     apply (simp add: sB_def)
    by (simp add: available)
  have cont: "continues_to env \<sigma> sC"
    using continues_to_trans[OF contA continues_to_trans[OF contB contC]] .
  have pcC: "Pc sC = 26" by (simp add: sC_def)
  have stkC: "Stack sC = [0, 573]" by (simp add: sC_def sB_def)
  have memC: "(576::nat) \<le> Memory_size sC" by (simp add: sC_def sB_def sA_def)
  have mem_contentC: "memory_read 0 573 (Memory sC) = bank_code_bytes"
  proof -
    have memeq: "Memory sC = memory_write 0 bank_code_bytes (Memory sA)"
      by (simp add: sC_def sB_def bank_constructor_runtime_slice_full
                del: bank_code_bytes_simp)
    have len: "length bank_code_bytes = 573" by eval
    show ?thesis
      unfolding memeq len[symmetric]
      by (rule memory_read_write_exact)
  qed
  have accC: "Accounts sC = Accounts \<sigma>" by (simp add: sC_def sB_def sA_def)
  show ?thesis
    using cont pcC stkC memC mem_contentC accC by blast
qed

(* pc 14-26 JUMPDEST, POP, then copy the runtime
   code (573 bytes, at constructor offset 28) into memory and RETURN
   this is the deployment. *)
lemma bank_constructor_deploy_returns:
  fixes env :: evm_env and \<sigma> :: exec_state and v :: evm_word
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc14: "Pc \<sigma> = 14" and stk14: "Stack \<sigma> = [v]"
      and mem14: "Memory_size \<sigma> = 96"
      and gas14: "Gas \<sigma> \<ge> 118"
      and available: "SHANGHAI \<le> Schedule env"
  shows "\<exists>\<sigma>' g. executes_to env \<sigma> \<sigma>' (FReturns g bank_code_bytes) \<and> Accounts \<sigma>' = Accounts \<sigma>"
proof -
  obtain \<sigma>2 where cont: "continues_to env \<sigma> \<sigma>2" and pc26: "Pc \<sigma>2 = 26"
                and stk26: "Stack \<sigma>2 = [0, 573]" and mem26: "(576::nat) \<le> Memory_size \<sigma>2"
                and mem_content: "memory_read 0 573 (Memory \<sigma>2) = bank_code_bytes"
                and acc: "Accounts \<sigma>2 = Accounts \<sigma>"
    using bank_constructor_deploy_continues[OF exec_code pc14 stk14 mem14 gas14 available] by blast
  obtain \<sigma>3 g where ret: "executes_to env \<sigma>2 \<sigma>3 (FReturns g bank_code_bytes)"
                and acc2: "Accounts \<sigma>3 = Accounts \<sigma>2"
    using bank_constructor_return_step[OF exec_code pc26 stk26 mem26 mem_content] by blast
  show ?thesis
    apply (rule exI, rule exI, rule conjI)
     apply (rule continues_to_executes_to[OF cont ret])
    using acc acc2 by simp
qed

theorem bank_deploy_correct:
  fixes env :: evm_env and \<sigma> :: exec_state
  assumes exec_code: "Executing_code env = IArray bank_constructor_bytes"
      and pc0: "Pc \<sigma> = 0" and stk0: "Stack \<sigma> = []"
      and mem0: "Memory_size \<sigma> = 0"
      and gas0: "Gas \<sigma> \<ge> 157"
      and cval0: "Call_value env = 0"
      and jd14: "14 \<in> Valid_jumpdests env"
      and available: "SHANGHAI \<le> Schedule env"
      and bank_addr: "Current_address env = bank_address"
      and fresh_account: "fmlookup (Accounts \<sigma>) (Current_address env) = None"
  shows "\<exists>\<sigma>' g. executes_to env \<sigma> \<sigma>' (FReturns g bank_code_bytes) \<and> bank_inv \<sigma>'"
proof -
  define \<sigma>1 where "\<sigma>1 = (\<sigma>\<lparr>Memory :=
                    fmupd 95 128 (fmupd 94 0 (fmupd 93 0 (fmupd 92 0 (fmupd 91 0 (fmupd 90 0
                     (fmupd 89 0 (fmupd 88 0 (fmupd 87 0 (fmupd 86 0 (fmupd 85 0 (fmupd 84 0
                     (fmupd 83 0 (fmupd 82 0 (fmupd 81 0 (fmupd 80 0 (fmupd 79 0 (fmupd 78 0
                     (fmupd 77 0 (fmupd 76 0 (fmupd 75 0 (fmupd 74 0 (fmupd 73 0 (fmupd 72 0
                     (fmupd 71 0 (fmupd 70 0 (fmupd 69 0 (fmupd 68 0 (fmupd 67 0 (fmupd 66 0
                     (fmupd 65 0 (fmupd 64 0 (Memory \<sigma>)))))))))))))))))))))))))))))))),
                Memory_size := 96, Stack := [0], Gas := Gas \<sigma> - 39, Pc := 14\<rparr>)"
  have gas0_39: "Gas \<sigma> \<ge> 39" using gas0 by linarith
  have cont: "continues_to env \<sigma> \<sigma>1"
    unfolding \<sigma>1_def
    by (rule bank_constructor_prologue_deploy[OF exec_code pc0 stk0 mem0 gas0_39 cval0 jd14])
  have acc1: "Accounts \<sigma>1 = Accounts \<sigma>" by (simp add: \<sigma>1_def)
  have pc14': "Pc \<sigma>1 = 14" by (simp add: \<sigma>1_def)
  have stk14': "Stack \<sigma>1 = [(0::evm_word)]" by (simp add: \<sigma>1_def)
  have mem14': "Memory_size \<sigma>1 = 96" by (simp add: \<sigma>1_def)
  have gas14': "Gas \<sigma>1 \<ge> 118"
  proof -
    have "Gas \<sigma>1 = Gas \<sigma> - 39" by (simp add: \<sigma>1_def)
    then show ?thesis using gas0 by linarith
  qed
  obtain \<sigma>' g where ret: "executes_to env \<sigma>1 \<sigma>' (FReturns g bank_code_bytes)"
                and acc2: "Accounts \<sigma>' = Accounts \<sigma>1"
    using bank_constructor_deploy_returns[OF exec_code pc14' stk14' mem14' gas14' available] by blast
  have exec: "executes_to env \<sigma> \<sigma>' (FReturns g bank_code_bytes)"
    using continues_to_executes_to[OF cont ret] .
  have acc: "Accounts \<sigma>' = Accounts \<sigma>"
    using acc1 acc2 by simp
  have get_acc_eq: "get_account \<sigma>' (Current_address env) = get_account \<sigma> (Current_address env)"
    by (simp add: acc)

  have fresh_storage: "Storage (get_account \<sigma> (Current_address env)) = fmempty"
    by (simp add: fresh_account empty_account_def)
  have bank_inv': "bank_inv \<sigma>'"
    unfolding bank_addr[symmetric] inv_def get_acc_eq
    using fresh_storage by (simp add: sum_storage_def)
  with exec show ?thesis by blast
qed

end
