theory Execution_Relations
  imports EVM_Effects
begin

(* chains step until it finishes. *)
inductive executes_to ::
  "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> final_state \<Rightarrow> bool"
where
  exec_done:
    "step env \<sigma> = Done \<sigma>' fin
     \<Longrightarrow> executes_to env \<sigma> \<sigma>' fin"

| exec_step:
    "\<lbrakk> step env \<sigma> = Continue \<sigma>1;
       executes_to env \<sigma>1 \<sigma>' fin \<rbrakk>
     \<Longrightarrow> executes_to env \<sigma> \<sigma>' fin"

| exec_call:
    "\<lbrakk> step env \<sigma> = Call env' \<sigma>_call frame;
       executes_to env' \<sigma>_call \<sigma>_ret fin_call;
       executes_to
         (Saved_env frame)
         (restore_caller_state (Saved_state frame) frame \<sigma>_ret fin_call)
         \<sigma>_final fin_final
     \<rbrakk>
     \<Longrightarrow> executes_to env \<sigma> \<sigma>_final fin_final"

(* like executes_to, but for an intermediate state
   using a chain of Continue steps
   for "block" lemmas  *)
inductive continues_to :: "evm_env \<Rightarrow> exec_state \<Rightarrow> exec_state \<Rightarrow> bool" where
  continues_refl:
    "continues_to env \<sigma> \<sigma>"
| continues_step:
    "\<lbrakk> step env \<sigma> = Continue \<sigma>1; continues_to env \<sigma>1 \<sigma>' \<rbrakk>
     \<Longrightarrow> continues_to env \<sigma> \<sigma>'"

lemma continues_to_trans:
  assumes "continues_to env \<sigma> \<sigma>'" and "continues_to env \<sigma>' \<sigma>''"
  shows "continues_to env \<sigma> \<sigma>''"
  using assms
  by (induct rule: continues_to.induct) (auto intro: continues_to.intros)

lemma continues_to_executes_to:
  assumes "continues_to env \<sigma> \<sigma>'" and "executes_to env \<sigma>' \<sigma>'' fin"
  shows "executes_to env \<sigma> \<sigma>'' fin"
  using assms
  by (induct rule: continues_to.induct) (auto intro: executes_to.intros)

lemma continues_to_executes_to_inv:
  assumes "continues_to env \<sigma> \<sigma>'"
      and "\<exists>sigF. executes_to env \<sigma>' sigF fin \<and> P sigF"
  shows "\<exists>sigF. executes_to env \<sigma> sigF fin \<and> P sigF"
  using assms continues_to_executes_to by blast

end
