theory Deduction
  imports Main Term
begin
abbreviation \<iota> :: msg where \<open>\<iota> \<equiv> Constant ''i''\<close>

type_synonym subst = subst_msg

text\<open>Assignment 6\<close>
text\<open>(a)\<close>
inductive deduce :: "msg set \<Rightarrow> msg \<Rightarrow> bool " ( infix "\<turnstile> " 72) where
  (* Axiom rule *)
  Ax: "\<lbrakk>u \<in> T\<rbrakk> \<Longrightarrow> T \<turnstile> u"
  (* Composition rule(s) *)
| HashI: "\<lbrakk>T \<turnstile> t\<rbrakk> \<Longrightarrow> T \<turnstile> Hash t"
| TupleI: "\<lbrakk>T \<turnstile> t1; T \<turnstile> t2\<rbrakk> \<Longrightarrow> T \<turnstile> Tuple t1 t2"
| SymmetricI: "\<lbrakk>T \<turnstile> t1; T \<turnstile> t2\<rbrakk> \<Longrightarrow> T \<turnstile> Symmetric t1 t2"
| PublicI: "\<lbrakk>T \<turnstile> t1; T \<turnstile> t2\<rbrakk> \<Longrightarrow> T \<turnstile> Public t1 t2"
| SignatureI:  "\<lbrakk>T \<turnstile> t\<rbrakk> \<Longrightarrow> T \<turnstile> Signature t \<iota>"
  (* Analysis rules *)
| Proj1: "\<lbrakk>T \<turnstile> Tuple t1 t2\<rbrakk> \<Longrightarrow> T \<turnstile> t1"
| Proj2: "\<lbrakk>T \<turnstile> Tuple t1 t2\<rbrakk> \<Longrightarrow> T \<turnstile> t2"
| Sdec: "\<lbrakk>T \<turnstile> Symmetric t k; T \<turnstile> k\<rbrakk> \<Longrightarrow> T \<turnstile> t"
| Adec: "\<lbrakk>T \<turnstile> Public t \<iota>\<rbrakk> \<Longrightarrow> T \<turnstile> t"


thm Ax Sdec insertCI
lemma "{\<lbrace>C ''m''\<rbrace>C ''x'', C ''x''} \<turnstile>  C ''m''"
proof -
  have "{\<lbrace>C ''m''\<rbrace>C ''x'', C ''x''} \<turnstile>  \<lbrace>C ''m''\<rbrace>C ''x''" by (simp add: Ax)
  moreover have "{\<lbrace>C ''m''\<rbrace>C ''x'', C ''x''} \<turnstile>  C ''x''" by (simp add: Ax)
  ultimately show ?thesis by (rule Sdec)
qed

lemma "{\<langle>C ''m'', C ''n''\<rangle>} \<turnstile> h\<langle>C ''n'', C ''m''\<rangle>"
proof -
  let ?T = "{\<langle>C ''m'', C ''n''\<rangle>}"
  have "\<langle>C ''m'', C ''n''\<rangle> \<in> ?T" by simp
  then have "?T  \<turnstile> \<langle>C ''m'', C ''n''\<rangle>" by (rule Ax)
  then have "?T  \<turnstile> C ''n''" and "?T  \<turnstile> C ''m''" by (auto dest: Proj2 Proj1)
  then have "?T  \<turnstile> \<langle>C ''n'', C ''m''\<rangle>" by (rule TupleI)
  then show ?thesis by (rule HashI)
qed

lemma "{\<lbrace>C ''m''\<rbrace>C ''k'', \<lparr>C ''k''\<rparr>\<iota>} \<turnstile> \<langle>C ''m'', \<bbar>C ''m''\<bbar>\<iota>\<rangle>" 
proof -
  let "(?k, ?m, ?T)" = "(C ''k'', C ''m'', {\<lbrace> C ''m''\<rbrace>C ''k'', \<lparr>C ''k''\<rparr>\<iota>})"

  have "?T \<turnstile> \<lbrace>?m\<rbrace>?k" by (simp add: Ax)
  moreover have "?T \<turnstile> ?k" by (simp add: Ax Adec)
  ultimately have "?T \<turnstile> ?m" by (rule Sdec)
  moreover have "{\<lbrace>?m\<rbrace>?k, \<lparr>?k\<rparr>\<iota>} \<turnstile>  \<bbar>?m\<bbar>\<iota>" using \<open>?T \<turnstile> ?m\<close> by (rule SignatureI)
  ultimately show ?thesis by (rule TupleI)
qed

text\<open>(b)\<close>
lemma deduce_weaken:
  assumes "G \<turnstile> t" and "G \<subseteq> H "
  shows "H \<turnstile> t"
  using assms
proof(induction G t rule: deduce.induct)
  case (Ax u T)
  have "u \<in> H" using \<open>u \<in> T\<close> and \<open>T \<subseteq> H\<close> by auto
  then show ?case by (rule deduce.Ax)
next
  case (HashI T t)
  then have "H \<turnstile> t" by auto
  then show ?case by (rule deduce.HashI)
next
  case (TupleI T t1 t2)
  then have "H \<turnstile> t1" and "H \<turnstile> t2" by auto
  then show ?case by (rule deduce.TupleI)
next
  case (SymmetricI T t1 t2)
  then have "H \<turnstile> t1" and "H \<turnstile> t2" by auto
  then show ?case by (rule deduce.SymmetricI)
next
  case (PublicI T t1 t2)
  then have "H \<turnstile> t1" and "H \<turnstile> t2" by auto
  then show ?case by (rule deduce.PublicI)
next
  case (SignatureI T t)
  then have "H \<turnstile> t" by auto
  then show ?case by (rule deduce.SignatureI)
next
  case (Proj1 T t1 t2)
  then have "H \<turnstile> \<langle>t1, t2\<rangle>" by auto
  then show ?case by (rule deduce.Proj1)
next
  case (Proj2 T t1 t2)
  then have "H \<turnstile> \<langle>t1, t2\<rangle>" by auto
  then show ?case by (rule deduce.Proj2)
next
  case (Sdec T t k)
  then have "H \<turnstile> \<lbrace>t\<rbrace>k" and "H \<turnstile> k" by auto
  then show ?case by (rule deduce.Sdec)
next
  case (Adec T t)
  then have "H \<turnstile> \<lparr>t\<rparr>\<iota>"  by auto
  then show ?case by (rule deduce.Adec)
qed

lemma deduce_cut:
  assumes "insert t H \<turnstile> u " and "H \<turnstile> t"
  shows "H \<turnstile> u "
  using assms

proof(induction "insert t H" u rule: deduce.induct)
  case (Ax u)
    thm insertE Ax insertE[OF Ax(1)]
    show ?case
    proof(rule insertE[OF Ax(1)])
      assume "u = t"
      then have "H \<turnstile> u" using \<open>H \<turnstile> t\<close> by simp
      then show ?thesis .
    next
      assume "u \<in> H"
      then have "H \<turnstile> u" by (rule deduce.Ax)
      then show ?thesis .
    qed
next
  case (HashI t)
  then have "H \<turnstile> t" by auto
  then show ?case by (rule deduce.HashI)
next
  case (TupleI t1 t2)
  then have "H \<turnstile> t1" and "H \<turnstile> t2"by auto
  then show ?case by (rule deduce.TupleI)
next
  case (SymmetricI t1 t2)
  then have "H \<turnstile> t1" and "H \<turnstile> t2"by auto
  then show ?case by (rule deduce.SymmetricI)
next
  case (PublicI t1 t2)
  then have "H \<turnstile> t1" and "H \<turnstile> t2"by auto
  then show ?case by (rule deduce.PublicI)
next
  case (SignatureI t)
  then have "H \<turnstile> t" by auto
  then show ?case by (rule deduce.SignatureI)
next
  case (Proj1 t1 t2)
  then have "H \<turnstile> \<langle>t1, t2\<rangle>" by auto
  then show ?case by (rule deduce.Proj1)
next
  case (Proj2 t1 t2)
  then have "H \<turnstile> \<langle>t1, t2\<rangle>" by auto
  then show ?case by (rule deduce.Proj2)
next
  case (Sdec t k)
  then have "H \<turnstile> \<lbrace>t\<rbrace>k" and "H \<turnstile> k" by auto
  then show ?case by (rule deduce.Sdec)
next
  case (Adec t)
  then have "H \<turnstile>  \<lparr>t\<rparr>\<iota>" by auto
  then show ?case by (rule deduce.Adec)
qed

text\<open>Assignment 7\<close>
datatype constraint =
  Constraint "msg list " "msg list " "msg " ( "((2_/ | _)/ \<Zrres> _)" [67,67,67] 66)

type_synonym constraints = "constraint list"

text\<open>(a)\<close>
fun fv_constraint :: "constraint \<Rightarrow> string set" where
  "fv_constraint (M|A\<Zrres>t) = (\<Union> m \<in> set (M@A). fv_msg m) \<union> fv_msg t" 

fun fv_constraints :: "constraints \<Rightarrow> string set" where
  "fv_constraints cs = (\<Union> c \<in> set cs. fv_constraint c)" 

fun sapply_constraint :: "subst \<Rightarrow> constraint \<Rightarrow> constraint" where
  "sapply_constraint \<sigma> (M|A\<Zrres>t) = (map (sapply_msg \<sigma>) M| map (sapply_msg \<sigma>) A \<Zrres> sapply_msg \<sigma> t)"

fun sapply_constraints :: "subst \<Rightarrow> constraints \<Rightarrow> constraints" where
  "sapply_constraints \<sigma> cs = map (sapply_constraint \<sigma>) cs"

lemma sapply_scomp_distrib_constraint: "sapply_constraint (scomp_msg \<sigma> \<tau>) c = sapply_constraint \<sigma> (sapply_constraint \<tau> c)" 
proof (cases c)
  case (Constraint M A t)
  then show ?thesis using sapply_scomp_distrib_msg by simp
qed

lemma sapply_scomp_distrib_constraints: "sapply_constraints (scomp_msg \<sigma> \<tau>) cs = sapply_constraints \<sigma> (sapply_constraints \<tau> cs)" 
  using sapply_scomp_distrib_constraint by simp

(* We are missing the main lemmas about them*)

text\<open>(b)\<close>
fun deduce_constraint :: "constraint \<Rightarrow> bool" where
  "deduce_constraint (M | A \<Zrres> t) \<longleftrightarrow> (set (M@A)  \<turnstile> t)"

definition sol :: "constraints \<Rightarrow> subst set" where
  "sol cs = {\<sigma>. \<forall>c \<in> set (sapply_constraints \<sigma> cs).  deduce_constraint c}"

lemma lemma5: "sol (cs1@cs2) = sol(cs1) \<inter> sol(cs2)" using sol_def by auto

lemma Var_sapply_id_constraints: "sapply_constraints Variable cs = cs"
  by (metis Var_sapply_id_msg map_idI sapply_constraint.elims sapply_constraints.simps)

lemma sol_sapply_constraints_forwards: "\<sigma> \<in> sol cs \<Longrightarrow> Variable \<in> sol (sapply_constraints \<sigma> cs)"
proof -
  assume "\<sigma> \<in> sol cs"
  then have "\<sigma> \<in> {\<sigma>. \<forall>c \<in> set (sapply_constraints \<sigma> cs).  deduce_constraint c}" by (simp only: sol_def)
  then have "\<sigma> \<in> {\<sigma>. \<forall>c \<in> set (sapply_constraints Variable (sapply_constraints \<sigma> cs)).  deduce_constraint c}" by (simp only: Var_sapply_id_constraints)
  then show ?thesis by (auto simp: sol_def)
qed

lemma sol_sapply_constraints_backwards: "Variable \<in> sol (sapply_constraints \<sigma> cs) \<Longrightarrow> \<sigma> \<in> sol cs"
proof -
  assume "Variable \<in> sol (sapply_constraints \<sigma> cs)"
  then have "Variable \<in> {\<sigma>'. \<forall>c\<in>set (sapply_constraints \<sigma>' (sapply_constraints \<sigma> cs)). deduce_constraint c}" by (simp only: sol_def)
  then have "\<forall>c\<in>set (sapply_constraints Variable (sapply_constraints \<sigma> cs)). deduce_constraint c" by (rule CollectD)
  then have "\<forall>c\<in>set (sapply_constraints \<sigma> cs). deduce_constraint c" by (simp only: Var_sapply_id_constraints)
  then show ?thesis by (simp add: sol_def)
qed

lemma lemma6: "\<tau> \<in> sol (sapply_constraints \<sigma> cs) \<Longrightarrow> scomp_msg \<tau> \<sigma> \<in> sol cs"
proof -
  assume "\<tau> \<in> sol (sapply_constraints \<sigma> cs)"
  then have "Variable \<in> sol (sapply_constraints \<tau> (sapply_constraints \<sigma> cs))" by (rule sol_sapply_constraints_forwards)
  then have "Variable \<in> sol (sapply_constraints (scomp_msg \<tau> \<sigma>) cs)" by (simp only: sapply_scomp_distrib_constraints)
  then have "(scomp_msg \<tau> \<sigma>) \<in> sol cs"  by (rule sol_sapply_constraints_backwards)
  then show ?thesis .
qed

text\<open>(c)\<close>
inductive rer1 :: "constraint \<Rightarrow> subst \<Rightarrow> constraints \<Rightarrow> bool" ( "(_)/ \<leadsto>\<^sub>1[_]/ (_)" [64,64,64]63) where
  (* Unification rule *)
  Unifl: "\<lbrakk>(\<forall>x. t \<noteq> V x); u \<in> set (M@A); unify_msg [(t, u)] = Some \<sigma>\<rbrakk> \<Longrightarrow> (M|A\<Zrres>t) \<leadsto>\<^sub>1[\<sigma>] []"
  (* Composition rule(s) *)
| Hashl: "(M | A \<Zrres> h(t)) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t)]"
| Tuplel: "(M | A \<Zrres> \<langle>t1, t2\<rangle>) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t1), (M | A \<Zrres> t2)]"
| Symmetricl: "(M | A \<Zrres> \<lbrace>t1\<rbrace>t2) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t1), (M | A \<Zrres> t2)]"
| Publicl: "(M | A \<Zrres> \<lparr>t1\<rparr>t2) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t1), (M | A \<Zrres> t2)]"
| Signaturel: "(M | A \<Zrres> \<bbar>t\<bbar>\<iota>) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t), (M | A \<Zrres> \<iota>)]"
  (* Analysis rules *)
| Projl: "((M1 @ \<langle>u, v\<rangle> # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#v#M1@M2)|(\<langle>u, v\<rangle>#A)\<Zrres>t)]"
| Sdecl: "((M1 @ \<lbrace>u\<rbrace>k # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#M1@M2)|(\<lbrace>u\<rbrace>k#A)\<Zrres>t), ((M1@M2)|(\<lbrace>u\<rbrace>k#A)\<Zrres>k)]"
| Adecl: "((M1 @ \<lparr>u\<rparr>\<iota> # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#M1@M2)|(\<lparr>u\<rparr>\<iota>#A)\<Zrres>t)]"
| Ksub:  "((M1 @ \<lparr>u\<rparr>(V x) # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable(x:= \<iota>)] [sapply_constraint (Variable(x:= \<iota>)) ((\<lparr>u\<rparr>(V x)#M1 @ M2)|A\<Zrres>t)]"
print_theorems

inductive rer :: "constraints \<Rightarrow> subst \<Rightarrow> constraints \<Rightarrow> bool" ("_/ \<leadsto>[_]/ _" [73,73,73]72) where
  Context: "\<lbrakk>c \<leadsto>\<^sub>1[\<sigma>] cs\<rbrakk> \<Longrightarrow> (cs1 @ c # cs2)  \<leadsto>[\<sigma>]  (cs @ sapply_constraints \<sigma> (cs1 @ cs2))"

inductive rer_star :: "constraints \<Rightarrow> subst \<Rightarrow> constraints \<Rightarrow> bool" ("_/ \<leadsto>*[_]/ _" [73,73,73]72) where
  i: "cs \<leadsto>*[Variable] cs"
| ii: "\<lbrakk>cs \<leadsto>[\<sigma>] cs'';  cs'' \<leadsto>*[\<tau>] cs'\<rbrakk> \<Longrightarrow> cs \<leadsto>*[scomp_msg \<tau> \<sigma>] cs'"

text\<open>(d)\<close>
fun is_simple_constraint :: "constraint \<Rightarrow> bool" where
  "is_simple_constraint (_ | _ \<Zrres> V _) = True"
| "is_simple_constraint _ = False"

definition is_simple :: "constraints \<Rightarrow> bool" where
  "is_simple cs = (\<forall>c \<in> set cs. is_simple_constraint c)"

definition red :: "constraints \<Rightarrow> subst set" where
  "red cs = {scomp_msg \<tau> \<sigma> | \<tau> \<sigma>. (\<exists>cs'. (cs \<leadsto>*[\<sigma>] cs') \<and> (is_simple cs') \<and> (\<tau> \<in> sol cs'))}"

text\<open>Assignment 8\<close>
text\<open>(a)\<close>
lemma single_unify_msg:
  assumes "unify_msg [(t, u)] = Some \<sigma>"
  shows "sapply_msg \<sigma> t = sapply_msg \<sigma> u"
proof -
  have "unifiess_msg \<sigma> [(t, u)]" using \<open>unify_msg [(t, u)] = Some \<sigma>\<close> by (rule i_msg)
  then have "\<forall>e\<in>set [(t, u)]. unifies_msg \<sigma> e" by (simp only: unifiess_msg_simps)
  then have "unifies_msg \<sigma> (t, u)" by simp
  then show ?thesis using unifies_msg_simps by simp
  thm sol_def
qed

(*NOT USED AS OF YET, RASMUS HAD AN IDEA ABOUT IT MAYBE MAKING SOME CASES IN LEMMA7 EASIER*)
lemma deduce_insert_derivable: "H \<turnstile> m \<Longrightarrow> (insert m H \<turnstile> t) \<longleftrightarrow> (H \<turnstile> t)"
proof -
  assume "H \<turnstile> m"
  show "(insert m H \<turnstile> t) \<longleftrightarrow> (H \<turnstile> t)"
    thm deduce_cut deduce_weaken subset_insertI
  proof (rule iffI)
    assume "insert m H \<turnstile> t"
    then show "H \<turnstile> t" using \<open>H \<turnstile> m\<close> by (rule deduce_cut)
  next
    assume "H \<turnstile> t"
    have "H \<subseteq> insert m H" by (rule subset_insertI)
    then show "insert m H \<turnstile> t" by (rule deduce_weaken[OF \<open>H \<turnstile> t\<close>])
  qed
qed

lemma sol_reorder: "set M = set M' \<Longrightarrow> \<rho> \<in> sol [M | A \<Zrres> t] \<longleftrightarrow> \<rho> \<in> sol [M' | A \<Zrres> t]"
proof -
  assume "set M = set M'"
  then show ?thesis by (simp add: sol_def)
qed

lemma lemma7:
  assumes "c \<leadsto>\<^sub>1[\<sigma>] cs" "\<tau> \<in> sol cs"
  shows "scomp_msg \<tau> \<sigma> \<in> sol [c]"
  using assms
proof (cases rule: rer1.cases)
  case (Unifl t u M A)
  then have "sapply_msg \<sigma> t = sapply_msg \<sigma> u" using \<open>unify_msg [(t, u)] = Some \<sigma>\<close> single_unify_msg by simp
  then have "\<forall>\<tau>. set (map (sapply_msg \<tau>) (map (sapply_msg \<sigma>) (M@A))) \<turnstile> sapply_msg \<tau> (sapply_msg \<sigma> t)" using Unifl deduce.Ax by auto
  then show ?thesis using Unifl sapply_scomp_distrib_msg sol_def by simp
next
  case (Hashl M A t)
  then show ?thesis
    using deduce.HashI assms(2) sol_def by simp
next
  case (Tuplel M A t1 t2)
  then show ?thesis 
    using deduce.TupleI assms(2) sol_def by simp
next
  case (Symmetricl M A t1 t2)
  then show ?thesis 
    using deduce.SymmetricI assms(2) sol_def by simp
next
  case (Publicl M A t1 t2)
  then show ?thesis 
    using deduce.PublicI assms(2) sol_def by simp
next
  case (Signaturel M A t)
  then show ?thesis 
    using deduce.SignatureI assms(2) sol_def by simp
next
  case (Projl M1 u v M2 A t)
  let ?u' = "sapply_msg \<tau> u"
  let ?v' = "sapply_msg \<tau> v"
  let ?t' = "sapply_msg \<tau> t"
  let ?H = "set (map (sapply_msg \<tau>) ((v # M1 @ M2) @ (\<langle>u, v\<rangle> # A)))"
  let ?H' = "set (map (sapply_msg \<tau>) ((M1 @ M2) @ \<langle>u, v\<rangle> # A))"
  let ?H'' = "set (map (sapply_msg \<tau>) (( M1 @ \<langle>u, v\<rangle> # M2) @ A))"

  have tuple_u_v_in_M: "(\<langle>?u', ?v'\<rangle>) \<in> ?H" by simp
  have tuple_u_v_in_M': "(\<langle>?u', ?v'\<rangle>) \<in> ?H'" by simp

  have "insert ?u' ?H \<turnstile> ?t'" using assms(2) Projl by (simp_all add: sol_def)
  then have "?H \<turnstile>  ?t'" using deduce.Proj1[OF deduce.Ax[OF tuple_u_v_in_M]] by (rule deduce_cut)
  then have "insert ?v' ?H'  \<turnstile> ?t'" by simp
  then have "?H' \<turnstile>  ?t' " using deduce.Proj2[OF deduce.Ax[OF tuple_u_v_in_M']] by (rule deduce_cut)
  then have "?H'' \<turnstile> ?t'" by simp
  then show ?thesis using Projl sapply_scomp_distrib_msg sol_def by simp
next
  case (Sdecl M1 u k M2 A t)
  let ?u' = "sapply_msg \<tau> u"
  let ?k' = "sapply_msg \<tau> k"
  let ?t' = "sapply_msg \<tau> t"
  let ?H = "set (map (sapply_msg \<tau>) ((M1 @ M2) @ \<lbrace>u\<rbrace>k # A))"

  have t_from_u: "insert ?u' ?H \<turnstile> ?t'" and k_in_H: "?H \<turnstile> ?k'"
    using assms(2) Sdecl by (simp_all add: sol_def)
  have sym_u_k_in_H: "\<lbrace>?u'\<rbrace>?k' \<in> ?H" by simp

  have "?H \<turnstile> ?u'" using deduce.Ax[OF sym_u_k_in_H] k_in_H by (rule deduce.Sdec)
  with t_from_u have "?H \<turnstile> ?t'" by (rule deduce_cut)
  then show ?thesis using Sdecl sapply_scomp_distrib_msg sol_def by simp
next
  case (Adecl M1 u M2 A t)
  let ?u' = "sapply_msg \<tau> u"
  let ?t' = "sapply_msg \<tau> t"
  let ?H = "set (map (sapply_msg \<tau>) ((M1 @ M2) @ \<lparr>u\<rparr>\<iota> # A))"

  have t_from_u: "insert ?u' ?H \<turnstile> ?t'" using assms(2) Adecl by (simp add: sol_def)
  have pub_u_in_H: "\<lparr>?u'\<rparr>\<iota> \<in> ?H" by simp

  have "?H \<turnstile> ?u'" using deduce.Ax[OF pub_u_in_H] by (rule deduce.Adec)
  with t_from_u have "?H \<turnstile> ?t'" by (rule deduce_cut)
  then show ?thesis using Adecl sapply_scomp_distrib_msg sol_def by simp
next
  case (Ksub M1 u x M2 A t)
  let ?c' = "(\<lparr>u\<rparr>(V x) # M1 @ M2) | A \<Zrres> t"

  have M_set_eq: "set (\<lparr>u\<rparr>(V x) # M1 @ M2) = set (M1 @ \<lparr>u\<rparr>V x # M2)" by auto
  have "\<tau> \<in> sol (sapply_constraints \<sigma> [?c'])" using assms(2) Ksub by simp
  then have "scomp_msg \<tau> \<sigma> \<in> sol [?c']" by (rule lemma6)
  then show ?thesis using sol_reorder[OF M_set_eq] Ksub by simp
qed

lemma lemma8:
  assumes "cs \<leadsto>[\<sigma>] cs'" "\<tau> \<in> sol cs'"
  shows "scomp_msg \<tau> \<sigma> \<in> sol cs"
  using assms
proof (cases rule: rer.cases)
  case (Context c cs cs1 cs2)
  then have "\<tau> \<in> sol cs \<inter> sol (sapply_constraints \<sigma> (cs1 @ cs2))" using lemma5 assms(2) by auto
  then show ?thesis
  proof(rule IntE)
    assume "\<tau> \<in> sol cs" "\<tau> \<in> sol (sapply_constraints \<sigma> (cs1 @ cs2))"
    have "scomp_msg \<tau> \<sigma> \<in> sol [c]" using Context(3) \<open>\<tau> \<in> sol cs\<close> by (rule lemma7)
    have "scomp_msg \<tau> \<sigma> \<in> sol (cs1 @ cs2)" using \<open>\<tau> \<in> sol (sapply_constraints \<sigma> (cs1 @ cs2))\<close> by (rule lemma6)
    have "scomp_msg \<tau> \<sigma> \<in> sol [c] \<inter> sol (cs1 @ cs2)" using \<open>scomp_msg \<tau> \<sigma> \<in> sol [c]\<close> \<open>scomp_msg \<tau> \<sigma> \<in> sol (cs1 @ cs2)\<close> by simp
    then have "scomp_msg \<tau> \<sigma> \<in> sol ([c] @ (cs1 @ cs2))" by (simp only: lemma5)
    then have "scomp_msg \<tau> \<sigma> \<in> sol (cs1 @ c # cs2)" by (simp add: sol_def)
    then show ?thesis using Context by simp
  qed
qed

lemma lemma9:
  assumes "cs \<leadsto>*[\<sigma>] cs'" "is_simple cs'" "\<tau> \<in> sol cs'"
  shows "scomp_msg \<tau> \<sigma> \<in> sol cs"
  using assms
proof(induction rule: rer_star.induct)
  case (i cs)
  then show ?case by simp
next
  case (ii cs \<sigma> cs'' \<rho>' cs')
  have "scomp_msg \<tau> \<rho>' \<in> sol cs''" using ii(4) ii(5) by (rule ii.IH)
  then have "scomp_msg (scomp_msg \<tau> \<rho>') \<sigma> \<in> sol cs" by (rule lemma8[OF ii(1)])
  then show ?case using scomp_assoc_msg by simp
qed

(* Soundness *)
lemma theorem4: "red cs \<subseteq> sol cs" using red_def lemma9 by auto

text\<open>(b)\<close>
fun \<theta> :: "msg \<Rightarrow> nat" where
  "\<theta> (h(t)) =  \<theta> t + 1"
| "\<theta> (\<langle>t1, t2\<rangle>) = \<theta> t1 + \<theta> t2 + 1"
| "\<theta> (\<lbrace>t1\<rbrace>t2)  = \<theta> t1 + \<theta> t2 + 1"
| "\<theta> (\<lparr>t1\<rparr>t2)  = \<theta> t1 + \<theta> t2 + 1"
| "\<theta> (\<bbar>t\<bbar>\<iota>)    = \<theta> t + \<theta> \<iota> + 1"
| "\<theta> _ = 1"

fun \<chi> ::  "msg \<Rightarrow> nat" where
  "\<chi> (h(t)) =  \<chi> t + 1"
| "\<chi> (\<langle>t, u\<rangle>) = \<chi> t * \<chi> u + 1"
| "\<chi> (\<lbrace>t\<rbrace>k)  = \<chi> t + \<theta> k + 1"
| "\<chi> (\<lparr>t\<rparr>k)  = \<chi> t + 1"
| "\<chi> (\<bbar>t\<bbar>k)    = \<chi> t + 1"
| "\<chi> _ = 1"

fun \<chi>s :: "msg list \<Rightarrow> nat" where
  "\<chi>s M = prod_list (map \<chi> M)"

fun w :: "constraint \<Rightarrow> nat" where
  "w (M |_ \<Zrres> t) = \<chi>s M * \<theta> t"

fun \<eta>\<^sub>1 :: "constraints \<Rightarrow> nat" where
  "\<eta>\<^sub>1 cs =  card (fv_constraints cs)"

fun \<eta>\<^sub>2 :: "constraints \<Rightarrow> nat" where
  "\<eta>\<^sub>2 cs = sum_list (map w cs)"

lemma \<theta>_pos: "0 < \<theta> t" by (cases t rule: \<theta>.cases) auto
lemma \<chi>_pos: "0 < \<chi> t" by (cases t rule: \<chi>.cases) auto
lemma \<chi>s_pos: "0 < \<chi>s M"
proof (induction M)
  case Nil
  then show ?case by simp
next
  case (Cons a M)
  then show ?case using \<chi>_pos by simp
qed

lemma \<chi>s_middle: "\<chi>s (M1 @ m # M2) = \<chi> m * \<chi>s (M1 @ M2)" by (simp add: mult_ac)

lemma fv_sapply_sdom_svran_constraint_subset:
  "fv_constraint (sapply_constraint \<sigma> c) \<subseteq> fv_constraint c - sdom_msg \<sigma> \<union> svran_msg \<sigma>"
  proof (cases c)
    case (Constraint M A t)
    have "fv_constraint (sapply_constraint \<sigma> c)
            = (\<Union>m \<in> set (M @ A). fv_msg (sapply_msg \<sigma> m)) \<union> fv_msg (sapply_msg \<sigma> t)"
      using Constraint by simp
    also have "\<dots> \<subseteq> (\<Union>m \<in> set (M @ A). fv_msg m - sdom_msg \<sigma> \<union> svran_msg \<sigma>)
                    \<union> (fv_msg t - sdom_msg \<sigma> \<union> svran_msg \<sigma>)"
      using fv_sapply_sdom_svran_msg_subset by blast
    also have "\<dots> = (\<Union>m \<in> set (M @ A). fv_msg m) \<union> fv_msg t - sdom_msg \<sigma> \<union> svran_msg \<sigma>" by auto
    also have "\<dots> \<subseteq> fv_constraint c - sdom_msg \<sigma> \<union> svran_msg \<sigma>"
      using Constraint by (simp only: fv_constraint.simps)
    finally show ?thesis .
  qed

lemma fv_sapply_sdom_svran_constraints_subset:
  "fv_constraints (sapply_constraints \<sigma> cs) \<subseteq> fv_constraints cs - sdom_msg \<sigma> \<union> svran_msg \<sigma>"
  using fv_sapply_sdom_svran_constraint_subset by auto

lemma double_sapply_iota_msg: "sapply_msg (Variable(x := \<iota>)) (sapply_msg (Variable(x := \<iota>)) m) = sapply_msg (Variable(x := \<iota>)) m"
  by (induction m arbitrary: x) simp_all

lemma double_sapply_iota_constraint: "sapply_constraint (Variable(x := \<iota>)) (sapply_constraint (Variable(x := \<iota>)) c) = sapply_constraint (Variable(x := \<iota>)) c"
  using double_sapply_iota_msg by (cases c) simp

lemma lemma10:
  assumes "c \<leadsto>\<^sub>1[\<sigma>] cs"
  shows "fv_constraints (cs @ (sapply_constraints \<sigma> cs')) \<subseteq> fv_constraints (c # cs')"
  using assms
proof(cases rule: rer1.cases)
  case (Unifl t u M A)
  have fv_subset: "fv_constraints (sapply_constraints \<sigma> cs') \<subseteq> (fv_constraints cs' - sdom_msg \<sigma>) \<union> svran_msg \<sigma>" using fv_sapply_sdom_svran_constraints_subset by auto
  have "svran_msg \<sigma> \<subseteq> fv_eqs_msg [(t, u)]" using lemma3_msg[OF Unifl(5)] by auto
  also have "\<dots> \<subseteq> fv_constraint c" using Unifl by auto
  finally have svran_subset: "svran_msg \<sigma>\<subseteq> fv_constraint c" .
  then show ?thesis using svran_subset fv_subset Unifl(2) by auto
next
  case (Hashl M A t)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Tuplel M A t1 t2)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Symmetricl M A t1 t2)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Publicl M A t1 t2)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Signaturel M A t)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Projl M1 u v M2 A t)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Sdecl M1 u k M2 A t)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Adecl M1 u M2 A t)
  then show ?thesis using Var_sapply_id_constraints by auto
next
  case (Ksub M1 u x M2 A t)
  have fv_subset_constraints: "fv_constraints (sapply_constraints \<sigma> cs') \<subseteq> (fv_constraints cs' - sdom_msg \<sigma>) \<union> svran_msg \<sigma>" using fv_sapply_sdom_svran_constraints_subset by auto
  have fv_subset_constraint: "fv_constraint (sapply_constraint \<sigma> c) \<subseteq> (fv_constraint c - sdom_msg \<sigma>) \<union> svran_msg \<sigma>" using fv_sapply_sdom_svran_constraint_subset by auto
  have "svran_msg \<sigma> = {}" using Ksub by simp
  
  have "fv_constraints (sapply_constraints \<sigma> cs') \<subseteq> fv_constraints cs' - sdom_msg \<sigma>" using fv_subset_constraints by (simp add: \<open>svran_msg \<sigma> = {}\<close>)
  then have fv_subset_constraints_simp: "fv_constraints (sapply_constraints \<sigma> cs') \<subseteq> fv_constraints cs'" by auto
  
  have "fv_constraint (sapply_constraint \<sigma> c) \<subseteq> fv_constraint c - sdom_msg \<sigma>" using fv_subset_constraint by (simp add: \<open>svran_msg \<sigma> = {}\<close>)
  then have fv_subset_constraint_simp :"fv_constraint (sapply_constraint \<sigma> c) \<subseteq> fv_constraint c" by auto

  have "sapply_constraints \<sigma> cs = [sapply_constraint (Variable(x := \<iota>)) (sapply_constraint (Variable(x := \<iota>)) ((\<lparr>u\<rparr>V x # M1 @ M2) | A \<Zrres> t))]" using Ksub by simp
  also have "\<dots> = [sapply_constraint (Variable(x := \<iota>)) ((\<lparr>u\<rparr>V x # M1 @ M2) | A \<Zrres> t)]" using double_sapply_iota_constraint Ksub by fast
  finally have kill_double: "sapply_constraints \<sigma> cs = cs" using Ksub by simp

  have new_fact: "fv_constraints cs = fv_constraint (sapply_constraint \<sigma> c)" using kill_double Ksub by simp
  have "fv_constraints cs \<union> fv_constraints (sapply_constraints \<sigma> cs') \<subseteq> fv_constraint c \<union> fv_constraints (cs')" 
    using fv_subset_constraints_simp fv_subset_constraint_simp new_fact by auto
  then show ?thesis by auto
qed

lemma lemma11:
  assumes "c \<leadsto>\<^sub>1[\<sigma>] cs" "\<sigma> \<noteq> Variable"
  shows "fv_constraints (cs @ sapply_constraints \<sigma> cs') \<noteq> fv_constraints (c # cs')"
  using assms
proof(cases rule: rer1.cases)
  case (Unifl t u M A)
  then obtain x where "x \<in> sdom_msg \<sigma>" using assms(2) sdom_msg_simps by fastforce
  have "sdom_msg \<sigma> \<subseteq> fv_eqs_msg [(t, u)]" and 
       empty_intersect: "sdom_msg \<sigma> \<inter> svran_msg \<sigma> = {}" 
    using lemma3_msg[OF Unifl(5)] by auto
  then have "x \<in> fv_constraints (c # cs')" using \<open>x \<in> sdom_msg \<sigma>\<close> Unifl by auto
  have fv_subset: "fv_constraints (sapply_constraints \<sigma> cs') \<subseteq> (fv_constraints cs' - sdom_msg \<sigma>) \<union> svran_msg \<sigma>" using fv_sapply_sdom_svran_constraints_subset by auto
  then have "x \<notin> fv_constraints (cs @ sapply_constraints \<sigma> cs')" using empty_intersect \<open>x \<in> sdom_msg \<sigma>\<close> Unifl(2) by auto
  then have "fv_constraints cs \<union> fv_constraints (sapply_constraints \<sigma> cs') \<noteq> fv_constraint c \<union> fv_constraints (cs')" using \<open>x \<in> fv_constraints (c # cs')\<close> by auto 
  then show ?thesis by simp
next
  case (Hashl M A t)
  then show ?thesis using assms by simp
next
  case (Tuplel M A t1 t2)
  then show ?thesis using assms by simp
next
  case (Symmetricl M A t1 t2)
  then show ?thesis using assms by simp
next
  case (Publicl M A t1 t2)
  then show ?thesis using assms by simp
next
  case (Signaturel M A t)
  then show ?thesis using assms by simp
next
  case (Projl M1 u v M2 A t)
  then show ?thesis using assms by simp
next
  case (Sdecl M1 u k M2 A t)
  then show ?thesis using assms by simp
next
  case (Adecl M1 u M2 A t)
  then show ?thesis using assms by simp
next
  case (Ksub M1 u x M2 A t)
  have sdom: "sdom_msg \<sigma> = {x}" and svran: "svran_msg \<sigma> = {}" using Ksub by simp_all

  have old: "x \<in> fv_constraints (c # cs')" using Ksub by auto

  have fv_subset: "fv_constraints (sapply_constraints \<sigma> cs') \<subseteq> fv_constraints cs' - {x}"
    using fv_sapply_sdom_svran_constraints_subset[of \<sigma> cs'] sdom svran by auto

  have "fv_constraints cs \<subseteq> fv_constraint c - {x}"
    using fv_sapply_sdom_svran_constraint_subset[of \<sigma> "(\<lparr>u\<rparr>V x # M1 @ M2) | A \<Zrres> t"] sdom svran Ksub by auto
  then have "x \<notin> fv_constraints cs" by auto
  moreover have "x \<notin> fv_constraints (sapply_constraints \<sigma> cs')" using fv_subset by auto
  ultimately have "x \<notin> fv_constraints (cs @ sapply_constraints \<sigma> cs')" by simp
  then show ?thesis using old by auto
qed

lemma lemma12:
  assumes "c \<leadsto>\<^sub>1[Variable] cs"
  shows "\<eta>\<^sub>2 cs < w c"
  using assms
proof(cases rule: rer1.cases)
  case (Unifl t u M A)
  have "0 < w c" using \<chi>s_pos \<theta>_pos Unifl(1) by auto
  moreover have "\<eta>\<^sub>2 cs = 0" using Unifl by simp
  ultimately show ?thesis by presburger
next
  case (Hashl M A t)
  have "\<eta>\<^sub>2 cs = \<chi>s M * \<theta> t" using Hashl by simp
  moreover have "w c = \<chi>s M * (1 + \<theta> t)" using Hashl by simp
  ultimately show ?thesis using Hashl \<chi>s_pos by auto
  (*then show ?thesis using Hashl \<chi>s_pos by auto (*this also works but I slightly prefer the above...*)*)
next
  case (Tuplel M A t1 t2)
  have "\<eta>\<^sub>2 cs = (\<chi>s M * \<theta> t1) + (\<chi>s M * \<theta> t2)" using Tuplel by simp
  moreover have "(\<chi>s M * \<theta> t1) + (\<chi>s M * \<theta> t2) = (\<chi>s M * (\<theta> t1 + \<theta> t2))" by algebra
  moreover have "w c = (\<chi>s M * (\<theta> t1 + \<theta> t2 +1))" using Tuplel by simp
  ultimately  show ?thesis using Tuplel \<chi>s_pos by auto
next
  case (Symmetricl M A t1 t2)
  have "\<eta>\<^sub>2 cs = (\<chi>s M * \<theta> t1) + (\<chi>s M * \<theta> t2)" using Symmetricl by simp
  moreover have "(\<chi>s M * \<theta> t1) + (\<chi>s M * \<theta> t2) = (\<chi>s M * (\<theta> t1 + \<theta> t2))" by algebra
  moreover have "w c = (\<chi>s M * (\<theta> t1 + \<theta> t2 + 1))"  using Symmetricl by simp
  ultimately  show ?thesis using Symmetricl \<chi>s_pos by auto
next
  case (Publicl M A t1 t2)
  have "\<eta>\<^sub>2 cs = (\<chi>s M * \<theta> t1) + (\<chi>s M * \<theta> t2)" using Publicl by simp
  moreover have "(\<chi>s M * \<theta> t1) + (\<chi>s M * \<theta> t2) = (\<chi>s M * (\<theta> t1 + \<theta> t2))" by algebra
  moreover have "w c = (\<chi>s M * (\<theta> t1 + \<theta> t2 + 1))"  using Publicl by simp
  ultimately show ?thesis using Publicl \<chi>s_pos by auto
next
  case (Signaturel M A t)
  have "\<eta>\<^sub>2 cs = (\<chi>s M * \<theta> t) + (\<chi>s M * \<theta> \<iota>)" using Signaturel by simp
  moreover have "(\<chi>s M * \<theta> t) + (\<chi>s M * \<theta> \<iota>) = (\<chi>s M * (\<theta> t + \<theta> \<iota>))" by algebra
  moreover have "w c = (\<chi>s M * (\<theta> t + \<theta> \<iota> + 1))"  using Signaturel by simp
  ultimately show ?thesis using Signaturel \<chi>s_pos by auto
next
  case (Projl M1 u v M2 A t)
  let ?K = "\<chi>s (M1 @ M2) * \<theta> t"

  have "\<eta>\<^sub>2 cs = w ((u # v # M1 @ M2) | (\<langle>u, v\<rangle> # A) \<Zrres> t)" using Projl(2) by simp
  also have "\<dots> = \<chi>s (u # v # M1 @ M2) * \<theta> t" by simp
  also have "\<dots> = \<chi> u * \<chi> v * ?K" by auto
  finally have \<eta>\<^sub>2_fact: "\<eta>\<^sub>2 cs = \<chi> u * \<chi> v * ?K" .

  have "w c = \<chi>s (M1 @ \<langle>u, v\<rangle> # M2) * \<theta> t" using Projl(1) by simp
  also have "\<dots> = \<chi> (\<langle>u, v\<rangle>) * ?K" by (simp only: \<chi>s_middle)
  finally have w_fact: "w c = \<chi> (\<langle>u, v\<rangle>) * ?K" .

  have "0 < ?K" using \<chi>s_pos \<theta>_pos by simp
  
  then show ?thesis using \<eta>\<^sub>2_fact w_fact by simp
next
  case (Sdecl M1 u k M2 A t)
  let ?M = "\<chi>s (M1 @ M2)"
  let ?T = "\<chi> u * ?M * \<theta> t"
  let ?K = "?M * \<theta> k"

  have cs_fact: "\<eta>\<^sub>2 cs = ?T + ?K" using Sdecl by simp

  have "w c = \<chi>s (M1 @ \<lbrace>u\<rbrace>k # M2) * \<theta> t" using Sdecl  by simp
  also have "\<dots> = \<chi> (\<lbrace>u\<rbrace>k) * ?M * \<theta> t" by (simp only: \<chi>s_middle)
  also have "\<dots> = ((\<chi> u) + \<theta> k + 1) * ?M * \<theta> t" by simp
  finally have c_fact: "w c = ?T + ?K * \<theta> t + ?M * \<theta> t" using Sdecl add_mult_distrib by auto
  
  have "?K \<le> ?K * \<theta> t" using \<theta>_pos[of t] by auto
  moreover have "0 < ?M * \<theta> t" using \<chi>s_pos \<theta>_pos by simp
  ultimately show ?thesis using cs_fact c_fact by linarith
next
  case (Adecl M1 u M2 A t)
  let ?M = "\<chi>s (M1 @ M2)"
  let ?T = "\<chi> u * ?M * \<theta> t"

  have cs_fact: "\<eta>\<^sub>2 cs = ?T" using Adecl by simp

  have "w c = \<chi>s (M1 @ \<lparr>u\<rparr>\<iota> # M2) * \<theta> t" using Adecl  by simp
  also have "\<dots> = \<chi> (\<lparr>u\<rparr>\<iota>) * ?M * \<theta> t" by (simp only: \<chi>s_middle)
  also have "\<dots> = ((\<chi> u) + 1) * ?M * \<theta> t" by simp
  finally have c_fact: "w c = ?T + ?M * \<theta> t" using add_mult_distrib by auto

  have "0 < ?M * \<theta> t" using \<chi>s_pos \<theta>_pos by simp
  then show ?thesis using cs_fact c_fact by linarith
next
  case (Ksub M1 u x M2 A t)
  have "(Variable x) \<noteq> ((Variable(x := \<iota>)) x)" by simp
  then show ?thesis using \<open>Variable = Variable(x := \<iota>)\<close> by simp
qed

(* Termination *)
lemma finite_fv_constraint[simp]: "finite (fv_constraint c)"
proof(cases c)
  case (Constraint x1 x2 x3)
  then show ?thesis by (simp add: fv_msg_def)
qed

lemma finite_fv_constraints[simp]: "finite (fv_constraints cs)"
  by simp

lemma \<eta>\<^sub>2_append: "\<eta>\<^sub>2 (cs1 @ cs2) = \<eta>\<^sub>2 cs1 + \<eta>\<^sub>2 cs2"
  by simp

lemma \<eta>\<^sub>2_middle: "\<eta>\<^sub>2 (cs1 @ c # cs2) = w c + \<eta>\<^sub>2 (cs1 @ cs2)"
  by simp

lemma rer_measures:
  assumes "cs \<leadsto>[\<sigma>] cs'" 
  shows "(cs', cs) \<in> measures [\<eta>\<^sub>1, \<eta>\<^sub>2]"
  using assms
proof (cases rule: rer.cases)
  case (Context c cs'_first cs1 cs2)
  have subeq: "fv_constraints cs' \<subseteq> fv_constraints cs"
      using lemma10[OF \<open>c \<leadsto>\<^sub>1[\<sigma>] cs'_first\<close>, of "cs1 @ cs2"] Context by auto
  then show ?thesis
  proof(cases "\<sigma> = Variable")
    case True
    have "\<eta>\<^sub>1 cs' \<le> \<eta>\<^sub>1 cs" using card_mono[OF finite_fv_constraints subeq] by auto
    then show ?thesis
    proof(rule measures_lesseq)
      have "c \<leadsto>\<^sub>1[Variable] cs'_first" using True Context by simp
      then have "\<eta>\<^sub>2 cs'_first < w c" by (rule lemma12)

      have "sapply_constraints \<sigma> (cs1 @ cs2) = (cs1 @ cs2)"
        using True Var_sapply_id_constraints by simp
      then have "\<eta>\<^sub>2 cs'_first + \<eta>\<^sub>2 (sapply_constraints \<sigma> (cs1 @ cs2)) < w c + \<eta>\<^sub>2 (cs1 @ cs2)"
        using \<open>\<eta>\<^sub>2 cs'_first < w c\<close> by simp
      then have "\<eta>\<^sub>2 cs' < \<eta>\<^sub>2 cs" using Context \<eta>\<^sub>2_append \<eta>\<^sub>2_middle by simp
      then show "(cs', cs) \<in> measures [\<eta>\<^sub>2]" by simp
    qed
  next
    case False
    have "fv_constraints cs' \<noteq> fv_constraints cs"
      using lemma11[OF \<open>c \<leadsto>\<^sub>1[\<sigma>] cs'_first\<close> False, of "cs1 @ cs2"] Context by auto
    then have sub: "fv_constraints cs' \<subset> fv_constraints cs" using subeq by auto
    have "\<eta>\<^sub>1 cs' < \<eta>\<^sub>1 cs"
      using psubset_card_mono[OF finite_fv_constraints] sub by auto
    then show ?thesis by simp
  qed
qed

lemma theorem5: "wf {(cs', cs). \<exists>\<sigma>. cs \<leadsto>[\<sigma>] cs'}"
  by (rule wf_subset[OF wf_measures]) (auto intro: rer_measures)

end