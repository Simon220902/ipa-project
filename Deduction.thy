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

lemma "{\<lbrace>C ''m''\<rbrace>C ''x'', C ''x''} \<turnstile>  C ''m''" by (meson Ax Sdec insertCI)
lemma "{\<langle>C ''m'', C ''n''\<rangle>} \<turnstile> h(\<langle>C ''n'', C ''m''\<rangle>)" by (meson Ax HashI Proj1 Proj2 TupleI insertI1)
lemma "{\<lbrace>C ''m''\<rbrace>C ''k'', \<lparr>C ''k''\<rparr>\<iota>} \<turnstile> \<langle>C ''m'', \<bbar>C ''m''\<bbar>\<iota>\<rangle>" by (meson Adec Ax Sdec SignatureI TupleI insertCI)

text\<open>(b)\<close>
lemma deduce_weaken:
  assumes "G \<turnstile> t" and "G \<subseteq> H "
  shows "H \<turnstile> t"
  sorry
lemma deduce_cut:
  assumes "insert t H \<turnstile> u " and "H \<turnstile> t"
  shows "H \<turnstile> u "
  sorry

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

(* We are missing the main lemmas about them*)

text\<open>(b)\<close>
fun deduce_constraint :: "constraint \<Rightarrow> bool" where
  "deduce_constraint (M | A \<Zrres> t) \<longleftrightarrow> (set (M@A)  \<turnstile> t)"

definition sol :: "constraints \<Rightarrow> subst set" where
  "sol cs = {\<sigma>. \<forall>c \<in> set (sapply_constraints \<sigma> cs).  deduce_constraint c}"

lemma lemma5: "sol (cs1@cs2) = sol(cs1) \<inter> sol(cs2)" sorry

lemma lemma6: "\<tau> \<in> sol (sapply_constraints \<sigma> cs) \<Longrightarrow> scomp_msg \<tau> \<sigma> \<in> sol cs" sorry

text\<open>(c)\<close>
inductive rer1 :: "constraint \<Rightarrow> subst \<Rightarrow> constraints \<Rightarrow> bool" ( "(_)/ \<leadsto>\<^sub>1[_]/ (_)" [64,64,64]63) where
  (* Unification rule *)
  Unifl: "\<lbrakk>t \<notin> fv_constraint c; u \<in> set (M@A); unify_msg [(V t, u)] = Some \<sigma>\<rbrakk> \<Longrightarrow> (M|A\<Zrres>V t) \<leadsto>\<^sub>1[\<sigma>] []"
  (* Composition rule(s) *)
| Hashl: "(M | A \<Zrres> h(t)) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t)]"
| Tuplel: "(M | A \<Zrres> \<langle>t1, t2\<rangle>) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t1), (M | A \<Zrres> t2)]"
| Symmetricl: "(M | A \<Zrres> \<lbrace>t1\<rbrace>t2) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t1), (M | A \<Zrres> t2)]"
| Publicl: "(M | A \<Zrres> \<lparr>t1\<rparr>t2) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t1), (M | A \<Zrres> t2)]"
| Signaturel: "(M | A \<Zrres> \<bbar>t1\<bbar>\<iota>) \<leadsto>\<^sub>1[Variable] [(M | A \<Zrres> t1), (M | A \<Zrres> \<iota>)]"
  (* Analysis rules *)
| Projl: "((\<langle>u, v\<rangle>#M)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#v#M)|(\<langle>u, v\<rangle>#A)\<Zrres>t)]"
| Sdecl: "((\<lbrace>u\<rbrace>k#M)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#M)|(\<lbrace>u\<rbrace>k#A)\<Zrres>t), (M|(\<lbrace>u\<rbrace>k#A)\<Zrres>k)]"
| Adecl: "((\<lparr>u\<rparr>\<iota>#M)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#M)|(\<lparr>u\<rparr>\<iota>#A)\<Zrres>t)]"
| Ksub:  "((\<lparr>u\<rparr>(V x)#M)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable(x:= \<iota>)] [sapply_constraint (Variable(x:= \<iota>)) ((\<lparr>u\<rparr>(V x)#M)|A\<Zrres>t)]"

inductive rer :: "constraints \<Rightarrow> subst \<Rightarrow> constraints \<Rightarrow> bool" ("_/ \<leadsto>[_]/ _" [73,73,73]72) where
  Context: "\<lbrakk>c \<leadsto>\<^sub>1[\<sigma>] cs\<rbrakk> \<Longrightarrow> (c#cs') \<leadsto>[\<sigma>] (cs @ (sapply_constraints \<sigma> cs'))"

inductive rer_star :: "constraints \<Rightarrow> subst \<Rightarrow> constraints \<Rightarrow> bool" ("_/ \<leadsto>*[_]/ _" [73,73,73]72) where
  i: "cs \<leadsto>*[Variable] cs"
| ii: "\<lbrakk>\<exists> cs''. cs \<leadsto>[\<sigma>] cs'' \<and> cs'' \<leadsto>*[\<tau>] cs'\<rbrakk> \<Longrightarrow> cs \<leadsto>*[scomp_msg \<tau> \<sigma>] cs'"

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
text\<open>(b)\<close>

text\<open>Assignment 9\<close>
text\<open>(a)\<close>
text\<open>(b)\<close>
text\<open>(c)\<close>
text\<open>(d)\<close>

text\<open>Assignment 10\<close>
text\<open>(a)\<close>
text\<open>(b)\<close>

end