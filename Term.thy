theory Term
  imports Main ipa_project
begin
text \<open>Assignment 5\<close>
text \<open>(a)\<close>
datatype msg
    = Constant string     ("C _" [74]74)
    | Variable string     ("V _" [74]74)
    | Hash msg            ("h(_)" [74]74)
    | Tuple msg msg       ("\<langle>_/, _\<rangle>" [74, 74]74)
    | Symmetric msg msg   ("\<lbrace>_\<rbrace>_" [74, 74]74)
    | Public msg msg      ("\<lparr>_\<rparr>_" [74, 74]74)
    | Signature msg msg   ("\<bbar>_\<bbar>_" [74, 74]74)

text \<open>(b)\<close>
datatype symbol
  = Cst string
  | Hsh
  | Tup
  | Sym
  | Pub
  | Sig

fun arity :: "symbol \<Rightarrow> nat" where
  "arity (Cst _) = 0"
| "arity Hsh = 1"
| "arity Tup = 2"
| "arity Sym = 2"
| "arity Pub = 2"
| "arity Sig = 2"

text \<open>(c)\<close>
type_synonym subst_msg = "string \<Rightarrow> msg"
type_synonym equation_msg = "msg \<times> msg"
type_synonym equations_msg = "equation_msg list"

fun embed :: "msg \<Rightarrow> (symbol, string) term" where
  "embed (Constant c) = Fun (Cst c) []"
| "embed (Variable v) = Var v"
| "embed (Hash m) = Fun Hsh [embed m]"
| "embed (Tuple m1 m2) = Fun Tup [embed m1, embed m2]"
| "embed (Symmetric m1 m2) = Fun Sym [embed m1, embed m2]"
| "embed (Public m1 m2) = Fun Pub [embed m1, embed m2]"
| "embed (Signature m1 m2) = Fun Sig [embed m1, embed m2]"

fun embed_eq :: "equation_msg \<Rightarrow> (symbol, string) equation" where
  "embed_eq e = (embed (fst e), embed (snd e))"

fun embed_eqs :: "equations_msg \<Rightarrow> (symbol, string) equations" where
  "embed_eqs es = map embed_eq es"

fun msg_of_term :: "(symbol, string) term \<Rightarrow> msg" where
  "msg_of_term (Var v) = Variable v"
| "msg_of_term (Fun (Cst c) []) = Constant c"
| "msg_of_term (Fun Hsh [t]) = Hash (msg_of_term t)"
| "msg_of_term (Fun Tup [t1, t2]) = Tuple (msg_of_term t1) (msg_of_term t2)"
| "msg_of_term (Fun Sym [t1, t2]) = Symmetric (msg_of_term t1) (msg_of_term t2)"
| "msg_of_term (Fun Pub [t1, t2]) = Public (msg_of_term t1) (msg_of_term t2)"
| "msg_of_term (Fun Sig [t1, t2]) = Signature (msg_of_term t1) (msg_of_term t2)"

lemma wf_term_embed [simp]: "wf_term arity (embed msg)" by (induction msg) simp_all

lemma msg_of_term_embed [simp]: "msg_of_term (embed msg) = msg" by (induction msg) simp_all

lemma embed_msg_of_term [simp]: "wf_term arity t \<Longrightarrow> embed (msg_of_term t) = t" 
proof (induction t)
  case (Var x)
  then show ?case by simp
next
  case (Fun f ts)
  then show ?case 
  proof (cases f)
    case (Cst x1)
    then show ?thesis using Fun.prems by auto
  next
    case Hsh
    from Fun.prems obtain t1 where "ts = [t1]"
      by (metis Hsh One_nat_def arity.simps(2) length_0_conv length_Suc_conv wf_term.simps(2))
    then show ?thesis using Fun.IH Fun.prems Hsh by auto
  next
    case Tup
    from Fun.prems obtain t1 and t2 where "ts = [t1, t2]"
      by (metis Tup arity.simps(3,5) embed.simps(6) length_0_conv length_Suc_conv wf_term.simps(2) wf_term_embed)
    then show ?thesis using Fun.IH Fun.prems Tup by auto
  next
    case Sym
    from Fun.prems obtain t1 and t2 where "ts = [t1, t2]"
      by (metis Sym embed.simps(5) length_0_conv length_Suc_conv wf_term.simps(2) wf_term_embed)
    then show ?thesis using Fun.IH Fun.prems Sym by auto
  next
    case Pub
    from Fun.prems obtain t1 and t2 where "ts = [t1, t2]"
      by (metis Pub embed.simps(6) length_0_conv length_Suc_conv wf_term.simps(2) wf_term_embed)
    then show ?thesis using Fun.IH Fun.prems Pub by auto
  next
    case Sig
    from Fun.prems obtain t1 and t2 where "ts = [t1, t2]"
      by (metis Sig embed.simps(7) length_0_conv length_Suc_conv wf_term.simps(2) wf_term_embed)
    then show ?thesis using Fun.IH Fun.prems Sig by auto
  qed
qed

lemma wf_subst_embed [simp]: "wf_subst arity (embed \<circ> \<sigma>)" by (simp add: wf_subst_def)
lemma msg_of_term_inject: "\<lbrakk>wf_term arity t1 ; wf_term arity t2 \<rbrakk> \<Longrightarrow> msg_of_term t1 = msg_of_term t2 \<longleftrightarrow> t1 = t2"
  using embed_msg_of_term by fastforce

text \<open>(d)\<close>
definition fv_msg :: "msg \<Rightarrow> string set" where
  "fv_msg m = fv (embed m)"

lemma fv_msg_simps [simp]: 
  "fv_msg (Constant c) = {}"
  "fv_msg (Variable v) = {v}"
  "fv_msg (Hash m) = fv_msg m"
  "fv_msg (Tuple m1 m2) = fv_msg m1 \<union> fv_msg m2"
  "fv_msg (Symmetric m1 m2) = fv_msg m1 \<union> fv_msg m2"
  "fv_msg (Public m1 m2) = fv_msg m1 \<union> fv_msg m2"
  "fv_msg (Signature m1 m2) = fv_msg m1 \<union> fv_msg m2"
  by (simp_all add: fv_msg_def)

fun fv_eq_msg :: "equation_msg \<Rightarrow> string set" where
  "fv_eq_msg e = (fv_msg (fst e)) \<union> (fv_msg (snd e))"

fun fv_eqs_msg :: "equations_msg \<Rightarrow> string set" where
  "fv_eqs_msg es = (\<Union>e \<in> set es. fv_eq_msg e)"

definition sapply_msg :: "subst_msg \<Rightarrow> msg \<Rightarrow> msg" where
  "sapply_msg \<sigma> m = msg_of_term (sapply (embed \<circ> \<sigma>) (embed m))"

lemma sapply_msg_simps [simp]:
  "sapply_msg \<sigma> (Constant c) = Constant c"
  "sapply_msg \<sigma> (Variable v) = \<sigma> v"
  "sapply_msg \<sigma> (Hash m) = Hash (sapply_msg \<sigma> m)"
  "sapply_msg \<sigma> (Tuple m1 m2) = Tuple (sapply_msg \<sigma> m1) (sapply_msg \<sigma> m2)"
  "sapply_msg \<sigma> (Symmetric m1 m2) = Symmetric (sapply_msg \<sigma> m1) (sapply_msg \<sigma> m2)"
  "sapply_msg \<sigma> (Public m1 m2) = Public (sapply_msg \<sigma> m1) (sapply_msg \<sigma> m2)"
  "sapply_msg \<sigma> (Signature m1 m2) = Signature (sapply_msg \<sigma> m1) (sapply_msg \<sigma> m2)"
  by (simp_all add: sapply_msg_def)

fun sapply_eq_msg :: "subst_msg \<Rightarrow> equation_msg \<Rightarrow> equation_msg" where
  "sapply_eq_msg \<sigma> e = (sapply_msg \<sigma> (fst e), sapply_msg \<sigma> (snd e))"

fun sapply_eqs_msg :: "subst_msg \<Rightarrow> equations_msg \<Rightarrow> equations_msg" where
  "sapply_eqs_msg \<sigma> es = map (sapply_eq_msg \<sigma>) es"

(*Maybe scomp should be done the same way as the others*)
fun scomp_msg ::  "subst_msg \<Rightarrow> subst_msg \<Rightarrow> subst_msg" where
  "scomp_msg \<sigma> \<tau> = (\<lambda> x. sapply_msg \<sigma> (\<tau> x))"

fun scomp_lifted_msg :: "subst_msg option \<Rightarrow> subst_msg \<Rightarrow> subst_msg option" where
  "scomp_lifted_msg None \<tau> = None"
| "scomp_lifted_msg (Some \<sigma>) \<tau> = Some (scomp_msg \<sigma> \<tau>)"

definition unifies_msg :: "subst_msg \<Rightarrow> equation_msg \<Rightarrow> bool" where
  "unifies_msg \<sigma> e = unifies (embed \<circ> \<sigma>) (embed_eq e)"

lemma unifies_msg_simps:
  "unifies_msg \<sigma> e \<longleftrightarrow> (sapply_msg \<sigma> (fst e) = sapply_msg \<sigma> (snd e))"
  by (simp add: unifies_def unifies_msg_def sapply_msg_def msg_of_term_inject wf_term_sapply)

definition unifiess_msg :: "subst_msg \<Rightarrow> equations_msg \<Rightarrow> bool" where
  "unifiess_msg \<sigma> es \<longleftrightarrow> (\<forall> e \<in> set es. unifies_msg \<sigma> e)"

(* We might need to transfer some helper theorems about unify*)
definition unify_msg :: "equations_msg \<Rightarrow> subst_msg option" where
  "unify_msg U = map_option  (\<lambda> \<sigma>. msg_of_term \<circ> \<sigma>) (unify (embed_eqs U))"

text\<open>(e)\<close>
lemma i_msg: "unify_msg eqs = Some \<sigma> \<Longrightarrow> unifiess_msg \<sigma> eqs"
proof -
  assume "unify_msg eqs = Some \<sigma>"
  from \<open>unify_msg eqs = Some \<sigma>\<close> obtain \<sigma>' where "unify (embed_eqs eqs) = Some \<sigma>'" and "\<sigma> = msg_of_term \<circ> \<sigma>'" using unify_msg_def by auto
  have "wf_eqs arity (embed_eqs eqs)" by auto
  thm i[OF \<open>unify (embed_eqs eqs) = Some \<sigma>'\<close>] wf_subst_unify[OF \<open>unify (embed_eqs eqs) = Some \<sigma>'\<close> \<open>wf_eqs arity (embed_eqs eqs)\<close>] 
  then show ?thesis sorry
qed

text\<open>(f)\<close>
definition sdom_msg :: "subst_msg \<Rightarrow> string set" where
  "sdom_msg \<sigma> = sdom (embed \<circ> \<sigma>)"
lemma sdom_msg_simps:
  "sdom_msg \<sigma> = {x. \<sigma> x \<noteq> Variable x}"
  sorry

definition svran_msg :: "subst_msg \<Rightarrow> string set" where
  "svran_msg \<sigma> = svran (embed \<circ> \<sigma>)"
lemma svran_msg_simps:
  "svran_msg \<sigma> = (\<Union>x \<in> sdom_msg \<sigma>. fv_msg (\<sigma> x))"
  sorry

lemma lemma3_msg: "unify_msg U = Some \<sigma> \<Longrightarrow> 
                          fv_eqs_msg (sapply_eqs_msg \<sigma> U) \<subseteq> fv_eqs_msg U \<and> 
                          sdom_msg \<sigma> \<subseteq> fv_eqs_msg U \<and>
                          svran_msg \<sigma> \<subseteq> fv_eqs_msg U \<and>
                          sdom_msg \<sigma> \<inter> svran_msg \<sigma> = {}"
  sorry

end