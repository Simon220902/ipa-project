theory Term
  imports Main ipa_project
begin
(* by Simon Lykke Andersen {sxd682} & Rasmus Kiel {zch403} *)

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

fun msg_of_term_eq :: "(symbol, string) equation \<Rightarrow> equation_msg" where
  "msg_of_term_eq e = (msg_of_term (fst e), msg_of_term (snd e))"

fun msg_of_term_eqs ::"(symbol, string) equations \<Rightarrow> equations_msg" where
  "msg_of_term_eqs es = map msg_of_term_eq es"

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

lemma wf_subst_embed [simp]: "wf_subst arity (embed \<circ> \<sigma>)"
  by (simp add: wf_subst_def)
lemma msg_of_term_inject: "\<lbrakk>wf_term arity t1 ; wf_term arity t2 \<rbrakk> \<Longrightarrow> msg_of_term t1 = msg_of_term t2 \<longleftrightarrow> t1 = t2"
  using embed_msg_of_term by fastforce

lemma msg_of_term_embed_id[simp]: "msg_of_term \<circ> embed = id"
  by (rule ext) simp

lemma msg_of_term_eq_embed_eq_id[simp]: "msg_of_term_eq \<circ> embed_eq = id"
  by (rule ext) simp

lemma msg_of_term_eqs_embed_eqs_id[simp]: "msg_of_term_eqs \<circ> embed_eqs = id"
  using msg_of_term_eq_embed_eq_id by auto

lemma embed_msg_of_term_id_term: "wf_term arity t \<Longrightarrow> embed (msg_of_term t) = t"
  by simp

lemma embed_msg_of_term_id: "wf_subst arity \<sigma> \<Longrightarrow> embed \<circ> (msg_of_term \<circ> \<sigma>) = \<sigma>"
  by (rule ext) (simp add: wf_subst_def)

lemma embed_Var_is_Variable [simp]: "embed msg = Var x \<longleftrightarrow> msg = Variable x"
  by (cases msg) auto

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

definition fv_eq_msg ::  "equation_msg \<Rightarrow> string set" where
  "fv_eq_msg e = fv_eq (embed_eq e)"

lemma fv_eq_msg_simps[simp]: "fv_eq_msg e = (fv_msg (fst e)) \<union> (fv_msg (snd e))"
  by (simp add: fv_eq_msg_def fv_msg_def)

definition fv_eqs_msg ::  "equations_msg \<Rightarrow> string set" where
  "fv_eqs_msg es = fv_eqs (embed_eqs es)"

lemma fv_eqs_msg_simps[simp]: "fv_eqs_msg es = (\<Union>e \<in> set es. fv_eq_msg e)"
  by (simp add: fv_eqs_msg_def fv_msg_def)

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

definition sapply_eq_msg :: "subst_msg \<Rightarrow> equation_msg \<Rightarrow> equation_msg" where
  "sapply_eq_msg \<sigma> e = msg_of_term_eq (sapply_eq (embed \<circ> \<sigma>) (embed_eq e))"

lemma sapply_eq_msg_simps[simp]: "sapply_eq_msg \<sigma> e = (sapply_msg \<sigma> (fst e), sapply_msg \<sigma> (snd e))"
  by (simp add: sapply_eq_msg_def sapply_msg_def)

definition sapply_eqs_msg :: "subst_msg \<Rightarrow> equations_msg \<Rightarrow> equations_msg" where
  "sapply_eqs_msg \<sigma> es = msg_of_term_eqs (sapply_eqs (embed \<circ> \<sigma>) (embed_eqs es))"

lemma sapply_eqs_msg_simps[simp]: "sapply_eqs_msg \<sigma> es = map (sapply_eq_msg \<sigma>) es"
  by (simp add: sapply_eqs_msg_def sapply_msg_def)

definition scomp_msg ::  "subst_msg \<Rightarrow> subst_msg \<Rightarrow> subst_msg" where
  "scomp_msg \<sigma> \<tau> = msg_of_term \<circ> (scomp (embed \<circ> \<sigma>) (embed \<circ> \<tau>))"

lemma scomp_msg_simps[simp]: "scomp_msg \<sigma> \<tau> = (\<lambda> x. sapply_msg \<sigma> (\<tau> x))"
 using scomp_msg_def sapply_msg_def by auto

fun scomp_lifted_msg :: "subst_msg option \<Rightarrow> subst_msg \<Rightarrow> subst_msg option" where
  "scomp_lifted_msg None \<tau> = None"
| "scomp_lifted_msg (Some \<sigma>) \<tau> = Some (scomp_msg \<sigma> \<tau>)"

lemma fv_sapply_msg: "fv_msg (sapply_msg \<sigma> t) = (\<Union>x \<in> fv_msg t. fv_msg (\<sigma> x))"
  by (induction t) simp_all

lemma sapply_cong_msg:
  assumes "\<And>x. x \<in> fv_msg t \<Longrightarrow> \<sigma> x = \<tau> x"
  shows "sapply_msg \<sigma> t = sapply_msg \<tau> t"
  using assms by (induction t) auto

lemma scomp_sapply_msg: "(scomp_msg \<sigma> \<tau>) x = sapply_msg \<sigma> (\<tau> x)"
  using scomp_sapply by auto

lemma sapply_scomp_distrib_msg: "sapply_msg (scomp_msg \<sigma> \<tau>) t = sapply_msg \<sigma> (sapply_msg \<tau> t)"
  by (induction t) simp_all

lemma scomp_assoc_msg: "scomp_msg (scomp_msg \<sigma> \<tau>) \<rho> = scomp_msg \<sigma> (scomp_msg \<tau> \<rho>)"
  using sapply_scomp_distrib_msg by auto 

lemma Var_sapply_id_msg: "sapply_msg Variable t = t"
  by (induction t) simp_all

lemma Var_scomp_msg[simp]: "scomp_msg Variable \<sigma> = \<sigma>"
  by (simp add: Var_sapply_id_msg)

lemma scomp_Var_msg[simp]: "scomp_msg \<sigma> Variable = \<sigma>"
  by (simp add: Var_sapply_id_msg)

definition unifies_msg :: "subst_msg \<Rightarrow> equation_msg \<Rightarrow> bool" where
  "unifies_msg \<sigma> e = unifies (embed \<circ> \<sigma>) (embed_eq e)"

lemma unifies_msg_simps:
  "unifies_msg \<sigma> e \<longleftrightarrow> (sapply_msg \<sigma> (fst e) = sapply_msg \<sigma> (snd e))"
  by (simp add: unifies_def unifies_msg_def sapply_msg_def msg_of_term_inject wf_term_sapply)

definition unifiess_msg :: "subst_msg \<Rightarrow> equations_msg \<Rightarrow> bool" where
  "unifiess_msg \<sigma> es = unifiess (embed \<circ> \<sigma>) (embed_eqs es)"

lemma unifiess_msg_simps:
  "unifiess_msg \<sigma> es \<longleftrightarrow> (\<forall> e \<in> set es. unifies_msg \<sigma> e)"
  by (simp add: unifiess_msg_def unifies_msg_def unifiess_def)

(* We might need to transfer some helper theorems about unify*)
definition unify_msg :: "equations_msg \<Rightarrow> subst_msg option" where
  "unify_msg U = map_option  (\<lambda> \<sigma>. msg_of_term \<circ> \<sigma>) (unify (embed_eqs U))"

text\<open>(e)\<close>

lemma unify_msg_embed: "unify_msg U = Some \<sigma> \<Longrightarrow> unify (embed_eqs U) = Some (embed \<circ> \<sigma>)"
proof -
  assume "unify_msg U = Some \<sigma>"
  from \<open>unify_msg U = Some \<sigma>\<close> obtain \<sigma>' where "unify (embed_eqs U) = Some \<sigma>'" and "\<sigma> = msg_of_term \<circ> \<sigma>'" using unify_msg_def by auto
  have "wf_eqs arity (embed_eqs U)" by auto
  then have "wf_subst arity \<sigma>'" by (rule wf_subst_unify[OF \<open>unify (embed_eqs U) = Some \<sigma>'\<close>])
  then have "embed \<circ> (msg_of_term \<circ> \<sigma>') = \<sigma>'" by (rule embed_msg_of_term_id)
  then have "embed \<circ> \<sigma> = \<sigma>'" using \<open>\<sigma> = msg_of_term \<circ> \<sigma>'\<close> by simp 
  then show ?thesis using \<open>unify (embed_eqs U) = Some \<sigma>'\<close> by simp
qed

lemma i_msg: "unify_msg eqs = Some \<sigma> \<Longrightarrow> unifiess_msg \<sigma> eqs"
proof -
  assume "unify_msg eqs = Some \<sigma>"
  then have "unify (embed_eqs eqs) = Some (embed \<circ> \<sigma>)" by (rule unify_msg_embed)
  then have "unifiess (embed \<circ> \<sigma>) (embed_eqs eqs)" by (rule i)
  then show ?thesis by (simp add: unifiess_msg_def)
qed

text\<open>(f)\<close>
definition sdom_msg :: "subst_msg \<Rightarrow> string set" where
  "sdom_msg \<sigma> = sdom (embed \<circ> \<sigma>)"
lemma sdom_msg_simps:
  "sdom_msg \<sigma> = {x. \<sigma> x \<noteq> Variable x}"
  by (simp add: sdom_msg_def sdom_def)

definition svran_msg :: "subst_msg \<Rightarrow> string set" where
  "svran_msg \<sigma> = svran (embed \<circ> \<sigma>)"
lemma svran_msg_simps:
  "svran_msg \<sigma> = (\<Union>x \<in> sdom_msg \<sigma>. fv_msg (\<sigma> x))"
  by (simp add: svran_msg_def svran_def fv_msg_def sdom_msg_def)

lemma sdom_Var_msg[simp]: "sdom_msg Variable = {}"
  by (simp add: sdom_msg_simps)
lemma svran_Var_msg[simp]: "svran_msg Variable = {}"
  by (simp add: svran_msg_simps)


lemma fv_sapply_sdom_svran_msg: "x \<in> fv_msg (sapply_msg \<sigma> t) \<Longrightarrow> x \<in> fv_msg t - sdom_msg \<sigma> \<union> svran_msg \<sigma>"
proof -
  assume "x \<in> fv_msg (sapply_msg \<sigma> t)"
  then have "x \<in> fv (embed (msg_of_term ((embed \<circ> \<sigma>) \<cdot> (embed t))))" by (simp only: fv_msg_def sapply_msg_def)
  have "wf_term arity ((embed \<circ> \<sigma>) \<cdot> (embed t))" using  wf_term_embed wf_subst_embed  by (rule wf_term_sapply)
  have "x \<in> fv ((embed \<circ> \<sigma>) \<cdot> (embed t))" using \<open>x \<in> fv (embed (msg_of_term ((embed \<circ> \<sigma>) \<cdot> (embed t))))\<close> by (simp add: embed_msg_of_term_id_term[OF \<open>wf_term arity ((embed \<circ> \<sigma>) \<cdot> (embed t))\<close>])
  then have \<open>x \<in> fv (embed t) - sdom (embed \<circ> \<sigma>) \<union> svran (embed \<circ> \<sigma>)\<close> by (rule fv_sapply_sdom_svran)
  then show ?thesis using fv_msg_def sdom_msg_def svran_msg_def by simp
qed

lemma fv_sapply_sdom_svran_msg_subset: "fv_msg (sapply_msg \<sigma> t) \<subseteq> fv_msg t - sdom_msg \<sigma> \<union> svran_msg \<sigma>" using fv_sapply_sdom_svran_msg by auto

lemma embed_comp_Variable_upd [simp]: "embed \<circ> Variable(x := t) = Var(x := embed t)"
  by (simp add: fun_eq_iff)

lemma sdom_single_non_trivial_msg [simp]:
  assumes "t \<noteq> Variable x"
  shows "sdom_msg (Variable(x:=t)) = {x}"
proof -
  have nontriv: "embed t \<noteq> Var x" using assms by simp
  have "sdom_msg (Variable(x:=t)) = sdom (embed \<circ> Variable(x:=t))" by (simp only: sdom_msg_def)
  also have "\<dots> = sdom (Var(x := embed t))" by simp
  also have "\<dots> = {x}" using nontriv by (rule sdom_single_non_trivial)
  finally show ?thesis .
qed

lemma svran_single_non_trivial_msg [simp]:
  assumes "t \<noteq> Variable x"
  shows "svran_msg (Variable(x:=t)) = fv_msg t"
proof -
  have nontriv: "embed t \<noteq> Var x" using assms by simp
  have "svran_msg (Variable(x:=t)) = svran (embed \<circ> Variable(x:=t))" by (simp only: svran_msg_def)
  also have "\<dots> = svran (Var(x := embed t))" by simp
  also have "\<dots> = fv (embed t)" using nontriv by (rule svran_single_non_trivial)
  finally show ?thesis by (simp add: fv_msg_def)
qed

lemma embed_msg_of_term_sapply_eq: "wf_subst arity \<sigma> \<Longrightarrow> embed_eq (msg_of_term_eq (sapply_eq \<sigma> (embed_eq e))) = sapply_eq \<sigma> (embed_eq e)"
  by (simp add: wf_term_sapply)

lemma swap_embed_sapply_eqs: "embed_eqs (sapply_eqs_msg \<sigma> U) = sapply_eqs (embed \<circ> \<sigma>) (embed_eqs U)"
proof -
  have "embed_eqs (sapply_eqs_msg \<sigma> U) = map (embed_eq \<circ> (sapply_eq_msg \<sigma>)) U" by simp
  also have "\<dots> = map (embed_eq \<circ> msg_of_term_eq \<circ> (sapply_eq (embed \<circ> \<sigma>)) \<circ> embed_eq)  U" using sapply_eq_msg_def by simp
  also have "\<dots> = map ((sapply_eq (embed \<circ> \<sigma>)) \<circ> embed_eq)  U" using embed_msg_of_term_sapply_eq[OF wf_subst_embed[of \<sigma>]] by simp
  finally show ?thesis by auto
qed

lemma lemma3_msg: "unify_msg U = Some \<sigma> \<Longrightarrow>
                          fv_eqs_msg (sapply_eqs_msg \<sigma> U) \<subseteq> fv_eqs_msg U \<and> 
                          sdom_msg \<sigma> \<subseteq> fv_eqs_msg U \<and>
                          svran_msg \<sigma> \<subseteq> fv_eqs_msg U \<and>
                          sdom_msg \<sigma> \<inter> svran_msg \<sigma> = {}"
proof -
  assume "unify_msg U = Some \<sigma>"
  then have "unify (embed_eqs U) = Some (embed \<circ> \<sigma>)" by (rule unify_msg_embed)

  have "fv_eqs (sapply_eqs (embed \<circ> \<sigma>) (embed_eqs U)) \<subseteq> fv_eqs (embed_eqs U) \<and> sdom (embed \<circ> \<sigma>) \<subseteq> fv_eqs (embed_eqs U) \<and> svran (embed \<circ> \<sigma>) \<subseteq> fv_eqs (embed_eqs U) \<and> sdom (embed \<circ> \<sigma>) \<inter> svran (embed \<circ> \<sigma>) = {}" using \<open>unify (embed_eqs U) = Some (embed \<circ> \<sigma>)\<close>  by (rule lemma3) 
  then have "fv_eqs (sapply_eqs(embed \<circ> \<sigma>) (embed_eqs U)) \<subseteq> fv_eqs (embed_eqs U)"
        and "sdom (embed \<circ> \<sigma>) \<subseteq> fv_eqs (embed_eqs U)"
        and "svran(embed \<circ> \<sigma>) \<subseteq> fv_eqs (embed_eqs U)"
        and "sdom (embed \<circ> \<sigma>) \<inter> svran (embed \<circ> \<sigma>) = {}" by auto

  have part1: "fv_eqs_msg (sapply_eqs_msg \<sigma> U) \<subseteq> fv_eqs_msg U"
  proof -
    have "fv_eqs (sapply_eqs (embed \<circ> \<sigma>) (embed_eqs U)) \<subseteq> fv_eqs_msg U" using \<open>fv_eqs (sapply_eqs (embed \<circ> \<sigma>) (embed_eqs U)) \<subseteq> fv_eqs (embed_eqs U)\<close> by (simp only: fv_eqs_msg_def)
    have "fv_eqs_msg (sapply_eqs_msg \<sigma> U) = fv_eqs (embed_eqs (sapply_eqs_msg \<sigma> U))" by (simp only: fv_eqs_msg_def)
    also have "\<dots> = fv_eqs (embed_eqs (msg_of_term_eqs (sapply_eqs (embed \<circ> \<sigma>) (embed_eqs U))))" by (simp only: sapply_eqs_msg_def)
    also have "\<dots> =  fv_eqs (embed_eqs (msg_of_term_eqs (embed_eqs (sapply_eqs_msg \<sigma> U))))" using swap_embed_sapply_eqs by simp
    also have "\<dots> = fv_eqs (embed_eqs (sapply_eqs_msg \<sigma> U))" by simp
    also have "\<dots> = fv_eqs (sapply_eqs (embed \<circ> \<sigma>) (embed_eqs U))" using swap_embed_sapply_eqs by simp
    also have "\<dots> \<subseteq> fv_eqs_msg U" using \<open>fv_eqs (sapply_eqs (embed \<circ> \<sigma>) (embed_eqs U)) \<subseteq> fv_eqs_msg U\<close> by simp
    finally show ?thesis .
  qed

  have part2: "sdom_msg \<sigma> \<subseteq> fv_eqs_msg U"
    using \<open>sdom (embed \<circ> \<sigma>) \<subseteq> fv_eqs (embed_eqs U)\<close> fv_eqs_msg_def sdom_msg_def unify_msg_embed by auto
  
  have part3: "svran_msg \<sigma> \<subseteq> fv_eqs_msg U"
    using \<open>svran (Term.embed \<circ> \<sigma>) \<subseteq> fv_eqs (embed_eqs U)\<close> fv_eqs_msg_def svran_msg_def by auto

  have part4: "sdom_msg \<sigma> \<inter> svran_msg \<sigma> = {}"
    using \<open>sdom (Term.embed \<circ> \<sigma>) \<inter> svran (Term.embed \<circ> \<sigma>) = {}\<close> svran_msg_def sdom_msg_def by simp
  
  show ?thesis using part1 part2 part3 part4 by auto
qed
end