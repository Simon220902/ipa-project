theory ipa_project
imports Main
begin

text \<open>Assignment 1\<close>

datatype ('f,'v) "term" = Var 'v | Fun 'f "('f,'v) term list"

text \<open>(a)\<close>
fun fv :: "('f,'v) term \<Rightarrow> 'v set" where
  "fv (Var v) = {v}"
| "fv (Fun _ ts) = (\<Union>t \<in> list.set ts. fv t)"

text \<open>(b)\<close>
type_synonym ('f,'v) "subst" = "'v \<Rightarrow> ('f,'v) term"

fun sapply :: "('f,'v) subst \<Rightarrow> ('f,'v) term \<Rightarrow> ('f,'v) term" (infixr "\<cdot>" 67) where
  "sapply \<sigma> (Var x) = \<sigma> x"
| "sapply \<sigma> (Fun f ts) = Fun f (map (sapply \<sigma>) ts)"

fun scomp ::  "('f,'v) subst \<Rightarrow> ('f,'v) subst \<Rightarrow> ('f,'v) subst" (infixl "\<circ>\<^sub>S" 75) where
  "scomp \<sigma> \<tau> = (\<lambda> x. sapply \<sigma> (\<tau> x))"

text \<open>(c)\<close>

lemma fv_sapply: "fv (\<sigma> \<cdot> t) = (\<Union>x \<in> fv t. fv (\<sigma> x))"
  by (induction t) simp_all

lemma sapply_cong:
  assumes "\<And>x. x \<in> fv t \<Longrightarrow> \<sigma> x = \<tau> x"
  shows "\<sigma> \<cdot> t = \<tau> \<cdot> t"
  using assms
proof(induction t)
  case (Var x)
  thm Var.prems
  have "x \<in> fv (Var x)" by simp
  then have "\<sigma> x = \<tau> x" using Var.prems by simp
  
  have "\<sigma> \<cdot> (Var x) = \<sigma> x" by simp
  also have "\<dots> = \<tau> x" by fact
  also have "\<dots> = \<tau> \<cdot> (Var x)" by simp
  finally show ?case by assumption
next
  case (Fun f ts)
  thm map_cong
  thm map_cong[OF refl]
  thm list.map_cong0
  thm Fun.IH
  thm Fun.prems
  have maps_sapply_equal: "map (sapply \<sigma>) ts = map (sapply \<tau>) ts"
  proof(rule map_cong[OF refl])
    fix t
    assume t_in_ts: "t \<in> set ts"
    show "\<sigma> \<cdot> t = \<tau> \<cdot> t"
    proof(rule Fun.IH[OF t_in_ts])
      fix x
      assume x_in_fv_t: "x \<in> fv t"
      from t_in_ts x_in_fv_t have "x \<in> \<Union> (fv ` set ts)" by (rule UN_I)
      then have "x \<in> fv (Fun f ts)" by simp
      then show "\<sigma> x = \<tau> x" by (rule Fun.prems)
    qed
  qed
  have "\<sigma> \<cdot> (Fun f ts) = Fun f (map (sapply \<sigma>) ts)" by (simp only: sapply.simps(2))
  also have "... =  Fun f (map (sapply \<tau>) ts)" by (simp only: maps_sapply_equal)
  finally show ?case by (simp only: sapply.simps(2)) 
qed


lemma scomp_sapply: "(\<sigma> \<circ>\<^sub>S \<tau>) x = \<sigma> \<cdot> (\<tau> x)"
proof -
  have "(\<sigma> \<circ>\<^sub>S \<tau>) x = (\<lambda> x. sapply \<sigma> (\<tau> x)) x" by (simp only: scomp.simps(1))
  then show ?thesis by simp
qed

lemma sapply_scomp_distrib: "(\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t = \<sigma> \<cdot> (\<tau> \<cdot> t)"
(*  by (induction t) simp_all*)
proof(induction t)
  case (Var x)
  have "(\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> (Var x) = (\<sigma> \<circ>\<^sub>S \<tau>) x" by (simp only: sapply.simps(1))
  also have "\<dots> = \<sigma> \<cdot> (\<tau> x)" by (simp only: scomp_sapply)
  also have "\<dots> = \<sigma> \<cdot> (\<tau> \<cdot> (Var x))" by (simp only: sapply.simps(1))
  finally show ?case.
next
  case (Fun f ts)
  thm map_cong
  have maps_sapply_equal: "map ((\<cdot>) (\<sigma> \<circ>\<^sub>S \<tau>)) ts = map (((\<cdot>) \<sigma>) \<circ> ((\<cdot>) \<tau>)) ts"
  proof(rule map_cong[OF refl])
    fix t
    assume t_in_ts: "t \<in> set ts"
    from t_in_ts have "\<sigma> \<circ>\<^sub>S \<tau> \<cdot> t = \<sigma> \<cdot> \<tau> \<cdot> t" by (rule Fun.IH)
    also have "\<dots> = ((\<cdot>) \<sigma> \<circ> (\<cdot>) \<tau>) t" by simp
    finally show "\<sigma> \<circ>\<^sub>S \<tau> \<cdot> t = ((\<cdot>) \<sigma> \<circ> (\<cdot>) \<tau>) t" by assumption
  qed
  have "(\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> (Fun f ts) = Fun f (map ((\<cdot>) (\<sigma> \<circ>\<^sub>S \<tau>)) ts)" by (simp only: sapply.simps(2))
  also have "\<dots> = Fun f (map (((\<cdot>) \<sigma>) \<circ> ((\<cdot>) \<tau>)) ts)" by (simp only: maps_sapply_equal)
  also have "\<dots> = Fun f (map ((\<cdot>) \<sigma>) (map ((\<cdot>) \<tau>) ts))" by (simp only: map_map)
  also have "\<dots> = \<sigma> \<cdot> (Fun f (map ((\<cdot>) \<tau>) ts))" by (simp only: sapply.simps(2))
  also have "\<dots> = \<sigma> \<cdot> \<tau> \<cdot> (Fun f ts)" by (simp only: sapply.simps(2))
  finally show ?case.
qed

lemma scomp_assoc: "(\<sigma> \<circ>\<^sub>S \<tau>) \<circ>\<^sub>S \<rho> = \<sigma> \<circ>\<^sub>S (\<tau> \<circ>\<^sub>S \<rho>)"
proof -
  have  "(\<sigma> \<circ>\<^sub>S \<tau>) \<circ>\<^sub>S \<rho> = (\<lambda> x.(\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> (\<rho> x))" by (simp only: scomp.simps) 
  also have "\<dots> = (\<lambda> x. \<sigma> \<cdot> (\<tau> \<cdot> (\<rho> x)))" by (simp only: sapply_scomp_distrib)
  also have "\<dots> = \<sigma> \<circ>\<^sub>S (\<lambda> y. \<tau> \<cdot> (\<rho> y))" by simp
  also have "\<dots> = \<sigma> \<circ>\<^sub>S (\<tau> \<circ>\<^sub>S \<rho>)" by (simp only: scomp.simps)
  finally show ?thesis.
qed

lemma scomp_Var[simp]: "\<sigma> \<circ>\<^sub>S Var = \<sigma>"
proof -
  have "\<sigma> \<circ>\<^sub>S Var = (\<lambda> x. \<sigma> \<cdot> (Var x))" by (simp only: scomp.simps)
  also have "\<dots> = (\<lambda> x. \<sigma> x)" by (simp only: sapply.simps)
  finally show ?thesis.
qed

lemma Var_sapply_id: "Var \<cdot> t = t"
proof(induction t)
  case (Var x)
  then show ?case by (simp only: sapply.simps(1))
next
  case (Fun f ts)
  have map_sapply_var_id: "map ((\<cdot>) Var) ts = ts"
  proof(rule map_idI)
    fix t
    assume t_in_ts: "t \<in> set ts"
    from t_in_ts show "Var \<cdot> t = t" by (rule Fun.IH)
  qed

  have "Var \<cdot> (Fun f ts) = Fun f (map ((\<cdot>) Var) ts)" by (simp only: sapply.simps(2))
  also have "\<dots> = Fun f ts" by (simp only: map_sapply_var_id)
  finally show ?case.
qed


lemma Var_scomp[simp]: "Var \<circ>\<^sub>S \<sigma> = \<sigma>"
proof -
  have "Var \<circ>\<^sub>S \<sigma> = (\<lambda> x. Var \<cdot> (\<sigma> x))" by (simp only: scomp.simps)
  also have "\<dots> = (\<lambda> x. \<sigma> x)" by (simp only: Var_sapply_id)
  finally show ?thesis .
qed

text \<open>(d)\<close>
definition sdom :: "('f,'v) subst \<Rightarrow> 'v set" where
  "sdom \<sigma> = {x. \<sigma> x \<noteq> Var x}"

definition svran :: "('f,'v) subst \<Rightarrow> 'v set" where
  "svran \<sigma> = (\<Union>x \<in> sdom \<sigma>. fv (\<sigma> x))"

lemma sdom_Var[simp]: "sdom Var = {}"
by (simp add: sdom_def)

lemma svran_Var[simp]: "svran Var = {}"
by (simp add: svran_def)

lemma sdom_single_non_trivial [simp]:
  assumes "t \<noteq> Var x"
  shows "sdom (Var(x:=t)) = {x}"
proof -
  have "sdom (Var(x:=t)) = {y. (Var(x:=t)) y \<noteq> Var y}" by (simp only: sdom_def)
  also have "... = {y. (if y = x then t else Var y) \<noteq> Var y}" by simp
  finally show ?thesis using assms by simp
qed

lemma svran_single_non_trivial [simp]:
  assumes "t \<noteq> Var x"
  shows "svran (Var(x:=t)) = fv t"
proof -
  have "svran (Var(x:=t)) = (\<Union>z \<in> sdom (Var(x:=t)). fv ((Var(x:=t)) z))" by (simp only: svran_def)
  also have "... = (\<Union>z \<in> {x}. fv ((Var(x:=t)) z))" using assms by simp
  also have "... = fv ((Var(x:=t)) x)" by simp
  also have "... = fv t" by simp
  finally show ?thesis .
qed

lemma fv_sapply_sdom_svran: "x \<in> fv (\<sigma> \<cdot> t) \<Longrightarrow> x \<in> (fv t - sdom \<sigma>) \<union> svran \<sigma>"
proof (induction t)
  case (Var x')
  then show ?case (*by (cases "x' \<in> sdom \<sigma>") (auto simp: sdom_def svran_def)*)
  proof (cases "x' \<in> sdom \<sigma>")
    case True
    have "x \<in> fv (\<sigma> x')" 
      using \<open>x \<in> fv (\<sigma> \<cdot> Var x')\<close> by (simp only: sapply.simps)
    have "x \<in> (\<Union>y \<in> sdom \<sigma>. fv (\<sigma> y))" 
      using \<open>x' \<in> sdom \<sigma>\<close> \<open>x \<in> fv (\<sigma> x')\<close> by (rule UN_I)
    then have "x \<in> svran \<sigma>" by (simp only: svran_def)
    then show ?thesis by (rule UnI2)
  next
    case False
    have "\<sigma> x' = Var x'" 
      using \<open>x' \<notin> sdom \<sigma>\<close> by (simp add: sdom_def)
    have "x \<in> fv (Var x')" 
      using \<open>x \<in> fv (\<sigma> \<cdot> Var x')\<close> \<open>\<sigma> x' = Var x'\<close> by simp
    have "x = x'" 
      using \<open>\<sigma> x' = Var x'\<close> \<open>x \<in> fv (Var x')\<close>by simp
    have "x \<notin> sdom \<sigma>" 
      using \<open>x = x'\<close> \<open>x' \<notin> sdom \<sigma>\<close> by simp
    have "x \<in> fv (Var x') - sdom \<sigma>" 
      using \<open>x \<in> fv (Var x')\<close> \<open>x \<notin> sdom \<sigma>\<close> by (rule DiffI)
    then show ?thesis by (rule UnI1)
  qed
next
  case (Fun f ts)
  have "x \<in> (\<Union>s \<in> set ts. fv (\<sigma> \<cdot> s))" 
    using \<open>x \<in> fv (\<sigma> \<cdot> Fun f ts)\<close> by simp
  show ?case using \<open>x \<in> (\<Union>s \<in> set ts. fv (\<sigma> \<cdot> s))\<close>
  proof (rule UN_E)
    fix s
    assume "s \<in> set ts"
    assume "x \<in> fv (\<sigma> \<cdot> s)"
    have x_in: "x \<in> fv s - sdom \<sigma> \<union> svran \<sigma>"
      using \<open>s \<in> set ts\<close> \<open>x \<in> fv (\<sigma> \<cdot> s)\<close> by (rule Fun.IH)
    show ?case
    proof (rule UnE[OF x_in])
      assume "x \<in> fv s - sdom \<sigma>"
      have "x \<in> fv s" 
        using \<open>x \<in> fv s - sdom \<sigma>\<close> by (rule DiffD1)
      have "x \<notin> sdom \<sigma>"
        using \<open>x \<in> fv s - sdom \<sigma>\<close> by (simp add: DiffD2)
      have "fv s \<subseteq> fv (Fun f ts)" 
        using \<open>s \<in> set ts\<close> by (simp add: UN_upper)
      have "x \<in> fv (Fun f ts)" 
        using \<open>x \<in> fv s\<close> \<open>fv s \<subseteq> fv (Fun f ts)\<close> by (rule set_rev_mp)
      have "x \<in> fv (Fun f ts) - sdom \<sigma>" 
        using \<open>x \<in> fv (Fun f ts)\<close> \<open>x \<notin> sdom \<sigma>\<close> by (rule DiffI)
      then show ?thesis by (rule UnI1)
    next
      assume "x \<in> svran \<sigma>"
      show ?thesis using \<open>x \<in> svran \<sigma>\<close> by (rule UnI2)
      qed
  qed
qed 

lemma sdom_scomp: "sdom (\<sigma> \<circ>\<^sub>S \<tau>) \<subseteq> sdom \<sigma>\<union> sdom \<tau>"
proof (rule subsetI)
  fix x
  assume "x \<in> sdom (\<sigma> \<circ>\<^sub>S \<tau>)"
  show "x \<in> sdom \<sigma> \<union> sdom \<tau>"
  proof (cases "x \<in> sdom \<tau>")
    case True
    then show ?thesis by (rule UnI2)
  next
    case False
    have "x \<in> sdom \<sigma>" using \<open>x \<in> sdom (\<sigma> \<circ>\<^sub>S \<tau>)\<close> False by (simp add: sdom_def)
    then show ?thesis by (rule UnI1)
  qed
qed

(* TODO: Go back to this (simon note: maybe try nested cases about svran on either... this should also be able to give contradiction, though maybe in an easier format to extract a helper lemma)*)
lemma svran_scomp: "svran (\<sigma> \<circ>\<^sub>S \<tau>) \<subseteq> svran \<sigma>\<union> svran \<tau>"
proof (rule subsetI)
  fix y
  assume "y \<in> svran (\<sigma> \<circ>\<^sub>S \<tau>)"
  have "y \<in> (\<Union>x \<in> sdom (\<sigma> \<circ>\<^sub>S \<tau>). fv ((\<sigma> \<circ>\<^sub>S \<tau>) x))" 
    using \<open>y \<in> svran (\<sigma> \<circ>\<^sub>S \<tau>)\<close> by (simp add: svran_def)
  then show "y \<in> svran \<sigma>\<union> svran \<tau>"
  proof (rule UN_E)
    fix x
    assume x_dom: "x \<in> sdom (\<sigma> \<circ>\<^sub>S \<tau>)"
    assume "y \<in> fv ((\<sigma> \<circ>\<^sub>S \<tau>) x)"
    have "y \<in> fv (\<sigma> \<cdot> (\<tau> x))" using \<open>y \<in> fv ((\<sigma> \<circ>\<^sub>S \<tau>) x)\<close> by simp
    have "y \<in> (fv (\<tau> x) - sdom \<sigma>) \<union> svran \<sigma>" using \<open>y \<in> fv (\<sigma> \<cdot> (\<tau> x))\<close> by (simp only: fv_sapply_sdom_svran)
    then show ?thesis
    proof (rule UnE)
      assume "y \<in> svran \<sigma>"
      then show ?thesis by (rule UnI1)
    next
      assume y_rest: "y \<in> fv (\<tau> x) - sdom \<sigma>"
      from y_rest have y_fv: "y \<in> fv (\<tau> x)" by (rule DiffD1)
      from y_rest have y_nd: "y \<notin> sdom \<sigma>" by simp
      show ?thesis
      proof (cases "x \<in> sdom \<tau>")
        case True
        from True y_fv have "y \<in> (\<Union>z \<in> sdom \<tau>. fv (\<tau> z))" by (rule UN_I)
        then have "y \<in> svran \<tau>" by (simp only: svran_def)
        then show ?thesis by (rule UnI2)
      next
        case False
        from False have \<tau>x: "\<tau> x = Var x" by (simp add: sdom_def)
        from y_fv have "y = x" by (simp only: \<tau>x fv.simps singleton_iff)
        with y_nd have x_nd: "x \<notin> sdom \<sigma>" by simp
        have comp_x: "(\<sigma> \<circ>\<^sub>S \<tau>) x = \<sigma> x" using \<tau>x by simp
        from x_dom have "(\<sigma> \<circ>\<^sub>S \<tau>) x \<noteq> Var x" by (simp add: sdom_def)
        with comp_x have "\<sigma> x \<noteq> Var x" by simp
        then have x_d: "x \<in> sdom \<sigma>" by (simp add: sdom_def)
        from x_nd x_d show ?thesis by (rule notE)
      qed
    qed
  qed
qed

text \<open>Assignment 2\<close>
type_synonym ('f, 'v) "equation" = "('f, 'v) term \<times> ('f, 'v) term"

type_synonym ('f, 'v) "equations" = "('f, 'v) equation list"

fun fv_eq :: "('f,'v) equation \<Rightarrow> 'v set" where
  "fv_eq (t1, t2) = fv t1 \<union> fv t2"
fun fv_eqs :: "('f,'v) equations \<Rightarrow> 'v set" where
  "fv_eqs es = (\<Union>e \<in> (list.set es). fv_eq e)"

fun sapply_eq :: "('f,'v) subst \<Rightarrow> ('f,'v) equation \<Rightarrow> ('f,'v) equation" where
  "sapply_eq \<sigma> (t1, t2) = (\<sigma> \<cdot> t1, \<sigma> \<cdot> t2)"
fun sapply_eqs :: "('f,'v) subst \<Rightarrow> ('f,'v) equations \<Rightarrow> ('f,'v) equations" where
  "sapply_eqs \<sigma> es = map (sapply_eq \<sigma>) es"

text \<open>(a)\<close>
lemma fv_eq_sapply: "fv_eq (sapply_eq \<sigma> e) = (\<Union>x \<in> fv_eq e. fv (\<sigma> x))"
proof -
  obtain t1 t2 where "e = (t1, t2)" by (rule prod.exhaust)
  then have "fv_eq (sapply_eq \<sigma> (t1, t2)) = fv (\<sigma> \<cdot> t1) \<union>  fv (\<sigma> \<cdot> t2)" by simp
  also have "... = (\<Union>x \<in> fv t1. fv (\<sigma> x)) \<union> (\<Union>x \<in> fv t2. fv (\<sigma> x))" by (simp add: fv_sapply)
  also have "... =  (\<Union>x \<in> fv t1 \<union> fv t2. fv (\<sigma> x))" by simp
  finally show ?thesis by (simp only: \<open>e = (t1, t2)\<close> fv_eq.simps)
qed

lemma fv_eqs_sapply: "fv_eqs (sapply_eqs \<sigma> es) = (\<Union>x \<in> fv_eqs es. fv (\<sigma> x))"
proof -
  have "fv_eqs (sapply_eqs \<sigma> es) = (\<Union>e \<in> (list.set (map (sapply_eq \<sigma>) es)). fv_eq e)" by simp
  also have "... = (\<Union>e \<in> (list.set es). fv_eq (sapply_eq \<sigma> e))" by simp
  also have "... = (\<Union>e \<in> (list.set es).(\<Union>x \<in> fv_eq e. fv (\<sigma> x)))" by (simp add: fv_eq_sapply)
  finally show ?thesis by simp
qed

lemma sapply_eq_scomp_distrib: "sapply_eq (\<sigma> \<circ>\<^sub>S \<tau>) e = sapply_eq \<sigma> (sapply_eq \<tau> e)"
proof(cases e)
  case (Pair t1 t2)
  thm Pair
  have "sapply_eq (\<sigma> \<circ>\<^sub>S \<tau>) e = ((\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t1,  (\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t2)" by (simp add: Pair)
  also have "\<dots> = (\<sigma> \<cdot> (\<tau> \<cdot> t1),  \<sigma> \<cdot> (\<tau> \<cdot> t2))"  by (simp only: sapply_scomp_distrib)
  also have "\<dots> = sapply_eq \<sigma> (\<tau> \<cdot> t1, \<tau> \<cdot> t2)" by simp
  also have "\<dots> = sapply_eq \<sigma> (sapply_eq \<tau> (t1, t2))" by simp
  finally show ?thesis by (simp only: Pair)
qed

lemma sapply_eqs_scomp_distrib: "sapply_eqs (\<sigma> \<circ>\<^sub>S \<tau>) es = sapply_eqs \<sigma> (sapply_eqs \<tau> es)"
proof -
  have map_eq: "map (\<lambda> e. sapply_eq (\<sigma> \<circ>\<^sub>S \<tau>) e) es = map (\<lambda> e. sapply_eq \<sigma> (sapply_eq \<tau> e)) es"
  proof(rule list.map_cong0)
    fix x
    assume "x \<in> set es"
    show "sapply_eq (\<sigma> \<circ>\<^sub>S \<tau>) x = sapply_eq \<sigma> (sapply_eq \<tau> x)" by (simp only: sapply_eq_scomp_distrib)
  qed
  have "sapply_eqs (\<sigma> \<circ>\<^sub>S \<tau>) es = map (\<lambda> e. sapply_eq (\<sigma> \<circ>\<^sub>S \<tau>) e) es" by simp
  also have "\<dots> = map (\<lambda> e. sapply_eq \<sigma> (sapply_eq \<tau> e)) es" by (simp only: map_eq)
  also have "\<dots> = map (sapply_eq \<sigma>) (map (sapply_eq \<tau>) es)" by simp
  finally show ?thesis by simp
qed

text \<open>(b)\<close>
definition unifies :: "('f,'v) subst \<Rightarrow> ('f,'v) equation \<Rightarrow> bool" where
  "unifies \<sigma> e \<longleftrightarrow> \<sigma> \<cdot> (fst e) = \<sigma> \<cdot> (snd e)"

definition unifiess :: "('f,'v) subst \<Rightarrow> ('f,'v) equations \<Rightarrow> bool" where
  "unifiess \<sigma> es \<longleftrightarrow> (\<forall> e \<in> set es. unifies \<sigma> e)"

definition is_mgu :: "('f,'v) subst \<Rightarrow> ('f,'v) equations \<Rightarrow> bool" where
  "is_mgu \<sigma> es \<longleftrightarrow> unifiess \<sigma> es \<and> (\<forall> \<tau>. unifiess \<tau> es \<longrightarrow> (\<exists> \<rho>. \<tau> = \<rho> \<circ>\<^sub>S \<sigma>))"

text \<open>(c)\<close>
lemma unifies_sapply_eq:
  "unifies \<sigma> (sapply_eq \<tau> eq) \<longleftrightarrow> unifies (\<sigma> \<circ>\<^sub>S \<tau>) eq"
proof(cases eq)
  case (Pair t1 t2)
  thm Pair
  have "unifies \<sigma> (sapply_eq \<tau> eq) \<longleftrightarrow> (\<sigma> \<cdot> (fst (sapply_eq \<tau> eq)) =  \<sigma> \<cdot> (snd (sapply_eq \<tau> eq)))" by (simp only: unifies_def)
  also have "\<dots> \<longleftrightarrow>  (fst (sapply_eq \<sigma> (sapply_eq \<tau> eq)) =  snd (sapply_eq \<sigma> (sapply_eq \<tau> eq)))"  by (simp add: Pair)
  also have "\<dots> \<longleftrightarrow> (fst (sapply_eq (\<sigma> \<circ>\<^sub>S \<tau>) eq) = snd (sapply_eq (\<sigma> \<circ>\<^sub>S \<tau>) eq))" by (simp only: sapply_eq_scomp_distrib) 
  also have "\<dots> \<longleftrightarrow> (fst ((\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t1, (\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t2) =  snd  ((\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t1, (\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t2))" by (simp only: sapply_eq.simps Pair)
  also have "\<dots> \<longleftrightarrow> ((\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> (fst eq) = (\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> (snd eq))" by (simp add: Pair)
  finally show ?thesis by (simp only: unifies_def)
qed

lemma unifiess_sapply_eqs:
  "unifiess \<sigma> (sapply_eqs \<tau> eqs) \<longleftrightarrow> unifiess  (\<sigma> \<circ>\<^sub>S \<tau>) eqs"
proof -
  have "unifiess \<sigma> (sapply_eqs \<tau> eqs) \<longleftrightarrow> unifiess \<sigma> (map (sapply_eq \<tau>) eqs)" by simp
  also have "\<dots> \<longleftrightarrow> (\<forall> eq \<in> set (map (sapply_eq \<tau>) eqs). unifies \<sigma> eq)" by (simp only: unifiess_def)
  also have "\<dots> \<longleftrightarrow>  (\<forall> eq \<in> set eqs. unifies \<sigma> (sapply_eq \<tau> eq))" by simp
  also have "\<dots> \<longleftrightarrow>  (\<forall> eq \<in> set eqs. unifies (\<sigma> \<circ>\<^sub>S \<tau>) eq)" by (simp only: unifies_sapply_eq)
  finally show ?thesis by (simp only: unifiess_def)
qed

text \<open>Assignment 3\<close>

text \<open>(a)\<close>

fun scomp_lifted :: "('f,'v) subst option \<Rightarrow> ('f,'v) subst \<Rightarrow> ('f,'v) subst option" (infixl "\<circ>\<^sub>S\<^sup>\<bottom>" 75) where
  "scomp_lifted None \<tau> = None"
| "scomp_lifted (Some \<sigma>) \<tau> = Some (\<sigma> \<circ>\<^sub>S \<tau>)"

lemma scomp_lifted_some: "m \<circ>\<^sub>S\<^sup>\<bottom> \<tau> = Some \<sigma> \<Longrightarrow> \<exists> \<sigma>'. m = Some \<sigma>' \<and> \<sigma> = \<sigma>' \<circ>\<^sub>S \<tau>"
proof -
  assume "m \<circ>\<^sub>S\<^sup>\<bottom> \<tau> = Some \<sigma>"
  then show ?thesis
  proof (cases m)
    case None
    then show ?thesis using \<open>m \<circ>\<^sub>S\<^sup>\<bottom> \<tau> = Some \<sigma>\<close> by simp
  next
    case (Some \<sigma>')
    then show ?thesis using \<open>m \<circ>\<^sub>S\<^sup>\<bottom> \<tau> = Some \<sigma>\<close> by simp
  qed
qed

function (sequential) unify :: "('f,'v) equations \<Rightarrow> ('f,'v) subst option" where
  "unify [] = Some Var"
| "unify ((Var x,t) # U') =
     (if (x \<notin> fv t)
      then unify (sapply_eqs (Var(x := t)) U') \<circ>\<^sub>S\<^sup>\<bottom> Var(x := t)
      else if (Var x = t)
      then unify U'
      else None)"
| "unify ((Fun f ts, Var x) # U') = unify (U' @ [(Var x, Fun f ts)])"
| "unify ((Fun f1 ts1, Fun f2 ts2)#U') =
     (if ((f1 = f2) \<and> ((length ts1) = (length ts2)))
      then unify (U' @ (zip ts1 ts2))
      else None)"
  by pat_completeness auto

(* Number of variables in U *)
definition \<chi>\<^sub>1 :: "('f,'v) equations \<Rightarrow> nat" where
  "\<chi>\<^sub>1 U = card (fv_eqs U)"

fun size_term :: "('f, 'v) term \<Rightarrow> nat" where
  "size_term (Var _) = 0" (* We got this from Exercises 3 *)
| "size_term (Fun _ ts) = 1 + sum_list (map size_term ts)"

(* Size of LHS of equations *)
definition \<chi>\<^sub>2 :: "('f,'v) equations \<Rightarrow> nat" where
  "\<chi>\<^sub>2 U = sum_list (map size_term (map fst U))"

(* Number of equations *)
definition \<chi>\<^sub>3 :: "('f,'v) equations \<Rightarrow> nat" where
  "\<chi>\<^sub>3 U = length U"

(* Finiteness of free varaibles *)
lemma fv_finite[simp]: "finite (fv t)"
  by (induction t) simp_all

lemma fv_eq_finite[simp]: "finite (fv_eq eq)"
proof(cases eq)
  case (Pair t1 t2)
  then show ?thesis by simp
qed

lemma fv_eqs_finite[simp]: "finite (fv_eqs eqs)"
  by simp

lemma fv_zip_equal_length: "length ts = length ts' \<Longrightarrow> \<Union>(fv_eq ` set (zip ts ts')) = \<Union>(fv ` set ts) \<union>  \<Union>(fv ` set ts')"
proof(induction ts ts' rule: list_induct2)
  case Nil
  then show ?case by simp
next
  case (Cons x xs y ys)
  have "\<Union> (fv_eq ` set (zip (x # xs) (y # ys))) = fv x \<union> fv y \<union> \<Union> (fv_eq ` set (zip xs ys))"
    by simp
  also have "\<dots> = fv x \<union> fv y \<union> (\<Union> (fv ` set xs) \<union> \<Union> (fv ` set ys))"
    by (simp only: Cons.IH)
  also have "\<dots> = \<Union> (fv ` set (x # xs)) \<union> \<Union> (fv ` set (y # ys))"
    by auto
  finally show ?case .
qed

lemma fv_eqs_zip_Fun: "length ts1 = length ts2 \<Longrightarrow> fv_eqs (U' @ zip ts1 ts2) = fv_eqs ((Fun f1 ts1, Fun f2 ts2) # U')"
  by (auto simp add: fv_zip_equal_length)

lemma sapply_eqs_zip: "sapply_eqs \<sigma> (zip ts1 ts2) = zip (map (sapply \<sigma>) ts1) (map (sapply \<sigma>) ts2)"
  by (induction ts1 ts2 rule: list_induct2') simp_all

lemma fv_eqs_sapply_single: "x \<notin> fv t \<Longrightarrow> fv_eqs (sapply_eqs (Var(x := t)) U') \<subseteq> (fv_eqs U' - {x}) \<union> fv t"
proof -
  assume "x \<notin> fv t"
  have "t \<noteq> Var x" using \<open>x \<notin> fv t\<close> by auto
  have "(fv_eqs (sapply_eqs (Var(x := t)) U')) = (\<Union> y \<in> fv_eqs U'. fv ((Var(x := t)) y))"
    by (simp only: fv_eqs_sapply)
  also have "\<dots> \<subseteq>  (\<Union> y \<in> fv_eqs U'. ({y} - sdom (Var(x := t))) \<union> svran (Var(x := t)))"
  proof (rule UN_mono)
    fix y
    show "fv_eqs U' \<subseteq> fv_eqs U'" by simp
    show "fv ((Var(x := t)) y) \<subseteq> ({y} - sdom (Var(x := t))) \<union> svran (Var(x := t))"
      using fv_sapply_sdom_svran[of _ "Var(x := t)" "Var y"] by (simp add: subset_iff)
  qed
  also have "\<dots> = (\<Union> y \<in> fv_eqs U'. ({y} - {x}) \<union> fv t)"
    using  \<open>t \<noteq> Var x\<close> by simp (*add: sdom_single_non_trivial[OF \<open>t \<noteq> Var x\<close>] svran_single_non_trivial[OF \<open>t \<noteq> Var x\<close>])*)
  also have "\<dots> \<subseteq> (fv_eqs U' - {x}) \<union> fv t"
    by auto
  finally show ?thesis .
qed

termination unify
proof(relation "measures [\<chi>\<^sub>1, \<chi>\<^sub>2, \<chi>\<^sub>3]")
  show "wf (measures [\<chi>\<^sub>1, \<chi>\<^sub>2, \<chi>\<^sub>3])" by simp
next
  (* Unify: \<chi>\<^sub>1: < *)
  fix x t U'
  assume "x \<notin> fv t"
  have subset: "fv_eqs (sapply_eqs (Var(x := t)) U') \<subset> fv_eqs ((Var x, t) # U')"
  proof -
    have "fv_eqs (sapply_eqs (Var(x := t)) U') \<subseteq> (fv_eqs U' - {x}) \<union> fv t"
      using \<open>x \<notin> fv t\<close> by (rule fv_eqs_sapply_single)
    also have "\<dots> \<subset> fv_eqs ((Var x, t) # U')"
      using \<open>x \<notin> fv t\<close> by auto
    finally show ?thesis .
  qed
  then have "card (fv_eqs (sapply_eqs (Var(x := t)) U')) < card (fv_eqs ((Var x, t) # U'))"
    by (simp add: psubset_card_mono)
  then show "(sapply_eqs (Var(x := t)) U', (Var x, t) # U') \<in> measures [\<chi>\<^sub>1, \<chi>\<^sub>2, \<chi>\<^sub>3]" 
    by (simp add: \<chi>\<^sub>1_def)
next
  (* Simp: \<chi>\<^sub>1: \<le>, \<chi>\<^sub>2: =, \<chi>\<^sub>3: < *)
  fix x t U'
  assume "\<not> x \<notin> fv t" "Var x = t"
  show "(U', (Var x, t) # U') \<in> measures [\<chi>\<^sub>1, \<chi>\<^sub>2, \<chi>\<^sub>3]"
  proof(rule measures_lesseq)
    show "\<chi>\<^sub>1 U' \<le> \<chi>\<^sub>1 ((Var x, t) # U')"
      by (auto intro: card_mono simp: \<chi>\<^sub>1_def)
    show "(U', (Var x, t) # U') \<in> measures [\<chi>\<^sub>2, \<chi>\<^sub>3]"
    proof -
      have \<chi>\<^sub>1Eq: "\<chi>\<^sub>2 U' = \<chi>\<^sub>2 ((Var x, t) # U')" by (simp add: \<chi>\<^sub>2_def)
      have \<chi>\<^sub>2Leq: "(U', (Var x, t) # U') \<in> measures [\<chi>\<^sub>3]"
        by (rule measures_less) (simp add: \<chi>\<^sub>3_def)
      then show ?thesis
        using disjI2[OF conjI[OF \<chi>\<^sub>1Eq \<chi>\<^sub>2Leq]] by simp
    qed
  qed
next
  (* Swap: \<chi>\<^sub>1: =, \<chi>\<^sub>2: < *)
  fix f ts x U'
  show "(U' @ [(Var x, Fun f ts)],(Fun f ts,Var x)#U') \<in> measures [\<chi>\<^sub>1, \<chi>\<^sub>2,\<chi>\<^sub>3]"
  proof -
    have \<chi>\<^sub>1Eq: "\<chi>\<^sub>1 (U' @ [(Var x, Fun f ts)]) = \<chi>\<^sub>1 ((Fun f ts,Var x)#U')"
      by (auto simp: \<chi>\<^sub>1_def)
    have  \<chi>\<^sub>2Lth:  "(U' @ [(Var x, Fun f ts)],(Fun f ts,Var x)#U') \<in> measures [\<chi>\<^sub>2, \<chi>\<^sub>3]"
      by (rule measures_less) (auto simp: \<chi>\<^sub>2_def)
    show ?thesis
      using disjI2[OF conjI[OF \<chi>\<^sub>1Eq \<chi>\<^sub>2Lth]] by simp
  qed
next
  (* Fun: \<chi>\<^sub>1: =, \<chi>\<^sub>2: < *)
  fix f1 f2 :: 'f and ts1 ts2 :: "('f, 'v) term list" and U' :: "('f, 'v) equations"
  assume "f1 = f2 \<and> length ts1 = length ts2"
  then have equal_length: "length ts1 = length ts2" by auto

  show "(U' @ zip ts1 ts2, (Fun f1 ts1, Fun f2 ts2) # U') \<in> measures [\<chi>\<^sub>1, \<chi>\<^sub>2, \<chi>\<^sub>3]"
  proof -
    have \<chi>\<^sub>1Eq: "\<chi>\<^sub>1 (U' @ zip ts1 ts2) = \<chi>\<^sub>1 ((Fun f1 ts1, Fun f2 ts2) # U')"
      using fv_eqs_zip_Fun[OF equal_length, of U' f1 f2] by (simp add: \<chi>\<^sub>1_def)
    
    have \<chi>\<^sub>2Lth:  "(U' @ zip ts1 ts2, (Fun f1 ts1, Fun f2 ts2) # U') \<in> measures [\<chi>\<^sub>2, \<chi>\<^sub>3]"
    proof(rule measures_less)
      have "\<chi>\<^sub>2 (U' @ zip ts1 ts2) = \<chi>\<^sub>2 U' + sum_list (map size_term (map fst (zip ts1 ts2)))"
        by (simp add: \<chi>\<^sub>2_def)
      also have "\<dots> =  \<chi>\<^sub>2 U' + sum_list (map size_term ts1)"
        by (simp add: map_fst_zip[OF equal_length])
      moreover have "\<chi>\<^sub>2 ((Fun f1 ts1, Fun f2 ts2) # U') =  \<chi>\<^sub>2 U' + 1 + sum_list (map size_term ts1)"
        by (simp add: \<chi>\<^sub>2_def)
      ultimately show "\<chi>\<^sub>2 (U' @ zip ts1 ts2) < \<chi>\<^sub>2 ((Fun f1 ts1, Fun f2 ts2) # U')" by simp
    qed
    show ?thesis
      using disjI2[OF conjI[OF \<chi>\<^sub>1Eq \<chi>\<^sub>2Lth]] by simp
  qed
qed

text \<open>(b)\<close>

text \<open>(i)\<close>

lemma sapply_trivial: "x \<notin> fv t \<Longrightarrow> (Var(x:=t)) \<cdot> t = t"
proof -
  assume "x \<notin> fv t"
  have "(Var(x:=t)) \<cdot> t = Var \<cdot> t"
  proof (rule sapply_cong)
    fix y
    assume "y \<in> fv t"
    then have "y \<noteq> x"
      using \<open>x \<notin> fv t\<close> by auto
    then show "(Var(x:=t)) y = Var y"
      by simp
  qed
  also have "\<dots> = t"
    by (rule Var_sapply_id)
  finally show ?thesis .
qed

lemma scomp_trivial: "\<tau> x = \<tau> \<cdot> t \<Longrightarrow> \<tau> \<circ>\<^sub>S (Var (x := t)) = \<tau>"
  by auto

lemma unifies_trivial: "unifies \<sigma> (t, t)"
  by (auto simp: unifies_def)

lemma unifiess_trivial: "unifiess \<sigma> ((t,t)#ts) = unifiess \<sigma> ts"
  by (auto simp: unifiess_def unifies_trivial)

lemma unifies_eq_comm: "unifies \<sigma> (t1, t2) = unifies \<sigma> (t2, t1)"
  by (auto simp: unifies_def)

lemma unifiess_eq_comm: "unifiess \<sigma> ((t1, t2)#U') = unifiess \<sigma> ((t2, t1)#U')"
  by (simp add: unifiess_def unifies_eq_comm)

lemma unifiess_app_eq_cons: "unifiess \<sigma> (U' @ [(t1, t2)]) = unifiess \<sigma> ((t1, t2) # U')"
  by (simp add: unifiess_def)

lemma unifies_Fun_zip: "length ts1 = length ts2 \<Longrightarrow> f1 = f2 \<Longrightarrow> unifies \<sigma> (Fun f1 ts1, Fun f2 ts2) = unifiess \<sigma> (zip ts1 ts2)"
proof -
  assume "length ts1 = length ts2" and "f1 = f2"
  have "unifies \<sigma> (Fun f1 ts1, Fun f2 ts2) = ((map (sapply \<sigma>) ts1) = (map (sapply \<sigma>) ts2))"
    by (simp add: \<open>f1 = f2\<close> unifies_def)
  also have "\<dots> = (\<forall>(a, b) \<in> set (zip (map (sapply \<sigma>) ts1) (map (sapply \<sigma>) ts2)). a = b)"
    using \<open>length ts1 = length ts2\<close> by (simp add: list_eq_iff_zip_eq)
  also have "\<dots> = (\<forall>(a, b) \<in> set (zip ts1 ts2). \<sigma> \<cdot> a = \<sigma> \<cdot> b)"
    by (auto simp: zip_map_map)
  also have "\<dots> = unifiess \<sigma> (zip ts1 ts2)"
    by (auto simp: unifiess_def unifies_def)
  finally show ?thesis .
qed

thm list_induct2 unifies_def unifiess_def


term is_mgu
thm is_mgu_def unifiess_def unify.induct
thm unifiess_def unifies_def

lemma i: "unify eqs = Some \<sigma> \<Longrightarrow> unifiess \<sigma> eqs"
proof(induction eqs arbitrary: \<sigma> rule: unify.induct)
  case 1
  then show ?case by (simp add: unifiess_def)
next
  thm unify.simps
  case (2 x t U')
  then show ?case 
  proof(cases "x \<notin> fv t")
    case True
    then show ?thesis
    proof(cases "unify (sapply_eqs (Var (x := t)) U')")
      case None
      have "unify ((Var x, t) # U') = None" using True None by simp
      then show ?thesis using \<open>unify ((Var x, t) # U') = Some \<sigma>\<close> by auto
    next
      case (Some \<sigma>')
      have "\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)" using 2 True Some by simp
      then have "unifiess \<sigma> ((Var x, t) # U') = unifiess \<sigma>' (sapply_eqs (Var(x := t)) ((Var x, t) # U'))"
        by (simp only: unifiess_sapply_eqs)
      also have "\<dots> = unifiess \<sigma>' ((t, t) # sapply_eqs (Var(x := t)) U')"
        using sapply_trivial[OF True] by simp
      also have "\<dots> = unifiess \<sigma>' (sapply_eqs (Var(x := t)) U')"
        by (simp only: unifiess_trivial)
      finally show "unifiess \<sigma> ((Var x, t) # U')" using 2(1)[OF True Some] by simp
    qed
  next
    case x_in_fv_t: False
    then show ?thesis
    proof(cases "Var x = t")
      case True
      have "unify ((Var x, t) # U') = unify U'" using x_in_fv_t True by auto
      then have "unify U' = Some \<sigma>" using 2 by simp
      then have "unifiess \<sigma> U'" using x_in_fv_t True by (auto intro: 2(2))
      then show ?thesis by (simp only: unifiess_trivial True)
    next
      case False
      have "unify ((Var x, t) # U') = None" using x_in_fv_t False by simp
      then show ?thesis using \<open>unify ((Var x, t) # U') = Some \<sigma>\<close> by simp
    qed
  qed
next
  case (3 f ts x U')
  have "unifiess \<sigma> (U' @ [(Var x, Fun f ts)])"
    using 3 by auto
  then have "unifiess \<sigma> ((Var x, Fun f ts) # U')"
    by (simp only: unifiess_app_eq_cons)
  then show ?case by (simp only: unifiess_eq_comm)
next
  case (4 f1 ts1 f2 ts2 U')
  then show ?case
  proof (cases "f1 = f2 \<and> length ts1 = length ts2")
    case True
    then have "f1 = f2" and "length ts1 = length ts2" by simp_all
    have "unify (U' @ zip ts1 ts2) = Some \<sigma>"
      using True 4(2) by simp
    then have "unifiess \<sigma> (U' @ zip ts1 ts2)"
      using True by (auto intro: 4(1))
    then have "unifiess \<sigma> U'" and "unifiess \<sigma> (zip ts1 ts2)"
      by (simp_all add: unifiess_def)
    then have "unifies \<sigma> (Fun f1 ts1, Fun f2 ts2)"
      using \<open>unifiess \<sigma> (zip ts1 ts2)\<close> by (simp add: unifies_Fun_zip[OF \<open>length ts1 = length ts2\<close> \<open>f1 = f2\<close>])
    then show ?thesis
      using \<open>unifiess \<sigma> U'\<close> by (simp add: unifiess_def)
  next
    case False
    have "unify ((Fun f1 ts1, Fun f2 ts2) # U') = None"
      using False by auto
    then show ?thesis using \<open>unify ((Fun f1 ts1, Fun f2 ts2) # U') = Some \<sigma>\<close> by simp
  qed
qed


text \<open>(ii)\<close>
lemma ii:  "unify eqs = Some \<sigma> \<Longrightarrow> unifiess \<tau> eqs \<Longrightarrow> \<exists>\<rho>. \<tau> = \<rho> \<circ>\<^sub>S \<sigma>"
proof(induction eqs arbitrary: \<sigma> rule: unify.induct)
  case 1
  then show ?case by simp
next
  case (2 x t U')
  thm 2 
  then show ?case 
  proof(cases "x \<notin> fv t")
    case True
    then show ?thesis
    proof(cases "unify (sapply_eqs (Var (x := t)) U')")
      case None
      have "unify ((Var x, t) # U') = None" using True None by simp
      then show ?thesis using \<open>unify ((Var x, t) # U') = Some \<sigma>\<close> by auto
    next
      case (Some \<sigma>')
      have "\<tau> x = \<tau> \<cdot> t" using 2(4) by (simp add: unifiess_def unifies_def)
      then have "\<tau> \<circ>\<^sub>S Var(x := t) = \<tau>" by (rule scomp_trivial)
      have "\<sigma> = \<sigma>' \<circ>\<^sub>S (Var(x:=t))"
        using 2(3) Some True by simp
      have "unifiess \<tau> U'"
        using 2(4) by (simp add: unifiess_def)
      then have "unifiess \<tau> (sapply_eqs (Var(x := t)) U')"
        by (simp only: unifiess_sapply_eqs \<open>\<tau> \<circ>\<^sub>S Var(x := t) = \<tau>\<close>)
      from 2(1)[OF True Some this] obtain \<rho> where "\<tau> = \<rho> \<circ>\<^sub>S \<sigma>'" by auto
      have "\<tau> = \<tau> \<circ>\<^sub>S Var(x := t)"
        by (simp only: \<open>\<tau> \<circ>\<^sub>S Var(x := t) = \<tau>\<close>)
      also have "\<dots> = (\<rho> \<circ>\<^sub>S \<sigma>') \<circ>\<^sub>S Var(x := t)"
        by (simp only: \<open>\<tau> = \<rho> \<circ>\<^sub>S \<sigma>'\<close>)
      also have "\<dots> = \<rho> \<circ>\<^sub>S (\<sigma>' \<circ>\<^sub>S Var(x := t))"
        by (simp only: scomp_assoc)
      also have "\<dots> = \<rho> \<circ>\<^sub>S \<sigma>"
        by (simp only: \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S (Var(x:=t))\<close>)
      finally show ?thesis
        by auto
    qed
  next
    case f: False
    then show ?thesis
    proof(cases "Var x = t")
      case True
      thm 2(3) True
      have "unify U' = Some \<sigma>"
        using 2(3) True by auto
      moreover have "unifiess \<tau> U'"
        using 2(4) by (auto simp: unifiess_def)
      ultimately show ?thesis by (rule 2(2)[OF f True ])
    next
      case False
      have "unify ((Var x, t) # U') = None"
        using f False by simp
      then show ?thesis using \<open>unify ((Var x, t) # U') = Some \<sigma>\<close> by auto
    qed
  qed
next
  case (3 f ts x U')
  then show ?case
    by (simp add: unifiess_app_eq_cons unifiess_eq_comm)
next
  case (4 f1 ts1 f2 ts2 U')
  then show ?case 
  proof (cases "f1 = f2 \<and> length ts1 = length ts2")
    case True
    then have "f1 = f2" and "length ts1 = length ts2" by simp_all
    have "unify (U' @ zip ts1 ts2) = Some \<sigma>"
      using 4(2) True by simp
    have "unifies \<tau> (Fun f1 ts1, Fun f2 ts2)" and "unifiess \<tau> U'"
      using 4(3) by (simp_all add: unifiess_def)
    then have "unifiess \<tau> (zip ts1 ts2)"
      by (simp add: unifies_Fun_zip[OF \<open>length ts1 = length ts2\<close> \<open>f1 = f2\<close>])
    then have "unifiess \<tau> (U' @ zip ts1 ts2)"
      using \<open>unifiess \<tau> U'\<close> \<open>unifiess \<tau> (zip ts1 ts2)\<close> by (auto simp: unifiess_def)
    show ?thesis
      using \<open>unify (U' @ zip ts1 ts2) = Some \<sigma>\<close> \<open>unifiess \<tau> (U' @ zip ts1 ts2)\<close>
      by (rule 4(1)[OF True])
  next
    case False
    have "unify ((Fun f1 ts1, Fun f2 ts2) # U') = None"
      using False by auto
    then show ?thesis using \<open>unify ((Fun f1 ts1, Fun f2 ts2) # U') = Some \<sigma>\<close> by auto
  qed
qed

lemma soundness: "unify eqs = Some \<sigma> \<Longrightarrow> is_mgu \<sigma> eqs"
proof -
  assume "unify eqs = Some \<sigma>"
  then have "unifiess \<sigma> eqs" by (rule i)
  have "\<forall>\<tau>. unifiess \<tau> eqs \<longrightarrow> (\<exists>\<rho>. \<tau> = \<rho> \<circ>\<^sub>S \<sigma>)"
  proof (intro allI impI)
    fix \<tau>
    assume "unifiess \<tau> eqs"
    show "\<exists>\<rho>. \<tau> = \<rho> \<circ>\<^sub>S \<sigma>"
      using \<open>unify eqs = Some \<sigma>\<close> \<open>unifiess \<tau> eqs\<close> by (rule ii)
  qed
  show ?thesis
    using \<open>unifiess \<sigma> eqs\<close> \<open>\<forall>\<tau>. unifiess \<tau> eqs \<longrightarrow> (\<exists>\<rho>. \<tau> = \<rho> \<circ>\<^sub>S \<sigma>)\<close>
    unfolding is_mgu_def by (rule conjI)
qed

text \<open>(c)\<close>
lemma size_x_strict_less: "x \<in> fv t \<Longrightarrow> Var x \<noteq> t \<Longrightarrow> size_term (\<sigma> x) < size_term (\<sigma> \<cdot> t)"
proof (induction t)
  case (Var x)
  then show ?case by auto
next
  case (Fun f ts)
  thm size_term.simps fv.simps Fun(1)[where x2a = t]
  have "\<exists>t'. t' \<in> set ts \<and> x \<in> fv t'" using Fun(2) by auto
  then obtain "t'" where "t' \<in> set ts" and "x \<in> fv t'" by auto
  have size_fun: "size_term (\<sigma> \<cdot> Fun f ts) = 1 + sum_list (map (size_term \<circ> ((\<cdot>) \<sigma>)) ts)" by simp
  have "size_term (\<sigma> \<cdot> t') \<in> set (map (size_term \<circ> ((\<cdot>) \<sigma>)) ts)" using \<open>t' \<in> set ts\<close> by simp
  then have "size_term (\<sigma> \<cdot> t') \<le> sum_list (map (size_term \<circ> ((\<cdot>) \<sigma>)) ts)" by (rule Groups_List.canonically_ordered_monoid_add_class.member_le_sum_list)
  then have t_ge_ts: "1 + size_term (\<sigma> \<cdot> t') \<le> size_term (\<sigma> \<cdot> Fun f ts)" by (simp add: size_fun)
  then show ?case
  proof (cases "Var x = t'")
    case True
    then show ?thesis using t_ge_ts True by auto
  next
    case False
    have "size_term (\<sigma> x) < size_term (\<sigma> \<cdot> t')"
      using \<open>t' \<in> set ts\<close> \<open>x \<in> fv t'\<close> False by (rule Fun(1))
    then show ?thesis using t_ge_ts by auto
  qed
qed
  

lemma lemma2: "(\<exists> \<tau>. unifiess \<tau> U) \<Longrightarrow> unify U \<noteq> None"
proof (induction U rule: unify.induct)
  case 1
  thm unify.simps
  then show ?case by simp
next
  case (2 x t U')
  thm unify.simps(2) 2
  from \<open>\<exists>\<tau>. unifiess \<tau> ((Var x, t) # U')\<close> obtain "\<tau>" where "unifiess \<tau> ((Var x, t) # U')" by auto
  then show ?case
  proof (cases "x \<notin> fv t")
    case True
    thm HOL.exE Hilbert_Choice.someI2_ex scomp_trivial 2
    have "\<tau> x = \<tau> \<cdot> t" using \<open>unifiess \<tau> ((Var x, t) # U')\<close> by (simp add: unifiess_def unifies_def)
    then have "\<tau> \<circ>\<^sub>S Var(x := t) = \<tau>" by (rule scomp_trivial)
    have "unifiess \<tau> U'"
      using \<open>unifiess \<tau> ((Var x, t) # U')\<close> by (simp add: unifiess_def)
    then have "unifiess \<tau> (sapply_eqs (Var(x := t)) U')"
      by (simp only: unifiess_sapply_eqs \<open>\<tau> \<circ>\<^sub>S Var(x := t) = \<tau>\<close>)
    then have "\<exists> \<tau>. (unifiess \<tau> (sapply_eqs (Var(x := t)) U'))" by auto
    then have "unify (sapply_eqs (Var(x := t)) U') \<noteq> None" by (rule 2(1)[OF True])
    then have "unify (sapply_eqs (Var(x := t)) U') \<circ>\<^sub>S\<^sup>\<bottom> Var(x := t) \<noteq> None" by auto
    then show ?thesis using True by simp
  next
    case x_in_fv_t: False
    then show ?thesis
    proof (cases "Var x = t")
      case True
      have "unifiess \<tau> U'" 
        using \<open>unifiess \<tau> ((Var x, t) # U')\<close> by (simp add: unifiess_def)
      then have "\<exists>\<tau>. unifiess \<tau> U'" by auto
      then have "unify U' \<noteq> None" by (rule 2(2)[OF x_in_fv_t True])
      have "unify U' = unify ((Var x, t) # U')" using x_in_fv_t True by auto
      then show ?thesis using \<open>unify U' \<noteq> None\<close> by simp
    next
      case False
      thm False x_in_fv_t 2 
      thm unifiess_def size_term.simps
      have "\<tau> x = \<tau> \<cdot> t" using x_in_fv_t False \<open>unifiess \<tau> ((Var x, t) # U')\<close> by (simp add: unifies_def unifiess_def)
      then have "size_term (\<tau> x) = size_term (\<tau> \<cdot> t)" by simp
      have "size_term (\<tau> x) < size_term (\<tau> \<cdot> t)" using x_in_fv_t False by (auto intro: size_x_strict_less)
      then have "size_term (\<tau> x) \<noteq> size_term (\<tau> \<cdot> t)" by simp
      then show ?thesis using \<open>size_term (\<tau> x) = size_term (\<tau> \<cdot> t)\<close> by simp
    qed
  qed
next
  case (3 f ts x U')
  thm unify.simps(3) 
  from \<open>\<exists>\<tau>. unifiess \<tau> ((Fun f ts, Var x) # U')\<close> obtain "\<tau>" where "unifiess \<tau> ((Fun f ts, Var x) # U')" by auto
  then have "unifiess \<tau> ((Var x, Fun f ts) # U')" by (simp only: unifiess_eq_comm)
  then have "unifiess \<tau> (U' @ [(Var x, Fun f ts)])" by (simp only: unifiess_app_eq_cons)
  then show ?case using 3 by auto
next
  case (4 f1 ts1 f2 ts2 U')
  from \<open>\<exists>\<tau>. unifiess \<tau> ((Fun f1 ts1, Fun f2 ts2) # U')\<close> obtain "\<tau>" where "unifiess \<tau> ((Fun f1 ts1, Fun f2 ts2) # U')" by auto
  then show ?case
  proof (cases "f1 = f2 \<and> length ts1 = length ts2")
    case True
    have "unifies \<tau> (Fun f1 ts1, Fun f2 ts2)" and "unifiess \<tau> U'"
      using \<open>unifiess \<tau> ((Fun f1 ts1, Fun f2 ts2) # U')\<close> by (simp_all add: unifiess_def)
    then have "unifiess \<tau> (zip ts1 ts2)"
      using \<open>f1 = f2 \<and> length ts1 = length ts2\<close> by (simp add: unifies_Fun_zip)
    then have "unifiess \<tau> (U' @ zip ts1 ts2)"
      using \<open>unifiess \<tau> U'\<close> \<open>unifiess \<tau> (zip ts1 ts2)\<close> by (auto simp: unifiess_def)
    then have "\<exists> \<tau>. unifiess \<tau> (U' @ zip ts1 ts2)"
      by auto
    then have "unify (U' @ zip ts1 ts2) \<noteq> None" by (rule 4(1)[OF True])
    then show ?thesis using True by simp
  next
    case False
    have "\<tau> \<cdot> Fun f1 ts1 = \<tau> \<cdot> Fun f2 ts2"
      using \<open>unifiess \<tau> ((Fun f1 ts1, Fun f2 ts2) # U')\<close> by (simp add: unifiess_def unifies_def)
    then have "f1 = f2" and "length ts1 = length ts2" 
      by (auto intro: map_eq_imp_length_eq)
    then show ?thesis using False by simp
  qed
qed

lemma completeness: "(\<exists> \<tau>. unifiess \<tau> U) \<Longrightarrow> \<exists> \<sigma>. unify U = Some \<sigma> \<and> is_mgu \<sigma> U"
proof -
  assume "\<exists> \<tau>. unifiess \<tau> U"
  then show ?thesis
  proof (cases "unify U")
    case None
    have "unify U \<noteq> None" using \<open>\<exists> \<tau>. unifiess \<tau> U\<close> by (rule lemma2)
    then show ?thesis using None by simp
  next
    case (Some \<sigma>)
    then show ?thesis using soundness by auto
  qed
qed

text \<open>(d)\<close>
lemma lemma3_i_ii_iii: "unify U = Some \<sigma> \<Longrightarrow> 
                          fv_eqs (sapply_eqs \<sigma> U) \<subseteq> fv_eqs U \<and> 
                          sdom \<sigma> \<subseteq> fv_eqs U \<and>
                          svran \<sigma> \<subseteq> fv_eqs U"
proof (induction U arbitrary: \<sigma> rule: unify.induct)
  case 1
  then show ?case by simp
next
  case (2 x t U')
  let ?U = "(Var x, t) # U'"
  show ?case
  proof (cases "x \<notin> fv t")
    case True
    have "unify (sapply_eqs (Var(x := t)) U') \<circ>\<^sub>S\<^sup>\<bottom> Var(x := t) = Some \<sigma>" using 2 True by simp
    from scomp_lifted_some[OF this] obtain \<sigma>' where \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close> and \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close> by auto
    
    have "fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U')) \<subseteq> fv_eqs (sapply_eqs (Var(x := t)) U')" using 2(1)[OF True \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close>] by auto
    also have "\<dots> \<subseteq> fv t \<union> fv_eqs U'" using fv_eqs_sapply_single[OF True] by auto
    finally have eq_1: "fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U')) \<subseteq> fv t \<union> fv_eqs U'" .
    
    have "sdom \<sigma>' \<subseteq> fv_eqs (sapply_eqs (Var(x := t)) U')" using 2(1)[OF True \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close>] by auto
    also have "\<dots> \<subseteq> fv t \<union> fv_eqs U'" using fv_eqs_sapply_single[OF True] by auto
    finally have eq_2: "sdom \<sigma>' \<subseteq> fv t \<union> fv_eqs U'" .

    have "svran \<sigma>' \<subseteq> fv_eqs (sapply_eqs (Var(x := t)) U')" using 2(1)[OF True \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close>] by auto
    also have "\<dots> \<subseteq> fv t \<union> fv_eqs U'" using fv_eqs_sapply_single[OF True] by auto
    finally have eq_3: "svran \<sigma>' \<subseteq> fv t \<union> fv_eqs U'" .

    have usefullFact: "fv_eqs ?U = fv t \<union> fv_eqs U' \<union> {x}" by simp
    have "fv_eqs (sapply_eqs \<sigma> ?U) = fv_eqs (sapply_eqs (\<sigma>' \<circ>\<^sub>S Var(x := t)) ?U)" using \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close> by simp
    also have "\<dots> = fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) ?U))" by (simp only: sapply_eqs_scomp_distrib)
    also have "\<dots> = fv (\<sigma>' \<cdot> t) \<union> fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U'))" by (simp add: True sapply_trivial)
    also have "\<dots> \<subseteq> fv t - sdom \<sigma>' \<union> svran \<sigma>' \<union> fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U'))"
    proof (rule subsetI)
      fix y
      assume "y \<in> fv (\<sigma>' \<cdot> t) \<union> fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U'))"
      then show \<open>y \<in> fv t - sdom \<sigma>' \<union> svran \<sigma>' \<union> fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U'))\<close>
      proof (rule UnE)
        assume "y \<in> fv (\<sigma>' \<cdot> t)"
        then have "y \<in> fv t - sdom \<sigma>' \<union> svran \<sigma>'" by (rule fv_sapply_sdom_svran)
        then show \<open>y \<in> fv t - sdom \<sigma>' \<union> svran \<sigma>' \<union> fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U'))\<close> by (rule Set.UnI1)
      next 
        assume "y \<in> fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U'))"
        then show \<open>y \<in> fv t - sdom \<sigma>' \<union> svran \<sigma>' \<union> fv_eqs (sapply_eqs \<sigma>' (sapply_eqs (Var(x := t)) U'))\<close> by (rule Set.UnI2)
      qed
    qed
    also have "\<dots> \<subseteq> fv t - sdom \<sigma>' \<union> svran \<sigma>' \<union> fv t \<union> fv_eqs U'" using eq_1 by auto
    also have "\<dots> \<subseteq> fv t - sdom \<sigma>' \<union> fv t \<union> fv_eqs U' \<union> fv t \<union> fv_eqs U'" using eq_3 by auto
    also have "\<dots> \<subseteq> fv_eqs ?U" using usefullFact by auto
    finally have new_i: "fv_eqs (sapply_eqs \<sigma> ?U) \<subseteq> fv_eqs ?U".

    have t_not_x: "t \<noteq> Var x" using fv.simps(1) True by auto
    have "sdom \<sigma> = sdom (\<sigma>' \<circ>\<^sub>S Var(x := t))" by (simp only: \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close>)
    also have "\<dots> \<subseteq> sdom \<sigma>' \<union> sdom (Var(x := t))" by (rule sdom_scomp)
    also have "\<dots> = sdom \<sigma>' \<union> {x}" by (simp only: sdom_single_non_trivial[OF t_not_x])
    also have "\<dots> \<subseteq> fv t \<union> fv_eqs U' \<union> {x}" using eq_2 by auto
    finally have  new_ii: "sdom \<sigma> \<subseteq> fv_eqs ?U" by (simp only: usefullFact)

    thm svran_scomp svran_single_non_trivial
    
    have "svran \<sigma> = svran (\<sigma>' \<circ>\<^sub>S Var(x := t))" by (simp only: \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close>)
    also have "\<dots>  \<subseteq> svran \<sigma>' \<union> svran (Var(x := t))" by (rule svran_scomp)
    also have "\<dots> = svran \<sigma>' \<union> fv t" by (simp only: svran_single_non_trivial[OF t_not_x])
    also have "\<dots> \<subseteq> fv t \<union> fv_eqs U' \<union> {x}" using eq_3 by auto
    finally have new_iii: "svran \<sigma> \<subseteq> fv_eqs ?U" by (simp only: usefullFact)

    then show ?thesis using new_i new_ii new_iii by auto
  next
    case x_in_fv_t: False
    then show ?thesis
    proof (cases "Var x = t")
      case True
      thm 2(2)[OF x_in_fv_t True] 2(3) unify.simps
      have "unify U' = Some \<sigma>" using True 2(3) by auto
      then have big_fact: "fv_eqs (sapply_eqs \<sigma> U') \<subseteq> fv_eqs U' \<and> sdom \<sigma> \<subseteq> fv_eqs U' \<and> svran \<sigma> \<subseteq> fv_eqs U'" using  2(2)[OF x_in_fv_t True] by simp
      thm fv_sapply_sdom_svran
      
      have "fv_eqs (sapply_eqs \<sigma> ?U) = fv (\<sigma> \<cdot> Var x) \<union> fv_eqs (sapply_eqs \<sigma> U')" using True by auto
      also have "\<dots> \<subseteq> {x} - sdom \<sigma> \<union> svran \<sigma> \<union> fv_eqs (sapply_eqs \<sigma> U')"
      proof (rule subsetI)
        fix y
        assume "y \<in> fv (\<sigma> \<cdot> Var x) \<union> fv_eqs (sapply_eqs \<sigma> U')"
        then show \<open>y \<in> {x} - sdom \<sigma> \<union> svran \<sigma> \<union> fv_eqs (sapply_eqs \<sigma> U')\<close>
        proof (rule UnE)
          assume "y \<in> fv (\<sigma> \<cdot> Var x)"
          then have "y \<in> {x} - sdom \<sigma> \<union> svran \<sigma>" using fv_sapply_sdom_svran[OF \<open>y \<in> fv (\<sigma> \<cdot> Var x)\<close>] by simp
          then show \<open>y \<in> {x} - sdom \<sigma> \<union> svran \<sigma> \<union> fv_eqs (sapply_eqs \<sigma> U')\<close> by (rule Set.UnI1)
        next 
          assume "y \<in> fv_eqs (sapply_eqs \<sigma> U')"
          then show \<open>y \<in> {x} - sdom \<sigma> \<union> svran \<sigma> \<union> fv_eqs (sapply_eqs \<sigma> U')\<close> by (rule Set.UnI2)
        qed
      qed
      also have "\<dots> \<subseteq> {x} \<union> fv_eqs U'" using big_fact by auto
      finally have new_i: "fv_eqs (sapply_eqs \<sigma> ?U) \<subseteq> fv_eqs ?U" using big_fact True by auto
      have new_ii: "sdom \<sigma> \<subseteq> fv_eqs ?U" using big_fact by auto
      have new_iii: "svran \<sigma> \<subseteq> fv_eqs ?U" using big_fact by auto
      then show ?thesis using new_i new_ii new_iii by auto
    next
      case False
      have "unify ?U = None" using x_in_fv_t False by simp
      then show ?thesis using \<open>unify ?U = Some \<sigma>\<close> by simp
    qed
  qed
next
  case (3 f ts x U')
  then show ?case by auto
next
  case (4 f1 ts1 f2 ts2 U')
  have cond: "f1 = f2 \<and> length ts1 = length ts2" using 4(2) by (simp split: if_splits)
  then have len: "length ts1 = length ts2" by simp
  have rec: "unify (U' @ zip ts1 ts2) = Some \<sigma>" using 4(2) cond by auto
  have IH: "fv_eqs (sapply_eqs \<sigma> (U' @ zip ts1 ts2)) \<subseteq> fv_eqs (U' @ zip ts1 ts2) \<and>
            sdom \<sigma> \<subseteq> fv_eqs (U' @ zip ts1 ts2) \<and>
            svran \<sigma> \<subseteq> fv_eqs (U' @ zip ts1 ts2)"
    by (rule 4(1)[OF cond rec])

  have fv_U: "fv_eqs (U' @ zip ts1 ts2) = fv_eqs ((Fun f1 ts1, Fun f2 ts2) # U')"
    by (rule fv_eqs_zip_Fun[OF len])

  have "fv_eqs (sapply_eqs \<sigma> (U' @ zip ts1 ts2)) = fv_eqs (sapply_eqs \<sigma> U' @ sapply_eqs \<sigma> (zip ts1 ts2))" by simp
  also have "\<dots> = fv_eqs (sapply_eqs \<sigma> U' @ zip (map (sapply \<sigma>) ts1) (map (sapply \<sigma>) ts2))"
    by (simp only: sapply_eqs_zip)
  also have "\<dots> = fv_eqs ((Fun f1 (map (sapply \<sigma>) ts1), Fun f2 (map (sapply \<sigma>) ts2)) # sapply_eqs \<sigma> U')"
    by (rule fv_eqs_zip_Fun) (simp add: len)
  finally have fv_\<sigma>U: "fv_eqs (sapply_eqs \<sigma> (U' @ zip ts1 ts2)) = fv_eqs (sapply_eqs \<sigma> ((Fun f1 ts1, Fun f2 ts2) # U'))" by simp

  show ?case using IH by (simp only: fv_U fv_\<sigma>U)
qed

lemma lemma3_iv:  "unify U = Some \<sigma> \<Longrightarrow> sdom \<sigma> \<inter> svran \<sigma> = {}"
proof (induction U arbitrary: \<sigma> rule: unify.induct)
  case 1
  then show ?case by simp
next
  case (2 x t U')
  let ?U = "(Var x, t) # U'"
  show ?case 
  proof (cases "x \<notin> fv t")
    case x_not_in_fv_t: True
    have "unify (sapply_eqs (Var(x := t)) U') \<circ>\<^sub>S\<^sup>\<bottom> Var(x := t) = Some \<sigma>" using x_not_in_fv_t "2.prems" by simp
    from scomp_lifted_some[OF this] obtain \<sigma>' where \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close> and \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close> by auto
    have IH: "sdom \<sigma>' \<inter> svran \<sigma>' = {}" by (rule 2(1)[OF x_not_in_fv_t  \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close>])
    have t_neq_x: "Var x \<noteq> t" using x_not_in_fv_t by auto
    thm lemma3_i_ii_iii[OF \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close>]  fv_eqs_sapply_single[OF x_not_in_fv_t]
    have "svran \<sigma>' \<subseteq> fv_eqs (sapply_eqs (Var(x := t)) U')"
      using lemma3_i_ii_iii[OF \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close>] by auto
    also have "\<dots> \<subseteq> (fv_eqs U' - {x}) \<union> fv t"
      by (simp only: fv_eqs_sapply_single[OF x_not_in_fv_t])
    finally have x_notin: "x \<notin> svran \<sigma>'" using x_not_in_fv_t by auto
    show ?thesis
    proof (rule equals0I)
      fix z
      assume "z \<in> sdom \<sigma> \<inter> svran \<sigma>"
      then have z_dom: "z \<in> sdom \<sigma>" and z_ran: "z \<in> svran \<sigma>" by auto
      have "z \<in> sdom (\<sigma>' \<circ>\<^sub>S Var(x := t))" using \<open>z \<in> sdom \<sigma>\<close> by (simp only: \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close>)
      then have "z \<in> sdom \<sigma>' \<union> sdom (Var(x := t))" 
      proof -
        have "sdom (\<sigma>' \<circ>\<^sub>S Var(x := t)) \<subseteq> sdom \<sigma>' \<union> sdom (Var(x := t))" by (rule sdom_scomp)
        then have "z \<in> sdom (\<sigma>' \<circ>\<^sub>S Var(x := t)) \<longrightarrow>  z \<in> sdom \<sigma>' \<union> sdom (Var(x := t))" by (rule in_mono)
        then show \<open>z \<in> sdom \<sigma>' \<union> sdom (Var(x := t))\<close> using \<open>z \<in> sdom (\<sigma>' \<circ>\<^sub>S Var(x := t))\<close> by simp
      qed
      then have z_dom_cases: "z \<in> sdom \<sigma>' \<union> {x}" using t_neq_x by auto

      have "z \<in> svran (\<sigma>' \<circ>\<^sub>S Var(x := t))" using \<open>z \<in> svran \<sigma>\<close> by (simp only: \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close>)
      then have "z \<in> svran \<sigma>' \<union> svran (Var(x := t))" 
      proof -
        have "svran (\<sigma>' \<circ>\<^sub>S Var(x := t)) \<subseteq> svran \<sigma>' \<union> svran (Var(x := t))" by (rule svran_scomp)
        then have "z \<in> svran (\<sigma>' \<circ>\<^sub>S Var(x := t)) \<longrightarrow>  z \<in> svran \<sigma>' \<union> svran (Var(x := t))" by (rule in_mono)
        then show \<open>z \<in> svran \<sigma>' \<union> svran (Var(x := t))\<close> using \<open>z \<in> svran (\<sigma>' \<circ>\<^sub>S Var(x := t))\<close> by simp
      qed
      then have z_ran_cases: "z \<in> svran \<sigma>' \<union> fv t" using t_neq_x by auto

      have z_dom': "z \<in> sdom \<sigma>'"
      proof (cases "z = x")
        case True
        then show ?thesis using True x_notin x_not_in_fv_t z_ran_cases by simp
      next
        case False
        then show ?thesis using z_dom_cases by auto
      qed
      obtain y where y_dom: "y \<in> sdom \<sigma>" and z_y: "z \<in> fv (\<sigma> y)"
        using z_ran svran_def by fast (* TODO *)
      have z_ran': "z \<in> svran \<sigma>'"
      proof (cases "y = x")
        case True
        then have "z \<in> fv (\<sigma>' \<cdot> t)" using \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close> z_y by auto
        then have "z \<in> fv t - sdom \<sigma>' \<union> svran \<sigma>'" by (rule fv_sapply_sdom_svran)
        then show ?thesis using z_dom' by auto
      next
        case False
        then have "\<sigma> y = \<sigma>' y" by (simp add: \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close>)
        then have "y \<in> sdom \<sigma>'" using sdom_def z_dom' z_y by fastforce (*TODO*)
        then show ?thesis using svran_def \<open>\<sigma> y = \<sigma>' y\<close> z_y by fastforce(*TODO*)
      qed
      show False using z_dom' z_ran' IH by auto
    qed
  next
    case x_in_fv_t: False
    then show ?thesis
    proof (cases "Var x = t")
      case True
      have "unify U' = Some \<sigma>" using True 2(3) by auto
      then show ?thesis using 2(2)[OF x_in_fv_t True] by simp
    next
      case False
      have "unify ?U = None" using x_in_fv_t False by simp
      then show ?thesis using \<open>unify ?U = Some \<sigma>\<close> by simp
    qed
  qed
next
  case (3 f ts x U')
  then show ?case by auto
next
  case (4 f1 ts1 f2 ts2 U')
  thm fv_eqs_zip_Fun
  have cond: "f1 = f2 \<and> length ts1 = length ts2" using 4(2) by (simp split: if_splits)
  then have len: "length ts1 = length ts2" by simp
  have rec: "unify (U' @ zip ts1 ts2) = Some \<sigma>" using 4(2) cond by auto
  then show ?case using cond rec 4(1) by auto
qed

lemma lemma3: "unify U = Some \<sigma> \<Longrightarrow> 
                          fv_eqs (sapply_eqs \<sigma> U) \<subseteq> fv_eqs U \<and> 
                          sdom \<sigma> \<subseteq> fv_eqs U \<and>
                          svran \<sigma> \<subseteq> fv_eqs U \<and>
                          sdom \<sigma> \<inter> svran \<sigma> = {}"
  using lemma3_i_ii_iii lemma3_iv by blast

text \<open>Assignment 4\<close>

text \<open>(a)\<close>

fun wf_term :: "('f \<Rightarrow> nat) \<Rightarrow> ('f,'v) term \<Rightarrow> bool" where
  "wf_term arity (Var x) = True"
| "wf_term arity (Fun f ts) = (length ts = arity f \<and> (\<forall>t \<in> set ts. wf_term arity t))"

definition wf_subst :: "('f \<Rightarrow> nat) \<Rightarrow> ('f,'v) subst \<Rightarrow> bool" where
  "wf_subst arity \<sigma> = (\<forall>x. wf_term arity (\<sigma> x))"

fun wf_eq :: "('f \<Rightarrow> nat) \<Rightarrow> ('f,'v) equation \<Rightarrow> bool" where
  "wf_eq arity (t1, t2) = (wf_term arity t1 \<and> wf_term arity t2)"

fun wf_eqs :: "('f \<Rightarrow> nat) \<Rightarrow> ('f,'v) equations \<Rightarrow> bool" where
  "wf_eqs arity es = (\<forall>e \<in> set es. wf_eq arity e)"

text \<open>(b)\<close>

lemma wf_term_sapply:
  "\<lbrakk> wf_term arity t; wf_subst arity \<sigma> \<rbrakk> \<Longrightarrow> wf_term arity (\<sigma> \<cdot> t)"
proof (induction t)
  case (Var x)
  thm wf_subst_def
  then have "(\<forall>x. wf_term arity (\<sigma> x))" by (simp add: wf_subst_def)
  then show ?case by simp
next
  case (Fun f ts)
  then show ?case by simp
qed

lemma wf_subst_scomp:
  "\<lbrakk> wf_subst arity \<sigma>; wf_subst arity \<tau> \<rbrakk> \<Longrightarrow> wf_subst arity (\<sigma> \<circ>\<^sub>S \<tau>)"
  by (simp add: wf_subst_def wf_term_sapply)

lemma wf_subst_Var: "wf_subst arity Var"
  by (simp add: wf_subst_def)

lemma wf_subst_single:
  "wf_term arity t \<Longrightarrow> wf_subst arity (Var(x := t))"
  by (simp add: wf_subst_def)

lemma wf_eqs_sapply_eqs:
  "\<lbrakk> wf_eqs arity U; wf_subst arity \<sigma> \<rbrakk> \<Longrightarrow> wf_eqs arity (sapply_eqs \<sigma> U)"
  using wf_term_sapply by fastforce

lemma wf_eqs_zip:
  assumes "wf_term arity (Fun f1 ts1)" and "wf_term arity (Fun f2 ts2)"
  shows "wf_eqs arity (zip ts1 ts2)"
  unfolding wf_eqs.simps
proof (rule ballI)
  fix e
  assume assm: "e \<in> set (zip ts1 ts2)"
  obtain e1 e2 where "e = (e1, e2)" by fastforce
  have assm2: "(e1, e2) \<in> set (zip ts1 ts2)" using assm by (simp only: \<open>e = (e1, e2)\<close>)
  show "wf_eq arity e" 
    using set_zip_leftD[OF assm2] set_zip_rightD[OF assm2] \<open>e = (e1, e2)\<close> assms(1,2) by auto
qed

lemma wf_subst_unify:
  "\<lbrakk> unify eqs = Some \<sigma>; wf_eqs arity eqs \<rbrakk> \<Longrightarrow> wf_subst arity \<sigma>"
proof (induction eqs arbitrary: \<sigma> rule: unify.induct)
  case 1
  then show ?case by (simp add: wf_subst_Var)
next
  case (2 x t U')
  show ?case
  proof (cases "x \<notin> fv t")
    case x_not_in_fv_t: True
    have "unify (sapply_eqs (Var(x := t)) U') \<circ>\<^sub>S\<^sup>\<bottom> Var(x := t) = Some \<sigma>" using 2 x_not_in_fv_t by simp
    from scomp_lifted_some[OF this] obtain \<sigma>' where \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close> and \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close> by auto
    have wf_t: "wf_term arity t" using "2.prems"(2) by simp
    have wf_U': "wf_eqs arity U'" using "2.prems"(2) by simp
    have wf_single: "wf_subst arity (Var(x := t))" by (rule wf_subst_single[OF wf_t])
    have "wf_eqs arity (sapply_eqs (Var(x := t)) U')" by (rule wf_eqs_sapply_eqs[OF wf_U' wf_single])
    then have "wf_subst arity \<sigma>'"
      by (rule "2.IH"(1)[OF x_not_in_fv_t \<open>unify (sapply_eqs (Var(x := t)) U') = Some \<sigma>'\<close>])
    then have "wf_subst arity (\<sigma>' \<circ>\<^sub>S Var(x := t))" using wf_single by (rule wf_subst_scomp)
    then show ?thesis by (simp only: \<open>\<sigma> = \<sigma>' \<circ>\<^sub>S Var(x := t)\<close>)
  next
    case x_in_fv_t: False
    show ?thesis
    proof (cases "Var x = t")
      case True
      show ?thesis using "2.IH"(2) "2.prems"(1,2) True by auto
    next
      case False
      then show ?thesis using 2(3) x_in_fv_t by auto
    qed
  qed
next
  case (3 f ts x U')
  then show ?case by simp
next
  case (4 f1 ts1 f2 ts2 U')
  have cond: "f1 = f2 \<and> length ts1 = length ts2" using 4(2) by (simp split: if_splits)
  then have len: "length ts1 = length ts2" by simp
  have rec: "unify (U' @ zip ts1 ts2) = Some \<sigma>" using 4(2) cond by auto
  have wf_Fun: "wf_term arity (Fun f1 ts1)" "wf_term arity (Fun f2 ts2)" using 4(3) by simp_all
  have wf_U': "wf_eqs arity U'" using 4(3) by simp
  have "wf_eqs arity (U' @ zip ts1 ts2)" using wf_U' wf_eqs_zip[OF wf_Fun] by auto
  then show ?case by (rule 4(1)[OF cond rec])
qed

end