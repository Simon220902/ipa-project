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

(* TODO: Go back to this *)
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
