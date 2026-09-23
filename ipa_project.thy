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
