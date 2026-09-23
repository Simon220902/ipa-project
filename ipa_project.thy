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
  assumes h: "\<And>x. x \<in> fv t \<Longrightarrow> \<sigma> x = \<tau> x"
  shows "\<sigma> \<cdot> t = \<tau> \<cdot> t"
proof(induction t)
  case (Var x)
  thm Var.prems
  have "x \<in> fv (Var x)" by simp
  moreover have "\<sigma> x = \<tau> x" using h by simp

  have "\<sigma> x = \<tau> x" by sorry (* via. assumption...*)

  have "\<sigma> \<cdot> (Var x) = \<sigma> x" by simp
  also have "\<dots> = \<tau> x" by sorry
  also have "\<dots> = \<tau> \<cdot> (Var x)" by simp
  finally show ?case by simp
next
  case (Fun x1a x2)
  then show ?case by simp
qed


lemma scomp_sapply: "(\<sigma> \<circ>\<^sub>S \<tau>) x = \<sigma> \<cdot> (\<tau> x)"
  by sorry
lemma sapply_scomp_distrib: "(\<sigma> \<circ>\<^sub>S \<tau>) \<cdot> t = \<sigma> \<cdot> (\<tau> \<cdot> t)"
  by sorry

lemma scomp_assoc: "(\<sigma> \<circ>\<^sub>S \<tau>) \<circ>\<^sub>S \<rho> = \<sigma> \<circ>\<^sub>S (\<tau> \<circ>\<^sub>S \<rho>)"
  by sorry
lemma scomp_Var[simp]: "\<sigma> \<circ>\<^sub>S Var = \<sigma>"
  by sorry
lemma Var_scomp[simp]: "Var \<circ>\<^sub>S \<sigma> = \<sigma>"
  by sorry



