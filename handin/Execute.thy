theory Execute
  imports Main Term Deduction
begin
(* by Simon Lykke Andersen {sxd682} & Rasmus Kiel {zch403} *)

text\<open>Assignment 9\<close>
text\<open>(a)\<close>
fun splits_helper :: "'a list \<Rightarrow> 'a list \<Rightarrow> ('a list \<times> 'a \<times> 'a list) list" where
  "splits_helper _ [] = []"
| "splits_helper xs (y#ys) = (xs, y, ys) # splits_helper (xs @ [y]) ys"

fun splits :: "'a list \<Rightarrow> ('a list \<times> 'a \<times> 'a list) list" where
  "splits xs = splits_helper [] xs"

fun exec_Unifl :: "constraint \<Rightarrow> (constraints \<times> subst) list" where
  "exec_Unifl (M | A \<Zrres> V x) = []"
| "exec_Unifl (M | A \<Zrres> t) = [([], \<sigma>). u \<leftarrow> M @ A, Some \<sigma> \<leftarrow> [unify_msg [(t, u)]]]"

fun exec_composition :: "constraint \<Rightarrow> (constraints \<times> subst) list" where
  "exec_composition (M | A \<Zrres> h(t)) = [([M | A \<Zrres> t], Variable)]"
| "exec_composition (M | A \<Zrres> \<langle>t1, t2\<rangle>) = [([M | A \<Zrres> t1, M | A \<Zrres> t2], Variable)]"
| "exec_composition (M | A \<Zrres> \<lbrace>t1\<rbrace>t2) = [([M | A \<Zrres> t1, M | A \<Zrres> t2], Variable)]"
| "exec_composition (M | A \<Zrres> \<lparr>t1\<rparr>t2) = [([M | A \<Zrres> t1, M | A \<Zrres> t2], Variable)]"
| "exec_composition (M | A \<Zrres> \<bbar>t\<bbar>\<iota>) = [([M | A \<Zrres> t, M | A \<Zrres> \<iota>], Variable)]"
| "exec_composition _ = []"

fun exec_analysis_rule :: "msg list \<Rightarrow> msg \<Rightarrow> msg list \<Rightarrow> msg list \<Rightarrow> msg \<Rightarrow> (constraints \<times> subst) list" where
  "exec_analysis_rule M1 (\<langle>u, v\<rangle>) M2 A t = [([(u#v#M1@M2) | (\<langle>u,v\<rangle>#A)\<Zrres>t], Variable)]"
| "exec_analysis_rule M1 (\<lbrace>u\<rbrace>k) M2 A t = [([((u#M1@M2) | (\<lbrace>u\<rbrace>k#A)\<Zrres>t), ((M1@M2) | (\<lbrace>u\<rbrace>k#A)\<Zrres>k)], Variable)]"
| "exec_analysis_rule M1 (\<lparr>u\<rparr>\<iota>) M2 A t = [([((u#M1@M2) | (\<lparr>u\<rparr>\<iota>#A)\<Zrres>t)], Variable)]"
| "exec_analysis_rule M1 (\<lparr>u\<rparr>(V x)) M2 A t = [([sapply_constraint (Variable(x:= \<iota>)) ((\<lparr>u\<rparr>(V x)#M1 @ M2) | A\<Zrres>t)], Variable(x := \<iota>))]"
| "exec_analysis_rule _ _ _ _ _  = []"

fun exec_analysis_rules :: "constraint \<Rightarrow> (constraints \<times> subst) list" where
  "exec_analysis_rules (M | A \<Zrres> t) = [(cs', \<sigma>). (M1, t', M2) \<leftarrow> splits M, (cs', \<sigma>) \<leftarrow> exec_analysis_rule M1 t' M2 A t]"

fun exec_rer1 :: "constraint \<Rightarrow> (constraints \<times> subst) list" where
  "exec_rer1 c = exec_Unifl c @ exec_composition c  @ exec_analysis_rules c"

fun exec_rer :: "constraints \<Rightarrow> (constraints \<times> subst) list" where
  "exec_rer in_cs = [(cs@(sapply_constraints \<sigma> (xs@ys)), \<sigma>). (xs, y, ys) \<leftarrow> splits in_cs, (cs, \<sigma>) \<leftarrow> exec_rer1 y]"

lemma splits_helper_append: "(xs, y, ys) \<in> set (splits_helper acc l) \<Longrightarrow> acc @ l = xs @ y # ys"
  by (induction acc l rule: splits_helper.induct) auto

lemma splits_append: "(xs, y, ys) \<in> set (splits l) \<Longrightarrow> l = xs @ y # ys"
  using splits_helper_append[of xs y ys "[]" l] by simp

lemma exec_Unifl_sound: "(cs, \<sigma>) \<in> set (exec_Unifl c) \<Longrightarrow> c \<leadsto>\<^sub>1[\<sigma>] cs"
  by (induction c rule: exec_Unifl.induct) (auto intro: rer1.Unifl)

lemma exec_composition_sound: "(cs, \<sigma>) \<in> set (exec_composition c) \<Longrightarrow> c \<leadsto>\<^sub>1[\<sigma>] cs"
  by (induction c rule: exec_composition.induct)
     (auto intro: rer1.Hashl rer1.Tuplel rer1.Symmetricl rer1.Publicl rer1.Signaturel)

lemma exec_analysis_rule_sound: "(cs, \<sigma>) \<in> set (exec_analysis_rule M1 m M2 A t) \<Longrightarrow> ((M1 @ m # M2) | A \<Zrres> t) \<leadsto>\<^sub>1[\<sigma>] cs"
  by (induction M1 m M2 A t rule: exec_analysis_rule.induct)
     (auto intro: rer1.Projl rer1.Sdecl rer1.Adecl rer1.Ksub simp del: sapply_constraint.simps)

lemma exec_analysis_rules_sound:
  assumes "(cs, \<sigma>) \<in> set (exec_analysis_rules c)"
  shows "c \<leadsto>\<^sub>1[\<sigma>] cs"
  using assms
proof(cases c)
  case (Constraint M A t)
  then obtain M1 m M2
    where split: "(M1, m, M2) \<in> set (splits M)" and step: "(cs, \<sigma>) \<in> set (exec_analysis_rule M1 m M2 A t)" using assms by auto
  have "M = M1 @ m # M2" using split by (rule splits_append)
  then show ?thesis using exec_analysis_rule_sound[OF step] Constraint by simp
qed

lemma exec_rer1_sound:
  assumes "(cs, \<sigma>) \<in> set (exec_rer1 c)"
  shows "c \<leadsto>\<^sub>1[\<sigma>] cs"
proof(cases c)
  case (Constraint M A t)
  have three_sets: "(cs, \<sigma>) \<in> set (exec_Unifl c) \<union> set (exec_composition c) \<union> set (exec_analysis_rules c)" using assms by simp
  then show ?thesis
  proof(rule UnE)
    assume "(cs, \<sigma>) \<in> set (exec_Unifl c) \<union> set (exec_composition c)"
    then show ?thesis
    proof(rule UnE)
      assume "(cs, \<sigma>) \<in> set (exec_Unifl c)"
      then show ?thesis by (rule exec_Unifl_sound)
    next
      assume "(cs, \<sigma>) \<in> set (exec_composition c)"
      then show ?thesis by (rule exec_composition_sound)
    qed
  next
    assume "(cs, \<sigma>) \<in> set (exec_analysis_rules c)"
    then show ?thesis by (rule exec_analysis_rules_sound)
  qed
qed


lemma exec_rer_sound: "(cs', \<sigma>) \<in> set (exec_rer cs) \<Longrightarrow> cs \<leadsto>[\<sigma>] cs'"
proof -
  assume "(cs', \<sigma>) \<in> set (exec_rer cs)"
  then obtain xs y ys cs0
    where "(xs, y, ys) \<in> set (splits cs)"  "(cs0, \<sigma>) \<in> set (exec_rer1 y)"
          and cs'_is: "cs' = cs0 @ sapply_constraints \<sigma> (xs @ ys)" by auto
  have "y \<leadsto>\<^sub>1[\<sigma>] cs0" using \<open>(cs0, \<sigma>) \<in> set (exec_rer1 y)\<close> by (rule exec_rer1_sound)
  then have "(xs @ y # ys) \<leadsto>[\<sigma>] (cs0 @ sapply_constraints \<sigma> (xs @ ys))" by (rule rer.Context)
  moreover have "cs = xs @ y # ys" using \<open>(xs, y, ys) \<in> set (splits cs)\<close> by (rule splits_append)
  ultimately show ?thesis using cs'_is by simp
qed

text\<open>(b)\<close>
fun find_map :: "('a \<Rightarrow> 'b option) \<Rightarrow> 'a list \<Rightarrow> 'b option" where
  "find_map f [] = None"
| "find_map f (x # xs) = (case f x of Some y \<Rightarrow> Some y | None \<Rightarrow> find_map f xs)"

lemma find_map_cong[fundef_cong]:
  "xs = ys \<Longrightarrow> (\<And>x. x \<in> set ys \<Longrightarrow> f x = g x) \<Longrightarrow> find_map f xs = find_map g ys"
proof(induction ys arbitrary: xs)
  case Nil
  then show ?case by simp
next
  case (Cons a ys)
  then show ?case by (cases "f a") (simp_all add: Cons)
qed

lemma find_map_Some: "find_map f xs = Some y \<Longrightarrow> \<exists> x \<in> set xs. f x = Some y"
proof(induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs')
  then show ?case
  proof(cases "f x")
    case None
    then have "find_map f xs' = Some y" using Cons.prems by auto
    then have "\<exists>x\<in>set xs'. f x = Some y" by (rule Cons.IH)
    then show ?thesis by auto
  next
    case (Some a)
    then show ?thesis using Cons by auto
  qed
qed

function search :: "constraints \<Rightarrow> (constraints \<times> subst) option" where
  "search cs = (if is_simple cs then Some (cs, Variable)
                else (find_map (\<lambda>(cs'', \<sigma>). map_option (\<lambda>(cs', \<tau>). (cs', scomp_msg \<tau> \<sigma>)) (search cs'')))
                              (exec_rer cs))"
  by pat_completeness auto
termination
proof (relation "{(cs', cs). \<exists>\<sigma>. cs \<leadsto>[\<sigma>] cs'}")
  show "wf {(cs', cs). \<exists>\<sigma>. cs \<leadsto>[\<sigma>] cs'}" by (rule theorem5)
next
  fix cs x cs'' \<sigma>
  assume "\<not> is_simple cs" "x \<in> set (exec_rer cs)" "(cs'', \<sigma>) = x" (* the fact that it isn't simple is not necessary *)
  then have "(cs'', \<sigma>) \<in> set (exec_rer cs)" by simp
  then have "cs \<leadsto>[\<sigma>] cs''" by (rule exec_rer_sound)
  then show "(cs'', cs) \<in> {(cs', cs). \<exists>\<sigma>. cs \<leadsto>[\<sigma>] cs'}" by auto
qed

text\<open>(c)\<close>
(* Constants *)
abbreviation a :: msg where \<open>a \<equiv> C ''a''\<close>
abbreviation b :: msg where \<open>b \<equiv> C ''b''\<close>
abbreviation k0 :: msg where \<open>k0 \<equiv> C ''k0''\<close>
abbreviation m1 :: msg where \<open>m1 \<equiv> C ''m1''\<close>
abbreviation na0 :: msg where \<open>na0 \<equiv> C ''na0''\<close>
abbreviation nb1 :: msg where \<open>nb1 \<equiv> C ''nb1''\<close>

(* Variables *)

abbreviation A0 :: msg where \<open>A0 \<equiv> V ''A0''\<close>
abbreviation B0 :: msg where \<open>B0 \<equiv> V ''B0''\<close>
abbreviation K1 :: msg where \<open>K1 \<equiv> V ''K1''\<close>
abbreviation Z0 :: msg where \<open>Z0 \<equiv> V ''Z0''\<close>
abbreviation NA1 :: msg where \<open>NA1 \<equiv> V ''NA1''\<close>
abbreviation NB0 :: msg where \<open>NB0 \<equiv> V ''NB0''\<close>

abbreviation abi :: "msg list" where \<open>abi \<equiv> [a, b, \<iota>]\<close>
abbreviation pub_k0 :: msg where \<open>pub_k0 \<equiv> \<lparr>\<langle>k0, \<bbar>k0\<bbar>A0\<rangle>\<rparr>B0\<close>
abbreviation sym_m1 :: msg where \<open>sym_m1 \<equiv> \<lbrace>m1\<rbrace>K1\<close>
abbreviation pub_na0 :: msg where \<open>pub_na0 \<equiv> \<lparr>\<langle>na0, A0\<rangle>\<rparr>B0\<close>
abbreviation pub_NA1 :: msg where \<open>pub_NA1 \<equiv> \<lparr>\<langle>NA1, nb1\<rangle>\<rparr>a\<close>
abbreviation pub_NB0 :: msg where \<open>pub_NB0 \<equiv> \<lparr>NB0\<rparr>B0\<close>

(* Key transport protocol*)
abbreviation ktp1_c :: constraint where \<open>ktp1_c \<equiv> (abi | [] \<Zrres> \<langle>A0, B0\<rangle>)\<close>
abbreviation ktp2_c :: constraint where \<open>ktp2_c \<equiv> ((pub_k0 # abi) | [] \<Zrres> \<lparr>\<langle>K1, \<bbar>K1\<bbar>a\<rangle>\<rparr>b)\<close>
abbreviation ktp3_c :: constraint where \<open>ktp3_c \<equiv> ((sym_m1 # pub_k0 # abi) | [] \<Zrres>\<lbrace>Z0\<rbrace>k0)\<close>
abbreviation ktp4_c :: constraint where \<open>ktp4_c \<equiv> ((sym_m1 # pub_k0 # abi) | [] \<Zrres>\<langle>K1, m1\<rangle>)\<close>

(* NSPK protocol*)
abbreviation nspk1_c :: constraint where \<open>nspk1_c \<equiv> (abi | [] \<Zrres> \<langle>A0, B0\<rangle>)\<close>
abbreviation nspk2_c :: constraint where \<open>nspk2_c \<equiv> ((pub_na0 # abi) | [] \<Zrres> \<lparr>\<langle>NA1, a\<rangle>\<rparr>b)\<close>
abbreviation nspk3_c :: constraint where \<open>nspk3_c \<equiv> ((pub_NA1 # pub_na0 # abi) | [] \<Zrres> \<lparr>\<langle>na0, NB0\<rangle>\<rparr>A0)\<close>
abbreviation nspk4_c :: constraint where \<open>nspk4_c \<equiv> ((pub_NB0 # pub_NA1 # pub_na0 # abi) | [] \<Zrres> \<lparr>nb1\<rparr>b)\<close>
abbreviation nspk5_c :: constraint where \<open>nspk5_c \<equiv> ((pub_NB0 # pub_NA1 # pub_na0 # abi) | [] \<Zrres> \<langle>NA1, nb1\<rangle>)\<close>

fun final_\<sigma> :: "constraints \<Rightarrow> ((string \<times> msg) set) option" where
  "final_\<sigma> cs =  map_option (\<lambda> (_, \<sigma>). {(x, \<sigma> x) | x. x \<in> fv_constraints cs}) (search cs)"

value "let ktp = [ktp1_c,ktp2_c,ktp3_c,ktp4_c] in final_\<sigma> ktp"
value "let nspk = [nspk1_c,nspk2_c,nspk3_c,nspk4_c,nspk5_c] in final_\<sigma> nspk"

text\<open>Assignment 10\<close>
(* Constraint Reduction Relation:
    (Theorem 4 (Soundness)) red cs \<subseteq> sol cs
    (Theorem 6 (Completeness)) sol cs \<subseteq> red cs [NOT PROVEN!]
*)
(* Why is it not phrased as:*)
(* lemma exec_soundness: "search cs = Some (cs', \<sigma>) \<Longrightarrow> \<sigma> \<in> red cs" *)
thm red_def
(* No substitution \<tau> \<in> sol cs' for cs' = [[] | [] \<Zrres> V x] *)
(* Missing assumption about non-empty initial intruder knowledge *)

text\<open>(a)\<close>
lemma exec_soundness: "search cs = Some (cs', \<sigma>) \<Longrightarrow> cs \<leadsto>*[\<sigma>] cs' \<and> is_simple cs'"
proof(induction cs arbitrary: cs' \<sigma> rule: search.induct)
  case (1 cs)
  then show ?case
  proof(cases "is_simple cs")
    case True
    then have "search cs = Some (cs, Variable)" by simp
    then have "cs' = cs" and "\<sigma> = Variable" using \<open>search cs = Some (cs', \<sigma>)\<close> by auto
    then have "cs \<leadsto>*[\<sigma>] cs'" using rer_star.i by simp
    then show ?thesis  using True \<open>cs' = cs\<close> by simp
  next
    case False
    have "find_map (\<lambda>(cs'', \<sigma>). map_option (\<lambda>(cs', \<tau>). (cs', scomp_msg \<tau> \<sigma>)) (search cs'')) (exec_rer cs) = Some (cs', \<sigma>)" using 1 False by simp
    then obtain cs'' \<rho> \<tau>
      where set_exec_rer: "(cs'', \<rho>) \<in> set (exec_rer cs)"
        and search_some: "search cs'' = Some (cs', \<tau>)"
        and sigma_scomp: "\<sigma> = scomp_msg \<tau> \<rho>"
      by (auto dest: find_map_Some)
    then have "cs'' \<leadsto>*[\<tau>] cs'" and "is_simple cs'"
      using 1(1)[OF False set_exec_rer refl[of "(cs'', \<rho>)"] search_some] by auto
    have "cs \<leadsto>[\<rho>] cs''" using set_exec_rer by (rule exec_rer_sound)
    then have "cs \<leadsto>*[scomp_msg \<tau> \<rho>] cs'" using \<open>cs'' \<leadsto>*[\<tau>] cs'\<close> by (rule rer_star.ii)
    then show ?thesis using \<open>is_simple cs'\<close> sigma_scomp by simp
  qed
qed

text\<open>(b)\<close>
lemma splits_helper_complete: "(acc @ xs, y, ys) \<in> set (splits_helper acc (xs @ y # ys))"
proof(induction xs arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  show ?case using Cons[where ?acc = "acc @ [a]"] by auto
qed

lemma splits_complete: "(xs, y, ys) \<in> set (splits (xs @ y # ys))"
  using splits_helper_complete[of "[]" xs y ys] by auto

lemma in_set_concat_map: "y \<in> set (f x) \<Longrightarrow> x \<in> set xs \<Longrightarrow> y \<in> set (concat (map f xs))"
  by auto

lemma exec_rer1_complete:
  assumes "c \<leadsto>\<^sub>1[\<sigma>] cs"
  shows "(cs, \<sigma>) \<in> set (exec_rer1 c)"
  using assms
proof(cases rule: rer1.cases)
  case (Unifl t u M A)
  let ?f = "\<lambda>u. case unify_msg [(t, u)] of None \<Rightarrow> [] | Some \<sigma> \<Rightarrow> [([], \<sigma>)]"
  have eq: "exec_Unifl (M | A \<Zrres> t) = concat (map ?f (M @ A))"
    using Unifl by (cases t) simp_all
  have "([], \<sigma>) \<in> set (?f u)" using Unifl by simp
  then have "([], \<sigma>) \<in> set (concat (map ?f (M @ A)))"
    using Unifl(4) by (rule in_set_concat_map)
  then show ?thesis using Unifl eq by auto
next
  case (Projl M1 u v M2 A t)
  let ?t' = "\<langle>u, v\<rangle>" (*The rest of the proofs will be identical, just with a new ?t' and using their corresponding rule to Projl *)
  let ?M = "(M1 @ ?t' # M2)"
  let ?f = "(\<lambda>(M1, t', M2). map (\<lambda>(x, y). (x, y)) (exec_analysis_rule M1 t' M2 A t))"
  have "(M1,  ?t', M2) \<in> set (splits ?M)" by (rule splits_complete)
  have "(cs, \<sigma>) \<in> set (exec_analysis_rule M1 ?t' M2 A t)" using Projl by simp
  then have "(cs, \<sigma>) \<in> set (?f (M1,  ?t', M2))" by simp
  then have "(cs, \<sigma>) \<in> set (concat (map ?f (splits ?M)))" using \<open>(M1, ?t', M2) \<in> set (splits ?M)\<close> by (rule in_set_concat_map)
  then show ?thesis using Projl by simp
next
  case (Sdecl M1 u k M2 A t)
  let ?t' = "\<lbrace>u\<rbrace>k"
  let ?M = "(M1 @ ?t' # M2)"
  let ?f = "(\<lambda>(M1, t', M2). map (\<lambda>(x, y). (x, y)) (exec_analysis_rule M1 t' M2 A t))"
  have "(M1,  ?t', M2) \<in> set (splits ?M)" by (rule splits_complete)
  have "(cs, \<sigma>) \<in> set (exec_analysis_rule M1 ?t' M2 A t)" using Sdecl by simp
  then have "(cs, \<sigma>) \<in> set (?f (M1,  ?t', M2))" by simp
  then have "(cs, \<sigma>) \<in> set (concat (map ?f (splits ?M)))" using \<open>(M1, ?t', M2) \<in> set (splits ?M)\<close> by (rule in_set_concat_map)
  then show ?thesis using Sdecl by simp
next
  case (Adecl M1 u M2 A t)
  let ?t' = "\<lparr>u\<rparr>\<iota>"
  let ?M = "(M1 @ ?t' # M2)"
  let ?f = "(\<lambda>(M1, t', M2). map (\<lambda>(x, y). (x, y)) (exec_analysis_rule M1 t' M2 A t))"
  have "(M1,  ?t', M2) \<in> set (splits ?M)" by (rule splits_complete)
  have "(cs, \<sigma>) \<in> set (exec_analysis_rule M1 ?t' M2 A t)" using Adecl by simp
  then have "(cs, \<sigma>) \<in> set (?f (M1,  ?t', M2))" by simp
  then have "(cs, \<sigma>) \<in> set (concat (map ?f (splits ?M)))" using \<open>(M1, ?t', M2) \<in> set (splits ?M)\<close> by (rule in_set_concat_map)
  then show ?thesis using Adecl by simp
next
  case (Ksub M1 u x M2 A t)
  let ?t' = "\<lparr>u\<rparr>V x"
  let ?M = "(M1 @ ?t' # M2)"
  let ?f = "(\<lambda>(M1, t', M2). map (\<lambda>(x, y). (x, y)) (exec_analysis_rule M1 t' M2 A t))"
  have "(M1,  ?t', M2) \<in> set (splits ?M)" by (rule splits_complete)
  have "(cs, \<sigma>) \<in> set (exec_analysis_rule M1 ?t' M2 A t)" using Ksub by simp
  then have "(cs, \<sigma>) \<in> set (?f (M1,  ?t', M2))" by simp
  then have "(cs, \<sigma>) \<in> set (concat (map ?f (splits ?M)))" using \<open>(M1, ?t', M2) \<in> set (splits ?M)\<close> by (rule in_set_concat_map)
  then show ?thesis using Ksub by simp
qed simp_all

lemma exec_rer_complete:
  assumes "cs \<leadsto>[\<sigma>] cs'"
  shows "(cs', \<sigma>) \<in> set (exec_rer cs)"
  using assms
proof(cases rule: rer.cases)
  case (Context c cs cs1 cs2)
  let ?f = "(\<lambda>(xs, y, ys). map (\<lambda>(cs, \<sigma>). (cs @ sapply_constraints \<sigma> (xs @ ys), \<sigma>)) (exec_rer1 y))"
  let ?CS = "cs1 @ c # cs2"
  have "(cs1, c, cs2) \<in> set (splits ?CS)" by (rule splits_complete)
  have "(cs, \<sigma>) \<in> set (exec_rer1 c)" using Context(3) by (rule exec_rer1_complete)
  then have "(cs', \<sigma>) \<in> set (?f (cs1, c, cs2))" using Context by auto
  then have "(cs', \<sigma>) \<in> set (concat (map ?f (splits ?CS)))" using \<open>(cs1, c, cs2) \<in> set (splits ?CS)\<close> by (rule in_set_concat_map)
  then show ?thesis using Context by simp
qed

lemma find_map_None: "x \<in> set xs \<Longrightarrow> f x \<noteq> None \<Longrightarrow> find_map f xs \<noteq> None"
proof(induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case
  proof(cases "f a")
    case None
    then show ?thesis using Cons by auto
  next
    case (Some a)
    then show ?thesis using Cons by auto
  qed
qed

lemma search_completeness:
  assumes "cs \<leadsto>*[\<sigma>] cs'" "is_simple cs'"
  shows "\<exists>cs'' \<sigma>'. search cs = Some (cs'', \<sigma>')"
  using assms
proof(induction cs \<sigma> cs' rule: rer_star.induct)
  case (i cs)
  then show ?case by simp
next
  case (ii cs \<sigma> cs'' \<tau> cs')
  let ?f = "(\<lambda>(cs'', \<sigma>). map_option (\<lambda>(cs', \<tau>). (cs', scomp_msg \<tau> \<sigma>)) (search cs''))"

  have "\<exists>cs''a \<sigma>'. search cs'' = Some (cs''a, \<sigma>')" using ii(4) by (rule ii(3))
  then obtain cs''a \<sigma>' where "search cs'' = Some (cs''a, \<sigma>')" by auto
  then have "?f (cs'', \<sigma>) \<noteq> None" by simp
  have "(cs'', \<sigma>) \<in> set (exec_rer cs)" using ii(1) by (rule exec_rer_complete)
  then have "find_map ?f (exec_rer cs) \<noteq> None" using \<open>?f (cs'', \<sigma>) \<noteq> None\<close> by (rule find_map_None)
  then show ?case
  proof(cases "is_simple cs")
    case True
    then show ?thesis by auto
  next
    case False
    then have "search cs \<noteq> None" using \<open>find_map ?f (exec_rer cs) \<noteq> None\<close> by simp
    then show ?thesis by simp
  qed
qed

end