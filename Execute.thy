theory Execute
  imports Main Term Deduction
begin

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


(*  (* Analysis rules *)
| Projl: "((M1 @ \<langle>u, v\<rangle> # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#v#M1@M2)|(\<langle>u, v\<rangle>#A)\<Zrres>t)]"
| Sdecl: "((M1 @ \<lbrace>u\<rbrace>k # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#M1@M2)|(\<lbrace>u\<rbrace>k#A)\<Zrres>t), ((M1@M2)|(\<lbrace>u\<rbrace>k#A)\<Zrres>k)]"
| Adecl: "((M1 @ \<lparr>u\<rparr>\<iota> # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable] [((u#M1@M2)|(\<lparr>u\<rparr>\<iota>#A)\<Zrres>t)]"
| Ksub:  "((M1 @ \<lparr>u\<rparr>(V x) # M2)|A\<Zrres>t) \<leadsto>\<^sub>1[Variable(x:= \<iota>)] [sapply_constraint (Variable(x:= \<iota>)) ((\<lparr>u\<rparr>(V x)#M1 @ M2)|A\<Zrres>t)]"*)
fun exec_analysis_rule :: "msg list \<Rightarrow> msg \<Rightarrow> msg list \<Rightarrow> msg list \<Rightarrow> msg \<Rightarrow> (constraints \<times> subst) list" where
  "exec_analysis_rule M1 (\<langle>u, v\<rangle>) M2 A t = [([(u#v#M1@M2) | (\<langle>u,v\<rangle>#A)\<Zrres>t], Variable)]"
| "exec_analysis_rule M1 (\<lbrace>u\<rbrace>k) M2 A t = [([((u#M1@M2) | (\<lbrace>u\<rbrace>k#A)\<Zrres>t), ((M1@M2) | (\<lbrace>u\<rbrace>k#A)\<Zrres>k)], Variable)]"
| "exec_analysis_rule M1 (\<lparr>u\<rparr>\<iota>) M2 A t = [([((u#M1@M2) | (\<lparr>u\<rparr>\<iota>#A)\<Zrres>t)], Variable)]"
| "exec_analysis_rule M1 (\<lparr>u\<rparr>(V x)) M2 A t = [([sapply_constraint (Variable(x:= \<iota>)) ((\<lparr>u\<rparr>(V x)#M1 @ M2) | A\<Zrres>t)], Variable(x := \<iota>))]"
| "exec_analysis_rule _ _ _ _ _  = []"

fun exec_analysis_rules :: "constraints \<Rightarrow> (constraints \<times> subst) list" where
  "exec_analysis_rules cs = [(cs', \<sigma>). (M | A \<Zrres> t) \<leftarrow> cs, (M1, t', M2) \<leftarrow> splits M, (cs', \<sigma>) \<leftarrow> exec_analysis_rule M1 t' M2 A t]"

(* \<langle>vc, vd\<rangle> \<lbrace>vc\<rbrace>vd*)
fun exec_rer1 :: "constraint \<Rightarrow> (constraints \<times> subst) list" where
  "exec_rer1 c = undefined"

fun exec_rer :: "constraints \<Rightarrow> (constraints \<times> subst) list" where
  "exec_rer in_cs = [(cs@(sapply_constraints \<sigma> (xs@ys)), \<sigma>). (xs, y, ys) \<leftarrow> splits in_cs, (cs, \<sigma>) \<leftarrow> exec_rer1 y]"

term fold
text\<open>(b)\<close>
text\<open>(c)\<close>
text\<open>(d)\<close>

text\<open>Assignment 10\<close>
text\<open>(a)\<close>
text\<open>(b)\<close>

end