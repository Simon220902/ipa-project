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

text\<open>(b)\<close>
function search :: "constraints \<Rightarrow> (constraints \<times> subst) option" where
  "search cs = (if is_simple cs
                then Some (cs, Variable)
                else case [(cs', scomp_msg \<tau> \<sigma>). (cs'', \<sigma>) \<leftarrow> exec_rer cs, Some (cs', \<tau>) \<leftarrow> [search cs'']] of
                       [] \<Rightarrow> None
                       | x#xs \<Rightarrow> Some x)"
 by pat_completeness auto
termination search
  apply (relation "{(cs', cs). \<exists>\<sigma>. cs \<leadsto>[\<sigma>] cs'}")
  (* goal 1: wf, which is Theorem 5;
     goal 2: needs  (cs'', \<sigma>) \<in> set (exec_rer cs) \<Longrightarrow> cs ⇝[\<sigma>] cs''  (soundness of 9a) *)
  sorry

text\<open>(c)\<close>


(* Constants *)
abbreviation a :: msg where \<open>a \<equiv> C ''a''\<close>
abbreviation b :: msg where \<open>b \<equiv> C ''b''\<close>
abbreviation k0 :: msg where \<open>k0 \<equiv> C ''k0''\<close>
abbreviation m1 :: msg where \<open>m1 \<equiv> C ''m1''\<close>

(* Variables *)

abbreviation A0 :: msg where \<open>A0 \<equiv> V ''A0''\<close>
abbreviation B0 :: msg where \<open>B0 \<equiv> V ''B0''\<close>
abbreviation K1 :: msg where \<open>K1 \<equiv> V ''K1''\<close>
abbreviation Z0 :: msg where \<open>Z0 \<equiv> V ''Z0''\<close>

abbreviation abi :: "msg list" where \<open>abi \<equiv> [a, b, \<iota>]\<close>
abbreviation pub_k0 :: msg where \<open>pub_k0 \<equiv> \<lparr>\<langle>k0, \<bbar>k0\<bbar>A0\<rangle>\<rparr>B0\<close>
abbreviation sym_m1 :: msg where \<open>sym_m1 \<equiv> \<lbrace>m1\<rbrace>K1\<close>

(* Key transport protocol*)
abbreviation ktp1_c :: constraint where \<open>ktp1_c \<equiv> (abi | [] \<Zrres> \<langle>A0, B0\<rangle>)\<close>
abbreviation ktp2_c :: constraint where \<open>ktp2_c \<equiv> ((pub_k0 # abi) | [] \<Zrres> \<lparr>\<langle>K1, \<bbar>K1\<bbar>a\<rangle>\<rparr>b)\<close>
abbreviation ktp3_c :: constraint where \<open>ktp3_c \<equiv> ((sym_m1 # pub_k0 # abi) | [] \<Zrres>\<lbrace>Z0\<rbrace>k0)\<close>
abbreviation ktp4_c :: constraint where \<open>ktp4_c \<equiv> ((sym_m1 # pub_k0 # abi) | [] \<Zrres>\<langle>K1, m1\<rangle>)\<close>



value "search [ktp1_c,ktp2_c,ktp3_c,ktp4_c]"

abbreviation  :: msg where \<open>a \<equiv> C ''a''\<close>



abbreviation \<iota> :: msg where \<open>\<iota> \<equiv> Constant ''i''\<close>
abbreviation \<iota> :: msg where \<open>\<iota> \<equiv> Constant ''i''\<close>

text\<open>Assignment 10\<close>
text\<open>(a)\<close>
text\<open>(b)\<close>

end