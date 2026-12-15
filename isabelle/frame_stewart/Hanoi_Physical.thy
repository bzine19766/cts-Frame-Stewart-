(* Hanoi_Physical: configurations and moves of the p-peg Tower of Hanoi, the physical CTS,
   reversibility and peg symmetry, non-well-foundedness, histories and distances.
   Split out of the single theory Hanoi_CTS.thy (session CTS_Hanoi), checked with Isabelle2025-2
   on 3 Dec 2026.  Definitions, statements, proofs and names are unchanged; only theory headers and
   locale context brackets were added.  Paper references in comments follow the earlier draft. *)
theory Hanoi_Physical
  imports Hanoi_CTS_Base
begin

section \<open>Configurations and moves\<close>

type_synonym conf = "nat list"
type_synonym lab  = "nat \<times> nat"     \<comment> \<open>(d, Y): move disc d to peg Y\<close>

text \<open>Disc @{text d} may move to peg @{text Y} iff it exists, @{text Y} is a peg different from its
  own, no smaller disc lies on its peg (it is on top) and no smaller disc lies on @{text Y}.\<close>
definition legal :: "nat \<Rightarrow> conf \<Rightarrow> lab \<Rightarrow> bool" where
  "legal p \<sigma> l \<longleftrightarrow> (case l of (d, Y) \<Rightarrow>
      d < length \<sigma> \<and> Y < p \<and> Y \<noteq> \<sigma> ! d \<and> (\<forall>i<d. \<sigma> ! i \<noteq> \<sigma> ! d) \<and> (\<forall>i<d. \<sigma> ! i \<noteq> Y))"

definition en_h :: "nat \<Rightarrow> conf \<Rightarrow> lab set" where
  "en_h p \<sigma> = {l. legal p \<sigma> l}"

fun step_h :: "conf \<Rightarrow> lab \<Rightarrow> conf" where
  "step_h \<sigma> (d, Y) = \<sigma>[d := Y]"

lemma en_h_iff:
  "(d, Y) \<in> en_h p \<sigma> \<longleftrightarrow>
     d < length \<sigma> \<and> Y < p \<and> Y \<noteq> \<sigma> ! d \<and> (\<forall>i<d. \<sigma> ! i \<noteq> \<sigma> ! d) \<and> (\<forall>i<d. \<sigma> ! i \<noteq> Y)"
  by (simp add: en_h_def legal_def)

lemma en_h_subset: "en_h p \<sigma> \<subseteq> {..<length \<sigma>} \<times> {..<p}"
proof (rule subsetI)
  fix l assume a: "l \<in> en_h p \<sigma>"
  obtain d Y where dY: "l = (d, Y)" by (cases l)
  from a have "(d, Y) \<in> en_h p \<sigma>" by (simp add: dY)
  then show "l \<in> {..<length \<sigma>} \<times> {..<p}" by (simp add: dY en_h_iff)
qed

lemma en_h_finite: "finite (en_h p \<sigma>)"
  by (rule finite_subset[OF en_h_subset]) auto

lemma length_step [simp]: "length (step_h \<sigma> l) = length \<sigma>"
  by (cases l) simp

section \<open>The physical CTS\<close>

locale hanoi =
  fixes p :: nat and m :: nat
  assumes three_pegs: "3 \<le> p"
begin

definition start :: conf where
  "start = replicate m 0"

sublocale phys: cts "en_h p" step_h start
  by unfold_locales (rule en_h_finite)

definition valid :: "conf \<Rightarrow> bool" where
  "valid \<sigma> \<longleftrightarrow> length \<sigma> = m \<and> (\<forall>x\<in>set \<sigma>. x < p)"

lemma valid_start: "valid start"
  using three_pegs by (auto simp: valid_def start_def)

lemma valid_nth:
  assumes "valid \<sigma>" and "i < length \<sigma>"
  shows "\<sigma> ! i < p"
proof -
  have "\<sigma> ! i \<in> set \<sigma>" using assms(2) by (rule nth_mem)
  then show ?thesis using assms(1) by (simp add: valid_def)
qed

lemma valid_step:
  assumes v: "valid \<sigma>" and l: "l \<in> en_h p \<sigma>"
  shows "valid (step_h \<sigma> l)"
proof -
  obtain d Y where dY: "l = (d, Y)" by (cases l)
  have l': "(d, Y) \<in> en_h p \<sigma>" using l by (simp add: dY)
  have Y: "Y < p" using l' by (simp add: en_h_iff)
  have "set (\<sigma>[d := Y]) \<subseteq> insert Y (set \<sigma>)" by (rule set_update_subset_insert)
  then have "\<forall>x\<in>set (\<sigma>[d := Y]). x < p" using v Y by (auto simp: valid_def)
  then show ?thesis using v dY by (simp add: valid_def)
qed

lemma valid_finite: "finite {\<sigma>. valid \<sigma>}"
proof -
  have "{\<sigma>. valid \<sigma>} = {xs. set xs \<subseteq> {..<p} \<and> length xs = m}"
    by (auto simp: valid_def)
  then show ?thesis by (simp add: finite_lists_length_eq)
qed

lemma reach_valid: "\<sigma> \<in> phys.reach \<Longrightarrow> valid \<sigma>"
  by (induction rule: phys.reach.induct) (auto intro: valid_start valid_step)

section \<open>Reversibility and peg symmetry (Lemma 3.3)\<close>

lemma move_back:
  assumes v: "valid \<sigma>" and l: "(d, Y) \<in> en_h p \<sigma>"
  shows "(d, \<sigma> ! d) \<in> en_h p (step_h \<sigma> (d, Y))"
    and "step_h (step_h \<sigma> (d, Y)) (d, \<sigma> ! d) = \<sigma>"
proof -
  from l have d: "d < length \<sigma>" and Y: "Y < p" and nY: "Y \<noteq> \<sigma> ! d"
    and top: "\<forall>i<d. \<sigma> ! i \<noteq> \<sigma> ! d" and free: "\<forall>i<d. \<sigma> ! i \<noteq> Y"
    by (simp_all add: en_h_iff)
  have pd: "\<sigma> ! d < p" using valid_nth[OF v d] .
  let ?\<tau> = "\<sigma>[d := Y]"
  have t_d: "?\<tau> ! d = Y" using d by simp
  have t_i: "\<And>i. i < d \<Longrightarrow> ?\<tau> ! i = \<sigma> ! i" by (metis less_irrefl nth_list_update_neq)
  show "(d, \<sigma> ! d) \<in> en_h p (step_h \<sigma> (d, Y))"
    unfolding step_h.simps en_h_iff
    using d pd nY top free t_d t_i by auto
  show "step_h (step_h \<sigma> (d, Y)) (d, \<sigma> ! d) = \<sigma>"
    by simp
qed

lemma legal_perm:
  assumes inj: "inj_on \<pi> {..<p}" and img: "\<pi> ` {..<p} \<subseteq> {..<p}"
    and v: "valid \<sigma>" and l: "(d, Y) \<in> en_h p \<sigma>"
  shows "(d, \<pi> Y) \<in> en_h p (map \<pi> \<sigma>)"
proof -
  from l have d: "d < length \<sigma>" and Y: "Y < p" and nY: "Y \<noteq> \<sigma> ! d"
    and top: "\<forall>i<d. \<sigma> ! i \<noteq> \<sigma> ! d" and free: "\<forall>i<d. \<sigma> ! i \<noteq> Y"
    by (simp_all add: en_h_iff)
  have pd: "\<sigma> ! d < p" using valid_nth[OF v d] .
  have pi: "\<And>i. i < d \<Longrightarrow> \<sigma> ! i < p" using valid_nth[OF v] d by (meson less_trans)
  have eq: "\<And>a b. a < p \<Longrightarrow> b < p \<Longrightarrow> \<pi> a = \<pi> b \<longleftrightarrow> a = b"
    using inj by (simp add: inj_on_eq_iff)
  have "\<pi> Y < p" using img Y by auto
  moreover have "\<pi> Y \<noteq> \<pi> (\<sigma> ! d)" using nY by (simp add: eq Y pd)
  moreover have "\<forall>i<d. \<pi> (\<sigma> ! i) \<noteq> \<pi> (\<sigma> ! d)" using top by (auto simp: eq pi pd)
  moreover have "\<forall>i<d. \<pi> (\<sigma> ! i) \<noteq> \<pi> Y" using free by (auto simp: eq pi Y)
  ultimately show ?thesis using d by (simp add: en_h_iff)
qed

lemma step_perm: "step_h (map \<pi> \<sigma>) (d, \<pi> Y) = map \<pi> (step_h \<sigma> (d, Y))"
  by (simp add: map_update)

lemma start_perm: "\<pi> 0 = 0 \<Longrightarrow> map \<pi> start = start"
  by (simp add: start_def)

section \<open>The physical CTS is not well-founded (Thm. 3.4)\<close>

lemma first_move: "1 \<le> m \<Longrightarrow> (0, 1) \<in> en_h p start"
  using three_pegs by (simp add: en_h_iff start_def)

lemma back_move: "1 \<le> m \<Longrightarrow> (0, 0) \<in> en_h p (start[0 := 1])"
  using three_pegs by (simp add: en_h_iff start_def)

lemma start_upd0 [simp]: "start[0 := 0] = start"
  unfolding start_def by (cases m) simp_all

lemma back_step: "step_h (start[0 := 1]) (0, 0) = start"
  by simp

theorem phys_infinite_run:
  assumes "1 \<le> m"
  shows "\<exists>f ls. \<forall>i. f (Suc i) = step_h (f i) (ls i) \<and> ls i \<in> en_h p (f i)"
proof -
  define f where "f i = (if even i then start else start[0 := 1])" for i :: nat
  define ls where "ls i = (if even i then (0::nat, 1::nat) else (0, 0))" for i :: nat
  have "f (Suc i) = step_h (f i) (ls i) \<and> ls i \<in> en_h p (f i)" for i
  proof (cases "even i")
    case True
    then show ?thesis using first_move[OF assms] by (simp add: f_def ls_def)
  next
    case False
    then show ?thesis using back_move[OF assms] by (simp add: f_def ls_def)
  qed
  then show ?thesis by blast
qed

theorem phys_no_measure:
  assumes "1 \<le> m"
  shows "\<not> (\<exists>\<mu> :: conf \<Rightarrow> nat. \<forall>c l. l \<in> en_h p c \<longrightarrow> \<mu> (step_h c l) < \<mu> c)"
proof
  assume "\<exists>\<mu> :: conf \<Rightarrow> nat. \<forall>c l. l \<in> en_h p c \<longrightarrow> \<mu> (step_h c l) < \<mu> c"
  then obtain \<mu> :: "conf \<Rightarrow> nat" where H: "\<And>c l. l \<in> en_h p c \<Longrightarrow> \<mu> (step_h c l) < \<mu> c"
    by blast
  have a: "\<mu> (step_h start (0, 1)) < \<mu> start" by (rule H[OF first_move[OF assms]])
  have b: "\<mu> (step_h (start[0 := 1]) (0, 0)) < \<mu> (start[0 := 1])" by (rule H[OF back_move[OF assms]])
  have a': "\<mu> (start[0 := 1]) < \<mu> start" using a by simp
  have b': "\<mu> start < \<mu> (start[0 := 1])" using b by (simp only: back_step)
  show False using a' b' by simp
qed

section \<open>Histories and distances\<close>

lemma eh_append:
  "phys.enabled_hist c (f @ h) \<longleftrightarrow> phys.enabled_hist c f \<and> phys.enabled_hist (phys.run c f) h"
  by (induction f arbitrary: c) auto

lemma run_append: "phys.run c (f @ h) = phys.run (phys.run c f) h"
  by (induction f arbitrary: c) auto

lemma reach_hist: "\<sigma> \<in> phys.reach \<Longrightarrow> \<exists>h. phys.enabled_hist start h \<and> phys.run start h = \<sigma>"
proof (induction rule: phys.reach.induct)
  case init
  have "phys.enabled_hist start [] \<and> phys.run start [] = start" by simp
  then show ?case by blast
next
  case (succ c l)
  then obtain h where h: "phys.enabled_hist start h" "phys.run start h = c" by blast
  have "phys.enabled_hist start (h @ [l])" using h succ by (simp add: eh_append)
  moreover have "phys.run start (h @ [l]) = step_h c l" using h by (simp add: run_append)
  ultimately show ?case by blast
qed

text \<open>@{text "conn a b k"}: some history of length @{text k} leads from @{text a} to @{text b}.\<close>
definition conn :: "conf \<Rightarrow> conf \<Rightarrow> nat \<Rightarrow> bool" where
  "conn a b k \<longleftrightarrow> (\<exists>h. phys.enabled_hist a h \<and> phys.run a h = b \<and> length h = k)"

text \<open>Distance from the start (the BFS level @{text \<rho>} of the paper).\<close>
definition rho :: "conf \<Rightarrow> nat" where
  "rho \<sigma> = (LEAST k. conn start \<sigma> k)"

lemma rho_le: "phys.enabled_hist start h \<Longrightarrow> rho (phys.run start h) \<le> length h"
  unfolding rho_def conn_def by (rule Least_le) blast

lemma rho_start [simp]: "rho start = 0"
  using rho_le[of "[]"] by simp

lemma rho_witness:
  assumes "\<sigma> \<in> phys.reach"
  shows "\<exists>h. phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>"
proof -
  obtain h where "phys.enabled_hist start h" "phys.run start h = \<sigma>"
    using reach_hist[OF assms] by blast
  then have "conn start \<sigma> (length h)" by (auto simp: conn_def)
  then have "conn start \<sigma> (rho \<sigma>)" unfolding rho_def by (rule LeastI)
  then show ?thesis by (simp add: conn_def)
qed

lemma rho_step:
  assumes r: "\<sigma> \<in> phys.reach" and l: "l \<in> en_h p \<sigma>"
  shows "rho (step_h \<sigma> l) \<le> Suc (rho \<sigma>)"
proof -
  obtain h where h: "phys.enabled_hist start h" "phys.run start h = \<sigma>" "length h = rho \<sigma>"
    using rho_witness[OF r] by blast
  have e: "phys.enabled_hist start (h @ [l])" using h l by (simp add: eh_append)
  have "phys.run start (h @ [l]) = step_h \<sigma> l" using h by (simp add: run_append)
  then show ?thesis using rho_le[OF e] h by simp
qed

text \<open>Triangle inequality along a history.\<close>
lemma rho_run:
  "\<sigma> \<in> phys.reach \<Longrightarrow> phys.enabled_hist \<sigma> h \<Longrightarrow> rho (phys.run \<sigma> h) \<le> rho \<sigma> + length h"
proof (induction h arbitrary: \<sigma>)
  case Nil then show ?case by simp
next
  case (Cons l h)
  have l: "l \<in> en_h p \<sigma>" and eh: "phys.enabled_hist (step_h \<sigma> l) h" using Cons.prems by simp_all
  have r': "step_h \<sigma> l \<in> phys.reach" using Cons.prems(1) l by (rule phys.reach.succ)
  have "rho (phys.run (step_h \<sigma> l) h) \<le> rho (step_h \<sigma> l) + length h" by (rule Cons.IH[OF r' eh])
  also have "\<dots> \<le> Suc (rho \<sigma>) + length h" using rho_step[OF Cons.prems(1) l] by simp
  finally show ?case by simp
qed

end

end
