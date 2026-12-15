(* Hanoi_Budget: the budget CTS, its well-foundedness, and the exactness and counting theorems.
   Split out of the single theory Hanoi_CTS.thy (session CTS_Hanoi), checked with Isabelle2025-2
   on 3 Dec 2026.  Definitions, statements, proofs and names are unchanged; only theory headers and
   locale context brackets were added.  Paper references in comments follow the earlier draft. *)
theory Hanoi_Budget
  imports Hanoi_Layered
begin

section \<open>The budget CTS (Def. 5.1, Lemma 5.2, Thm. 5.5)\<close>

locale hanoi_budget = hanoi +
  fixes B :: nat and hb :: "conf \<Rightarrow> nat"
begin

definition en_b :: "conf \<times> nat \<Rightarrow> lab set" where
  "en_b c = {l \<in> en_h p (fst c). snd c + 1 + hb (step_h (fst c) l) \<le> B}"

definition step_b :: "conf \<times> nat \<Rightarrow> lab \<Rightarrow> conf \<times> nat" where
  "step_b c l = (step_h (fst c) l, Suc (snd c))"

definition mu_b :: "conf \<times> nat \<Rightarrow> nat" where
  "mu_b c = B - snd c"

lemma en_b_finite: "finite (en_b c)"
  by (rule finite_subset[of _ "en_h p (fst c)"]) (auto simp: en_b_def en_h_finite)

lemma mu_b_dec: "l \<in> en_b c \<Longrightarrow> mu_b (step_b c l) < mu_b c"
  by (auto simp: en_b_def step_b_def mu_b_def)

text \<open>Lemma 5.2: the budget CTS is well-founded, whatever the lower bound @{text hb}.\<close>
sublocale bud: cts_wf en_b step_b "(start, 0)" mu_b
  by unfold_locales (simp_all add: en_b_finite mu_b_dec)

lemma bud_hist:
  "bud.enabled_hist c h \<Longrightarrow> phys.enabled_hist (fst c) h \<and> bud.run c h = (phys.run (fst c) h, snd c + length h)"
  by (induction h arbitrary: c) (auto simp: en_b_def step_b_def)

text \<open>Every physical history that ends in the target set and fits in the budget survives the
  pruning, provided @{text hb} never overestimates the remaining distance to the target.\<close>
lemma bud_keeps:
  assumes adm: "\<And>\<tau> g. phys.enabled_hist \<tau> g \<Longrightarrow> phys.run \<tau> g \<in> T \<Longrightarrow> hb \<tau> \<le> length g"
  shows "phys.enabled_hist \<sigma> h \<Longrightarrow> phys.run \<sigma> h \<in> T \<Longrightarrow> k + length h \<le> B
           \<Longrightarrow> bud.enabled_hist (\<sigma>, k) h"
proof (induction h arbitrary: \<sigma> k)
  case Nil then show ?case by simp
next
  case (Cons l h)
  have l: "l \<in> en_h p \<sigma>" and eh: "phys.enabled_hist (step_h \<sigma> l) h"
    and t: "phys.run (step_h \<sigma> l) h \<in> T" using Cons.prems by simp_all
  have "hb (step_h \<sigma> l) \<le> length h" by (rule adm[OF eh t])
  then have "l \<in> en_b (\<sigma>, k)" using l Cons.prems(3) by (simp add: en_b_def)
  moreover have "bud.enabled_hist (step_h \<sigma> l, Suc k) h"
    using Cons.IH[OF eh t, of "Suc k"] Cons.prems(3) by simp
  moreover have "step_b (\<sigma>, k) l = (step_h \<sigma> l, Suc k)" by (simp add: step_b_def)
  ultimately show ?case by simp
qed

text \<open>Thm. 5.5: the histories of the budget CTS that reach @{text "(s, rho s)"} are exactly the
  shortest physical paths to @{text s}; no target configuration is reached early.\<close>
theorem budget_exact:
  assumes adm: "\<And>\<tau> g. phys.enabled_hist \<tau> g \<Longrightarrow> phys.run \<tau> g \<in> T \<Longrightarrow> hb \<tau> \<le> length g"
    and sT: "s \<in> T" and budget: "rho s \<le> B"
  shows "{h \<in> bud.Occ (start, 0). bud.run (start, 0) h = (s, rho s)}
           = {h. phys.enabled_hist start h \<and> phys.run start h = s \<and> length h = rho s}"
proof (rule set_eqI, rule iffI)
  fix h assume "h \<in> {h \<in> bud.Occ (start, 0). bud.run (start, 0) h = (s, rho s)}"
  then have e: "bud.enabled_hist (start, 0) h" and r: "bud.run (start, 0) h = (s, rho s)"
    by (simp_all add: bud.Occ_def)
  then show "h \<in> {h. phys.enabled_hist start h \<and> phys.run start h = s \<and> length h = rho s}"
    using bud_hist[OF e] by simp
next
  fix h assume "h \<in> {h. phys.enabled_hist start h \<and> phys.run start h = s \<and> length h = rho s}"
  then have e: "phys.enabled_hist start h" and r: "phys.run start h = s" and len: "length h = rho s"
    by simp_all
  have rT: "phys.run start h \<in> T" unfolding r by (rule sT)
  have kB: "0 + length h \<le> B" using len budget by simp
  have "bud.enabled_hist (start, 0) h" by (rule bud_keeps[OF adm e rT kB])
  moreover have "bud.run (start, 0) h = (s, rho s)" using bud_hist[OF calculation] r len by simp
  ultimately show "h \<in> {h \<in> bud.Occ (start, 0). bud.run (start, 0) h = (s, rho s)}"
    by (simp add: bud.Occ_def)
qed

corollary budget_count:
  assumes adm: "\<And>\<tau> g. phys.enabled_hist \<tau> g \<Longrightarrow> phys.run \<tau> g \<in> T \<Longrightarrow> hb \<tau> \<le> length g"
    and sT: "s \<in> T" and budget: "rho s \<le> B"
  shows "bud.val (\<lambda>c. if c = (s, rho s) then 1 else 0 :: nat) (start, 0)
           = lay.val (\<lambda>\<tau>. if \<tau> = s then 1 else 0 :: nat) start"
proof -
  have fin: "finite (bud.Occ (start, 0))" by (rule bud.Occ_finite)
  have "bud.val (\<lambda>c. if c = (s, rho s) then 1 else 0 :: nat) (start, 0)
          = (\<Sum>h\<in>bud.Occ (start, 0). if bud.run (start, 0) h = (s, rho s) then 1 else 0)"
    by (simp add: bud.val_occ)
  also have "\<dots> = card {h \<in> bud.Occ (start, 0). bud.run (start, 0) h = (s, rho s)}"
    by (rule sum_indicator_card[OF fin])
  also have "\<dots> = npaths s"
    by (simp add: budget_exact[OF adm sT budget] npaths_def)
  also have "\<dots> = lay.val (\<lambda>\<tau>. if \<tau> = s then 1 else 0 :: nat) start"
    by (rule lay_count[symmetric])
  finally show ?thesis .
qed

theorem budget_no_early_arrival:
  assumes minD: "\<And>t. t \<in> T \<Longrightarrow> t \<in> phys.reach \<Longrightarrow> D \<le> rho t"
    and e: "bud.enabled_hist (start, 0) h" and t: "fst (bud.run (start, 0) h) \<in> T"
  shows "D \<le> length h"
proof -
  have eh: "phys.enabled_hist start h" and r: "bud.run (start, 0) h = (phys.run start h, length h)"
    using bud_hist[OF e] by simp_all
  have tr: "phys.run start h \<in> phys.reach" by (rule phys.reach_run[OF eh])
  have "D \<le> rho (phys.run start h)" using minD t r tr by simp
  also have "\<dots> \<le> length h" by (rule rho_le[OF eh])
  finally show ?thesis .
qed

end

end
