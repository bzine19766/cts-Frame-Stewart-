(* Hanoi_Layered: the forward-layered CTS (well-founded), its histories are the shortest physical
   paths, its counting valuation counts them; potentials give lower bounds.
   Split out of the single theory Hanoi_CTS.thy (session CTS_Hanoi), checked with Isabelle2025-2
   on 3 Dec 2026.  Definitions, statements, proofs and names are unchanged; only theory headers and
   locale context brackets were added.  Paper references in comments follow the earlier draft. *)
theory Hanoi_Layered
  imports Hanoi_Physical
begin

context hanoi
begin

section \<open>The layered CTS (Prop. 3.8)\<close>

text \<open>Keep only the moves that go one level further from the start.\<close>
definition en_lay :: "conf \<Rightarrow> lab set" where
  "en_lay \<sigma> = {l \<in> en_h p \<sigma>. valid \<sigma> \<and> rho (step_h \<sigma> l) = Suc (rho \<sigma>)}"

definition ecc :: nat where
  "ecc = Max (rho ` {\<sigma>. valid \<sigma>})"

definition mu_lay :: "conf \<Rightarrow> nat" where
  "mu_lay \<sigma> = ecc - rho \<sigma>"

lemma rho_le_ecc: "valid \<sigma> \<Longrightarrow> rho \<sigma> \<le> ecc"
  unfolding ecc_def by (rule Max_ge) (auto simp: valid_finite)

lemma en_lay_finite: "finite (en_lay \<sigma>)"
  by (rule finite_subset[of _ "en_h p \<sigma>"]) (auto simp: en_lay_def en_h_finite)

lemma mu_lay_dec: "l \<in> en_lay \<sigma> \<Longrightarrow> mu_lay (step_h \<sigma> l) < mu_lay \<sigma>"
proof -
  assume l: "l \<in> en_lay \<sigma>"
  then have v: "valid \<sigma>" and lh: "l \<in> en_h p \<sigma>" and up: "rho (step_h \<sigma> l) = Suc (rho \<sigma>)"
    by (simp_all add: en_lay_def)
  have "rho (step_h \<sigma> l) \<le> ecc" using rho_le_ecc[OF valid_step[OF v lh]] .
  then show ?thesis using up by (simp add: mu_lay_def)
qed

sublocale lay: cts_wf en_lay step_h start mu_lay
  by unfold_locales (simp_all add: en_lay_finite mu_lay_dec)

text \<open>(i) is the interpretation above. (ii) Histories of the layered CTS are shortest paths.\<close>

lemma lay_hist_phys:
  "lay.enabled_hist c h \<Longrightarrow> phys.enabled_hist c h \<and> lay.run c h = phys.run c h"
  by (induction h arbitrary: c) (auto simp: en_lay_def)

lemma lay_hist_rho:
  "lay.enabled_hist c h \<Longrightarrow> rho (lay.run c h) = rho c + length h"
  by (induction h arbitrary: c) (auto simp: en_lay_def)

text \<open>A physical history is \emph{tight} if it gains one level per move.\<close>
lemma tight_is_layered:
  "\<sigma> \<in> phys.reach \<Longrightarrow> phys.enabled_hist \<sigma> h \<Longrightarrow> rho (phys.run \<sigma> h) = rho \<sigma> + length h
     \<Longrightarrow> lay.enabled_hist \<sigma> h"
proof (induction h arbitrary: \<sigma>)
  case Nil then show ?case by simp
next
  case (Cons l h)
  have l: "l \<in> en_h p \<sigma>" and eh: "phys.enabled_hist (step_h \<sigma> l) h" using Cons.prems(2) by simp_all
  have r': "step_h \<sigma> l \<in> phys.reach" using Cons.prems(1) l by (rule phys.reach.succ)
  have tri: "rho (phys.run (step_h \<sigma> l) h) \<le> rho (step_h \<sigma> l) + length h"
    by (rule rho_run[OF r' eh])
  have full: "rho (phys.run (step_h \<sigma> l) h) = rho \<sigma> + Suc (length h)"
    using Cons.prems(3) by simp
  have ge: "Suc (rho \<sigma>) \<le> rho (step_h \<sigma> l)" using tri full by simp
  have up: "rho (step_h \<sigma> l) = Suc (rho \<sigma>)" using ge rho_step[OF Cons.prems(1) l] by simp
  have "l \<in> en_lay \<sigma>" using l up reach_valid[OF Cons.prems(1)] by (simp add: en_lay_def)
  moreover have "lay.enabled_hist (step_h \<sigma> l) h"
    using Cons.IH[OF r' eh] full up by simp
  ultimately show ?case by simp
qed

theorem lay_hist_shortest:
  "lay.enabled_hist start h \<and> lay.run start h = \<sigma>
     \<longleftrightarrow> phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>"
proof
  assume a: "lay.enabled_hist start h \<and> lay.run start h = \<sigma>"
  then show "phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>"
    using lay_hist_phys[of start h] lay_hist_rho[of start h] by auto
next
  assume a: "phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>"
  then have "lay.enabled_hist start h"
    using tight_is_layered[OF phys.reach.init, of h] by simp
  then show "lay.enabled_hist start h \<and> lay.run start h = \<sigma>"
    using a lay_hist_phys[of start h] by simp
qed

text \<open>(iii) The counting valuation with contribution @{text "[\<cdot> = \<sigma>]"} counts the shortest paths.\<close>

definition npaths :: "conf \<Rightarrow> nat" where
  "npaths \<sigma> = card {h. phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>}"

theorem lay_count:
  "lay.val (\<lambda>\<tau>. if \<tau> = \<sigma> then 1 else 0 :: nat) start = npaths \<sigma>"
proof -
  have fin: "finite (lay.Occ start)" by (rule lay.Occ_finite)
  have "lay.val (\<lambda>\<tau>. if \<tau> = \<sigma> then 1 else 0 :: nat) start
          = (\<Sum>h\<in>lay.Occ start. if lay.run start h = \<sigma> then 1 else 0)"
    by (simp add: lay.val_occ)
  also have "\<dots> = card {h \<in> lay.Occ start. lay.run start h = \<sigma>}"
    by (rule sum_indicator_card[OF fin])
  also have "{h \<in> lay.Occ start. lay.run start h = \<sigma>}
           = {h. phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>}"
  proof (rule set_eqI)
    fix h
    show "h \<in> {h \<in> lay.Occ start. lay.run start h = \<sigma>}
          \<longleftrightarrow> h \<in> {h. phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>}"
      using lay_hist_shortest[of h \<sigma>] by (auto simp: lay.Occ_def)
  qed
  finally show ?thesis by (simp add: npaths_def)
qed

section \<open>Potentials give lower bounds (Prop. 9.2)\<close>

theorem potential_lower_bound:
  fixes \<phi> :: "conf \<Rightarrow> int" and T :: "conf set"
  assumes onT: "\<And>t. t \<in> T \<Longrightarrow> \<phi> t \<le> 0"
    and lip: "\<And>c l. l \<in> en_h p c \<Longrightarrow> \<phi> c \<le> \<phi> (step_h c l) + 1"
  shows "phys.enabled_hist c h \<Longrightarrow> phys.run c h \<in> T \<Longrightarrow> \<phi> c \<le> int (length h)"
proof (induction h arbitrary: c)
  case Nil then show ?case using onT by simp
next
  case (Cons l h)
  have l: "l \<in> en_h p c" and eh: "phys.enabled_hist (step_h c l) h"
    and t: "phys.run (step_h c l) h \<in> T" using Cons.prems by simp_all
  have "\<phi> (step_h c l) \<le> int (length h)" by (rule Cons.IH[OF eh t])
  then show ?case using lip[OF l] by simp
qed

end

end
