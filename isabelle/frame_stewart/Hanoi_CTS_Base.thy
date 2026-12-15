(* Hanoi_CTS_Base: the minimal extract of the general CTS theory used by the Frame-Stewart
   (multi-peg Tower of Hanoi) development.  Session parent: HOL-Library only.

   PROVENANCE.  Every definition and lemma below is copied VERBATIM (same names, same statements,
   same proofs) from the session CTS_Base of the general CTS development, version of 11 Nov 2026,
   as built with Isabelle2025-2 on 3 Dec 2026.  Source files and MD5 checksums:
     CTS_Core.thy        48f70e8ec9662afceb9d562c107380f1   entire file body (locales cts, cts_wf;
                         reach, run, enabled_hist, reach_run, reach_invariant, no_infinite_run)
     CTS_Valuation.thy   7b327ab6835146d1afee69b25a4146a6   val, val_eq, val_unique
                         (omitted: sum_hom, val_hom, valr, val_valr_inj)
     CTS_Frontier.thy    c9e0398b2560f87a5c92257cd30ea330   cts_inj_Cons, sum_Cons_UN; Occ, Occ_Nil,
                         Occ_unfold, Occ_finite, enabled_hist_append, run_append, hist_length,
                         val_occ  (omitted: cts_inj_append, sum_append_UN, frontiers)
     CTS_Relational.thy  2c6f81bf92edb07933002bc1fa58cf08   sum_indicator_card  (omitted: the rest)
   Only the theory header, the section structure and comments were changed.  The original
   source comments that say "not yet checked" are out of date: CTS_Base builds with Isabelle2025-2. *)
theory Hanoi_CTS_Base
  imports Main
begin

section \<open>Labelled CTS, reachability, histories, measures  (from CTS_Core.thy)\<close>

text \<open>A labelled CTS: finite sets of enabled labels and a (total) step function.
  Only the values of @{text step} on enabled labels are ever used.\<close>
locale cts =
  fixes en   :: "'c \<Rightarrow> 'l set"
    and step :: "'c \<Rightarrow> 'l \<Rightarrow> 'c"
    and c0   :: "'c"
  assumes en_finite: "finite (en c)"
begin

inductive_set reach :: "'c set" where
  init: "c0 \<in> reach"
| succ: "c \<in> reach \<Longrightarrow> l \<in> en c \<Longrightarrow> step c l \<in> reach"

text \<open>Histories (occurrences) and the configuration they run to.\<close>
fun run :: "'c \<Rightarrow> 'l list \<Rightarrow> 'c" where
  "run c [] = c"
| "run c (l # h) = run (step c l) h"

fun enabled_hist :: "'c \<Rightarrow> 'l list \<Rightarrow> bool" where
  "enabled_hist c [] = True"
| "enabled_hist c (l # h) = (l \<in> en c \<and> enabled_hist (step c l) h)"

lemma reach_run: "enabled_hist c0 h \<Longrightarrow> run c0 h \<in> reach"
proof -
  have "c \<in> reach \<Longrightarrow> enabled_hist c h \<Longrightarrow> run c h \<in> reach" for c
    by (induction h arbitrary: c) (auto intro: reach.succ)
  then show "enabled_hist c0 h \<Longrightarrow> run c0 h \<in> reach" using reach.init by blast
qed

lemma reach_invariant:
  assumes "Inv c0" and "\<And>c l. Inv c \<Longrightarrow> l \<in> en c \<Longrightarrow> Inv (step c l)" and "c \<in> reach"
  shows "Inv c"
  using assms(3) by (induction rule: reach.induct) (auto intro: assms(1,2))

end

text \<open>A measure into the naturals (sufficient for finitely branching well-founded systems, Prop. 3.6).\<close>
locale cts_wf = cts en step c0
  for en :: "'c \<Rightarrow> 'l set" and step :: "'c \<Rightarrow> 'l \<Rightarrow> 'c" and c0 :: 'c +
  fixes mu :: "'c \<Rightarrow> nat"
  assumes mu_dec: "l \<in> en c \<Longrightarrow> mu (step c l) < mu c"
begin

lemma no_infinite_run: "\<not> (\<forall>i. f (Suc i) = step (f i) (ls i) \<and> ls i \<in> en (f i))"
proof
  assume H: "\<forall>i. f (Suc i) = step (f i) (ls i) \<and> ls i \<in> en (f i)"
  have "mu (f i) + i \<le> mu (f 0)" for i
  proof (induction i)
    case 0 then show ?case by simp
  next
    case (Suc i)
    have "mu (f (Suc i)) < mu (f i)" using H mu_dec by metis
    then show ?case using Suc by simp
  qed
  from this[of "Suc (mu (f 0))"] show False by simp
qed

end

section \<open>Valuations: existence and uniqueness  (from CTS_Valuation.thy)\<close>

declare sum.cong [fundef_cong]

context cts_wf
begin

function val :: "('c \<Rightarrow> 'k::comm_monoid_add) \<Rightarrow> 'c \<Rightarrow> 'k" where
  "val g c = g c + (\<Sum>l\<in>en c. val g (step c l))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(g, c). mu c)") (auto simp: mu_dec)

declare val.simps [simp del]

lemma val_eq: "val g c = g c + (\<Sum>l\<in>en c. val g (step c l))"
  by (rule val.simps)

text \<open>Uniqueness (Prop. 4.3): any solution of the valuation equation is @{const val}.\<close>
lemma val_unique:
  assumes eq: "\<And>c. W c = g c + (\<Sum>l\<in>en c. W (step c l))"
  shows "W c = val g c"
proof (induction c rule: measure_induct_rule[of mu])
  case (less c)
  have "W c = g c + (\<Sum>l\<in>en c. W (step c l))" by (rule eq)
  also have "\<dots> = g c + (\<Sum>l\<in>en c. val g (step c l))"
    by (simp add: less.IH mu_dec cong: sum.cong)
  also have "\<dots> = val g c" by (rule val_eq[symmetric])
  finally show ?case .
qed

end

section \<open>Reindexing, occurrences, valuation as a sum over occurrences  (from CTS_Frontier.thy)\<close>


lemma cts_inj_Cons: "inj_on ((#) x) A"
  by (rule inj_onI) simp

lemma sum_Cons_UN:
  assumes "finite L" and "\<forall>l\<in>L. finite (A l)"
  shows "(\<Sum>h\<in>(\<Union>l\<in>L. (#) l ` A l). f h) = (\<Sum>l\<in>L. \<Sum>h\<in>A l. f (l # h))"
proof -
  have dj: "\<forall>l\<in>L. \<forall>l'\<in>L. l \<noteq> l' \<longrightarrow> (#) l ` A l \<inter> (#) l' ` A l' = {}" by auto
  have fA: "\<forall>l\<in>L. finite ((#) l ` A l)" using assms(2) by simp
  have "(\<Sum>h\<in>(\<Union>l\<in>L. (#) l ` A l). f h) = (\<Sum>l\<in>L. \<Sum>h\<in>(#) l ` A l. f h)"
    by (rule sum.UNION_disjoint[OF assms(1) fA dj])
  also have "\<dots> = (\<Sum>l\<in>L. \<Sum>h\<in>A l. f (l # h))"
    by (rule sum.cong[OF refl]) (simp add: sum.reindex[OF cts_inj_Cons] comp_def)
  finally show ?thesis .
qed

context cts_wf
begin

section \<open>Occurrences\<close>

text \<open>An occurrence below @{text c} is an enabled history from @{text c}; it runs to a configuration.
  Different occurrences may run to the same configuration.\<close>
definition Occ :: "'c \<Rightarrow> 'l list set" where
  "Occ c = {h. enabled_hist c h}"

lemma Occ_Nil [simp]: "[] \<in> Occ c"
  by (simp add: Occ_def)

lemma Occ_unfold: "Occ c = insert [] (\<Union>l\<in>en c. (#) l ` Occ (step c l))"
proof (rule set_eqI)
  fix h
  show "h \<in> Occ c \<longleftrightarrow> h \<in> insert [] (\<Union>l\<in>en c. (#) l ` Occ (step c l))"
    by (cases h) (auto simp: Occ_def)
qed

lemma Occ_finite: "finite (Occ c)"
proof (induction c rule: measure_induct_rule[of mu])
  case (less c)
  have "\<forall>l\<in>en c. finite (Occ (step c l))" using less.IH mu_dec by blast
  then have "finite (\<Union>l\<in>en c. (#) l ` Occ (step c l))" using en_finite by simp
  then show ?case by (simp only: Occ_unfold[of c] finite_insert)
qed

lemma enabled_hist_append:
  "enabled_hist c (f @ h) \<longleftrightarrow> enabled_hist c f \<and> enabled_hist (run c f) h"
  by (induction f arbitrary: c) auto

lemma run_append: "run c (f @ h) = run (run c f) h"
  by (induction f arbitrary: c) auto

lemma hist_length: "enabled_hist c h \<Longrightarrow> length h \<le> mu c"
proof (induction h arbitrary: c)
  case Nil then show ?case by simp
next
  case (Cons l h)
  have "length h \<le> mu (step c l)" using Cons.IH Cons.prems by simp
  moreover have "mu (step c l) < mu c" using Cons.prems mu_dec by simp
  ultimately show ?case by simp
qed

section \<open>The valuation is the sum of the contributions of all occurrences\<close>

theorem val_occ: "val g c = (\<Sum>h\<in>Occ c. g (run c h))"
proof (induction c rule: measure_induct_rule[of mu])
  case (less c)
  let ?U = "\<Union>l\<in>en c. (#) l ` Occ (step c l)"
  have fO: "\<forall>l\<in>en c. finite (Occ (step c l))" using Occ_finite by blast
  have fU: "finite ?U" using fO en_finite by simp
  have nU: "[] \<notin> ?U" by auto
  have A: "(\<Sum>h\<in>Occ c. g (run c h)) = g c + (\<Sum>h\<in>?U. g (run c h))"
  proof -
    have "(\<Sum>h\<in>Occ c. g (run c h)) = (\<Sum>h\<in>insert [] ?U. g (run c h))"
      by (simp only: Occ_unfold[of c])
    also have "\<dots> = g (run c []) + (\<Sum>h\<in>?U. g (run c h))"
      by (rule sum.insert[OF fU nU])
    finally show ?thesis by simp
  qed
  have B: "(\<Sum>h\<in>?U. g (run c h)) = (\<Sum>l\<in>en c. \<Sum>h\<in>Occ (step c l). g (run (step c l) h))"
    using sum_Cons_UN[OF en_finite fO, of "\<lambda>h. g (run c h)"] by simp
  have "val g c = g c + (\<Sum>l\<in>en c. val g (step c l))" by (rule val_eq)
  also have "\<dots> = g c + (\<Sum>l\<in>en c. \<Sum>h\<in>Occ (step c l). g (run (step c l) h))"
    by (simp add: less.IH mu_dec cong: sum.cong)
  also have "\<dots> = g c + (\<Sum>h\<in>?U. g (run c h))" using B by simp
  also have "\<dots> = (\<Sum>h\<in>Occ c. g (run c h))" using A by simp
  finally show ?case .
qed

end

section \<open>A counting lemma  (from CTS_Relational.thy)\<close>

lemma sum_indicator_card:
  assumes "finite A"
  shows "(\<Sum>d\<in>A. if Q d then 1 else 0 :: nat) = card {d \<in> A. Q d}"
  using assms
proof (induction rule: finite_induct)
  case empty then show ?case by simp
next
  case (insert x A)
  have fin: "finite {d \<in> A. Q d}" by (rule finite_subset[OF _ insert.hyps(1)]) auto
  have nx: "x \<notin> {d \<in> A. Q d}" using insert.hyps(2) by simp
  show ?case
  proof (cases "Q x")
    case True
    have e: "{d \<in> insert x A. Q d} = insert x {d \<in> A. Q d}" using True by auto
    show ?thesis using insert True by (simp only: e card_insert_disjoint[OF fin nx]) simp
  next
    case False
    have e: "{d \<in> insert x A. Q d} = {d \<in> A. Q d}" using False by auto
    show ?thesis using insert False by (simp only: e) simp
  qed
qed

end
