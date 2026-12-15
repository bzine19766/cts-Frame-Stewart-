(* Hanoi_Connect (Tier 1): connectivity of the physical Hanoi CTS.
   Paper: Proposition "Every configuration is reachable".

   Free-standing histories ehist/hrun are introduced so that statements can vary the number of
   discs (the locale hanoi fixes m); they coincide with phys.enabled_hist / phys.run
   (lemmas phys_ehist, phys_hrun).

   Encoding reminder: a configuration is the list of pegs of discs 0,...,m-1 (0 = smallest).
   Legality of moving disc d only looks at the discs i < d; larger discs never block. *)
theory Hanoi_Connect
  imports Hanoi_Physical
begin

section \<open>Free-standing histories\<close>

fun ehist :: "nat \<Rightarrow> conf \<Rightarrow> lab list \<Rightarrow> bool" where
  "ehist p c [] = True"
| "ehist p c (l # h) = (l \<in> en_h p c \<and> ehist p (step_h c l) h)"

fun hrun :: "conf \<Rightarrow> lab list \<Rightarrow> conf" where
  "hrun c [] = c"
| "hrun c (l # h) = hrun (step_h c l) h"

lemma ehist_append: "ehist p c (f @ h) \<longleftrightarrow> ehist p c f \<and> ehist p (hrun c f) h"
  by (induction f arbitrary: c) auto

lemma hrun_append: "hrun c (f @ h) = hrun (hrun c f) h"
  by (induction f arbitrary: c) auto

section \<open>Adding larger discs does not affect the moves of smaller ones\<close>

lemma en_h_append:
  assumes "(d, Y) \<in> en_h p \<sigma>"
  shows "(d, Y) \<in> en_h p (\<sigma> @ r)"
  using assms by (auto simp: en_h_iff nth_append)

lemma ehist_lift:
  "ehist p \<sigma> h \<Longrightarrow> ehist p (\<sigma> @ r) h \<and> hrun (\<sigma> @ r) h = hrun \<sigma> h @ r"
proof (induction h arbitrary: \<sigma>)
  case Nil then show ?case by simp
next
  case (Cons l h)
  obtain d Y where l: "l = (d, Y)" by (cases l)
  have en: "(d, Y) \<in> en_h p \<sigma>" and eh: "ehist p (\<sigma>[d := Y]) h"
    using Cons.prems by (simp_all add: l)
  have d: "d < length \<sigma>" using en by (simp add: en_h_iff)
  have upd: "(\<sigma> @ r)[d := Y] = \<sigma>[d := Y] @ r" using d by (simp add: list_update_append)
  have IH: "ehist p (\<sigma>[d := Y] @ r) h \<and> hrun (\<sigma>[d := Y] @ r) h = hrun (\<sigma>[d := Y]) h @ r"
    by (rule Cons.IH[OF eh])
  show ?case using en_h_append[OF en, of r] IH upd d by (simp add: l)
qed

section \<open>Connectivity for any number of discs\<close>

text \<open>Between any two configurations with the same number of discs (pegs below @{text p}) there is
  a history.  Induction on the number of discs: if the largest disc is already in place, move the
  others; otherwise park the others on a third peg @{text z}, move the largest disc, and move the
  others to their places.\<close>
lemma conn_general:
  assumes p: "3 \<le> p"
  shows "length \<sigma> = n \<Longrightarrow> length \<tau> = n \<Longrightarrow> set \<sigma> \<subseteq> {..<p} \<Longrightarrow> set \<tau> \<subseteq> {..<p}
         \<Longrightarrow> \<exists>h. ehist p \<sigma> h \<and> hrun \<sigma> h = \<tau>"
proof (induction n arbitrary: \<sigma> \<tau>)
  case 0
  then have "\<sigma> = []" "\<tau> = []" by simp_all
  then show ?case by (intro exI[of _ "[]"]) simp
next
  case (Suc n)
  obtain \<sigma>' x where \<sigma>: "\<sigma> = \<sigma>' @ [x]"
    using Suc.prems(1) by (cases \<sigma> rule: rev_cases) auto
  obtain \<tau>' y where \<tau>: "\<tau> = \<tau>' @ [y]"
    using Suc.prems(2) by (cases \<tau> rule: rev_cases) auto
  have ls: "length \<sigma>' = n" using Suc.prems(1) \<sigma> by simp
  have lt: "length \<tau>' = n" using Suc.prems(2) \<tau> by simp
  have s\<sigma>: "set \<sigma>' \<subseteq> {..<p}" using Suc.prems(3) \<sigma> by auto
  have s\<tau>: "set \<tau>' \<subseteq> {..<p}" and y: "y < p" using Suc.prems(4) \<tau> by auto
  show ?case
  proof (cases "x = y")
    case True
    obtain h where h: "ehist p \<sigma>' h" "hrun \<sigma>' h = \<tau>'"
      using Suc.IH[OF ls lt s\<sigma> s\<tau>] by blast
    have "ehist p (\<sigma>' @ [x]) h \<and> hrun (\<sigma>' @ [x]) h = \<tau>' @ [x]"
      using ehist_lift[OF h(1), of "[x]"] h(2) by simp
    then show ?thesis using \<sigma> \<tau> True by blast
  next
    case False
    define z where "z = (if x \<noteq> 0 \<and> y \<noteq> 0 then 0 else if x \<noteq> 1 \<and> y \<noteq> 1 then 1 else (2::nat))"
    have z: "z < p" "z \<noteq> x" "z \<noteq> y" using p False by (auto simp: z_def)
    define Z where "Z = replicate n z"
    have lZ: "length Z = n" by (simp add: Z_def)
    have sZ: "set Z \<subseteq> {..<p}" using z(1) by (auto simp: Z_def)
    obtain h1 where h1: "ehist p \<sigma>' h1" "hrun \<sigma>' h1 = Z"
      using Suc.IH[OF ls lZ s\<sigma> sZ] by blast
    obtain h2 where h2: "ehist p Z h2" "hrun Z h2 = \<tau>'"
      using Suc.IH[OF lZ lt sZ s\<tau>] by blast
    have L1: "ehist p (\<sigma>' @ [x]) h1 \<and> hrun (\<sigma>' @ [x]) h1 = Z @ [x]"
      using ehist_lift[OF h1(1), of "[x]"] h1(2) by simp
    have L2: "ehist p (Z @ [y]) h2 \<and> hrun (Z @ [y]) h2 = \<tau>' @ [y]"
      using ehist_lift[OF h2(1), of "[y]"] h2(2) by simp
    have m: "(n, y) \<in> en_h p (Z @ [x])"
      using z y False by (auto simp: en_h_iff Z_def nth_append)
    have s: "step_h (Z @ [x]) (n, y) = Z @ [y]"
      using lZ by (simp add: list_update_append)
    have e: "ehist p (\<sigma>' @ [x]) (h1 @ (n, y) # h2)"
      using L1 m s L2 lZ by (simp add: ehist_append)
    have r: "hrun (\<sigma>' @ [x]) (h1 @ (n, y) # h2) = \<tau>' @ [y]"
      using L1 s L2 lZ by (simp add: hrun_append)
    show ?thesis using e r \<sigma> \<tau> by blast
  qed
qed

section \<open>Connectivity of the physical CTS\<close>

context hanoi
begin

lemma phys_ehist: "phys.enabled_hist c h = ehist p c h"
  by (induction h arbitrary: c) auto

lemma phys_hrun: "phys.run c h = hrun c h"
  by (induction h arbitrary: c) auto

theorem connected:
  assumes "valid \<sigma>" and "valid \<tau>"
  shows "\<exists>h. phys.enabled_hist \<sigma> h \<and> phys.run \<sigma> h = \<tau>"
proof -
  have f: "length \<sigma> = length \<sigma>" "length \<tau> = length \<sigma>" "set \<sigma> \<subseteq> {..<p}" "set \<tau> \<subseteq> {..<p}"
    using assms by (auto simp: valid_def)
  obtain h where "ehist p \<sigma> h" "hrun \<sigma> h = \<tau>"
    using conn_general[OF three_pegs f] by blast
  then show ?thesis by (auto simp: phys_ehist phys_hrun)
qed

text \<open>Proposition "every configuration is reachable": the reachable configurations of the
  physical CTS are exactly the valid ones (all p^m of them).\<close>
theorem reach_iff_valid: "\<sigma> \<in> phys.reach \<longleftrightarrow> valid \<sigma>"
proof
  assume "\<sigma> \<in> phys.reach"
  then show "valid \<sigma>" by (rule reach_valid)
next
  assume v: "valid \<sigma>"
  obtain h where "phys.enabled_hist start h" "phys.run start h = \<sigma>"
    using connected[OF valid_start v] by blast
  then show "\<sigma> \<in> phys.reach" using phys.reach_run by metis
qed

end

end
