(* Hanoi_Projection (Tier 1): admissible lower bounds from exact distances in projected systems.
   Paper: Lemma "Lower bounds from fewer discs" and Definition "The lower bound h of the
   experiments"; the budget-exactness theorem instantiated with that concrete h.

   Three different objects are kept apart:
     gdist p tau      the EXACT distance, in the Hanoi system with length tau discs, from tau to the
                      target set G (defined as a LEAST; it is the quantity the GPU tabulates).
     hblocks p bs     a SUM of such exact distances over disjoint blocks of consecutive discs: an
                      ADMISSIBLE LOWER BOUND for the distance to G in the ORIGINAL system
                      (lemma hblocks_adm), in general not equal to it.
     budget_exact_pdb correctness of PRUNING the budget CTS with that lower bound.

   A block (a, k) is the set of discs a, ..., a+k-1; the projection of a configuration onto it is
   take k (drop a sigma), i.e. the restriction renumbered by a shift.  The experiments only use
   blocks of consecutive discs. *)
theory Hanoi_Projection
  imports Hanoi_Connect Hanoi_Budget
begin

section \<open>The target set and exact distances\<close>

text \<open>@{text "inG p \<tau>"}: no disc on peg 0, and some peg among 1..p-1 is empty (the set G of
  the half-search theorem).\<close>
definition inG :: "nat \<Rightarrow> conf \<Rightarrow> bool" where
  "inG p \<tau> \<longleftrightarrow> 0 \<notin> set \<tau> \<and> (\<exists>Y. 0 < Y \<and> Y < p \<and> Y \<notin> set \<tau>)"

text \<open>Exact distance to G in the Hanoi system with @{text "length \<tau>"} discs.\<close>
definition gdist :: "nat \<Rightarrow> conf \<Rightarrow> nat" where
  "gdist p \<tau> = (LEAST n. \<exists>h. ehist p \<tau> h \<and> inG p (hrun \<tau> h) \<and> length h = n)"

lemma gdist_le:
  "ehist p \<tau> h \<Longrightarrow> inG p (hrun \<tau> h) \<Longrightarrow> gdist p \<tau> \<le> length h"
  unfolding gdist_def by (rule Least_le) blast

section \<open>Projection onto a block of consecutive discs\<close>

definition inblk :: "nat \<Rightarrow> nat \<Rightarrow> lab \<Rightarrow> bool" where
  "inblk a k l \<longleftrightarrow> a \<le> fst l \<and> fst l < a + k"

definition ph :: "nat \<Rightarrow> nat \<Rightarrow> lab list \<Rightarrow> lab list" where
  "ph a k h = map (\<lambda>l. (fst l - a, snd l)) (filter (inblk a k) h)"

lemma proj_in:
  assumes en: "(d, Y) \<in> en_h p \<sigma>" and ad: "a \<le> d" and dk: "d < a + k"
  shows "(d - a, Y) \<in> en_h p (take k (drop a \<sigma>))"
proof -
  from en have d: "d < length \<sigma>" and Yp: "Y < p" and nY: "Y \<noteq> \<sigma> ! d"
    and top: "\<forall>i<d. \<sigma> ! i \<noteq> \<sigma> ! d" and free: "\<forall>i<d. \<sigma> ! i \<noteq> Y"
    by (simp_all add: en_h_iff)
  let ?t = "take k (drop a \<sigma>)"
  have nth_t: "\<And>i. i < k \<Longrightarrow> a + i < length \<sigma> \<Longrightarrow> ?t ! i = \<sigma> ! (a + i)"
    by simp
  have l1: "d - a < length \<sigma> - a" using d ad by (rule diff_less_mono)
  have l2: "d - a < k" using ad dk by arith
  have len: "d - a < length ?t" using l1 l2 by simp
  have td: "?t ! (d - a) = \<sigma> ! d" using nth_t[of "d - a"] d ad dk by simp
  have rest: "\<forall>i<d - a. ?t ! i \<noteq> \<sigma> ! d \<and> ?t ! i \<noteq> Y"
  proof (intro allI impI)
    fix i assume i: "i < d - a"
    have ti: "?t ! i = \<sigma> ! (a + i)" using nth_t[of i] i d ad dk by simp
    have ai: "a + i < d" using i ad by simp
    have "\<sigma> ! (a + i) \<noteq> \<sigma> ! d" using top ai by blast
    moreover have "\<sigma> ! (a + i) \<noteq> Y" using free ai by blast
    ultimately show "?t ! i \<noteq> \<sigma> ! d \<and> ?t ! i \<noteq> Y" using ti by simp
  qed
  have c3: "Y \<noteq> ?t ! (d - a)" unfolding td by (rule nY)
  have c4: "\<forall>i<d - a. ?t ! i \<noteq> ?t ! (d - a)" unfolding td using rest by blast
  have c5: "\<forall>i<d - a. ?t ! i \<noteq> Y" using rest by blast
  show ?thesis unfolding en_h_iff using len Yp c3 c4 c5 by blast
qed

lemma proj_step_in:
  assumes "a \<le> d" "d < a + k"
  shows "take k (drop a (\<sigma>[d := Y])) = (take k (drop a \<sigma>))[d - a := Y]"
  using assms by (simp add: drop_update_swap take_update_swap)

lemma proj_step_out:
  assumes "\<not> (a \<le> d \<and> d < a + k)"
  shows "take k (drop a (\<sigma>[d := Y])) = take k (drop a \<sigma>)"
proof (cases "d < a")
  case True
  then show ?thesis by (simp add: drop_update_cancel)
next
  case False
  then have ad: "a \<le> d" and kd: "k \<le> d - a" using assms by auto
  have "drop a (\<sigma>[d := Y]) = (drop a \<sigma>)[d - a := Y]" using ad by (rule drop_update_swap)
  then show ?thesis using kd by (simp add: take_update_cancel)
qed

text \<open>Projecting a history: keep the moves of the discs of the block, renumbered.\<close>
lemma proj_hist:
  "ehist p \<sigma> h \<Longrightarrow>
     ehist p (take k (drop a \<sigma>)) (ph a k h) \<and>
     hrun (take k (drop a \<sigma>)) (ph a k h) = take k (drop a (hrun \<sigma> h))"
proof (induction h arbitrary: \<sigma>)
  case Nil then show ?case by (simp add: ph_def)
next
  case (Cons l h)
  obtain d Y where l: "l = (d, Y)" by (cases l)
  have en: "(d, Y) \<in> en_h p \<sigma>" and eh: "ehist p (\<sigma>[d := Y]) h"
    using Cons.prems by (simp_all add: l)
  have IH: "ehist p (take k (drop a (\<sigma>[d := Y]))) (ph a k h) \<and>
            hrun (take k (drop a (\<sigma>[d := Y]))) (ph a k h) = take k (drop a (hrun (\<sigma>[d := Y]) h))"
    by (rule Cons.IH[OF eh])
  show ?case
  proof (cases "a \<le> d \<and> d < a + k")
    case True
    have php: "ph a k (l # h) = (d - a, Y) # ph a k h" using True by (simp add: ph_def inblk_def l)
    have m: "(d - a, Y) \<in> en_h p (take k (drop a \<sigma>))" using proj_in[OF en] True by blast
    have s: "take k (drop a (\<sigma>[d := Y])) = (take k (drop a \<sigma>))[d - a := Y]"
      using True by (simp add: proj_step_in)
    have "ehist p (take k (drop a \<sigma>)) ((d - a, Y) # ph a k h)" using m IH s by simp
    moreover have "hrun (take k (drop a \<sigma>)) ((d - a, Y) # ph a k h) = take k (drop a (hrun \<sigma> (l # h)))"
      using IH s by (simp add: l)
    ultimately show ?thesis by (simp add: php)
  next
    case False
    have php: "ph a k (l # h) = ph a k h" using False by (simp add: ph_def inblk_def l)
    have s: "take k (drop a (\<sigma>[d := Y])) = take k (drop a \<sigma>)" using False by (rule proj_step_out)
    have "ehist p (take k (drop a \<sigma>)) (ph a k h)" using IH s by simp
    moreover have "hrun (take k (drop a \<sigma>)) (ph a k h) = take k (drop a (hrun \<sigma> (l # h)))"
      using IH s by (simp add: l)
    ultimately show ?thesis by (simp add: php)
  qed
qed

lemma inG_proj: "inG p \<tau> \<Longrightarrow> inG p (take k (drop a \<tau>))"
proof -
  assume g: "inG p \<tau>"
  have sub: "set (take k (drop a \<tau>)) \<subseteq> set \<tau>"
    by (meson set_drop_subset set_take_subset subset_trans)
  show ?thesis using g sub by (auto simp: inG_def)
qed

text \<open>One block: the exact distance of the projection is at most the number of moves of the
  block's discs in any history of the original system that reaches G.\<close>
lemma gdist_proj_le:
  assumes "ehist p \<sigma> h" and "inG p (hrun \<sigma> h)"
  shows "gdist p (take k (drop a \<sigma>)) \<le> length (filter (inblk a k) h)"
proof -
  have P: "ehist p (take k (drop a \<sigma>)) (ph a k h)"
    and R: "hrun (take k (drop a \<sigma>)) (ph a k h) = take k (drop a (hrun \<sigma> h))"
    using proj_hist[OF assms(1)] by simp_all
  have "inG p (hrun (take k (drop a \<sigma>)) (ph a k h))" unfolding R by (rule inG_proj[OF assms(2)])
  then have "gdist p (take k (drop a \<sigma>)) \<le> length (ph a k h)" by (rule gdist_le[OF P])
  then show ?thesis by (simp add: ph_def)
qed

section \<open>Several disjoint blocks: an admissible lower bound\<close>

fun disj_blocks :: "(nat \<times> nat) list \<Rightarrow> bool" where
  "disj_blocks [] = True"
| "disj_blocks (b # bs) =
     ((\<forall>b'\<in>set bs. \<forall>d. \<not> (fst b \<le> d \<and> d < fst b + snd b \<and> fst b' \<le> d \<and> d < fst b' + snd b'))
      \<and> disj_blocks bs)"

definition hblocks :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> conf \<Rightarrow> nat" where
  "hblocks p bs \<sigma> = sum_list (map (\<lambda>b. gdist p (take (snd b) (drop (fst b) \<sigma>))) bs)"

lemma filter_disj:
  "(\<And>x. P x \<Longrightarrow> Q x \<Longrightarrow> False) \<Longrightarrow>
     length (filter P h) + length (filter Q h) = length (filter (\<lambda>x. P x \<or> Q x) h)"
  by (induction h) auto

lemma blocks_count:
  "disj_blocks bs \<Longrightarrow>
     sum_list (map (\<lambda>b. length (filter (inblk (fst b) (snd b)) h)) bs)
       \<le> length (filter (\<lambda>l. \<exists>b\<in>set bs. inblk (fst b) (snd b) l) h)"
proof (induction bs)
  case Nil then show ?case by simp
next
  case (Cons b bs)
  have db: "disj_blocks bs" using Cons.prems by simp
  have dis: "\<And>l. inblk (fst b) (snd b) l \<Longrightarrow> (\<exists>b'\<in>set bs. inblk (fst b') (snd b') l) \<Longrightarrow> False"
    using Cons.prems by (auto simp: inblk_def)
  have "sum_list (map (\<lambda>b. length (filter (inblk (fst b) (snd b)) h)) (b # bs))
        = length (filter (inblk (fst b) (snd b)) h)
          + sum_list (map (\<lambda>b. length (filter (inblk (fst b) (snd b)) h)) bs)" by simp
  also have "\<dots> \<le> length (filter (inblk (fst b) (snd b)) h)
                 + length (filter (\<lambda>l. \<exists>b\<in>set bs. inblk (fst b) (snd b) l) h)"
    using Cons.IH[OF db] by simp
  also have "\<dots> = length (filter (\<lambda>l. inblk (fst b) (snd b) l \<or> (\<exists>b'\<in>set bs. inblk (fst b') (snd b') l)) h)"
    by (rule filter_disj[OF dis])
  also have "\<dots> = length (filter (\<lambda>l. \<exists>b'\<in>set (b # bs). inblk (fst b') (snd b') l) h)"
    by simp
  finally show ?case .
qed

text \<open>Lemma "Lower bounds from fewer discs": for disjoint blocks, the sum of the exact projected
  distances is at most the length of any history that reaches G.\<close>
lemma hblocks_adm:
  assumes "disj_blocks bs" and "ehist p \<sigma> h" and "inG p (hrun \<sigma> h)"
  shows "hblocks p bs \<sigma> \<le> length h"
proof -
  have "hblocks p bs \<sigma> \<le> sum_list (map (\<lambda>b. length (filter (inblk (fst b) (snd b)) h)) bs)"
    unfolding hblocks_def by (rule sum_list_mono) (rule gdist_proj_le[OF assms(2,3)])
  also have "\<dots> \<le> length (filter (\<lambda>l. \<exists>b\<in>set bs. inblk (fst b) (snd b) l) h)"
    by (rule blocks_count[OF assms(1)])
  also have "\<dots> \<le> length h" by (rule length_filter_le)
  finally show ?thesis .
qed

section \<open>The two partitions of the experiments\<close>

text \<open>Smallest-first: blocks of @{text K} consecutive discs starting from disc @{text a}.\<close>
function blocks_up :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "blocks_up K a m = (if K = 0 \<or> m \<le> a then [] else (a, min K (m - a)) # blocks_up K (a + K) m)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(K, a, m). m - a)") auto

declare blocks_up.simps [simp del]

lemma blocks_up_Nil: "K = 0 \<or> m \<le> a \<Longrightarrow> blocks_up K a m = []"
  by (subst blocks_up.simps) simp

lemma blocks_up_Cons:
  "\<not> (K = 0 \<or> m \<le> a) \<Longrightarrow> blocks_up K a m = (a, min K (m - a)) # blocks_up K (a + K) m"
  by (subst blocks_up.simps) simp

lemma blocks_up_ge: "b \<in> set (blocks_up K a m) \<Longrightarrow> a \<le> fst b"
proof (induction K a m rule: blocks_up.induct)
  case (1 K a m)
  show ?case
  proof (cases "K = 0 \<or> m \<le> a")
    case True
    then show ?thesis using "1.prems" by (simp add: blocks_up_Nil)
  next
    case False
    then have "b = (a, min K (m - a)) \<or> b \<in> set (blocks_up K (a + K) m)"
      using "1.prems" by (simp add: blocks_up_Cons)
    then show ?thesis using "1.IH" False by auto
  qed
qed

lemma disj_blocks_up: "disj_blocks (blocks_up K a m)"
proof (induction K a m rule: blocks_up.induct)
  case (1 K a m)
  show ?case
  proof (cases "K = 0 \<or> m \<le> a")
    case True
    then show ?thesis by (simp add: blocks_up_Nil)
  next
    case False
    have ge: "\<forall>b'\<in>set (blocks_up K (a + K) m). a + K \<le> fst b'" using blocks_up_ge by blast
    have "\<forall>b'\<in>set (blocks_up K (a + K) m). \<forall>d.
            \<not> (a \<le> d \<and> d < a + min K (m - a) \<and> fst b' \<le> d \<and> d < fst b' + snd b')"
      using ge by fastforce
    then show ?thesis using "1.IH" False by (simp add: blocks_up_Cons)
  qed
qed

text \<open>Largest-first: blocks of @{text K} consecutive discs ending at disc @{text "t - 1"}.\<close>
function blocks_down :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "blocks_down K t = (if K = 0 \<or> t = 0 then [] else (t - min K t, min K t) # blocks_down K (t - min K t))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(K, t). t)") auto

declare blocks_down.simps [simp del]

lemma blocks_down_Nil: "K = 0 \<or> t = 0 \<Longrightarrow> blocks_down K t = []"
  by (subst blocks_down.simps) simp

lemma blocks_down_Cons:
  "\<not> (K = 0 \<or> t = 0) \<Longrightarrow> blocks_down K t = (t - min K t, min K t) # blocks_down K (t - min K t)"
  by (subst blocks_down.simps) simp

lemma blocks_down_le: "b \<in> set (blocks_down K t) \<Longrightarrow> fst b + snd b \<le> t"
proof (induction K t rule: blocks_down.induct)
  case (1 K t)
  show ?case
  proof (cases "K = 0 \<or> t = 0")
    case True
    then show ?thesis using "1.prems" by (simp add: blocks_down_Nil)
  next
    case False
    then have "b = (t - min K t, min K t) \<or> b \<in> set (blocks_down K (t - min K t))"
      using "1.prems" by (simp add: blocks_down_Cons)
    then show ?thesis using "1.IH" False by auto
  qed
qed

lemma disj_blocks_down: "disj_blocks (blocks_down K t)"
proof (induction K t rule: blocks_down.induct)
  case (1 K t)
  show ?case
  proof (cases "K = 0 \<or> t = 0")
    case True
    then show ?thesis by (simp add: blocks_down_Nil)
  next
    case False
    have le: "\<forall>b'\<in>set (blocks_down K (t - min K t)). fst b' + snd b' \<le> t - min K t"
      using blocks_down_le by blast
    have "\<forall>b'\<in>set (blocks_down K (t - min K t)). \<forall>d.
            \<not> (t - min K t \<le> d \<and> d < t - min K t + min K t \<and> fst b' \<le> d \<and> d < fst b' + snd b')"
      using le by fastforce
    then show ?thesis using "1.IH" False by (simp add: blocks_down_Cons)
  qed
qed

text \<open>Definition "The lower bound h of the experiments": the larger of the two block sums, for the
  largest-first and the smallest-first partition of the @{text m} discs into blocks of at most
  @{text K} consecutive discs (K = 12, 10, 9 for p = 4, 5, 6).\<close>
definition hpdb :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> conf \<Rightarrow> nat" where
  "hpdb p K m \<sigma> = max (hblocks p (blocks_down K m) \<sigma>) (hblocks p (blocks_up K 0 m) \<sigma>)"

theorem hpdb_adm:
  assumes "ehist p \<sigma> h" and "inG p (hrun \<sigma> h)"
  shows "hpdb p K m \<sigma> \<le> length h"
  using hblocks_adm[OF disj_blocks_down assms] hblocks_adm[OF disj_blocks_up assms]
  by (simp add: hpdb_def)

section \<open>Pruning with the concrete bound is exact\<close>

context hanoi_budget
begin

lemma adm_hpdb:
  assumes hb: "hb = hpdb p K m"
  shows "\<And>\<tau> g. phys.enabled_hist \<tau> g \<Longrightarrow> phys.run \<tau> g \<in> {\<sigma>. inG p \<sigma>} \<Longrightarrow> hb \<tau> \<le> length g"
proof -
  fix \<tau> g
  assume a1: "phys.enabled_hist \<tau> g" and a2: "phys.run \<tau> g \<in> {\<sigma>. inG p \<sigma>}"
  have e: "ehist p \<tau> g" using a1 by (simp add: phys_ehist)
  have t: "inG p (hrun \<tau> g)" using a2 by (simp add: phys_hrun)
  show "hb \<tau> \<le> length g" unfolding hb by (rule hpdb_adm[OF e t])
qed

text \<open>Theorem "Exactness of the budget CTS", part (b), for the concrete lower bound of the
  experiments: no admissibility hypothesis remains.\<close>
theorem budget_exact_pdb:
  assumes hb: "hb = hpdb p K m" and sG: "inG p s" and budget: "rho s \<le> B"
  shows "{h \<in> bud.Occ (start, 0). bud.run (start, 0) h = (s, rho s)}
           = {h. phys.enabled_hist start h \<and> phys.run start h = s \<and> length h = rho s}"
proof (rule budget_exact[OF adm_hpdb[OF hb]])
  show "s \<in> {\<sigma>. inG p \<sigma>}" using sG by simp
  show "rho s \<le> B" by (rule budget)
qed

corollary budget_count_pdb:
  assumes hb: "hb = hpdb p K m" and sG: "inG p s" and budget: "rho s \<le> B"
  shows "bud.val (\<lambda>c. if c = (s, rho s) then 1 else 0 :: nat) (start, 0)
           = lay.val (\<lambda>\<tau>. if \<tau> = s then 1 else 0 :: nat) start"
proof (rule budget_count[OF adm_hpdb[OF hb]])
  show "s \<in> {\<sigma>. inG p \<sigma>}" using sG by simp
  show "rho s \<le> B" by (rule budget)
qed

end

end
