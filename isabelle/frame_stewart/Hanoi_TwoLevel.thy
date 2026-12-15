(* Hanoi_TwoLevel (Tier 1): the level-by-level search of the budget CTS needs only two stored
   levels.  Paper: Lemma "Two stored levels suffice" and equation (prunedbfs).

   pbfs k = (L'_k, V_k): the k-th level and the set of configurations visited up to level k, for
   the pruned breadth-first search
       L'_0 = {start},
       L'_(k+1) = { s' not in V_k : s' is a successor of some s in L'_k, and k+1 + hb s' <= B }.
   Proved here:
     adj_level   if s in L'_i, s -> s' is a move and s' in L'_j, then j <= i + 1;
     two_levels  a successor of L'_k that was already visited lies in L'_k or L'_(k-1).
   Nothing is assumed about hb (any function works); B is arbitrary. *)
theory Hanoi_TwoLevel
  imports Hanoi_Budget
begin

context hanoi_budget
begin

primrec pbfs :: "nat \<Rightarrow> conf set \<times> conf set" where
  "pbfs 0 = ({start}, {start})"
| "pbfs (Suc k) =
     (let N = {\<sigma>'. \<sigma>' \<notin> snd (pbfs k) \<and> (\<exists>\<sigma>\<in>fst (pbfs k). \<exists>l\<in>en_h p \<sigma>. step_h \<sigma> l = \<sigma>')
                 \<and> Suc k + hb \<sigma>' \<le> B}
      in (N, snd (pbfs k) \<union> N))"

definition lv :: "nat \<Rightarrow> conf set" where "lv k = fst (pbfs k)"
definition vis :: "nat \<Rightarrow> conf set" where "vis k = snd (pbfs k)"

lemma lv_0: "lv 0 = {start}" by (simp add: lv_def)
lemma vis_0: "vis 0 = {start}" by (simp add: vis_def)

lemma lv_Suc:
  "lv (Suc k) = {\<sigma>'. \<sigma>' \<notin> vis k \<and> (\<exists>\<sigma>\<in>lv k. \<exists>l\<in>en_h p \<sigma>. step_h \<sigma> l = \<sigma>') \<and> Suc k + hb \<sigma>' \<le> B}"
  by (simp add: lv_def vis_def Let_def)

lemma vis_Suc: "vis (Suc k) = vis k \<union> lv (Suc k)"
  by (simp add: lv_def vis_def Let_def)

lemma lv_sub_vis: "lv k \<subseteq> vis k"
  by (cases k) (auto simp: lv_0 vis_0 vis_Suc)

lemma vis_mono_Suc: "vis k \<subseteq> vis (Suc k)"
  by (auto simp: vis_Suc)

lemma vis_mono: "i \<le> j \<Longrightarrow> vis i \<subseteq> vis j"
  using lift_Suc_mono_le[of vis i j] vis_mono_Suc by blast

lemma lv_Suc_notin: "\<sigma> \<in> lv (Suc k) \<Longrightarrow> \<sigma> \<notin> vis k"
  by (simp add: lv_Suc)

lemma lv_Suc_budget: "\<sigma> \<in> lv (Suc k) \<Longrightarrow> Suc k + hb \<sigma> \<le> B"
  by (simp add: lv_Suc)

lemma vis_iff: "\<sigma> \<in> vis k \<longleftrightarrow> (\<exists>j\<le>k. \<sigma> \<in> lv j)"
proof (induction k)
  case 0 then show ?case by (simp add: lv_0 vis_0)
next
  case (Suc k) then show ?case by (auto simp: vis_Suc le_Suc_eq)
qed

lemma lv_valid: "\<sigma> \<in> lv k \<Longrightarrow> valid \<sigma>"
proof (induction k arbitrary: \<sigma>)
  case 0 then show ?case by (simp add: lv_0 valid_start)
next
  case (Suc k)
  then obtain \<sigma>0 l where "\<sigma>0 \<in> lv k" "l \<in> en_h p \<sigma>0" "step_h \<sigma>0 l = \<sigma>"
    by (auto simp: lv_Suc)
  then show ?case by (metis Suc.IH valid_step)
qed

text \<open>The levels of two adjacent configurations differ by at most one (in the direction of the
  move; by reversibility, also in the other direction).\<close>
lemma adj_level:
  assumes \<sigma>: "\<sigma> \<in> lv i" and l: "l \<in> en_h p \<sigma>" and \<sigma>': "step_h \<sigma> l \<in> lv j"
  shows "j \<le> Suc i"
proof (rule ccontr)
  assume "\<not> j \<le> Suc i"
  then obtain j' where j: "j = Suc j'" and ij: "Suc i \<le> j'" by (cases j) auto
  let ?s = "step_h \<sigma> l"
  have s': "?s \<in> lv (Suc j')" using \<sigma>' j by simp
  have nv: "?s \<notin> vis j'" using s' by (rule lv_Suc_notin)
  have nvi: "?s \<notin> vis i" using nv vis_mono[of i j'] ij by auto
  have "Suc j' + hb ?s \<le> B" using s' by (rule lv_Suc_budget)
  then have bud: "Suc i + hb ?s \<le> B" using ij by linarith
  have "?s \<in> lv (Suc i)" unfolding lv_Suc using nvi \<sigma> l bud by blast
  then have "?s \<in> vis j'" using lv_sub_vis[of "Suc i"] vis_mono[OF ij] by blast
  then show False using nv by simp
qed

text \<open>Lemma "Two stored levels suffice": a successor of a configuration of level k that has
  already been visited lies in level k or in level k - 1.  Hence the duplicate test of the GPU
  search only needs the current and the previous level.\<close>
theorem two_levels:
  assumes \<sigma>: "\<sigma> \<in> lv k" and l: "l \<in> en_h p \<sigma>" and v: "step_h \<sigma> l \<in> vis k"
  shows "step_h \<sigma> l \<in> lv k \<or> (\<exists>k'. k = Suc k' \<and> step_h \<sigma> l \<in> lv k')"
proof -
  let ?s = "step_h \<sigma> l"
  obtain j where j: "j \<le> k" "?s \<in> lv j" using v vis_iff by blast
  obtain d Y where dY: "l = (d, Y)" by (cases l)
  have v\<sigma>: "valid \<sigma>" by (rule lv_valid[OF \<sigma>])
  have lY: "(d, Y) \<in> en_h p \<sigma>" using l dY by simp
  have back1: "(d, \<sigma> ! d) \<in> en_h p ?s" and back2: "step_h ?s (d, \<sigma> ! d) = \<sigma>"
    using move_back[OF v\<sigma> lY] dY by simp_all
  have "k \<le> Suc j" by (rule adj_level[OF j(2) back1]) (simp only: back2 \<sigma>)
  then have "k = j \<or> k = Suc j" using j(1) by arith
  then show ?thesis using j(2) by auto
qed

end

end
