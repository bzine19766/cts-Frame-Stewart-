# Audit pack: paper ↔ Isabelle correspondence

Paper: *Configuration Transition Systems for Exact Search: An Application to the Frame–Stewart Conjecture* (project zip of 3 Dec 2026, `paper/main.tex`, 49 pp.).
Isabelle: session `FrameStewart_CTS` (frozen Tier 1, `isabelle/frame_stewart/`, Isabelle2025-2, parent `HOL-Library` only).
All statements below are copied verbatim from the two sources by `make_pack.py`; theorem numbers and page numbers are those of the compiled PDF.

## 0. Findings of a first pass (for the audit to confirm or reject)

| # | Where | Finding | Severity | Proposed action |
|---|---|---|---|---|
| F1 | Prop. 3.2, Thm 3.6, all `cts_wf` interpretations | Isabelle's measure must decrease along enabled moves from **every** configuration; the paper's Definition only requires it between **reachable** configurations. The checked results hold under the stronger hypothesis; for the Hanoi systems this is satisfied (guards `valid σ`, budget counter), so no application result is affected. | wording | State in §6 that the formal notion of measure is the global one, or weaken `cts_wf` in a future version. |
| F2 | Thm 3.4 vs `phys_infinite_run`, `phys_no_measure` | `phys_infinite_run` does not state `f 0 = start` (the proof builds such an f, the statement forgets it), and `phys_no_measure` refutes only global measures (F1). The paper claims non-well-foundedness from c₀ and no measure on reachable configurations. The checked statement is **weaker** than the paper. | genuine gap (easy) | Add `f 0 = start` to the statement (one line), or downgrade the tag to 'checked in a weaker form'. |
| F3 | Lemma 4.2(ii) tag | Uses `proj_hist` (block (0,m)); the step 'the projection of a history without moves of disc m is the history itself' is not a stated lemma. | minor | Add a 3-line lemma, or mark (ii) as 'follows from `proj_hist`'. |
| F4 | Def. G_m, D_p, H_p, N_p, M_m | Only G (`inG`) is defined in Isabelle; the quantities of the three central paper-only theorems are not. | expected | None now; needed only for Tier 2. |
| F6 | Paper (V3) | The "independent Python code" (`count_opt.py`) evaluates the counting formula, so it checks the programs, not Theorem 4.6. A full-graph count that does not use the theorem (9 Dec, §3.2) now confirms N_p(n) for p=4, n≤9; p=5, n≤7; p=6, n≤6. | wording | Reword (V3) and add the full-graph check to the paper. |
| F5 | GPU tables vs `gdist` | Equality of the computed pattern-database tables with `gdist` is experimental only (stated in the paper). | expected | None. |

No `sorry`, `oops`, `axiomatization`; locale `hanoi` assumes only `3 ≤ p`; `hanoi_budget` assumes nothing.

## 1. Definitions

### Labelled CTS, histories, reachability — consistent

**Paper Definition 2.1** (p. 7) [Labelled CTS {\cite[Def.~3.1]{BounebWoodcockCTS}}]
```latex
A \emph{configuration transition system} is a tuple $\T=(\C,\Lab,\en,\delta,c_0)$ where
\begin{enumerate}[label=(\alph*),nosep]
\item $\C$ is a set of \emph{configurations};
\item $\Lab$ is a set of \emph{labels} (kinds of moves);
\item $\en:\C\to\mathcal{P}_{\mathrm{fin}}(\Lab)$ gives the finite set of labels \emph{enabled} at each configuration;
\item $\delta:\C\times\Lab\rightharpoonup\C$ is a partial \emph{transition function}, defined exactly when $\ell\in\en(c)$;
\item $c_0\in\C$ is the \emph{initial configuration}.
\end{enumerate}
We write $c\xrightarrow{\ell}c'$ when $\ell\in\en(c)$ and $\delta(c,\ell)=c'$.
```

*Hanoi_CTS_Base.thy:25*
```isabelle
locale cts =
  fixes en   :: "'c \<Rightarrow> 'l set"
    and step :: "'c \<Rightarrow> 'l \<Rightarrow> 'c"
    and c0   :: "'c"
  assumes en_finite: "finite (en c)"
```
*Hanoi_CTS_Base.thy:60*
```isabelle
locale cts_wf = cts en step c0
  for en :: "'c \<Rightarrow> 'l set" and step :: "'c \<Rightarrow> 'l \<Rightarrow> 'c" and c0 :: 'c +
  fixes mu :: "'c \<Rightarrow> nat"
  assumes mu_dec: "l \<in> en c \<Longrightarrow> mu (step c l) < mu c"
```
*Hanoi_CTS_Base.thy:41, context `cts`*
```isabelle
fun enabled_hist :: "'c \<Rightarrow> 'l list \<Rightarrow> bool" where
  "enabled_hist c [] = True"
| "enabled_hist c (l # h) = (l \<in> en c \<and> enabled_hist (step c l) h)"
```
*Hanoi_CTS_Base.thy:37, context `cts`*
```isabelle
fun run :: "'c \<Rightarrow> 'l list \<Rightarrow> 'c" where
  "run c [] = c"
| "run c (l # h) = run (step c l) h"
```
*Hanoi_CTS_Base.thy:32, context `cts`*
```isabelle
inductive_set reach :: "'c set" where
  init: "c0 \<in> reach"
| succ: "c \<in> reach \<Longrightarrow> l \<in> en c \<Longrightarrow> step c l \<in> reach"
```

*Notes.* Paper: δ partial, defined exactly on en(c). Isabelle: `step` total, only applied under `en`. Equivalent for every statement that quantifies over enabled histories.

### Physical Hanoi CTS — consistent

**Paper Definition 2.2** (p. 7) [Physical Hanoi CTS]
```latex
$\T_p^m=(P^m,\ \Lab,\ \en,\ \delta,\ 0^m)$ with
\begin{itemize}[nosep]
\item configurations $\sigma=(\sigma(1),\dots,\sigma(m))\in P^m$, where $\sigma(d)$ is the peg of disc $d$;
\item labels $\Lab=\{1,\dots,m\}\times P$; the label $(d,Y)$ means ``move disc $d$ to peg $Y$'';
\item $(d,Y)\in\en(\sigma)$ iff (i)~no disc smaller than $d$ is on peg $\sigma(d)$ (so $d$ is on top), (ii)~$Y\neq\sigma(d)$, and (iii)~no disc smaller than $d$ is on peg $Y$;
\item $\delta(\sigma,(d,Y))=\sigma[d\mapsto Y]$, the configuration in which only disc $d$ has changed peg;
\item $c_0=0^m$, all discs on peg $0$.
\end{itemize}
There are exactly $p^m$ configurations. Every $\sigma\in P^m$ describes a legal arrangement (the discs on a peg are stacked by size), and $P^m$ also contains configurations that might not be reachable from $c_0$; \cref{prop:conn} shows that here there are none.
```

*Hanoi_Physical.thy:17*
```isabelle
definition legal :: "nat \<Rightarrow> conf \<Rightarrow> lab \<Rightarrow> bool" where
  "legal p \<sigma> l \<longleftrightarrow> (case l of (d, Y) \<Rightarrow>
      d < length \<sigma> \<and> Y < p \<and> Y \<noteq> \<sigma> ! d \<and> (\<forall>i<d. \<sigma> ! i \<noteq> \<sigma> ! d) \<and> (\<forall>i<d. \<sigma> ! i \<noteq> Y))"
```
*Hanoi_Physical.thy:21*
```isabelle
definition en_h :: "nat \<Rightarrow> conf \<Rightarrow> lab set" where
  "en_h p \<sigma> = {l. legal p \<sigma> l}"
```
*Hanoi_Physical.thy:24*
```isabelle
fun step_h :: "conf \<Rightarrow> lab \<Rightarrow> conf" where
  "step_h \<sigma> (d, Y) = \<sigma>[d := Y]"
```
*Hanoi_Physical.thy:48*
```isabelle
locale hanoi =
  fixes p :: nat and m :: nat
  assumes three_pegs: "3 \<le> p"
```
*Hanoi_Physical.thy:59, context `hanoi`*
```isabelle
definition valid :: "conf \<Rightarrow> bool" where
  "valid \<sigma> \<longleftrightarrow> length \<sigma> = m \<and> (\<forall>x\<in>set \<sigma>. x < p)"
```

*Notes.* Discs numbered 0..m−1 in Isabelle (smallest = 0), 1..m in the paper. A configuration is a list; P^m corresponds to `valid` lists. Top-disc condition ⇔ `∀i<d. σ!i ≠ σ!d`; free-destination condition ⇔ `∀i<d. σ!i ≠ Y`.

### Target set G_m — consistent (G); M, D, H, N absent

**Paper Definition 4.1** (p. 15) [Target set, midpoints, half distance]
```latex
\[
\begin{aligned}
\G_m&=\{\sigma\in P^m:\ \text{no disc on peg }0,\ \text{and some peg among }1,\dots,p-1\\&\hspace{3.2em}\text{is empty}\},\\
\Mid_m&=\{\sigma\in P^m:\ \text{no disc on peg }0\text{ or on peg }\goal\}\ \subseteq\ \G_m,
\end{aligned}
\]
and $\Dp_p(m)=\min\{\rho(\sigma):\sigma\in\G_m\}$, the distance in $\T_p^m$ from $0^m$ to $\G_m$.
```

*Hanoi_Projection.thy:24*
```isabelle
definition inG :: "nat \<Rightarrow> conf \<Rightarrow> bool" where
  "inG p \<tau> \<longleftrightarrow> 0 \<notin> set \<tau> \<and> (\<exists>Y. 0 < Y \<and> Y < p \<and> Y \<notin> set \<tau>)"
```

*Notes.* `inG p τ` ⇔ no disc on peg 0 and some peg in 1..p−1 empty. The midpoint set M_m, the distance D_p(m), H_p(n) and N_p(n) have **no Isabelle definition** (they are only needed by the paper-only results).

### Distance ρ — consistent

**Paper Proposition 3.9** (p. 13) [The layered CTS]
```latex
Let $\T^{\lay}$ be $\T_p^m$ with $\en^{\lay}$, and $e=\max_\sigma\rho(\sigma)$; the maximum exists because $P^m$ is finite and every configuration is reachable (\cref{prop:conn}), so $\rho$ is finite everywhere. Then
(i) $\mu=e-\rho$ is a measure, so $\T^{\lay}$ is well-founded;
(ii) the histories of $\T^{\lay}$ from $0^m$ that end at $\sigma$ are exactly the shortest physical paths from $0^m$ to $\sigma$;
(iii) with the counting question $g=[\,\cdot=\sigma]$, the valuation at $0^m$ is
\begin{equation}\label{eq:c}
\begin{gathered}
c(\sigma)=\#\{\text{shortest paths }0^m\to\sigma\},\\
c(0^m)=1,\qquad c(\sigma)=\sum_{\tau\in\Lv_{k-1},\ \tau\to\sigma}c(\tau)\quad(\sigma\in\Lv_k).
\end{gathered}
\end{equation}
```

*Hanoi_Physical.thy:209, context `hanoi`*
```isabelle
definition conn :: "conf \<Rightarrow> conf \<Rightarrow> nat \<Rightarrow> bool" where
  "conn a b k \<longleftrightarrow> (\<exists>h. phys.enabled_hist a h \<and> phys.run a h = b \<and> length h = k)"
```
*Hanoi_Physical.thy:213, context `hanoi`*
```isabelle
definition rho :: "conf \<Rightarrow> nat" where
  "rho \<sigma> = (LEAST k. conn start \<sigma> k)"
```

*Notes.* `rho` is a LEAST; its value on configurations that cannot be reached is unspecified. Connectivity (`reach_iff_valid`) shows every valid configuration is reachable, so this does not matter for valid configurations.

### Layered CTS — consistent

**Paper Proposition 3.9** (p. 13) [The layered CTS]
```latex
Let $\T^{\lay}$ be $\T_p^m$ with $\en^{\lay}$, and $e=\max_\sigma\rho(\sigma)$; the maximum exists because $P^m$ is finite and every configuration is reachable (\cref{prop:conn}), so $\rho$ is finite everywhere. Then
(i) $\mu=e-\rho$ is a measure, so $\T^{\lay}$ is well-founded;
(ii) the histories of $\T^{\lay}$ from $0^m$ that end at $\sigma$ are exactly the shortest physical paths from $0^m$ to $\sigma$;
(iii) with the counting question $g=[\,\cdot=\sigma]$, the valuation at $0^m$ is
\begin{equation}\label{eq:c}
\begin{gathered}
c(\sigma)=\#\{\text{shortest paths }0^m\to\sigma\},\\
c(0^m)=1,\qquad c(\sigma)=\sum_{\tau\in\Lv_{k-1},\ \tau\to\sigma}c(\tau)\quad(\sigma\in\Lv_k).
\end{gathered}
\end{equation}
```

*Hanoi_Layered.thy:16, context `hanoi`*
```isabelle
definition en_lay :: "conf \<Rightarrow> lab set" where
  "en_lay \<sigma> = {l \<in> en_h p \<sigma>. valid \<sigma> \<and> rho (step_h \<sigma> l) = Suc (rho \<sigma>)}"
```
*Hanoi_Layered.thy:19, context `hanoi`*
```isabelle
definition ecc :: nat where
  "ecc = Max (rho ` {\<sigma>. valid \<sigma>})"
```
*Hanoi_Layered.thy:22, context `hanoi`*
```isabelle
definition mu_lay :: "conf \<Rightarrow> nat" where
  "mu_lay \<sigma> = ecc - rho \<sigma>"
```
*Hanoi_Layered.thy:92, context `hanoi`*
```isabelle
definition npaths :: "conf \<Rightarrow> nat" where
  "npaths \<sigma> = card {h. phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>}"
```

*Notes.* `en_lay` has an extra guard `valid σ`, needed because `cts_wf` requires the measure to decrease from every configuration (see Finding F1).

### Budget CTS — consistent

**Paper Definition 5.1** (p. 21) [Budget CTS]
```latex
Let $B\in\N$ and let $h:P^m\to\N$. The \emph{budget CTS} $\T^{B,h}$ has configurations $(\sigma,k)\in P^m\times\N$ ($k$ counts the moves made so far), initial configuration $(0^m,0)$, the labels of $\T_p^m$, and
\[
\begin{aligned}
\en^{B,h}(\sigma,k)&=\{\ell\in\en(\sigma):\ k+1+h(\delta(\sigma,\ell))\le B\},\\
\delta^{B,h}((\sigma,k),\ell)&=(\delta(\sigma,\ell),k+1).
\end{aligned}
\]
```

*Hanoi_Budget.thy:11*
```isabelle
locale hanoi_budget = hanoi +
  fixes B :: nat and hb :: "conf \<Rightarrow> nat"
```
*Hanoi_Budget.thy:15, context `hanoi_budget`*
```isabelle
definition en_b :: "conf \<times> nat \<Rightarrow> lab set" where
  "en_b c = {l \<in> en_h p (fst c). snd c + 1 + hb (step_h (fst c) l) \<le> B}"
```
*Hanoi_Budget.thy:18, context `hanoi_budget`*
```isabelle
definition step_b :: "conf \<times> nat \<Rightarrow> lab \<Rightarrow> conf \<times> nat" where
  "step_b c l = (step_h (fst c) l, Suc (snd c))"
```
*Hanoi_Budget.thy:21, context `hanoi_budget`*
```isabelle
definition mu_b :: "conf \<times> nat \<Rightarrow> nat" where
  "mu_b c = B - snd c"
```

*Notes.* Same enabling condition k+1+h(δ(σ,ℓ)) ≤ B; `hb` is arbitrary in the locale.

### Exact projected distance — consistent

**Paper Lemma 5.5** (p. 22) [Lower bounds from fewer discs]
```latex
For a set $S$ of discs, let $\sigma|_S$ be the restriction of $\sigma$ to $S$, read as a configuration of $\T_p^{|S|}$ (discs renumbered in size order), and let $h_S(\sigma)=\dist(\sigma|_S,\G_{|S|})$ in $\T_p^{|S|}$. If $S_1,\dots,S_r$ are disjoint, then
\[
h(\sigma)=\sum_{j=1}^r h_{S_j}(\sigma)\ \le\ \dist(\sigma,\G_m),
\]
and the maximum of several such sums is again a lower bound.
```

*Hanoi_Projection.thy:28*
```isabelle
definition gdist :: "nat \<Rightarrow> conf \<Rightarrow> nat" where
  "gdist p \<tau> = (LEAST n. \<exists>h. ehist p \<tau> h \<and> inG p (hrun \<tau> h) \<and> length h = n)"
```

*Notes.* Defined for lists of any length; for a projection onto a block of k consecutive discs it is the distance in T_p^k.

### Lower bound of the experiments — consistent

**Paper Definition 5.6** (p. 23) [The lower bound $h$ of the experiments]
```latex
Fix a group size $K\ge1$ ($K=12,10,9$ for $p=4,5,6$) and write discs $1<\dots<m$. The \emph{largest-first} partition $\mathcal{S}^{\downarrow}$ cuts $(m,m-1,\dots,1)$ into consecutive groups of $K$ discs, starting from the largest, the last group possibly smaller; the \emph{smallest-first} partition $\mathcal{S}^{\uparrow}$ cuts $(1,2,\dots,m)$ in the same way starting from the smallest. Then
\[
h(\sigma)=\max\Bigl(\sum_{S\in\mathcal{S}^{\downarrow}}h_S(\sigma),\ \sum_{S\in\mathcal{S}^{\uparrow}}h_S(\sigma)\Bigr),
\]
with only the first term when $m\le K$ (then both partitions are $\{\{1,\dots,m\}\}$ and $h(\sigma)=\dist(\sigma,\G_m)$ exactly). By \cref{lem:pdb}, $h(\sigma)\le\dist(\sigma,\G_m)$ for every $\sigma$.
```

*Hanoi_Projection.thy:157*
```isabelle
definition hblocks :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> conf \<Rightarrow> nat" where
  "hblocks p bs \<sigma> = sum_list (map (\<lambda>b. gdist p (take (snd b) (drop (fst b) \<sigma>))) bs)"
```
*Hanoi_Projection.thy:303*
```isabelle
definition hpdb :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> conf \<Rightarrow> nat" where
  "hpdb p K m \<sigma> = max (hblocks p (blocks_down K m) \<sigma>) (hblocks p (blocks_up K 0 m) \<sigma>)"
```

*Notes.* Paper: 'only the first term when m ≤ K'. Isabelle always takes the max of both sums; for m ≤ K both partitions are the single block (0,m), so the two definitions agree. K = 0 gives h = 0 (not used).

## 2. Checked results (tagged in the paper)

### Proposition 3.2: [cf.~{\cite[Prop.~3.9]{BounebWoodcockCTS}}]

**Paper Proposition 3.2** (p. 10) [cf.~{\cite[Prop.~3.9]{BounebWoodcockCTS}}]
```latex
Let $\T$ be a CTS with a measure $\mu$. Then for every reachable $c$, every history from $c$ has length at most $\mu(c)$, $\Occ(c)$ is finite, and $\T$ is well-founded.
```

*Hanoi_CTS_Base.thy:169, context `cts_wf`*
```isabelle
lemma hist_length: "enabled_hist c h \<Longrightarrow> length h \<le> mu c"
```
*Hanoi_CTS_Base.thy:154, context `cts_wf`*
```isabelle
lemma Occ_finite: "finite (Occ c)"
```
*Hanoi_CTS_Base.thy:66, context `cts_wf`*
```isabelle
lemma no_infinite_run: "\<not> (\<forall>i. f (Suc i) = step (f i) (ls i) \<and> ls i \<in> en (f i))"
```

*Correspondence.* Isabelle's `cts_wf` assumes the measure decreases along **every** enabled move, from any configuration; the paper only asks it between **reachable** configurations. The checked statement therefore has a stronger hypothesis than the paper's (Finding F1).

### Theorem 3.6: [Valuation theorem; cf.~{\cite[Props.~4.3, 4.4]{BounebWoodcockCTS}}]

**Paper Theorem 3.6** (p. 12) [Valuation theorem; cf.~{\cite[Props.~4.3, 4.4]{BounebWoodcockCTS}}]
```latex
Let $\T$ be a CTS with a measure. Then every question has exactly one valuation, namely
\[
V(c)=\bigoplus_{h\in\Occ(c)}g\bigl(\run_c(h)\bigr)\qquad(c\in\Reach):
\]
the value of $c$ is the sum of the contributions of the configurations reached by all histories from $c$, each counted once per history.
```

*Hanoi_CTS_Base.thy:97, context `cts_wf`*
```isabelle
lemma val_eq: "val g c = g c + (\<Sum>l\<in>en c. val g (step c l))"
```
*Hanoi_CTS_Base.thy:101, context `cts_wf`*
```isabelle
lemma val_unique:
  assumes eq: "\<And>c. W c = g c + (\<Sum>l\<in>en c. W (step c l))"
  shows "W c = val g c"
```
*Hanoi_CTS_Base.thy:181, context `cts_wf`*
```isabelle
theorem val_occ: "val g c = (\<Sum>h\<in>Occ c. g (run c h))"
```

*Correspondence.* Values in any `comm_monoid_add`; same stronger notion of measure as above (F1).

### Proposition 2.3: prop:valid

**Paper Proposition 2.3** (p. 8) 
```latex
$\T_p^m$ is a CTS in the sense of \cref{def:cts}, and $|\en(\sigma)|\le\binom{p}{2}$ for every $\sigma$. (Isabelle checks the CTS property, i.e.\ finiteness of the enabled sets; the numerical bound is proved on paper only.)
```

*Hanoi_Physical.thy:40*
```isabelle
lemma en_h_finite: "finite (en_h p \<sigma>)"
```

*Correspondence.* Only finiteness is checked; the bound C(p,2) is paper-only (stated so in the paper).

### Proposition 2.6: [Every configuration is reachable]

**Paper Proposition 2.6** (p. 9) [Every configuration is reachable]
```latex
In $\T_p^m$, $\Reach=P^m$: every configuration can be reached from $0^m$, and from any other configuration.
```

*Hanoi_Connect.thy:59*
```isabelle
lemma conn_general:
  assumes p: "3 \<le> p"
  shows "length \<sigma> = n \<Longrightarrow> length \<tau> = n \<Longrightarrow> set \<sigma> \<subseteq> {..<p} \<Longrightarrow> set \<tau> \<subseteq> {..<p}
         \<Longrightarrow> \<exists>h. ehist p \<sigma> h \<and> hrun \<sigma> h = \<tau>"
```
*Hanoi_Connect.thy:123, context `hanoi`*
```isabelle
theorem connected:
  assumes "valid \<sigma>" and "valid \<tau>"
  shows "\<exists>h. phys.enabled_hist \<sigma> h \<and> phys.run \<sigma> h = \<tau>"
```
*Hanoi_Connect.thy:136, context `hanoi`*
```isabelle
theorem reach_iff_valid: "\<sigma> \<in> phys.reach \<longleftrightarrow> valid \<sigma>"
```

*Correspondence.* Isabelle is stronger: a history between any two configurations, for any number of discs.

### Lemma 3.3: [Reversibility and peg symmetry]

**Paper Lemma 3.3** (p. 11) [Reversibility and peg symmetry]
```latex
In $\T_p^m$: (i) if $\sigma\xrightarrow{(d,Y)}\sigma'$ then $\sigma'\xrightarrow{(d,\sigma(d))}\sigma$; (ii) for every permutation $\pi$ of the pegs, $\sigma\mapsto\pi\circ\sigma$ maps moves to moves, with $(d,Y)\mapsto(d,\pi(Y))$; it fixes $0^m$ whenever $\pi(0)=0$.
```

*Hanoi_Physical.thy:97, context `hanoi`*
```isabelle
lemma move_back:
  assumes v: "valid \<sigma>" and l: "(d, Y) \<in> en_h p \<sigma>"
  shows "(d, \<sigma> ! d) \<in> en_h p (step_h \<sigma> (d, Y))"
    and "step_h (step_h \<sigma> (d, Y)) (d, \<sigma> ! d) = \<sigma>"
```
*Hanoi_Physical.thy:116, context `hanoi`*
```isabelle
lemma legal_perm:
  assumes inj: "inj_on \<pi> {..<p}" and img: "\<pi> ` {..<p} \<subseteq> {..<p}"
    and v: "valid \<sigma>" and l: "(d, Y) \<in> en_h p \<sigma>"
  shows "(d, \<pi> Y) \<in> en_h p (map \<pi> \<sigma>)"
```
*Hanoi_Physical.thy:135, context `hanoi`*
```isabelle
lemma step_perm: "step_h (map \<pi> \<sigma>) (d, \<pi> Y) = map \<pi> (step_h \<sigma> (d, Y))"
```
*Hanoi_Physical.thy:138, context `hanoi`*
```isabelle
lemma start_perm: "\<pi> 0 = 0 \<Longrightarrow> map \<pi> start = start"
```

*Correspondence.* Hypotheses `valid σ`, π injective on pegs and mapping pegs into pegs are explicit.

### Theorem 3.4: [The physical CTS is not well-founded]

**Paper Theorem 3.4** (p. 11) [The physical CTS is not well-founded]
```latex
For all $p\ge3$ and $m\ge1$, $\T_p^m$ is not well-founded, and it has no measure.
```

*Hanoi_Physical.thy:155, context `hanoi`*
```isabelle
theorem phys_infinite_run:
  assumes "1 \<le> m"
  shows "\<exists>f ls. \<forall>i. f (Suc i) = step_h (f i) (ls i) \<and> ls i \<in> en_h p (f i)"
```
*Hanoi_Physical.thy:172, context `hanoi`*
```isabelle
theorem phys_no_measure:
  assumes "1 \<le> m"
  shows "\<not> (\<exists>\<mu> :: conf \<Rightarrow> nat. \<forall>c l. l \<in> en_h p c \<longrightarrow> \<mu> (step_h c l) < \<mu> c)"
```

*Correspondence.* **Weaker than the paper** (Finding F2): the infinite run is not stated to start at `start`, and 'no measure' is in the global sense of F1.

### Proposition 3.9: [The layered CTS]

**Paper Proposition 3.9** (p. 13) [The layered CTS]
```latex
Let $\T^{\lay}$ be $\T_p^m$ with $\en^{\lay}$, and $e=\max_\sigma\rho(\sigma)$; the maximum exists because $P^m$ is finite and every configuration is reachable (\cref{prop:conn}), so $\rho$ is finite everywhere. Then
(i) $\mu=e-\rho$ is a measure, so $\T^{\lay}$ is well-founded;
(ii) the histories of $\T^{\lay}$ from $0^m$ that end at $\sigma$ are exactly the shortest physical paths from $0^m$ to $\sigma$;
(iii) with the counting question $g=[\,\cdot=\sigma]$, the valuation at $0^m$ is
\begin{equation}\label{eq:c}
\begin{gathered}
c(\sigma)=\#\{\text{shortest paths }0^m\to\sigma\},\\
c(0^m)=1,\qquad c(\sigma)=\sum_{\tau\in\Lv_{k-1},\ \tau\to\sigma}c(\tau)\quad(\sigma\in\Lv_k).
\end{gathered}
\end{equation}
```

*Hanoi_Layered.thy:75, context `hanoi`*
```isabelle
theorem lay_hist_shortest:
  "lay.enabled_hist start h \<and> lay.run start h = \<sigma>
     \<longleftrightarrow> phys.enabled_hist start h \<and> phys.run start h = \<sigma> \<and> length h = rho \<sigma>"
```
*Hanoi_Layered.thy:95, context `hanoi`*
```isabelle
theorem lay_count:
  "lay.val (\<lambda>\<tau>. if \<tau> = \<sigma> then 1 else 0 :: nat) start = npaths \<sigma>"
```

*Correspondence.* Matches (ii) and (iii); (i) well-foundedness via the interpretation `lay` with `mu_lay`.

### Lemma 4.2: [Adding and removing a largest disc]

**Paper Lemma 4.2** (p. 16) [Adding and removing a largest disc]
```latex
For $\sigma\in P^m$ and a peg $x$ write $(\sigma,x)\in P^{m+1}$ for the configuration in which discs $1,\dots,m$ are as in $\sigma$ and disc $m+1$ is on peg $x$.
\begin{enumerate}[label=(\roman*),nosep]
\item Every history $h$ of $\T_p^m$ from $\sigma$ is a history of $\T_p^{m+1}$ from $(\sigma,x)$, and it ends in $(\run_\sigma(h),x)$.
\item Conversely, a history of $\T_p^{m+1}$ from $(\sigma,x)$ in which disc $m+1$ never moves is a history of $\T_p^m$ from $\sigma$.
\end{enumerate}
```

*Hanoi_Connect.thy:37*
```isabelle
lemma ehist_lift:
  "ehist p \<sigma> h \<Longrightarrow> ehist p (\<sigma> @ r) h \<and> hrun (\<sigma> @ r) h = hrun \<sigma> h @ r"
```
*Hanoi_Projection.thy:91*
```isabelle
lemma proj_hist:
  "ehist p \<sigma> h \<Longrightarrow>
     ehist p (take k (drop a \<sigma>)) (ph a k h) \<and>
     hrun (take k (drop a \<sigma>)) (ph a k h) = take k (drop a (hrun \<sigma> h))"
```

*Correspondence.* (i) is exactly `ehist_lift`. (ii) follows from `proj_hist` with the block (0,m) **plus** the fact that projecting a history without moves of disc m gives back the same history; that last step is not a stated Isabelle lemma (Finding F3).

### Lemma 5.2: lem:budgetwf

**Paper Lemma 5.2** (p. 21) 
```latex
$\T^{B,h}$ is a CTS, and $\mu(\sigma,k)=B-k$ is a measure; so it is well-founded, for any $h$.
```

*Hanoi_Budget.thy:21, context `hanoi_budget`*
```isabelle
definition mu_b :: "conf \<times> nat \<Rightarrow> nat" where
  "mu_b c = B - snd c"
```

*Correspondence.* Interpretation `bud` of `cts_wf` with `mu_b = B − k`.

### Theorem 5.8: [Exactness of the budget CTS]

**Paper Theorem 5.8** (p. 23) [Exactness of the budget CTS]
```latex
Let $m=n-1$, $D=\Dp_p(m)$, let $B$ be any integer with $B\ge D$ (for example the one of \cref{lem:B}), and let $h:P^m\to\N$ be admissible, $h(\sigma)\le\dist(\sigma,\G_m)$ for all $\sigma$ (for example the one of \cref{def:h}). Well-foundedness of $\T^{B,h}$ is \cref{lem:budgetwf} and needs neither assumption. Exactness is the following.
\begin{enumerate}[label=(\alph*),nosep]
\item \emph{No early arrival:} no history of $\T^{B,h}$ from $(0^m,0)$ reaches a configuration $(\sigma,k)$ with $\sigma\in\G_m$ and $k<D$.
\item \emph{All shortest histories are kept:} for every $s\in\G_m$ with $\rho(s)=D$, projection $(\sigma,k)\mapsto\sigma$ is a bijection from the histories of $\T^{B,h}$ from $(0^m,0)$ to $(s,D)$ onto the set of \emph{all} shortest paths $0^m\to s$ in $\T_p^m$. In particular there are $c(s)$ of them.
\end{enumerate}
Consequently, the first level of $\T^{B,h}$ that meets $\G_m$ is $D$, and the budget CTS yields $\Hopt_p(n)=2D+1$ and $N_p(n)$ exactly, whether or not the Frame--Stewart conjecture holds (\cref{rem:upper}).
```

*Hanoi_Budget.thy:102, context `hanoi_budget`*
```isabelle
theorem budget_no_early_arrival:
  assumes minD: "\<And>t. t \<in> T \<Longrightarrow> t \<in> phys.reach \<Longrightarrow> D \<le> rho t"
    and e: "bud.enabled_hist (start, 0) h" and t: "fst (bud.run (start, 0) h) \<in> T"
  shows "D \<le> length h"
```
*Hanoi_Budget.thy:60, context `hanoi_budget`*
```isabelle
theorem budget_exact:
  assumes adm: "\<And>\<tau> g. phys.enabled_hist \<tau> g \<Longrightarrow> phys.run \<tau> g \<in> T \<Longrightarrow> hb \<tau> \<le> length g"
    and sT: "s \<in> T" and budget: "rho s \<le> B"
  shows "{h \<in> bud.Occ (start, 0). bud.run (start, 0) h = (s, rho s)}
           = {h. phys.enabled_hist start h \<and> phys.run start h = s \<and> length h = rho s}"
```
*Hanoi_Budget.thy:83, context `hanoi_budget`*
```isabelle
corollary budget_count:
  assumes adm: "\<And>\<tau> g. phys.enabled_hist \<tau> g \<Longrightarrow> phys.run \<tau> g \<in> T \<Longrightarrow> hb \<tau> \<le> length g"
    and sT: "s \<in> T" and budget: "rho s \<le> B"
  shows "bud.val (\<lambda>c. if c = (s, rho s) then 1 else 0 :: nat) (start, 0)
           = lay.val (\<lambda>\<tau>. if \<tau> = s then 1 else 0 :: nat) start"
```

*Correspondence.* Isabelle is more general (any target set T, any s∈T with ρ(s) ≤ B, any admissible h). Paper (a) uses D = min ρ over G: corresponds to hypothesis `minD`.

### Lemma 5.5: [Lower bounds from fewer discs]

**Paper Lemma 5.5** (p. 22) [Lower bounds from fewer discs]
```latex
For a set $S$ of discs, let $\sigma|_S$ be the restriction of $\sigma$ to $S$, read as a configuration of $\T_p^{|S|}$ (discs renumbered in size order), and let $h_S(\sigma)=\dist(\sigma|_S,\G_{|S|})$ in $\T_p^{|S|}$. If $S_1,\dots,S_r$ are disjoint, then
\[
h(\sigma)=\sum_{j=1}^r h_{S_j}(\sigma)\ \le\ \dist(\sigma,\G_m),
\]
and the maximum of several such sums is again a lower bound.
```

*Hanoi_Projection.thy:137*
```isabelle
lemma gdist_proj_le:
  assumes "ehist p \<sigma> h" and "inG p (hrun \<sigma> h)"
  shows "gdist p (take k (drop a \<sigma>)) \<le> length (filter (inblk a k) h)"
```
*Hanoi_Projection.thy:191*
```isabelle
lemma hblocks_adm:
  assumes "disj_blocks bs" and "ehist p \<sigma> h" and "inG p (hrun \<sigma> h)"
  shows "hblocks p bs \<sigma> \<le> length h"
```

*Correspondence.* Checked for **blocks of consecutive discs** only; the paper states it for arbitrary disc sets S (paper-only beyond consecutive blocks, stated in §6).

### Definition 5.6: [The lower bound $h$ of the experiments]

**Paper Definition 5.6** (p. 23) [The lower bound $h$ of the experiments]
```latex
Fix a group size $K\ge1$ ($K=12,10,9$ for $p=4,5,6$) and write discs $1<\dots<m$. The \emph{largest-first} partition $\mathcal{S}^{\downarrow}$ cuts $(m,m-1,\dots,1)$ into consecutive groups of $K$ discs, starting from the largest, the last group possibly smaller; the \emph{smallest-first} partition $\mathcal{S}^{\uparrow}$ cuts $(1,2,\dots,m)$ in the same way starting from the smallest. Then
\[
h(\sigma)=\max\Bigl(\sum_{S\in\mathcal{S}^{\downarrow}}h_S(\sigma),\ \sum_{S\in\mathcal{S}^{\uparrow}}h_S(\sigma)\Bigr),
\]
with only the first term when $m\le K$ (then both partitions are $\{\{1,\dots,m\}\}$ and $h(\sigma)=\dist(\sigma,\G_m)$ exactly). By \cref{lem:pdb}, $h(\sigma)\le\dist(\sigma,\G_m)$ for every $\sigma$.
```

*Hanoi_Projection.thy:306*
```isabelle
theorem hpdb_adm:
  assumes "ehist p \<sigma> h" and "inG p (hrun \<sigma> h)"
  shows "hpdb p K m \<sigma> \<le> length h"
```
*Hanoi_Projection.thy:282*
```isabelle
lemma disj_blocks_down: "disj_blocks (blocks_down K t)"
```
*Hanoi_Projection.thy:235*
```isabelle
lemma disj_blocks_up: "disj_blocks (blocks_up K a m)"
```

*Correspondence.* Admissibility of the concrete bound, no hypotheses.

### Lemma 5.11: [Two stored levels suffice]

**Paper Lemma 5.11** (p. 25) [Two stored levels suffice]
```latex
The sets $\Lv'_k$ are the BFS levels of the subgraph induced by $K=\bigcup_k\Lv'_k$. Consequently a neighbour of $\Lv'_k$ that lies in $\Lv'_0\cup\dots\cup\Lv'_k$ lies in $\Lv'_{k-1}\cup\Lv'_k$, so the GPU only needs to store two previous levels.
```

*Hanoi_TwoLevel.thy:73, context `hanoi_budget`*
```isabelle
lemma adj_level:
  assumes \<sigma>: "\<sigma> \<in> lv i" and l: "l \<in> en_h p \<sigma>" and \<sigma>': "step_h \<sigma> l \<in> lv j"
  shows "j \<le> Suc i"
```
*Hanoi_TwoLevel.thy:93, context `hanoi_budget`*
```isabelle
theorem two_levels:
  assumes \<sigma>: "\<sigma> \<in> lv k" and l: "l \<in> en_h p \<sigma>" and v: "step_h \<sigma> l \<in> vis k"
  shows "step_h \<sigma> l \<in> lv k \<or> (\<exists>k'. k = Suc k' \<and> step_h \<sigma> l \<in> lv k')"
```

*Correspondence.* Second sentence only; first sentence is paper-only (stated in §6).

### Proposition 9.2: prop:potential

**Paper Proposition 9.2** (p. 40) 
```latex
If $\varphi$ is a potential for $T$, then every path from $\sigma$ to $T$ has at least $\varphi(\sigma)$ moves. The distance to $T$ is itself a potential, and it is the largest one.
```

*Hanoi_Layered.thy:117, context `hanoi`*
```isabelle
theorem potential_lower_bound:
  fixes \<phi> :: "conf \<Rightarrow> int" and T :: "conf set"
  assumes onT: "\<And>t. t \<in> T \<Longrightarrow> \<phi> t \<le> 0"
    and lip: "\<And>c l. l \<in> en_h p c \<Longrightarrow> \<phi> c \<le> \<phi> (step_h c l) + 1"
  shows "phys.enabled_hist c h \<Longrightarrow> phys.run c h \<in> T \<Longrightarrow> \<phi> c \<le> int (length h)"
```

*Correspondence.* Lipschitz condition required on all configurations and moves (slightly stronger hypothesis than the paper's, harmless).
## 3. The three central results proved on paper only

The audit cannot compare these with Isabelle statements, because none exist. What can be checked is:
- that each proof uses only definitions that agree with the formal ones (§1);
- that each step rests either on an Isabelle-checked lemma or on an explicit paper argument;
- that the independent computations agree with the theorems on small cases.

The quantities M_m, D_p(m), H_p(n) and N_p(n) have **no Isabelle definition** (Finding F4). If they are added later, the definitions below are the ones agreed on 3 Dec 2026:

| Paper | Intended Isabelle definition |
|---|---|
| G_m | `inG p σ` (exists) |
| M_m | `0 ∉ set σ ∧ p−1 ∉ set σ` |
| D_p(m) | `gdist p (replicate m 0)`, the least length of a history from 0^m to G |
| H_p(n) | the least length of a history from `replicate n 0` to `replicate n (p−1)` |
| N_p(n) | the number of histories of length H_p(n) between those two configurations |

### 3.1 Half-search theorem (Theorem 4.4): H_p(n) = 2 D_p(n−1) + 1, for p ≥ 3, n ≥ 1

| Step | Claim | Justification | Machine-checked support |
|---|---|---|---|
| 0 | Solutions exist; H and D are well defined | connectivity; G_m ≠ ∅ | `conn_general`, `reach_iff_valid` |
| 1 | The moves before the first move of disc n form a history of T_p^m ending in G_m | Lemma 4.2(ii); legality of moving disc n needs its peg's smaller discs gone and its target free of smaller discs | `proj_hist` (but see F3) |
| 2 | The moves after the last move of disc n give, after reversal and the exchange (0 g), a history from 0^m to G_m | Lemma 4.3(ii): reversal plus peg relabelling | `move_back` and `legal_perm` cover single moves; **the history-level reversal and relabelling are paper-only** |
| 3 | Length ≥ 2D+1; equality forces one move of disc n, each half exactly D moves, midpoint in M_m at distance exactly D | counting argument (completed in the 3 Dec revision) | — |
| 4 | Construction of a solution of length 2D+1 | Lemma 4.3(i) moves a G-configuration into M_m; Lemma 4.2(i) | `ehist_lift`, `legal_perm`, `start_perm` |

**Edge cases to check.**
- n = 1 (m = 0): P^0 = {ε}, G_0 = M_0 = {ε}, D = 0, so H = 1.
- p = 3: G_m = {g^m} ∪ {1^m}, D = 2^m − 1, so H = 2^n − 1.

**Independent evidence.** The full-graph count of §3.2 (9 Dec) also gives H_p(n) for the same 22 cases, and these equal FS_p(n). `python/fs_reference.py` compares 2d+1 with an unrestricted BFS of the full graph for p = 3..6 and small n, and with the Frame–Stewart value. Its output ends with "ALL OK".

### 3.2 Counting theorem (Theorem 4.6): N_p(n) = Σ_{s ∈ M_m, ρ(s) = D} c(s)²

| Step | Claim | Justification | Machine-checked support |
|---|---|---|---|
| a | An optimal solution decomposes uniquely as (s, α, β): prefix α, move (n, g), suffix β | Thm 4.4: disc n moves exactly once | — |
| b | The prefixes are exactly the shortest paths 0^m → s; there are c(s) of them | ρ(s) = D | `npaths` / `lay_count` (c(s) as a CTS valuation) |
| c | The suffixes from s are in bijection with the shortest paths 0^m → s | Lemma 4.3(ii) with τ∘s = s for s ∈ M_m | **paper-only** (as in 3.1, step 2) |
| d | Every pair (α, β) gives a solution (independence) | Lemma 4.2(i) for both halves | `ehist_lift` |
| e | Different triples give different solutions | the position of the unique move of disc n | — |

**Points the audit should confirm.**
- c(s) is the number of **label histories**, equivalently of paths (Remark 2.4). This matches `npaths`, which counts label lists.
- N_p(n) counts label histories in the same sense.

**Independent evidence.**
- **Correction to the paper's (V3):** `python/count_opt.py`, the "independent Python code" of (V3), is independent *code*, but it uses the counting formula itself, so it is **not** independent of the theorem.
- A check that does not use the theorem was run on 9 Dec 2026 (`audit/independent_full_count.py`). It runs a breadth-first search on the **full** n-disc graph from 0^n and counts shortest paths to g^n directly, with no half-search and no midpoints. All 22 cases agree with the values in the paper and in the OEIS b-file:
  - p = 4, n ≤ 9 (both H and N_4(n));
  - p = 5, n ≤ 7;
  - p = 6, n ≤ 6.
- The worked example (Example 4.7) for p = 4, n = 6 lists all 3 + 3 paths and the total N = 18. One full 17-move solution was replayed and found legal (3 Dec).
- The reproduced published terms of A143807 (n ≤ 11).

### 3.3 Nesting lemma (Lemma 4.8) and universal layers (Corollary 4.9)

| Step | Claim | Justification | Machine-checked support |
|---|---|---|---|
| a | In any history from 0^{m+1} of length ≤ D_p(m), disc m+1 never moves | its first move requires the small discs to be in G_m, which takes ≥ D_p(m) moves | `proj_hist` (projection of the prefix); the counting step is paper-only |
| b | ρ_{m+1}((σ,0)) = ρ_m(σ) whenever ρ_m(σ) ≤ D_p(m) | ≤ by Lemma 4.2(i); ≥ by (a) and Lemma 4.2(ii) | `ehist_lift`, `proj_hist` |
| c | ι is a bijection from L_k(T^m) onto L_k(T^{m+1}) for k ≤ D_p(m) | (a) and (b) | — |
| d | Universal a_p(k) for every m ≥ k | D_p(m) ≥ m (every disc must leave peg 0) and D_p is strictly increasing | — |

**Independent evidence.** The saved level profiles in `data/processed/levels_p*_n*.csv` can be compared on their common prefixes for consecutive n. This comparison has **not** yet been run. Two of these files, `levels_p4_n20.csv` and `levels_p5_n16.csv`, are empty: those runs ran out of memory. They have been removed from the project.

### 3.4 Suggested priority, if any of these is to be mechanised later
1. History-level reversal and peg relabelling (used by 3.1 step 2 and 3.2 step c). This is small and would close the shared gap.
2. The definitions D, H, N and M (F4), and the half-search theorem.
3. The counting bijection.
4. Nesting.

## 4. Reproducibility tasks still open

The full list is in README §6.

| Task | Status |
|---|---|
| Public repository and Zenodo DOI | open |
| CUDA toolkit, driver and host CPU of the Colab runs | open |
| `maxpaths` per level for the largest runs (64-bit overflow argument) | open: not in the saved CSV files; needs one re-run per instance, or the original logs |
| OEIS submissions | open |
| Check the claims of Menon's current arXiv version | open |
| Acknowledgements; licence | open |
| CPU rebuild from the packaged sources reproduces values in the paper | done (3 Dec): N₄(12), N₅(13), visited(5,13), `fs_reference.py` ALL OK |
| Independent Isabelle build | to be done by JW |
