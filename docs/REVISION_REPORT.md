# Phase II revision report

**Paper:** *Configuration Transition Systems for Exact Search: An Application to the Frame–Stewart Conjecture*
**Source:** `main.tex` and `refs.bib`, 48 pages
**Isabelle reference:** the frozen session `FrameStewart_CTS` (Tier 1), in `isabelle/frame_stewart/`, with its build log of 3 Dec 2026 13:12. The archive's SHA-256 is `ab9206c3f046726dd02f2119840dd0da25199b921f674875d6dd6a6a29a4465c`.

The Isabelle sources were not changed in Phase II, and no new proof obligations were added.

## 1. Changes to the manuscript

### Title, abstract, highlights and keywords
- **Title:** "Configuration Transition Systems for Exact Search: An Application to the Frame–Stewart Conjecture" (unchanged from the previous revision).
- **Abstract:** one new sentence. It says what the standalone Isabelle/HOL development checks: the CTS foundations, connectivity, admissibility of the projected bound, exact pruning with that bound, and two stored levels. It also says that the half-search and counting theorems are proved on paper.
- **Highlights:** a new highlight on the Isabelle-checked admissibility and exact pruning.
- **Keywords:** added "Isabelle/HOL".

### Introduction
- The contributions box is reorganised into three parts:
  - **Mathematics:** the CTS model, the half-search, counting and nesting theorems, and the budget CTS.
  - **Formal methods:** the standalone Isabelle session.
  - **Parallel computation:** the GPU programs and the results.
- A new sentence explains the tag \[Isabelle: *name*\], which marks the checked statements. A statement without a tag is proved on paper only.
- Table 1, "formalisation" row: updated to the standalone session and the Tier 1 results.

### Isabelle tags on statements (17 tags)
- Prop. 3.2 (measures): `hist_length`, `Occ_finite`, `no_infinite_run`.
- Thm 3.6 (valuations): `val_eq`, `val_unique`, `val_occ`.
- Prop. 2.3: the tag says **finiteness of the enabled sets only**. The statement now says explicitly that the bound |en(σ)| ≤ C(p,2) is proved on paper only. This **corrects the earlier overclaim**.
- Prop. 2.6 (connectivity): `conn_general`, `connected`, `reach_iff_valid`. Previously this was a paper proof.
- Lemma 3.3: `move_back`, `legal_perm`, `step_perm`, `start_perm`.
- Thm 3.4: `phys_infinite_run`, `phys_no_measure`.
- Prop. 3.9 (layered CTS): `mu_lay_dec`, `lay_hist_shortest`, `lay_count`.
- Lemma 4.2 (new, adding a largest disc): `ehist_lift` for part (i) and `proj_hist` for part (ii).
- Lemma 5.2: `bud`, `mu_b_dec`.
- Lemma 5.5: `hblocks_adm`, **for blocks of consecutive discs**. The lemma for arbitrary disc sets remains a paper proof.
- Def. 5.6: `hpdb`, `hpdb_adm`.
- Thm 5.8: `budget_no_early_arrival`, `budget_exact` and `budget_count`, plus `budget_exact_pdb` and `budget_count_pdb` for the concrete bound.
- Lemma 5.11: `adj_level` and `two_levels`, **second sentence only**.
- Prop. 9.2: `potential_lower_bound`.

### Proofs
- **New Lemma 4.2, "Adding and removing a largest disc".** The structural fact that the half-search, counting and nesting proofs rely on is now stated and proved, instead of being used informally ("disc n never blocks a smaller disc"). Its two parts correspond to the Isabelle lemmas `ehist_lift` and `proj_hist`.
- **Thm 4.4 (half-search).**
  - The statement now defines a solution, and explains why H_p(n) and D_p(n−1) are well defined (by connectivity, and because G is non-empty).
  - Steps 1, 2 and 4 now cite Lemma 4.2 explicitly.
  - Step 3 now proves the counting argument in full. A solution with t₁ ≠ t₂ has at least 2D+2 moves, so in an optimal solution the prefix and suffix have exactly D moves each, and the midpoint is at distance exactly D.
- **Lemma 4.8 (nesting).** The proof now uses Lemma 4.2.
- **Lemma 5.11 (two levels).** The proof of the first sentence (the levels are the BFS levels of the induced subgraph) is completed. Every configuration of level j has a neighbour in level j−1 and none in levels below j−1, so by induction its distance is exactly j.

### Section 6 (Isabelle), rewritten
- 6.1 describes the standalone session:
  - its only parent is HOL-Library;
  - 8 theories, 1,389 lines, 102 lemmas;
  - no `sorry`, `oops` or `axiomatization`;
  - a clean build takes 17 s;
  - a theory dependency diagram.
- 6.2 describes the CTS base, copied verbatim with provenance.
- 6.3 describes the Hanoi systems and states the locale assumptions:
  - `hanoi` assumes only p ≥ 3;
  - `hanoi_budget` assumes nothing about B or h;
  - admissibility is an explicit hypothesis of the generic theorems.
- 6.4 covers connectivity.
- 6.5 keeps three notions apart:
  - the **exact distance in a projected system** (`gdist`);
  - the **admissible lower bound** in the original system (`hblocks`, `hpdb`);
  - the **correctness of pruning** with that bound (`budget_exact_pdb`).
- 6.6 covers two stored levels.
- 6.7 lists the results that remain paper proofs.
- 6.8 covers certificates (no verified checker).
- Table 4 is a new correspondence table (result | Isabelle theory | theorem names | status and hypotheses), now on its own page. It covers every result, including those that are experimental or not implemented.

### GPU, Discussion and Data
- Algorithm C now states that Isabelle's table entry is `gdist`, and that the correctness of the host BFS tables rests on testing (V1)–(V4).
- **"Three kinds of evidence"** now gives the exact scope of the Isabelle checks. They cover pruning at the level of the transition system, but not the programs, the computed tables, or the half-search, counting and nesting theorems.
- **Data and code:** the Isabelle session and its build log are now listed as distributed material.

## 2. Results not mechanised (proved on paper)
1. Lemma 4.3, the peg exchanges.
2. Thm 4.4, the half-search theorem H_p(n) = 2D_p(n−1)+1.
3. Thm 4.6, the counting theorem N_p(n) = Σ c(s)².
4. Lemma 4.8 and Corollary 4.9, nesting and universal layers.
5. Lemma 5.5 for non-consecutive disc sets. The consecutive case, which is the only one the experiments use, is checked.
6. Lemma 5.11, first sentence; and the remark that merging histories by configuration is exact.
7. Prop. 2.3, the numerical bound |en(σ)| ≤ C(p,2).
8. Def. 3.7, Prop. 5.9 and Cor. 5.10: the optimum-with-count monoid, exact pruning, and the answer as one valuation.
9. Lemma 7.1, chunked evaluation.
10. Not implemented: a verified checker for the finite-instance certificates.

## 3. Results that are experimental only
- The GPU and host programs compute the levels, the counts and the tables h_S correctly. This is supported by the protocol (V1)–(V4): plain BFS on the full system for small n; CPU/GPU agreement; reproducing the 11 published A143807 terms; agreement between Algorithms B and C on 48 values; independent Python code for small cases.
- All values in Tables 5–8, the new OEIS terms, the layer sequences and Observation 8.1.

## 4. Reproducibility checklist for the GPU experiments

| Item | Status |
|---|---|
| Source code (CUDA, CPU, Python, notebooks) | available from the authors; **public repository and Zenodo DOI needed** |
| Exact build commands and compiler flags | in the notebooks; **state them in the repository README** |
| GPU model | NVIDIA Tesla T4, 16 GB (Colab) |
| CUDA toolkit, driver, host CPU | **missing** (author note on p. 34) |
| Chunk size, group size K, partitions | stated (K = 12/10/9; chunk 2²²) |
| Timing method | stated: `std::chrono` around the level loop; table construction timed separately |
| Number of runs | stated: one run per instance; the programs are deterministic |
| Overflow argument for 64-bit counts | condition stated; **the observed per-level maxima (`maxpaths`) are missing** |
| Validation protocol | (V1)–(V4) stated |
| Raw outputs (CSV per run) | available; **include them in the archive** |
| OEIS b-files | prepared; **submit to OEIS, then cite the A-numbers** |
| Isabelle session and build log | frozen and distributed |

## 5. Critical assessment for TCS

**Strengths**
- A clear and correct central theoretical story. A non-well-founded system is made well-founded by restricting the enabled labels, with a measure, and the budget CTS is exact without assuming the conjecture. Both of these are now machine-checked for the concrete bound used in the experiments.
- The paper is self-contained. Every general CTS result it uses is restated with a proof, so no essential claim depends on the companion manuscript.
- The account of verification is honest. Every statement is marked as checked, proved on paper or experimental, and Table 4 is complete.
- It makes new computational contributions: 10 new terms of A143807 and five new sequences.

**Weaknesses a referee may still raise**
1. **No new instance of the conjecture.** The confirmed ranges do not go beyond earlier records (Korf–Felner; Hinz–Petr). The paper says this openly. Its value lies in the method, the counts and the formal guarantees.
2. **The central counting results are proved on paper only.** Thm 4.4 and Thm 4.6 are proved carefully, but a formal-methods referee may ask for them in Isabelle. Tier 2 is described as future work.
3. **The programs are validated by testing only, on one GPU model.** The counts N_p(n) for large n rely on a single code base. An independent reproduction (another GPU, or a CPU run for mid-size n) would strengthen the new OEIS terms.
4. **Length.** 48 pages is long for TCS. Candidates for supplementary material:
   - the OEIS appendix data;
   - Table 3 (FS-type solutions);
   - parts of §8.6–8.7;
   - the four-way comparison of §3.3.
5. **Observation 8.1** is empirical. It is presented as an observation, with the prediction that was later confirmed. Some referees may want it shortened.

**Blocking items before submission** (all need input from you)
1. A public repository with a Zenodo DOI for the code, data and Isabelle session.
2. The CUDA, driver and CPU versions.
3. The observed per-level maxima (`maxpaths`) for the overflow argument.
4. The acknowledgements.
5. A check of the claims in the current arXiv version of Menon's paper.
6. The OEIS submissions; then replace "new" with A-numbers if they are approved before submission.

**Verdict.** Mathematically sound as far as I can check. The formal and experimental claims are now accurately bounded. It is suitable for TCS once the six blocking items are resolved, and a reduction in length would help.
