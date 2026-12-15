# Response to the CAPRI specification-fidelity audit of 14 December 2026

The Isabelle session is unchanged (Tier 1 stays frozen). All changes below are to the manuscript, the CUDA sources, the scripts and the data. Each item points to the place in the revised `paper/main.tex`.

| Audit item | Action |
|---|---|
| F1: global versus reachable measure and valuation | The tags of Prop. 3.2 and Thm 3.6 now say "global form". §6.2 states that the formal measure is global, and gives the reachable-restriction bridge as a paper argument. The Table 4 row is qualified. |
| F2: Thm 3.4 checked in weaker forms | The tag now cites `first_move` and `back_move`, and notes that `phys_infinite_run` and `phys_no_measure` check weaker forms. §6.3 explains the paper step. The Table 4 row now reads "weaker forms checked". |
| F3: Lemma 4.2(ii) derived | The tag and the Table 4 row now say "(ii) derived from `proj_hist`". §6.3 states the missing identity. |
| Prop. 3.9: the recurrence is not checked | The tag, the Table 4 row and §6.3 now exclude the recurrence in (iii). |
| Thm 5.8: scope | The tag gives (a) with its premise D ≤ ρ on targets, and (b). It notes that the final claims about H and N use the paper-only Thms 4.4 and 4.6; §6.3 says the same. |
| Prop. 9.2: missing premise; partial tag | The statement now assumes T is reachable from every configuration for the "largest potential" clause, and gives the counterexample with T = ∅. The tag says "first sentence only". |
| §4A: certificate for Algorithm C | Certificates are now claimed for Algorithms A and B only. The auditor's counterexample (4 pegs, 3 half-discs, B = D = 4) is included, together with the construction φ = max(q, h) and its conditions, marked as not implemented. The same restriction is stated in the Discussion. |
| §4B: Bellman sentence | Replaced. With the equation imposed everywhere there is no finite solution. With boundary d = 0 on a nonempty T and the equation imposed off T, the solution is unique and equals the distance. This is kept separate from the non-uniqueness of the counting valuation. |
| §4C: overflow | **The programs are now checked.** Before each level they test C(p,2)·max_k ≤ 2⁶⁴−1 (`safe64`) and report the margin (`headroom_bits`). They detect any carry out of the 128-bit sum of squares (`sum128`). The exit code is non-zero on failure. The paper's overflow paragraph is rewritten, and a new Table `tab:overflow` gives the results. |
| §4C: overflow evidence | **Complete.** T4 re-run on 14 Dec: 54 Algorithm C runs (every count in Table 7) and 45 Algorithm B runs, all with `safe64` = yes, `sum128` = ok and exit code 0. Every N and H was reproduced exactly, and B agrees with C. Smallest margins: 10.1 bits (p=4, n=21), 27.1 bits (p=5, n=20), 36.4 bits (p=6, n=16). The SHA-256 of the sources compiled on the T4 equals that of the packaged `cuda/*.cu`. A CPU build reproduced the 48 smaller runs identically. Data: `data/raw/overflow_cert_T4/` and `data/processed/overflow_cert_cpu.csv`. Environment: CUDA 13.0, driver 580.82.07, Xeon 2.00 GHz (2 vCPUs). |
| §4C: one-byte tables | The paper now gives the maximum table entries (48, 19, 14). `hanoi_prune.cu` now aborts if a distance would reach the sentinel 255, if a block has more than 2³² configurations, or if the breadth-first search of a block misses any configuration. Tested: p=3 with K=9 aborts as expected. |
| §4C: Table 6 baseline | The caption now says that the p=5, n=16 forward-layering figure is the sum of Algorithm A's levels and that no count is compared in that row. The text says "wherever both programs completed". |
| §4C: chunk lemma | The sum is now indexed by predecessor configurations. The recurrence is stated for shortest histories in the retained induced graph, and agreement with the physical counts is claimed only at the first-hit targets. |
| Nesting | The proof now says the earliest move of the new largest disc is move D+1, so level D is included. D_p(m) ≥ m is proved directly (each disc must leave peg 0). The corollary says that smaller instances are recovered from the configurations themselves up to their first hit of G, not from aggregate sizes. |
| Counting, independence step | "alone on peg 0" replaced by "stays on peg 0". |
| F6: (V3) | Reworded: `count_opt.py` is a separate implementation of the same formula. The full-graph check (22 cases, exact ranges) is now in (V3). The 42-pair nesting-profile agreement (901 common levels) is added in §8. |
| OEIS | The sequences are now described as "prepared for submission"; the author note is kept until the submissions are made. |
| Menon | The author note is replaced by a precise statement: v5, Theorems 11 and 24, claims optimality in the first two nontrivial regimes; not assessed and not used. |
| Audit record | §6.1 records the independent rebuild and the correspondence audit (14 Dec). |

## Still open

1. A public release with a DOI, a licence and the acknowledgements.
2. The actual OEIS submissions.

## Merge of JW's revised source (14 Dec 2026, `docs/JW_main_F1_F2_F3_F6.tex`)

JW's file revises the 9 Dec manuscript for F1, F2, F3 and F6. All 22 of its changed lines are now in `paper/main.tex`; JW's wording replaces ours wherever the two overlap:
- the sentence explaining the tags;
- the tags of Prop. 3.2, Thm 3.4, Thm 3.6 and Lemma 4.2;
- the proof of Thm 3.4 (the reachable two-cycle contradiction);
- the proof of Lemma 4.2(ii) via `proj_hist` with block (0, m);
- the §6 introduction;
- the F1 restriction paragraph in §6.2, including the extension of valuations off Reach;
- the F2 paragraph in §6.3;
- Table 4, rows 1, 5 and 7, and its caption;
- (V3);
- the "Isabelle-checked theorems" item.

Everything else from the 14 Dec audit response is kept. This covers:
- the certificate restriction to Algorithms A and B;
- the Bellman sentence;
- the potentials premise;
- the overflow checks and table;
- the table guards;
- the Table 6 caption;
- the chunk lemma, the nesting proof and the counting wording;
- the OEIS and Menon wording;
- the Thm 5.8 and Prop. 3.9 scope.

## JW review of the unmechanised proofs (14 Dec 2026, evening)

JW's review (`docs/JW_Three_Unmechanised_Proofs_Review.md`) found Theorems 4.4 and 4.6 and the nesting lemma correct for ordinary Hanoi, and asked for the following changes, all made in `paper/main.tex` (54 pages, 0 errors, 0 undefined references). The Isabelle session and Table 4 are unchanged.

- **Half-search theorem.** Proof kept. Added after Step 4: the distances to G_m and M_m are equal; 1^m is in M_m; the case m = 0; the construction does not assume the conjecture. Lemma 4.3(ii): the reverse of a move labelled (d,Y) from σ is labelled (d,σ(d)).
- **Counting theorem.** Proof rewritten with P_s and Q_s. The independence step now lifts any prefix with the largest disc fixed on peg 0, makes the middle move, and lifts any suffix. "Onto the triples" is replaced by the disjoint union. Stated that the mirror bijection only counts suffixes, and gave the case n = 1. New Remark 4.8: the search stops at G_m but sums over M_m; at p = 4, n = 2, summing over G would give 3 instead of 2.
- **Nesting lemma.** Proof by closed balls and differences of balls; c is preserved; sharpness of the cutoff. New Remark 4.10: the embedding is isometric at every depth, and only "onto the whole level" stops at the cutoff.
- **Corollary 4.11** (was 4.9). D_p(m) ≥ m directly from G_m (already in rev5); D_p(m+1) ≥ D_p(m)+1. Restated as (i) a_{p,r}(k) = a_{p,m}(k) for k ≤ D_p(r); (ii) a run on r discs gives a_p(k) through D_p(r), even for k > r; (iii) an unpruned search that keeps configurations recovers each smaller search through its first G_r-hit, and N_p(r+1) if counts are kept. Limits stated: layer totals are not enough, truncation (p = 4: six level-9 states of the four-disc system missed), and pruned searches.
- **Downstream wording.** Transport of valuations restricted to identically truncated systems; introduction, contributions, the Figure 9 caption and the "one deep run" future-work item narrowed.
- **Parity-constrained item (§9).** Presented as an open extension, with JW's counterexample: D_G = 6, D_M = 7, H = 15, N = 9.

All numbers in the new text were checked independently by plain BFS: `audit/review_checks.py`.

## JW reproduction of the full-graph check (14 Dec 2026, late)

JW reproduced all 22 full-graph cases, and also confirmed them with a separate stack-based backward implementation. Following his note:
- (V3) now says that the search finishes the layer in which the goal is first found. Stopping at the first discovery gives the right length but the wrong count: for p=4, n=6, 17 moves but 6 solutions instead of 18. (V3) also says that the Python midpoint program checks an implementation of the formula, that the full-graph search tests the formula itself, and that neither reproduces the largest GPU counts.
- New `audit/verify_full_count.py`: a pass/fail verifier against F_p(n) and against `data/processed/counts_p*.csv`, with the early-stop regression test. Exit status 0 means all checks passed. Output: `audit/verify_full_count_output.txt` (22/22 PASS, regression PASS).

## JW merged revision and pre-submission handoff (15 Dec 2026)

`paper/main.tex` is now JW's merged revision (SHA-256 b62e1982…), with E1–E3 resolved from the checked-arithmetic T4 rerun of 14 Dec. Our rev7 is kept in `docs/main_rev7_ZB_2026-12-14.tex`.
- **E1:** the original GPU runs never logged maxpaths or midpoints; those fields were added on 14 Dec. The T4 rerun covers all 54 Algorithm C runs and all 45 Algorithm B runs. b·M ≤ 2^64−1 holds in every run. q·M² ≤ 2^128−1 holds in all 45 B runs. For the 9 C-only instances q was not logged, so the final sum rests on the run-time 128-bit carry check. Per-run table: `data/processed/overflow_bounds_T4.csv`.
- **E2:** the original CUDA, driver, Thrust and host versions were not recorded, so the timings are labelled historical. The rerun environment (CUDA 13.0 / V13.0.88, driver 580.82.07, Xeon 2.00 GHz with 2 vCPUs) is stated as a rerun.
- **E3:** the original GPU B/C comparison outputs were not kept. In the rerun, C reproduced all 45 nontrivial B counts, and the rerun reproduced every archived count and visited total: 45 B and 9 C.
- E4–E6 are left for both authors. JW's CPU receipts are in `audit/jw_cpu_receipts/`.
