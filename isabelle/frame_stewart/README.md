# FrameStewart_CTS: standalone Isabelle/HOL development, Stage 1 + Tier 1

This is the Isabelle development that accompanies the paper *Configuration Transition Systems for Exact Search: An Application to the Frame–Stewart Conjecture*.

- **Stage 1:** the minimal CTS base, plus the existing Hanoi development split into modules. It contains no new mathematics.
- **Tier 1:** three new theories: connectivity, admissible lower bounds from exact projected distances with exact pruning by the concrete bound, and the two-level lemma.
- **Tier 2 (not started):** half-search, counting with squares, nesting.

## Build record

| Date | Content | Command | Result |
|---|---|---|---|
| 3 Dec 2026, 12:48 | Stage 1 | `isabelle build -c -v -d . FrameStewart_CTS` | Finished, 8 s; sessions used: Pure, Tools, HOL, HOL-Library, FrameStewart_CTS |
| 3 Dec 2026, 13:10 | Tier 1, first attempt | same | **failed**: 2 proofs (`proj_in`, `two_levels`) |
| 3 Dec 2026, 13:12 | Tier 1, with fixes | same | **Finished, 17 s**; clean rebuild, the same sessions only |

Size: 8 theories, 1,389 lines and 102 lemmas, theorems or corollaries. No `sorry`, `oops` or `axiomatization`.

## Build

Use Isabelle2025-2. Put this folder anywhere, for example `D:/isabelle/Isabelle2025-2/frame_stewart`. Then, in the Cygwin terminal:

```
cd /cygdrive/d/isabelle/Isabelle2025-2/frame_stewart
./build.sh
```

`build.sh` does three things:
1. It checks that the theory files contain no `sorry`, `oops` or `axiomatization`.
2. It prints the sessions this one depends on.
3. It runs `isabelle build -c -v -d . FrameStewart_CTS`, where `-c` forces a clean rebuild of this session, and writes the output to `build_log.txt`.

A successful build ends with `Finished FrameStewart_CTS`. The log should list only `Pure`, `HOL`, `HOL-Library` and `FrameStewart_CTS`; `CTS_Base` should not appear.

## Session and dependencies

```
HOL-Library                       (only parent session)
 └─ FrameStewart_CTS
     Hanoi_CTS_Base   (imports Main)            verbatim extract of the general CTS theory
     └─ Hanoi_Physical                          configurations, moves, physical CTS, symmetry,
        │                                       non-well-foundedness, histories, distances rho
        ├─ Hanoi_Connect   (Tier 1)             free-standing histories; connectivity
        └─ Hanoi_Layered                        layered CTS, shortest paths, counting, potentials
           └─ Hanoi_Budget                      budget CTS: well-foundedness, exactness, counting
              ├─ Hanoi_TwoLevel   (Tier 1)      pruned BFS levels; two stored levels suffice
              └─ Hanoi_Projection (Tier 1)      (also imports Hanoi_Connect) exact projected
                                                distances, admissible bound, exact pruning
   Hanoi_Main imports Hanoi_Budget, Hanoi_Connect, Hanoi_Projection, Hanoi_TwoLevel
```

Planned for Tier 2, not yet written: `Hanoi_Theory` (half-search, counting with squares, nesting).

## Provenance of `Hanoi_CTS_Base`

Every definition and lemma in `Hanoi_CTS_Base` is copied word for word from the session `CTS_Base`, version of 11 Nov 2026. The names, statements and proofs are unchanged. Only the theory header, section titles and comments differ.

| Source file (MD5) | Extracted | Omitted |
|---|---|---|
| `CTS_Core.thy` (48f70e8e…) | the whole body: locales `cts` and `cts_wf`; `reach`, `run`, `enabled_hist`, `reach_run`, `reach_invariant`, `no_infinite_run` | — |
| `CTS_Valuation.thy` (7b327ab6…) | `val`, `val_eq`, `val_unique` | `sum_hom`, `val_hom`, `valr`, `val_valr_inj` |
| `CTS_Frontier.thy` (c9e0398b…) | `cts_inj_Cons`, `sum_Cons_UN`, `Occ`, `Occ_Nil`, `Occ_unfold`, `Occ_finite`, `enabled_hist_append`, `run_append`, `hist_length`, `val_occ` | `cts_inj_append`, `sum_append_UN`, frontiers |
| `CTS_Relational.thy` (2c6f81bf…) | `sum_indicator_card` | relational systems, trees |

The general CTS sessions are not modified.

## Comparison with the previous development

| | Before (session `CTS_Hanoi`) | Now (session `FrameStewart_CTS`) |
|---|---|---|
| Parent session | `CTS_Base` | `HOL-Library` |
| CTS theory | 6 theories, 966 lines, imported | 1 theory, 232 lines, extracted word for word |
| Hanoi theories | `Hanoi_CTS.thy`, 498 lines | `Hanoi_Physical`, `Hanoi_Layered`, `Hanoi_Budget` and `Hanoi_Main`: the same text, split |
| Statements and proofs | — | unchanged; only `theory` headers and `context hanoi begin … end` brackets added |

## Status of the mathematical results (after Tier 1)

| Mathematical result | Isabelle theory | Formal status | Remaining assumptions |
|---|---|---|---|
| Measure ⇒ bounded histories, finitely many histories, no infinite run | `Hanoi_CTS_Base` (`hist_length`, `Occ_finite`, `no_infinite_run`) | proved | none |
| Valuation: existence, uniqueness, sum over histories | `Hanoi_CTS_Base` (`val_eq`, `val_unique`, `val_occ`) | proved | the type of values must be `comm_monoid_add` |
| The physical Hanoi system is a CTS; enabled sets are finite | `Hanoi_Physical` (`en_h_finite`, interpretation `phys`) | proved | locale `hanoi`: `3 ≤ p` |
| The bound \|en(σ)\| ≤ C(p,2) | — | **paper proof only** | — |
| Reachable configurations are valid | `Hanoi_Physical` (`reach_valid`) | proved | — |
| Connectivity: there is a history between any two configurations, for any number of discs and p ≥ 3 | `Hanoi_Connect` (`conn_general`, `connected`) | proved | `3 ≤ p` |
| Every valid configuration is reachable (reach = valid) | `Hanoi_Connect` (`reach_iff_valid`) | proved | locale `hanoi` |
| Reversibility and peg symmetry | `Hanoi_Physical` (`move_back`, `legal_perm`, `step_perm`, `start_perm`) | proved | `valid σ`; π injective on the pegs and mapping pegs to pegs |
| The physical system is not well-founded and has no measure | `Hanoi_Physical` (`phys_infinite_run`, `phys_no_measure`) | proved | `1 ≤ m` |
| Distances ρ (BFS levels), triangle inequality | `Hanoi_Physical` (`rho_le`, `rho_witness`, `rho_step`, `rho_run`) | proved | ρ is defined with `LEAST`, so its value on unreachable configurations is unspecified |
| Layered CTS is well-founded; its histories are the shortest paths; its valuation counts them | `Hanoi_Layered` (`mu_lay_dec`, `lay_hist_shortest`, `lay_count`) | proved | `en_lay` includes a `valid σ` guard |
| Potentials give lower bounds | `Hanoi_Layered` (`potential_lower_bound`) | proved | none |
| Budget CTS is well-founded, for any B and h | `Hanoi_Budget` (`mu_b_dec`, interpretation `bud`) | proved | none |
| Budget exactness: the histories reaching (s, ρ(s)) are exactly the shortest paths to s | `Hanoi_Budget` (`bud_keeps`, `budget_exact`) | proved | premises: `adm` (h is admissible for a target set T, for every list τ), `s ∈ T`, `rho s ≤ B` |
| Budget counting equals layered counting | `Hanoi_Budget` (`budget_count`) | proved | same premises |
| No early arrival | `Hanoi_Budget` (`budget_no_early_arrival`) | proved | premise `minD`: D ≤ ρ(t) for reachable t ∈ T |
| Exact distance to G in a projected system (what the GPU tables store) | `Hanoi_Projection` (`gdist`, `gdist_le`) | defined as a `LEAST`; `gdist_le` proved | that the GPU tables equal `gdist` is **not** formal; it rests on BFS and testing |
| Projecting a history onto a block of consecutive discs gives a history of the smaller system | `Hanoi_Projection` (`proj_in`, `proj_hist`, `inG_proj`) | proved | none |
| One block: the projected exact distance is at most the number of that block's moves | `Hanoi_Projection` (`gdist_proj_le`) | proved | none |
| Disjoint blocks: the sum of projected exact distances is an **admissible lower bound** in the original system | `Hanoi_Projection` (`hblocks_adm`) | proved | `disj_blocks bs` |
| The two partitions of the experiments are disjoint | `Hanoi_Projection` (`disj_blocks_down`, `disj_blocks_up`) | proved | none |
| The concrete bound of Def. 5.6 (maximum of the two sums) is admissible | `Hanoi_Projection` (`hpdb_adm`) | proved | none |
| Exactness and counting of the budget CTS pruned with the concrete bound | `Hanoi_Projection` (`budget_exact_pdb`, `budget_count_pdb`) | proved | `hb = hpdb p K m`, `inG p s`, `rho s ≤ B`; **no admissibility hypothesis** |
| Levels of adjacent configurations differ by at most one | `Hanoi_TwoLevel` (`adj_level`) | proved | none (any `hb`, any `B`) |
| Two stored levels suffice | `Hanoi_TwoLevel` (`two_levels`) | proved | none |
| The pruned levels are the BFS levels of the induced subgraph (first sentence of the lemma) | — | **paper proof only** | — |
| Merging histories by configuration in the pruned BFS is exact | — | **paper proof only** | — |
| Half-search theorem H_p(n) = 2D_p(n−1)+1 | — | **paper proof only** (Tier 2) | — |
| Counting theorem N_p(n) = Σ c(s)² | — | **paper proof only** (Tier 2) | — |
| Nesting lemma, universal layers | — | **paper proof only** (Tier 2) | — |
| Optimum-with-count monoid, exact pruning, Cor. 5.10 | — | **paper proof only** (optional) | — |
| Chunked GPU evaluation (Lemma 7.1) | — | **paper proof only** (not planned) | — |
| Checker for finite-instance certificates | — | not implemented | — |

Locale assumptions: `hanoi` assumes `3 ≤ p`; `hanoi_budget` fixes `B` and `hb` and assumes nothing about them. No admissibility or other hypothesis is hidden in a locale. Every hypothesis of a theorem is stated in that theorem.
