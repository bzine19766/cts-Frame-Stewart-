# cts-Frame-Stewart-

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25230019.svg)](https://doi.org/10.5281/zenodo.25230019)

Code, data and Isabelle/HOL session for the manuscript

> Zine El Abidine Bouneb and Jim Woodcock, *Configuration Transition Systems for Exact Search: An Application to the Frame–Stewart Conjecture* (manuscript in preparation for *Theoretical Computer Science*).

The manuscript itself (LaTeX source and PDF) is not part of this repository. The version used in the paper is release `v1.0`, archived on Zenodo: [10.5281/zenodo.25230019](https://doi.org/10.5281/zenodo.25230019).

## Contents

```
cuda/                 GPU programs (CUDA + Thrust); they also build for the CPU (OpenMP backend)
  hanoi_bfs.cu          Algorithm A: two-bit level marks (no counts)
  hanoi_count.cu        Algorithm B: frontier search with shortest-path counts, N_p(n)
  hanoi_prune.cu        Algorithm C: budget CTS with projected (pattern-database) lower bounds
cpu/hanoi_bfs.c       CPU/OpenMP reference of Algorithm A
python/               reference code for small cases
  fs_reference.py       Frame–Stewart recurrence; replays the FS solution; full BFS; checks 2D+1
  count_opt.py          midpoint-formula count of optimal solutions
  fs_type_count.py      Frame–Stewart-type solutions
  pruned_count.py       reference for the pruned (budget) search
notebooks/            Colab notebooks used for the Tesla T4 runs
scripts/              build_cpu.sh, build_gpu.sh, run_tests.sh, overflow_cert_runs.sh
data/raw/             outputs of the T4 runs: results/ (Alg. A), results_count/ (Alg. B),
                      results_prune/ (Alg. C), overflow_cert_T4/ (checked-arithmetic rerun), cpu_big.log
data/processed/       CSV files behind the paper's tables and figures, incl. overflow_bounds_T4.csv
figures/              scripts that draw the paper's figures from data/processed (run from figures/)
oeis/                 b-files and submission texts for the OEIS
isabelle/frame_stewart/  standalone Isabelle/HOL session FrameStewart_CTS, with build_log.txt
audit/                validation scripts and the paper ↔ Isabelle correspondence (AUDIT_PACK.md)
docs/                 revision and audit-response notes
```

## Isabelle/HOL (Isabelle2025-2)

```
cd isabelle/frame_stewart
./build.sh            # clean build of session FrameStewart_CTS; writes build_log.txt
```

The only parent session is `HOL-Library`. There are eight theories, 1,389 lines and 102 lemmas, with no `sorry`, `oops` or axioms. The recorded build took 17 s. Table 4 of the paper and `isabelle/frame_stewart/README.md` list what is checked. The half-search theorem, the counting theorem and the nesting lemma are paper proofs only.

## Programs

CPU builds (no GPU needed):

```
THRUST_INC=/usr/local/cuda/include ./scripts/build_cpu.sh
./build/hanoi_bfs_cpu   4 10          # Algorithm A
./build/hanoi_count_cpu 4 12          # Algorithm B: N=1617066802 (A143807, n=12)
./build/hanoi_prune_cpu 5 13          # Algorithm C: N=5672071914930, visited=512157
python3 python/fs_reference.py        # ends with "ALL OK"
```

`THRUST_INC` must point to a directory that contains `thrust/`, `cub/` and `cuda/`. That is either the CUDA toolkit's include directory or a stand-alone copy of NVIDIA CCCL.

GPU builds:

```
./scripts/build_gpu.sh sm_75          # Tesla T4
./build/hanoi_prune_gpu 5 20 --csv out.csv
```

Each program prints one summary line:

```
p= n= d= H=2d+1= F= MATCH N= midpoints= G= visited= maxpaths= safe64= headroom_bits= sum128= time=
```

The option `--csv` writes the size of each breadth-first level. The programs exit non-zero if an arithmetic check fails:
- `safe64`: binom(p,2)·M ≤ 2^64−1 before each level;
- `sum128`: no carry in the 128-bit sum of squares;
- the guards on the one-byte lower-bound tables.

## Validation

```
python3 -I audit/verify_full_count.py   # direct full-graph count, 22 small cases; exit 0 = all PASS
python3 -I audit/review_checks.py       # checks of the worked counterexamples in Section 4
```

`data/raw/overflow_cert_T4/` holds the checked-arithmetic rerun of every GPU count: 54 Algorithm C runs and 45 Algorithm B runs on a Tesla T4. The environment was CUDA 13.0 (nvcc V13.0.88) with driver 580.82.07, recorded in `env.txt`. Every run passed both checks and reproduced the archived counts and visited totals exactly. `data/processed/overflow_bounds_T4.csv` gives the per-run bounds.

The CUDA, driver and host versions of the original Colab sessions were not recorded.

## Where each result comes from

| Paper item | Program | Data |
|---|---|---|
| Confirmed ranges, Algorithm A rows | `hanoi_bfs.cu` | `data/raw/results/` |
| Confirmed ranges, Algorithm B rows; N_p(n) up to n = 19/15/14 for 4/5/6 pegs | `hanoi_count.cu` | `data/raw/results_count/`, `data/processed/counts_p*.csv` |
| Algorithm C rows; N_p(n) beyond that; pruning table | `hanoi_prune.cu` | `data/raw/results_prune/`, `data/processed/new_p*.csv` |
| Layer sequences a_4, a_5, a_6 | `hanoi_count.cu --csv` | `data/processed/levels_p*_n*.csv` |
| Frame–Stewart-type solutions | `python/fs_type_count.py` | — |
| OEIS terms | — | `oeis/` |

## Licence

Released under the MIT License (see `LICENSE`).
