# Frame–Stewart verifier (CTS experiments)

## Files
| file | role |
|---|---|
| `fs_reference.py` | Frame–Stewart DP; replays the FS execution on the physical CTS (legal, simple, reaches c*); plain full-graph BFS for tiny n; checks full BFS = 2d+1 = F_p(n) |
| `hanoi_bfs.c` | CPU/OpenMP half-search, 2 bits per configuration (reference implementation) |
| `hanoi_bfs.cu` | GPU port of the same algorithm, same output line; `--csv` writes the BFS layer profile |
| `run_tests.sh` | builds both, requires GPU = CPU on all small cases, then runs 4 pegs and 5 pegs |

On a GPU machine: `./run_tests.sh sm_80` (A100) or `sm_90` (H100).

## The theorem the verifier rests on
For p ≥ 3 and n ≥ 1, **H_p(n) = 2d + 1**, where d is the distance in the (n−1)-disk
physical CTS from "all disks on peg 0" to
G = { no disk on peg 0, and at least one other peg empty }.

*Lower bound*: this is the proof of lecture §14 with "the third peg" replaced by "the other p−2 pegs".
Just before the first move of disk n (from peg 0 to some peg Y), the small disks avoid pegs 0 and Y, so the
prefix has length ≥ d. Just after the last move of disk n (onto the goal peg), the small disks avoid
the goal peg and the peg disk n came from. By reversibility and a peg relabelling, the suffix also has length ≥ d.
*Upper bound*: take a shortest prefix to a G-state that avoids the goal peg (one exists by symmetry of pegs 1..p−1),
move disk n, then run the prefix backwards with pegs 0 and goal swapped.

A single BFS over p^(n−1) configurations, stopped at the first level meeting G, therefore gives the exact optimum.
`fs_reference.py` checks the theorem against unrestricted full-graph BFS for p = 3..6 and small n.

## Results so far (CPU reference in this workspace, 2 threads)
All cases MATCH F_p(n):
- p=3: n ≤ 10 (sanity check)
- p=4: n ≤ 17 (4.29·10⁹ configurations, 32 s)
- p=5: n ≤ 14 (1.22·10⁹ configurations, 8 s)

The GPU binary compiles with CUDA 13.5 (sm_80) but has not run on hardware yet.

## Memory needed by the GPU array (p^(n−1)/4 bytes)
| p=4 | n=18: 4.3 GB | n=19: 17 GB | n=20: 69 GB | n=21: 275 GB |
|---|---|---|---|---|
| **p=5** | **n=15: 1.5 GB** | **n=16: 7.6 GB** | **n=17: 38 GB** | **n=18: 191 GB** |

## What is already known (the bar for novelty)
- p=4: proved by Bousch (2014). Before that, Korf–Felner (IJCAI 2007) verified it computationally up to 30 discs.
- p=5: Hinz and co-authors (ENDM 2016) proved minimality for 20 discs.
- Demontis (2019, Discrete Math. Algorithms Appl.) claims a proof for all p. Its acceptance by the community needs checking before we write the paper.

So brute force on one GPU reproduces the known results but does not go past them (5 pegs stops around n=17).
Going past n=20 on 5 pegs needs the planned extensions:
1. **Symmetry quotient**: pegs 1..p−1 are interchangeable in the half problem, which gives up to a 24× saving for p=5. In CTS terms this is a representation map, a quotient as in Prop. 10.8.
2. **Bounded search instead of full BFS**: prove that no G-state lies within D = (F_p(n)−1)/2 − 1 moves, using an admissible lower bound h (pattern databases built by the same GPU BFS) and pruning when g + h > D. This is sound pruning in the tropical monoid (Thms 5.6–5.8, Prop. 5.12).
3. **Frontier-only storage**: only about 6% of the 4-peg space is visited before depth d (255M of 4.3G at n=17).
