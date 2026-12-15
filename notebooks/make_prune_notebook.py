import json
cells = []
def md(t): cells.append({"cell_type": "markdown", "metadata": {}, "source": t})
def code(t): cells.append({"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [], "source": t})

md("""# Frame–Stewart on a budget-bounded, pruned well-founded CTS (GPU)

*Runtime → Change runtime type → T4 GPU*, then *Run all*.

Same outputs as before (optimum H = 2D+1, number of optimal solutions N), but the search keeps a configuration
reached at level L only if **L + h ≤ B**:
* **B** = (F_p(n)−1)/2, the Frame–Stewart half length. It makes the CTS well-founded with no full search, and
  because Frame–Stewart is an upper bound the result is exact even if the conjecture failed;
* **h** = exact distance to the target set in smaller systems holding only a group of discs (pattern databases),
  added over disjoint groups.

The notebook first re-derives every count known so far (OEIS A143807 and our T4 runs) and stops at the first
disagreement. Then it runs as far as memory and time allow.
""")
code("""!nvidia-smi --query-gpu=name,memory.total,compute_cap --format=csv
import subprocess
cap = subprocess.run(['nvidia-smi','--query-gpu=compute_cap','--format=csv,noheader'],
                     capture_output=True, text=True).stdout.strip().split('\\n')[0]
ARCH = 'sm_' + cap.replace('.', ''); print('compiling for', ARCH)""")
code("%%writefile hanoi_prune.cu\n" + open("hanoi_prune.cu").read())
code("""!nvcc -O3 -arch=$ARCH -std=c++17 -x cu hanoi_prune.cu -o hanoi_prune_gpu -Wno-deprecated-declarations 2>&1 | grep -v -i deprecat | head
!ls -la hanoi_prune_gpu""")

md("## 1. Regression: every known count must be reproduced with pruning switched on")
code(r'''import re, subprocess, time, os
import pandas as pd
def run(p, n, extra=(), timeout=None):
    cmd = ['./hanoi_prune_gpu', str(p), str(n), '--quiet', *extra]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(status='TIMEOUT', line='', err='timeout')
    s = r.stdout.strip()
    get = lambda k: (re.search(k + r'=(\S+)', s) or [None, None])[1]
    st = 'MATCH' if ' MATCH ' in s else ('MISMATCH' if 'MISMATCH' in s else 'ERROR')
    return dict(status=st, line=s, err=r.stderr.strip()[-400:], d=get(r'\bd'), N=get(r'\bN'),
                visited=get('visited'), time=get(r'\btime'), h0=get('h0'), B=get(r'\bB'),
                pdbtime=get('pdbtime'), overflow='OVERFLOW' in s)

KNOWN = {
 4: [1, 2, 2, 22, 40, 18, 2468, 11698, 11426, 2178, 74056628, 1617066802, 2937460402, 1442154962,
     47706912, 77187607256997410, 40456181993417128436, 186222437457823940850, 183475757493414426834],
 5: [1, 3, 6, 6, 342, 6570, 32598, 59994, 45954, 12150, 76962204, 41882570370, 5672071914930,
     175281512672466, 1331057688943140],
 6: [1, 4, 12, 24, 24, 4872, 431064, 14104656, 189805752, 1197273312, 3929952816, 6866011008,
     6380353800, 2956046400],
}
for p, vals in KNOWN.items():
    for n, want in enumerate(vals, start=1):
        r = run(p, n)
        ok = r['status'] == 'MATCH' and r['N'] is not None and int(r['N']) == want and not r['overflow']
        print(f"p={p} n={n:2d} N={r['N']} visited={r['visited']} t={r['time']}  {'ok' if ok else 'FAIL'}", flush=True)
        if not ok: raise RuntimeError(r)
print('\nAll known counts reproduced with pruning.')''')

md("## 2. Beyond the known terms\nEach sweep starts at the first unknown n and stops at the first failure (memory, time limit of 2 h per case, or mismatch). Results are saved after every case.")
code(r'''os.makedirs('results_prune', exist_ok=True)
def sweep(p, n_from, n_to, timeout=7200):
    rows = []
    for n in range(n_from, n_to + 1):
        r = run(p, n, timeout=timeout)
        print(r['line'] or f"p={p} n={n}: {r['status']} {r['err']}", flush=True)
        if r['status'] != 'MATCH' or r['overflow']:
            print('*** stopped ***'); break
        rows.append(dict(pegs=p, disks=n, d=int(r['d']), H=2*int(r['d'])+1, N_optimal=r['N'],
                         visited=r['visited'], seconds=r['time'], h_start=r['h0'], B=r['B'], pdb_seconds=r['pdbtime']))
        pd.DataFrame(rows).to_csv(f'results_prune/new_p{p}.csv', index=False)
    return pd.DataFrame(rows)''')
code("n6 = sweep(6, 15, 24); n6")
code("n5 = sweep(5, 16, 20); n5")
code("n4 = sweep(4, 20, 23); n4")

md("## 3. Lists and download")
code(r'''for p, df in ((4, n4), (5, n5), (6, n6)):
    full = KNOWN[p] + [int(x) for x in df.N_optimal]
    print(f'{p} pegs, n = 1..{len(full)}:'); print(', '.join(map(str, full))); print()
!nvidia-smi --query-gpu=name --format=csv,noheader > results_prune/gpu.txt
!zip -qr results_prune.zip results_prune
from google.colab import files
files.download('results_prune.zip')''')

nb = {"nbformat": 4, "nbformat_minor": 5,
      "metadata": {"accelerator": "GPU", "colab": {"provenance": [], "gpuType": "T4"},
                   "kernelspec": {"name": "python3", "display_name": "Python 3"},
                   "language_info": {"name": "python"}},
      "cells": cells}
json.dump(nb, open("frame_stewart_prune_colab.ipynb", "w"), indent=1)
print("cells:", len(cells))
