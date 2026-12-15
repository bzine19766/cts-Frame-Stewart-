import json
cells = []
def md(t): cells.append({"cell_type": "markdown", "metadata": {}, "source": t})
def code(t): cells.append({"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [], "source": t})

md("""# Frame–Stewart: optimum **and number of optimal solutions** (GPU, frontier search)

*Runtime → Change runtime type → T4 GPU*, then *Run all*.

For p pegs and n disks the program reports
* **H = 2d+1** (exact optimum) and whether it equals the Frame–Stewart number F_p(n);
* **N** = number of optimal solutions = Σ c(s)² over the midpoints s (pegs 0 and goal empty) at depth d,
  where c(s) is the number of shortest paths to s (optimum-with-count valuation).

N for 4 pegs is OEIS **A143807**, which has 11 terms. N for 5 and 6 pegs is not in OEIS (checked for 5 pegs).
""")
code("""!nvidia-smi --query-gpu=name,memory.total,compute_cap --format=csv
import subprocess
cap = subprocess.run(['nvidia-smi','--query-gpu=compute_cap','--format=csv,noheader'],
                     capture_output=True, text=True).stdout.strip().split('\\n')[0]
ARCH = 'sm_' + cap.replace('.', ''); print('compiling for', ARCH)""")
code("%%writefile hanoi_count.cu\n" + open("hanoi_count.cu").read())
code("""!nvcc -O3 -arch=$ARCH -std=c++17 -x cu hanoi_count.cu -o hanoi_count_gpu -Wno-deprecated-declarations 2>&1 | grep -v deprecated | head
!ls -la hanoi_count_gpu""")

md("## 1. Cross-check against OEIS A143807 and the CPU reference values\nThe cell stops with an error at the first disagreement.")
code(r'''import re, subprocess, time
def run(p, n, chunk=None, csv=None):
    cmd = ['./hanoi_count_gpu', str(p), str(n), '--quiet']
    if chunk: cmd += ['--chunk', str(chunk)]
    if csv: cmd += ['--csv', csv]
    r = subprocess.run(cmd, capture_output=True, text=True)
    s = r.stdout.strip()
    get = lambda k: (re.search(k + r'=(\S+)', s) or [None, None])[1]
    return dict(rc=r.returncode, line=s, err=r.stderr.strip()[-400:], d=get(r'\bd'), N=get(r'\bN'),
                status='MATCH' if ' MATCH ' in s else ('MISMATCH' if 'MISMATCH' in s else 'ERROR'),
                overflow='OVERFLOW' in s, visited=get('visited'), time=get('time'))

A143807 = [1, 2, 2, 22, 40, 18, 2468, 11698, 11426, 2178, 74056628]          # OEIS, 4 pegs
CPU = {  # same source built with the OpenMP backend (n<=15 for 4 pegs also checked by an independent Python BFS)
 4: {12: 1617066802, 13: 2937460402, 14: 1442154962, 15: 47706912, 16: 77187607256997410},
 5: dict(enumerate([1, 3, 6, 6, 342, 6570, 32598, 59994, 45954, 12150, 76962204,
                    41882570370, 5672071914930, 175281512672466], start=1)),
 6: dict(enumerate([1, 4, 12, 24, 24, 4872, 431064, 14104656, 189805752, 1197273312], start=1)),
}
ref = {(4, n): v for n, v in enumerate(A143807, start=1)}
ref.update({(p, n): v for p in CPU for n, v in CPU[p].items()})
for (p, n), want in sorted(ref.items()):
    r = run(p, n, chunk=(1000 if n <= 10 else None))      # tiny chunks also test the merge path
    got = int(r['N']) if r['N'] else None
    ok = r['status'] == 'MATCH' and got == want and not r['overflow']
    print(f"p={p} n={n:2d}  N={got}  {'ok' if ok else 'FAIL (want %d)' % want}  t={r['time']}")
    if not ok: raise RuntimeError(r)
print('\nAll reference values reproduced on the GPU.')''')

md("## 2. New terms\nEach sweep stops at the first case that fails (usually out of memory). Results go to `results_count/`.")
code(r'''import os, pandas as pd
os.makedirs('results_count', exist_ok=True)
def sweep(p, n_from, n_to):
    rows = []
    for n in range(n_from, n_to + 1):
        t = time.time(); r = run(p, n, csv=f'results_count/levels_p{p}_n{n}.csv')
        if r['status'] == 'ERROR':
            print(f'p={p} n={n}: stopped ->', r['err'] or r['line']); break
        print(r['line'], flush=True)
        rows.append(dict(pegs=p, disks=n, d=int(r['d']), H=2*int(r['d'])+1, status=r['status'],
                         N_optimal=r['N'], overflow=r['overflow'], visited=r['visited'], seconds=r['time']))
        pd.DataFrame(rows).to_csv(f'results_count/counts_p{p}.csv', index=False)
        if r['status'] != 'MATCH' or r['overflow']: print('*** stop: see line above ***'); break
    return pd.DataFrame(rows)
c4 = sweep(4, 1, 20); c4''')
code("c5 = sweep(5, 1, 17); c5")
code("c6 = sweep(6, 1, 14); c6")

md("## 3. OEIS-style lists and download")
code(r'''for p, df in ((4, c4), (5, c5), (6, c6)):
    print(f'{p} pegs, n = 1..{df.disks.max()}:'); print(', '.join(df.N_optimal.astype(str))); print()
!nvidia-smi --query-gpu=name --format=csv,noheader > results_count/gpu.txt
!zip -qr results_count.zip results_count
from google.colab import files
files.download('results_count.zip')''')

nb = {"nbformat": 4, "nbformat_minor": 5,
      "metadata": {"accelerator": "GPU", "colab": {"provenance": [], "gpuType": "T4"},
                   "kernelspec": {"name": "python3", "display_name": "Python 3"},
                   "language_info": {"name": "python"}},
      "cells": cells}
json.dump(nb, open("frame_stewart_count_colab.ipynb", "w"), indent=1)
print("cells:", len(cells))
