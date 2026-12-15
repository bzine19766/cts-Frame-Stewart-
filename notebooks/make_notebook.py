import json

def src(path):
    return open(path).read()

cells = []
def md(t): cells.append({"cell_type": "markdown", "metadata": {}, "source": t})
def code(t): cells.append({"cell_type": "code", "metadata": {}, "execution_count": None,
                           "outputs": [], "source": t})

md("""# Frame–Stewart verifier on Colab (CTS half-search, GPU)

**Before running:** *Runtime → Change runtime type → GPU* (T4 is free; A100/L4 on Pro).
Then *Runtime → Run all*.

The verifier uses **H_p(n) = 2d + 1**, where d is the BFS distance, in the (n−1)-disk physical CTS, from "all on peg 0" to
G = {no disk on peg 0, some other peg empty}. It compares H_p(n) with the Frame–Stewart number F_p(n).

| GPU | memory | 4 pegs up to | 5 pegs up to |
|---|---|---|---|
| T4 / L4 | 15 / 22 GB | n = 18 | n = 16 |
| A100 40 GB | 40 GB | n = 19 | n = 16 (n = 17 needs 38.2 GB, borderline) |
| A100 80 GB / H100 | 80 GB | n = 20 | n = 17 |
""")

code("""!nvidia-smi --query-gpu=name,memory.total,compute_cap --format=csv
import subprocess
cap = subprocess.run(['nvidia-smi','--query-gpu=compute_cap','--format=csv,noheader'],
                     capture_output=True, text=True).stdout.strip().split('\\n')[0]
ARCH = 'sm_' + cap.replace('.', '')
print('compiling for', ARCH)""")

md("## 1. Source files")
for f in ("fs_reference.py", "hanoi_bfs.c", "hanoi_bfs.cu"):
    code(f"%%writefile {f}\n" + src(f))

md("## 2. Build")
code("""!gcc -O3 -march=native -fopenmp hanoi_bfs.c -o hanoi_bfs_cpu
!nvcc -O3 -arch=$ARCH hanoi_bfs.cu -o hanoi_bfs_gpu
!ls -la hanoi_bfs_cpu hanoi_bfs_gpu""")

md("## 3. Independent check of the 2d+1 theorem (pure Python, full-graph BFS, tiny n)")
code("!python3 fs_reference.py | tail -8")

md("## 4. GPU vs CPU on small cases\nEvery line must say `agree`; the cell raises an error otherwise.")
code(r'''import re, subprocess
def run(binary, p, n, extra=()):
    r = subprocess.run([binary, str(p), str(n), '--quiet', *extra], capture_output=True, text=True)
    line = r.stdout.strip()
    d = re.search(r'\bd=(-?\d+)', line); g = re.search(r'\|G at depth d\|=(\d+)', line)
    t = re.search(r'time=([\d.]+)s', line)
    return dict(code=r.returncode, line=line, err=r.stderr.strip()[-300:],
                d=int(d.group(1)) if d else None, G=int(g.group(1)) if g else None,
                time=float(t.group(1)) if t else None)

for p, nmax in ((3, 12), (4, 14), (5, 12), (6, 9)):
    for n in range(1, nmax + 1):
        c, g = run('./hanoi_bfs_cpu', p, n), run('./hanoi_bfs_gpu', p, n)
        same = (c['d'], c['G'], c['code']) == (g['d'], g['G'], g['code'])
        print(f"p={p} n={n:2d}  cpu d={c['d']} |G|={c['G']}   gpu d={g['d']} |G|={g['G']}  "
              + ('agree' if same else 'DISAGREE'))
        if not same:
            raise RuntimeError(f"GPU/CPU disagree at p={p} n={n}\ncpu: {c}\ngpu: {g}")
print('\nGPU kernel agrees with the CPU reference on all small cases.')''')

md("## 5. Four pegs (Bousch 2014: every row must be MATCH)\nStops at the first n that does not fit in GPU memory.")
code(r'''import os, pandas as pd
os.makedirs('results', exist_ok=True)
def sweep(p, n_from, n_to):
    rows = []
    for n in range(n_from, n_to + 1):
        r = run('./hanoi_bfs_gpu', p, n, ('--csv', f'results/levels_p{p}_n{n}.csv'))
        if r['d'] is None:
            print(f'p={p} n={n}: stopped ->', r['err'] or r['line']); break
        status = 'MATCH' if 'MATCH' in r['line'] and 'MISMATCH' not in r['line'] else 'MISMATCH'
        print(r['line'])
        rows.append(dict(pegs=p, disks=n, states=p**(n-1), d=r['d'], H=2*r['d']+1,
                         status=status, G_at_d=r['G'], seconds=r['time']))
        if status == 'MISMATCH':
            print('*** MISMATCH: H differs from F_p(n). Keep this output! ***'); break
    df = pd.DataFrame(rows); df.to_csv(f'results/summary_p{p}.csv', index=False)
    return df
df4 = sweep(4, 2, 20); df4''')

md("## 6. Five pegs (open in general; Hinz et al. 2016 proved n = 20)")
code("df5 = sweep(5, 2, 18); df5")

md("## 7. BFS layer profile (number of new configurations per level)")
code(r'''import matplotlib.pyplot as plt, glob
fig, axes = plt.subplots(1, 2, figsize=(12, 4))
for ax, p, df in ((axes[0], 4, df4), (axes[1], 5, df5)):
    for n in df['disks'].tail(4):
        f = f'results/levels_p{p}_n{n}.csv'
        if os.path.exists(f):
            L = pd.read_csv(f); ax.semilogy(L['level'], L['new'], label=f'n={n}')
    ax.set_title(f'{p} pegs: frontier size per BFS level'); ax.set_xlabel('level'); ax.legend()
plt.tight_layout(); plt.savefig('results/layer_profile.png', dpi=150); plt.show()''')

md("## 8. Download all results")
code("""!nvidia-smi --query-gpu=name --format=csv,noheader > results/gpu.txt
!zip -qr results.zip results
from google.colab import files
files.download('results.zip')""")

nb = {"nbformat": 4, "nbformat_minor": 5,
      "metadata": {"accelerator": "GPU", "colab": {"provenance": [], "gpuType": "T4"},
                   "kernelspec": {"name": "python3", "display_name": "Python 3"},
                   "language_info": {"name": "python"}},
      "cells": cells}
json.dump(nb, open("frame_stewart_colab.ipynb", "w"), indent=1)
print("cells:", len(cells))
