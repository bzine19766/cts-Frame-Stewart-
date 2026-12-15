import pandas as pd, numpy as np, matplotlib, math, sys
matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.insert(0, "../python")
from fs_reference import F
plt.rcParams.update({"font.family": "serif", "font.size": 9, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.grid": True, "grid.alpha": .25,
                     "legend.frameon": False, "pdf.fonttype": 42})
COL = {4: "#1f4e79", 5: "#e76f51", 6: "#2a9d8f"}
MK = {4: "o", 5: "s", 6: "^"}
import os; os.makedirs("fig", exist_ok=True)
D = "../data/processed/"

def all_counts(p):
    a = pd.read_csv(f"{D}counts_p{p}.csv", dtype={"N_optimal": str})[["disks", "N_optimal"]]
    b = pd.read_csv(f"{D}new_p{p}.csv", dtype={"N_optimal": str})[["disks", "N_optimal"]]
    return pd.concat([a, b]).drop_duplicates("disks").sort_values("disks").reset_index(drop=True)

# ---- layer profiles (nesting lemma) ---------------------------------------
LAST = {4: 19, 5: 15, 6: 14}
fig, axs = plt.subplots(1, 3, figsize=(7.2, 2.4))
for ax, p in zip(axs, (4, 5, 6)):
    ns = list(range(LAST[p] - 4, LAST[p] + 1))
    for n, a in zip(ns, np.linspace(.35, 1, len(ns))):
        L = pd.read_csv(f"{D}levels_p{p}_n{n}.csv")
        ax.semilogy(L.level, L.new, color=COL[p], alpha=a, lw=1.1 + .3 * (n == ns[-1]), label=f"$n={n}$")
        ax.plot(L.level.iloc[-1], L.new.iloc[-1], "o", ms=3, color=COL[p], alpha=a)
    ax.set_title(f"$p={p}$ pegs", fontsize=9); ax.set_xlabel("BFS level $k$")
    if p == 4: ax.set_ylabel(r"$|\mathcal{L}_k|$")
    ax.legend(fontsize=6.5, loc="lower right")
fig.tight_layout(); fig.savefig("fig/layers.pdf"); plt.close(fig)

# ---- number of optimal solutions --------------------------------------------
fig, ax = plt.subplots(figsize=(7.2, 2.9))
for p in (4, 5, 6):
    c = all_counts(p)
    ax.plot(c.disks, [math.log10(int(v)) for v in c.N_optimal], "-", marker=MK[p], ms=3.5, color=COL[p], label=f"$p={p}$")
    for n, v in zip(c.disks, c.N_optimal):
        if n < p: continue
        vals = [2 * F(p, k) + F(p - 1, n - k) for k in range(1, n)]
        if vals.count(min(vals)) == 1:
            ax.plot(n, math.log10(int(v)), MK[p], ms=9, mfc="none", mec=COL[p], mew=1.1)
ax.axvspan(11.5, 21.5, color=COL[4], alpha=.05)
ax.text(16.5, 0.4, "new terms of A143807 ($n=12..21$)", ha="center", color=COL[4], fontsize=8)
ax.set_xlabel("number of discs $n$"); ax.set_ylabel(r"$\log_{10} N_p(n)$"); ax.set_xticks(range(1, 22))
ax.legend(loc="upper left", title=r"hollow: unique optimal split ($n \geq p$)", title_fontsize=7)
fig.tight_layout(); fig.savefig("fig/counts.pdf"); plt.close(fig)

# ---- timing: algorithm B (plain) vs C (pruned) ------------------------------
fig, ax = plt.subplots(figsize=(3.6, 2.7))
for p in (4, 5, 6):
    b = pd.read_csv(f"{D}counts_p{p}.csv").dropna(); b = b[b.visited > 1e5]
    ax.loglog(b.visited.astype(float), b.seconds.str.rstrip("s").astype(float), marker=MK[p], ms=3, color=COL[p], lw=.8, alpha=.55)
    c = pd.read_csv(f"{D}new_p{p}.csv")
    ax.loglog(c.visited.astype(float), c.seconds.str.rstrip("s").astype(float), marker=MK[p], ms=4.5, color=COL[p], lw=1.4, label=f"$p={p}$")
ax.set_xlabel("visited configurations"); ax.set_ylabel("GPU time on T4 [s]")
ax.text(2e5, 15, "faint: Algorithm B\nbold: Algorithm C", fontsize=7)
ax.legend(loc="lower right")
fig.tight_layout(); fig.savefig("fig/timing.pdf"); plt.close(fig)

# ---- pruning effect -----------------------------------------------------------
plain = {(4, 15): 12901264, (4, 16): 64287334, (4, 17): 255103138, (4, 18): 813860860, (4, 19): 2133548752,
         (5, 13): 18219557, (5, 14): 65386273, (5, 15): 224874749, (5, 16): 685983557,
         (6, 12): 23285626, (6, 13): 73991686, (6, 14): 230880826}
pruned = {(4, 15): 113998, (4, 16): 2149144, (4, 17): 15867778, (4, 18): 74175475, (4, 19): 244809898,
          (5, 13): 512157, (5, 14): 2340249, (5, 15): 7961489, (5, 16): 22140161,
          (6, 12): 677471, (6, 13): 1125921, (6, 14): 2056541}
fig, ax = plt.subplots(figsize=(3.6, 2.7))
for p in (4, 5, 6):
    ks = sorted(k for k in plain if k[0] == p)
    ax.plot([k[1] for k in ks], [100 * pruned[k] / plain[k] for k in ks], marker=MK[p], color=COL[p], label=f"$p={p}$")
ax.set_yscale("log"); ax.set_xlabel("number of discs $n$"); ax.set_ylabel("kept by pruning [% of plain]")
ax.legend(); fig.tight_layout(); fig.savefig("fig/pruning.pdf"); plt.close(fig)
print("ok")
