import json,re
I=json.load(open('isa_items.json')); P=json.load(open('paper_items.json'))
num={}
for m in re.finditer(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}\{(\d+)\}',open('../paper/main.aux').read()):  # main.aux of a compiled copy of the manuscript (not in this repository)
    num[m.group(1)]=(m.group(2),m.group(3))
def isa(names):
    out=[]
    for n in names:
        x=I[n]; loc=f"{x['theory']}.thy:{x['line']}"+(f", context `{x['ctx']}`" if x['ctx'] and x['ctx']!='context' else "")
        out.append(f"*{loc}*\n```isabelle\n{x['text']}\n```")
    return "\n".join(out)
def pap(lab):
    x=P[lab]; n,pg=num.get(lab,('?','?'))
    body=re.sub(r'\\isatag\{[^}]*\}','',x['body']).strip()
    return f"**Paper {x['env'].capitalize()} {n}** (p. {pg}) {x['title']}\n```latex\n{body}\n```"
D=[ # (paper concept, paper label, isabelle names, notes, verdict)
("Labelled CTS, histories, reachability","def:cts",["cts","cts_wf","enabled_hist","run","reach"],
 "Paper: δ partial, defined exactly on en(c). Isabelle: `step` total, only applied under `en`. Equivalent for every statement that quantifies over enabled histories.","consistent"),
("Physical Hanoi CTS","def:phys",["legal","en_h","step_h","hanoi","valid"],
 "Discs numbered 0..m−1 in Isabelle (smallest = 0), 1..m in the paper. A configuration is a list; P^m corresponds to `valid` lists. Top-disc condition ⇔ `∀i<d. σ!i ≠ σ!d`; free-destination condition ⇔ `∀i<d. σ!i ≠ Y`.","consistent"),
("Target set G_m","def:G",["inG"],
 "`inG p τ` ⇔ no disc on peg 0 and some peg in 1..p−1 empty. The midpoint set M_m, the distance D_p(m), H_p(n) and N_p(n) have **no Isabelle definition** (they are only needed by the paper-only results).","consistent (G); M, D, H, N absent"),
("Distance ρ","prop:lay",["conn","rho"],
 "`rho` is a LEAST; its value on configurations that cannot be reached is unspecified. Connectivity (`reach_iff_valid`) shows every valid configuration is reachable, so this does not matter for valid configurations.","consistent"),
("Layered CTS","prop:lay",["en_lay","ecc","mu_lay","npaths"],
 "`en_lay` has an extra guard `valid σ`, needed because `cts_wf` requires the measure to decrease from every configuration (see Finding F1).","consistent"),
("Budget CTS","def:budget",["hanoi_budget","en_b","step_b","mu_b"],
 "Same enabling condition k+1+h(δ(σ,ℓ)) ≤ B; `hb` is arbitrary in the locale.","consistent"),
("Exact projected distance","lem:pdb",["gdist"],
 "Defined for lists of any length; for a projection onto a block of k consecutive discs it is the distance in T_p^k.","consistent"),
("Lower bound of the experiments","def:h",["hblocks","hpdb"],
 "Paper: 'only the first term when m ≤ K'. Isabelle always takes the max of both sums; for m ≤ K both partitions are the single block (0,m), so the two definitions agree. K = 0 gives h = 0 (not used).","consistent"),
]
T=[ # tagged results
("prop:measure",["hist_length","Occ_finite","no_infinite_run"],"Isabelle's `cts_wf` assumes the measure decreases along **every** enabled move, from any configuration; the paper only asks it between **reachable** configurations. The checked statement therefore has a stronger hypothesis than the paper's (Finding F1)."),
("thm:val",["val_eq","val_unique","val_occ"],"Values in any `comm_monoid_add`; same stronger notion of measure as above (F1)."),
("prop:valid",["en_h_finite"],"Only finiteness is checked; the bound C(p,2) is paper-only (stated so in the paper)."),
("prop:conn",["conn_general","connected","reach_iff_valid"],"Isabelle is stronger: a history between any two configurations, for any number of discs."),
("lem:sym",["move_back","legal_perm","step_perm","start_perm"],"Hypotheses `valid σ`, π injective on pegs and mapping pegs into pegs are explicit."),
("thm:notwf",["phys_infinite_run","phys_no_measure"],"**Weaker than the paper** (Finding F2): the infinite run is not stated to start at `start`, and 'no measure' is in the global sense of F1."),
("prop:lay",["lay_hist_shortest","lay_count"],"Matches (ii) and (iii); (i) well-foundedness via the interpretation `lay` with `mu_lay`."),
("lem:lift",["ehist_lift","proj_hist"],"(i) is exactly `ehist_lift`. (ii) follows from `proj_hist` with the block (0,m) **plus** the fact that projecting a history without moves of disc m gives back the same history; that last step is not a stated Isabelle lemma (Finding F3)."),
("lem:budgetwf",["mu_b"],"Interpretation `bud` of `cts_wf` with `mu_b = B − k`."),
("thm:budget",["budget_no_early_arrival","budget_exact","budget_count"],"Isabelle is more general (any target set T, any s∈T with ρ(s) ≤ B, any admissible h). Paper (a) uses D = min ρ over G: corresponds to hypothesis `minD`."),
("lem:pdb",["gdist_proj_le","hblocks_adm"],"Checked for **blocks of consecutive discs** only; the paper states it for arbitrary disc sets S (paper-only beyond consecutive blocks, stated in §6)."),
("def:h",["hpdb_adm","disj_blocks_down","disj_blocks_up"],"Admissibility of the concrete bound, no hypotheses."),
("lem:twolevels",["adj_level","two_levels"],"Second sentence only; first sentence is paper-only (stated in §6)."),
("prop:potential",["potential_lower_bound"],"Lipschitz condition required on all configurations and moves (slightly stronger hypothesis than the paper's, harmless)."),
]
out=["# Audit pack: paper ↔ Isabelle correspondence",
"","Paper: *Configuration Transition Systems for Exact Search: An Application to the Frame–Stewart Conjecture* (project zip of 3 Dec 2026, `paper/main.tex`, 49 pp.).",
"Isabelle: session `FrameStewart_CTS` (frozen Tier 1, `isabelle/frame_stewart/`, Isabelle2025-2, parent `HOL-Library` only).",
"All statements below are copied verbatim from the two sources by `make_pack.py`; theorem numbers and page numbers are those of the compiled PDF.","",
"## 0. Findings of a first pass (for the audit to confirm or reject)","",
"| # | Where | Finding | Severity | Proposed action |","|---|---|---|---|---|",
"| F1 | Prop. 3.2, Thm 3.6, all `cts_wf` interpretations | Isabelle's measure must decrease along enabled moves from **every** configuration; the paper's Definition only requires it between **reachable** configurations. The checked results hold under the stronger hypothesis; for the Hanoi systems this is satisfied (guards `valid σ`, budget counter), so no application result is affected. | wording | State in §6 that the formal notion of measure is the global one, or weaken `cts_wf` in a future version. |",
"| F2 | Thm 3.4 vs `phys_infinite_run`, `phys_no_measure` | `phys_infinite_run` does not state `f 0 = start` (the proof builds such an f, the statement forgets it), and `phys_no_measure` refutes only global measures (F1). The paper claims non-well-foundedness from c₀ and no measure on reachable configurations. The checked statement is **weaker** than the paper. | genuine gap (easy) | Add `f 0 = start` to the statement (one line), or downgrade the tag to 'checked in a weaker form'. |",
"| F3 | Lemma 4.2(ii) tag | Uses `proj_hist` (block (0,m)); the step 'the projection of a history without moves of disc m is the history itself' is not a stated lemma. | minor | Add a 3-line lemma, or mark (ii) as 'follows from `proj_hist`'. |",
"| F4 | Def. G_m, D_p, H_p, N_p, M_m | Only G (`inG`) is defined in Isabelle; the quantities of the three central paper-only theorems are not. | expected | None now; needed only for Tier 2. |",
"| F5 | GPU tables vs `gdist` | Equality of the computed pattern-database tables with `gdist` is experimental only (stated in the paper). | expected | None. |",
"","No `sorry`, `oops`, `axiomatization`; locale `hanoi` assumes only `3 ≤ p`; `hanoi_budget` assumes nothing.","",
"## 1. Definitions",""]
for name,lab,ns,note,ver in D:
    out+= [f"### {name} — {ver}","",pap(lab),"",isa(ns),"",f"*Notes.* {note}",""]
out+=["## 2. Checked results (tagged in the paper)",""]
for lab,ns,note in T:
    out+= [f"### {P[lab]['env'].capitalize()} {num[lab][0]}: {P[lab]['title'] or lab}","",pap(lab),"",isa(ns),"",f"*Correspondence.* {note}",""]
open('AUDIT_PACK_part1.md','w').write("\n".join(out))
print(len("\n".join(out)))
