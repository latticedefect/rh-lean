"""
26_ricci_flow_test_saved.sage
IMPORT the saved cells (read-only). Run the normalized Ollivier-Ricci flow dw/dt = -kappa*w
(the Ch4 §4.6.6 method) on the SAVED per-edge kappa, for the framework operators B_2(p) (q=2)
of all 8 primes. Report the surgery (collapsed edges -> core components), and whether the
GOLDEN PAIR (the Wick/H4 rotation modes, orbit-a {1/phi,-phi}, the W=-1 arrow sector)
SURVIVES into the IR core -- i.e. does the Ricci flow keep the chirality/Lorentzian mode.
Pure post-processing of saved spectrum+curvature. 2026-06-29.
"""
import json, os
import numpy as np

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]


def load(p, q):
    with open(os.path.join(RAW, "p%d_q%d.json" % (p, q))) as f:
        return json.load(f)


def components(nverts, edge_list):
    adj = {i: set() for i in range(nverts)}
    for (u, v) in edge_list:
        adj[u].add(v); adj[v].add(u)
    seen = set(); comps = []
    for s in range(nverts):
        if s in seen:
            continue
        stack = [s]; comp = []
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x); comp.append(x)
            stack.extend(adj[x] - seen)
        comps.append(sorted(comp))
    return comps


def golden_divides(Mat, verts):
    # restrict matrix to verts, test T^2+T-1 | charpoly (exact, integer matrix)
    sub = [[Mat[i][j] for j in verts] for i in verts]
    import numpy.polynomial.polynomial as P
    # exact charpoly via Faddeev-LeVerrier on integer matrix
    n = len(verts)
    A = [row[:] for row in sub]
    # use sympy-free integer charpoly: Newton's identities from traces of powers
    # build via numpy for roots check instead (golden ~ root 0.618 / -1.618)
    Anp = np.array(sub, dtype=float)
    ev = np.linalg.eigvals(Anp).real
    has_pos = any(abs(e - 0.6180339887) < 1e-3 for e in ev)
    has_neg = any(abs(e + 1.6180339887) < 1e-3 for e in ev)
    return has_pos and has_neg


def ricci_flow_surgery(cell):
    n = cell["dim"]; Mat = cell["matrix"]
    edges = [(e[0], e[1]) for e in cell["edges"]]
    kap = {(e[0], e[1]): e[5] for e in cell["edges"]}
    w = {e: 1.0 for e in edges}
    dt = 0.005; ne = len(edges)
    for _ in range(4000):
        for e in edges:
            w[e] = max(0.0, w[e] - kap[e] * w[e] * dt)
        tot = sum(w.values())
        if tot > 0:
            for e in edges:
                w[e] *= ne / tot
    collapsed = [e for e in edges if w[e] < 0.01]
    survive = [e for e in edges if w[e] >= 0.01]
    comps = components(n, survive)
    comps.sort(key=len, reverse=True)
    return collapsed, comps, Mat


OUT = []
def w_(s=""): OUT.append(s)

w_("=" * 92)
w_("RICCI FLOW TEST on saved B_2(p) (q=2), all 8 framework primes  (flow dw/dt=-kappa*w on saved kappa)")
w_("  surgery = collapsed edges -> core components ; golden = does {1/phi,-phi} survive into core")
w_("=" * 92)
w_("  %4s %4s | %8s | %-22s | %s" % ("p", "dim", "collapsed", "core component sizes", "golden in core?"))
w_("  " + "-" * 84)

for p in FRAMEWORK:
    c = load(p, 2)
    collapsed, comps, Mat = ricci_flow_surgery(c)
    sizes = [len(x) for x in comps]
    big = comps[0]
    gold = golden_divides(Mat, big) if len(big) >= 2 else False
    # also: golden in the FULL operator (for reference)
    gold_full = golden_divides(Mat, list(range(c["dim"])))
    w_("  %4d %4d | %8d | %-22s | core:%s  (full:%s)" % (
        p, c["dim"], len(collapsed), str(sizes), "YES" if gold else "no", "YES" if gold_full else "no"))

w_("")
w_("Reading: the flow collapses positive-curvature (shear/EM) edges; the surviving core is the")
w_("IR geometry. 'golden in core' = the Wick/H4 arrow mode (orbit-a) is kept by gravity's flow.")

text = "\n".join(OUT)
outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "26_ricci_flow_test_saved.txt")
open(outpath, "w").write(text + "\n")
print(text)
print("\nSaved to %s" % outpath)
