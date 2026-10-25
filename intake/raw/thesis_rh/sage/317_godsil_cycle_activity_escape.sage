"""
317_godsil_cycle_activity_escape.sage -- 2026-09-11

Follow-on to 315 (B_2(p) is a ferromagnet; phi^4 + Lieb-Sokal Lee-Yang verified) and
316 (Heilmann-Lieb puts every matching root inside the Ramanujan interval).

FIRST, A CORRECTION TO 316.  Receipt 316 compared the matching polynomial of the SIMPLE
underlying graph against the spectrum of the 3-regular MULTIGRAPH B_2(p).  Those are two
different graphs, so the "exactly one eigenvalue outside" line was not apples-to-apples.
Part (A) here redoes the comparison on ONE graph at a time.

THEN THE DEFORMATION.  Godsil:  charpoly(G) = sum over sets C of vertex-disjoint cycles
of (-2)^{|C|} mu(G - V(C)).  Interpolate the cycle activity:

    P_t(x) = sum_C t^{|C|} mu(G - V(C), x),     P_0 = mu   (Heilmann-Lieb, in-interval)
                                                P_{-2} = charpoly(A)

Predictions registered BEFORE the run; falsifiers named.

(A) ONE GRAPH AT A TIME.  PREDICT: for the simple graph, max matching root < 2 sqrt 2
    (Heilmann-Lieb, D = 3) and its own top adjacency eigenvalue is reported alongside --
    no prediction made about whether THAT exceeds the edge, it is measured.
    For the multigraph B, the top eigenvalue is exactly 3 by 3-regularity.

(B) GODSIL EXACT.  PREDICT: P_{-2} == charpoly(simple graph) identically, as polynomials
    over ZZ, at every level enumerated.  FALSIFIER: any coefficient mismatch.

(C) THE ESCAPE.  PREDICT (registered as a QUESTION): the roots of P_t stay real for all
    t in [-2, 0], and the top root crosses the Heilmann-Lieb edge 2 sqrt 2 at a single
    t* in (-2, 0).  Measure t*.  FALSIFIER of the real-rootedness half: a complex root.

(D) WEIGHTED MULTIGRAPH.  Matching polynomial of the WEIGHTED graph (edge multiplicities
    from B, loops excluded from matchings) by the deletion recursion
    mu(G) = x mu(G-v) - sum_{u~v} w_uv mu(G-u-v).
    PREDICT: all roots real and inside [-2 sqrt 2, 2 sqrt 2] (Heilmann-Lieb for
    multigraphs, max degree 3), while the operator itself has lambda = 3 outside.
"""

import json, os, sys
from itertools import combinations
import numpy as np

sys.setrecursionlimit(100000)

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "317_godsil_cycle_activity_escape"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    if isinstance(o, (int, np.integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        return float(o)
    try:
        return float(o)
    except Exception:
        return str(o)

def rowj(tag, **kw):
    d = {"tag": tag}
    d.update(kw)
    JSONL.write(json.dumps(_san(d)) + "\n")
    JSONL.flush()

R = PolynomialRing(ZZ, 'x')
xx = R.gen()
EDGE = RR(2) * sqrt(RR(2))
LEVELS = [167, 197, 263, 349]

def brandt(p):
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    G = Graph()
    G.add_vertices(range(H))
    W = {}
    loops = {}
    for i in range(H):
        for j in range(H):
            if i == j:
                if B[i, j] != 0:
                    loops[i] = int(B[i, j])
            elif i < j and (B[i, j] != 0 or B[j, i] != 0):
                G.add_edge(i, j)
                W[(i, j)] = max(int(B[i, j]), int(B[j, i]))
    return B, H, G, W, loops

def sym_spectrum(B):
    Bn = np.array(B, dtype=float)
    ev = np.linalg.eig(Bn.T)
    k = int(np.argmax(ev[0].real))
    w = np.abs(ev[1][:, k].real)
    w = w / w.sum()
    d2 = np.sqrt(w)
    S = (d2[:, None] * Bn) / d2[None, :]
    return np.sort(np.linalg.eigvalsh((S + S.T) / 2.0))[::-1]

# ----------------------------------------------------------------- (A)
say("=" * 78)
say("(A) ONE GRAPH AT A TIME -- correcting receipt 316's mixed comparison")
say("=" * 78)
say("Heilmann-Lieb edge for max degree 3 : 2*sqrt(2) = %s" % EDGE.str(digits=15))
say("")
say("%-5s %3s | %-34s | %-30s" % ("p", "H", "SIMPLE underlying graph", "MULTIGRAPH B_2(p)"))
say("%-5s %3s | %10s %10s %10s | %10s %8s"
    % ("", "", "max mu rt", "top eig", "eig>edge?", "top eig", "n>edge"))
for p in LEVELS:
    B, H, G, W, loops = brandt(p)
    mu = G.matching_polynomial()
    mrts = [RR(r) for r, _ in mu.roots(RR, multiplicities=True)]
    mmax = max(abs(r) for r in mrts)
    simple_eigs = np.sort(np.linalg.eigvalsh(np.array(G.adjacency_matrix(), dtype=float)))[::-1]
    s_top = float(simple_eigs[0])
    s_out = int(np.sum(np.abs(simple_eigs) > float(EDGE) + 1e-12))
    lam = sym_spectrum(B)
    m_out = int(np.sum(np.abs(lam) > float(EDGE) + 1e-12))
    say("%-5d %3d | %10.6f %10.6f %10s | %10.6f %8d"
        % (p, H, float(mmax), s_top, str(s_top > float(EDGE)), float(lam[0]), m_out))
    rowj("A_one_graph", p=p, H=H, max_matching_root=float(mmax),
         simple_top_eig=s_top, simple_n_outside=s_out,
         multigraph_top_eig=float(lam[0]), multigraph_n_outside=m_out,
         edge=float(EDGE),
         matching_inside=bool(float(mmax) <= float(EDGE) + 1e-12))

# ----------------------------------------------------------------- cycles
def all_cycles(G):
    adj = {v: sorted(G.neighbors(v)) for v in G.vertices(sort=True)}
    res = []
    for s in sorted(adj):
        stack = [([s], {s})]
        while stack:
            path, vis = stack.pop()
            last = path[-1]
            for u in adj[last]:
                if u < s:
                    continue
                if u == s:
                    if len(path) >= 3 and path[1] < path[-1]:
                        res.append(tuple(path))
                elif u not in vis:
                    stack.append((path + [u], vis | {u}))
    return res

def disjoint_sets(cycles, cap=400000):
    vsets = [frozenset(c) for c in cycles]
    out = [[]]
    def rec(start, used, cur):
        if len(out) > cap:
            return
        for i in range(start, len(vsets)):
            if not (vsets[i] & used):
                cur.append(i)
                out.append(list(cur))
                rec(i + 1, used | vsets[i], cur)
                cur.pop()
    rec(0, frozenset(), [])
    return out

# ----------------------------------------------------------------- (B)(C)
say("")
say("=" * 78)
say("(B) GODSIL IDENTITY, EXACT   +   (C) THE CYCLE-ACTIVITY ESCAPE")
say("=" * 78)

for p in LEVELS:
    B, H, G, W, loops = brandt(p)
    cy = all_cycles(G)
    if len(cy) > 4000:
        say("p = %d : %d cycles -- skipped (enumeration cap)" % (p, len(cy)))
        rowj("BC_skip", p=p, n_cycles=len(cy))
        continue
    ds = disjoint_sets(cy)
    lens = {}
    for c in cy:
        lens[len(c)] = lens.get(len(c), 0) + 1
    mucache = {}
    terms = []
    for S in ds:
        vs = frozenset().union(*[frozenset(cy[i]) for i in S]) if S else frozenset()
        if vs not in mucache:
            rest = [v for v in G.vertices(sort=True) if v not in vs]
            mucache[vs] = R(G.subgraph(rest).matching_polynomial()) if rest else R(1)
        terms.append((len(S), mucache[vs]))
    P_m2 = sum(R((-2) ** k) * m for k, m in terms)
    ch = R(G.characteristic_polynomial())
    ok = bool(P_m2 == ch)
    say("")
    say("p = %4d  H = %2d   cycles %d  (by length %s)   disjoint cycle sets %d"
        % (p, H, len(cy), dict(sorted(lens.items())), len(ds)))
    say("  Godsil  P_{-2} == charpoly  :  %s" % ok)
    if not ok:
        say("  MISMATCH : %s" % (P_m2 - ch))
    rowj("B_godsil", p=p, H=H, n_cycles=len(cy), cycle_lengths=dict(sorted(lens.items())),
         n_disjoint_sets=len(ds), identity_exact=ok)

    def Pt(t):
        c = [0.0] * (H + 1)
        for k, m in terms:
            tk = t ** k
            for d, co in enumerate(m.list()):
                c[d] += tk * float(co)
        return np.array(c[::-1])

    say("  %8s %12s %12s %12s" % ("t", "max root", "all real", "max|Im|/|z|"))
    prev = None
    tstar = None
    allreal = True
    for t in [0.0, -0.25, -0.5, -0.75, -1.0, -1.25, -1.5, -1.75, -2.0]:
        rts = np.roots(Pt(t))
        imr = float(np.max(np.abs(rts.imag) / np.maximum(np.abs(rts), 1e-300)))
        real = bool(imr < 1e-9)
        allreal = allreal and real
        mx = float(np.max(rts.real))
        say("  %8.3f %12.8f %12s %12.2e" % (t, mx, real, imr))
        rowj("C_deform", p=p, t=float(t), max_root=mx, all_real=real, max_im_rel=imr)
        if prev is not None and prev[1] <= float(EDGE) < mx:
            lo, hi = prev[0], t
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if float(np.max(np.roots(Pt(mid)).real)) <= float(EDGE):
                    lo = mid
                else:
                    hi = mid
            tstar = 0.5 * (lo + hi)
        prev = (t, mx)
    say("  roots real along the whole path t in [-2,0] : %s" % allreal)
    if tstar is not None:
        say("  ESCAPE: top root crosses 2*sqrt(2) at t* = %.12f   |t*| = %.12f"
            % (tstar, abs(tstar)))
    rowj("C_escape", p=p, all_real_on_path=allreal,
         t_star=float(tstar) if tstar is not None else None)

say("")
say("done A-C")

# ----------------------------------------------------------------- (E)(F)(G)
say("")
say("=" * 78)
say("(E) FINE SCAN: is real-rootedness kept along the whole path?")
say("=" * 78)

def build_terms(p, cycle_cap=20000, set_cap=200000):
    B, H, G, W, loops = brandt(p)
    cy = all_cycles(G)
    if len(cy) > cycle_cap:
        return None, H, len(cy), None
    ds = disjoint_sets(cy, cap=set_cap)
    mucache = {}
    terms = []
    for S in ds:
        vs = frozenset().union(*[frozenset(cy[i]) for i in S]) if S else frozenset()
        if vs not in mucache:
            rest = [v for v in G.vertices(sort=True) if v not in vs]
            mucache[vs] = R(G.subgraph(rest).matching_polynomial()) if rest else R(1)
        terms.append((len(S), mucache[vs]))
    return terms, H, len(cy), len(ds)

def Ptc(terms, H, t):
    c = [0.0] * (H + 1)
    for k, m in terms:
        tk = t ** k
        for d, co in enumerate(m.list()):
            c[d] += tk * float(co)
    return np.array(c[::-1])

for p in [167, 197, 263]:
    terms, H, ncy, nds = build_terms(p)
    ts = np.linspace(-2.0, 0.0, 401)
    worst = 0.0
    worst_t = -2.0
    nbad = 0
    for t in ts:
        rts = np.roots(Ptc(terms, H, float(t)))
        imr = float(np.max(np.abs(rts.imag) / np.maximum(np.abs(rts), 1e-300)))
        if imr > 1e-9:
            nbad += 1
        if imr > worst:
            worst, worst_t = imr, float(t)
    say("p = %4d  401 activities in [-2,0] : complex-root activities %d / 401  "
        "worst max|Im|/|z| = %.3e at t = %.4f" % (p, nbad, worst, worst_t))
    rowj("E_fine", p=p, n_grid=401, n_complex=nbad, worst_im_rel=worst,
         worst_t=worst_t, real_rooted_throughout=bool(nbad == 0))

    if nbad == 0:
        lo, hi = 0.0, -2.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if float(np.max(np.roots(Ptc(terms, H, mid)).real)) <= float(EDGE):
                lo = mid
            else:
                hi = mid
        tstar = 0.5 * (lo + hi)
        say("  clean crossing of 2*sqrt(2) at t* = %.15f" % tstar)
        cands = {
            "-phi": -float((1 + np.sqrt(5.0)) / 2),
            "-(1 + 1/sqrt2)": -(1 + 1 / np.sqrt(2.0)),
            "-sqrt(pi)": -float(np.sqrt(np.pi)),
            "-(2 sqrt2 - 1)": -(2 * np.sqrt(2.0) - 1),
            "-phi^2/sqrt2": -float(((1 + np.sqrt(5.0)) / 2) ** 2 / np.sqrt(2.0)),
            "-7/4": -1.75,
            "-(3 - 2 sqrt2) - phi": -(3 - 2 * np.sqrt(2.0)) - float((1 + np.sqrt(5.0)) / 2),
            "-2 + (3-2sqrt2)^(3/2)": -2 + (3 - 2 * np.sqrt(2.0)) ** 1.5,
        }
        say("  %-26s %16s %12s" % ("candidate", "value", "|diff|"))
        for k, v in sorted(cands.items(), key=lambda kv: abs(kv[1] - tstar)):
            say("  %-26s %16.12f %12.2e" % (k, v, abs(v - tstar)))
        rowj("E_tstar", p=p, t_star=float(tstar),
             candidates={k: float(v) for k, v in cands.items()},
             best=min(cands.items(), key=lambda kv: abs(kv[1] - tstar))[0],
             best_diff=float(min(abs(v - tstar) for v in cands.values())))

say("")
say("=" * 78)
say("(F) LEVEL 349 with the cycle cap raised")
say("=" * 78)
terms, H, ncy, nds = build_terms(349, cycle_cap=20000)
if terms is None:
    say("p = 349 : %d cycles, still above cap" % ncy)
    rowj("F_349", n_cycles=ncy, done=False)
else:
    B4, H4, G4, W4, L4 = brandt(349)
    P = R(0)
    for k, m in terms:
        P += R((-2) ** k) * m
    ok = bool(P == R(G4.characteristic_polynomial()))
    say("p = 349  H = %d  cycles %d  disjoint sets %d  Godsil exact: %s"
        % (H, ncy, nds, ok))
    ts = np.linspace(-2.0, 0.0, 201)
    nbad = 0
    worst = 0.0
    for t in ts:
        rts = np.roots(Ptc(terms, H, float(t)))
        imr = float(np.max(np.abs(rts.imag) / np.maximum(np.abs(rts), 1e-300)))
        if imr > 1e-9:
            nbad += 1
        worst = max(worst, imr)
    say("  201 activities: complex-root activities %d / 201, worst %.3e" % (nbad, worst))
    rowj("F_349", n_cycles=ncy, n_disjoint=nds, godsil_exact=ok, H=H,
         n_complex=nbad, worst_im_rel=worst, real_rooted_throughout=bool(nbad == 0))

say("")
say("=" * 78)
say("(G) how many SIMPLE-graph eigenvalues sit outside the Heilmann-Lieb edge")
say("=" * 78)
for p in LEVELS:
    B, H, G, W, loops = brandt(p)
    e = np.sort(np.linalg.eigvalsh(np.array(G.adjacency_matrix(), dtype=float)))[::-1]
    out = [float(v) for v in e if abs(v) > float(EDGE) + 1e-12]
    say("p = %4d  H = %2d  simple-graph eigenvalues outside : %d  %s"
        % (p, H, len(out), [round(v, 9) for v in out]))
    rowj("G_simple_outside", p=p, H=H, n_outside=len(out), outside=out)

say("")
say("done E-G")

# ----------------------------------------------------------------- (H)
# CONTROL.  Part (E) found level 167 alone real-rooted along the whole activity path.
# Before that can be called a property OF 167 it has to be separated from the obvious
# confound: 167 also has the fewest cycles (28 vs 185 / 593 / 7088).  Sweep every
# supersingular level below 400 that is small enough to enumerate and ask whether
# real-rootedness tracks the LEVEL or tracks the CYCLE RANK.
say("")
say("=" * 78)
say("(H) CONTROL SWEEP -- real-rootedness vs cycle rank across the tower")
say("=" * 78)
say("%-6s %3s %6s %8s %10s %8s %12s" %
    ("p", "H", "rank", "cycles", "disj sets", "cplx/201", "real all t"))
sweep = [q for q in prime_range(11, 400)]
for p in sweep:
    try:
        B, H, G, W, loops = brandt(p)
    except Exception as e:
        continue
    if H < 3:
        continue
    rank = G.size() - G.order() + G.connected_components_number()
    cy = all_cycles(G)
    if len(cy) > 20000:
        say("%-6d %3d %6d %8d %10s %8s %12s" % (p, H, rank, len(cy), "-", "-", "skipped"))
        rowj("H_sweep", p=p, H=H, cycle_rank=int(rank), n_cycles=len(cy), skipped=True)
        continue
    ds = disjoint_sets(cy, cap=200000)
    mucache = {}
    terms = []
    for S in ds:
        vs = frozenset().union(*[frozenset(cy[i]) for i in S]) if S else frozenset()
        if vs not in mucache:
            rest = [v for v in G.vertices(sort=True) if v not in vs]
            mucache[vs] = R(G.subgraph(rest).matching_polynomial()) if rest else R(1)
        terms.append((len(S), mucache[vs]))
    nbad = 0
    worst = 0.0
    for t in np.linspace(-2.0, 0.0, 201):
        rts = np.roots(Ptc(terms, H, float(t)))
        imr = float(np.max(np.abs(rts.imag) / np.maximum(np.abs(rts), 1e-300)))
        if imr > 1e-9:
            nbad += 1
        worst = max(worst, imr)
    say("%-6d %3d %6d %8d %10d %8d %12s"
        % (p, H, rank, len(cy), len(ds), nbad, str(nbad == 0)))
    rowj("H_sweep", p=p, H=H, cycle_rank=int(rank), n_cycles=len(cy),
         n_disjoint=len(ds), n_complex=nbad, worst_im_rel=worst,
         real_rooted_throughout=bool(nbad == 0), skipped=False)

say("")
say("done H")
JSONL.close()
LOG.close()
