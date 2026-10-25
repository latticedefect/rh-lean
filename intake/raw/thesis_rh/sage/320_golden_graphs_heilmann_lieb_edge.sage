"""
320_golden_graphs_heilmann_lieb_edge.sage -- 2026-09-11

The phi side, placed inside the Heilmann-Lieb / Lee-Yang frame built in 315-317.

Source of the claim: RIEMANN_HYPOTHESIS_PROOF_v2_Jan25.md Part -15.9 and -15.10 --
"pentagon eigenvalues necessarily involve phi", and "breathing modes mu_1 = 3 - phi,
mu_2 = 2 + phi with frequency ratio sqrt(mu_2/mu_1) = phi exactly".

Receipt 316 found the golden path P_4 sits exactly phi^{-2} inside its Heilmann-Lieb
edge (2 - phi = phi^{-2} in ZZ[phi]).  This receipt asks whether the PENTAGON -- the
5-fold object the document leans on -- does the same, and what its matching polynomial
(the Lee-Yang/free-fermion object) actually is.

Predictions registered BEFORE the run; falsifiers named.

(A) PENTAGON SPECTRUM.  PREDICT: adjacency C_5 has spectrum {2, 1/phi (x2), -phi (x2)}
    exactly, so the SPECTRAL GAP of the pentagon is 2 - phi = phi^{-2}, the same exact
    golden quantity as the path's gap to its edge.  FALSIFIER: gap != phi^{-2} in ZZ[phi].

(B) PENTAGON MATCHING POLYNOMIAL.  C_5 is 2-regular so its Heilmann-Lieb edge is
    2 sqrt(2-1) = 2.  PREDICT: mu(C_5) = x^5 - 5x^3 + 5x, roots 0 and +-sqrt(2+phi),
    +-sqrt(3-phi), all strictly inside [-2, 2], and the ratio of the two positive roots
    is EXACTLY phi -- i.e. the document's "breathing ratio" is the ratio of the
    pentagon's MATCHING roots.  FALSIFIER: ratio != phi in the number field.

(C) GODSIL ON A CYCLE.  For any cycle, charpoly = mu - 2 (one cycle, factor (-2)^1).
    PREDICT: the receipt-317 deformation P_t = mu + t is a RIGID SHIFT, so the top root
    reaches the edge 2 exactly at t = -2 and not before.  FALSIFIER: an earlier crossing.

(D) THE GOLDEN GRAPH FAMILY vs THE EDGE.  P_4, C_5, Petersen, dodecahedron,
    icosahedron: adjacency spectrum, matching roots, edge 2 sqrt(D-1), and the gaps,
    with exact identification in ZZ[phi] or QQ(sqrt2) where one exists.

(E) DEFORMATION.  Run 317's real-rootedness test on the golden polyhedra.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "320_golden_graphs_heilmann_lieb_edge"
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

K = NumberField(x ** 2 - x - 1, 'phi')
phi = K.gen()
PHI = float((1 + np.sqrt(5.0)) / 2)

# ----------------------------------------------------------------- (A)
say("=" * 78)
say("(A) PENTAGON ADJACENCY SPECTRUM AND SPECTRAL GAP")
say("=" * 78)
C5 = graphs.CycleGraph(5)
ch5 = C5.characteristic_polynomial()
say("charpoly(C_5) = %s" % ch5)
say("factored      = %s" % ch5.factor())
ev = sorted([RR(r) for r, m in ch5.roots(RR, multiplicities=True) for _ in range(m)])[::-1]
say("eigenvalues   = %s" % [r.str(digits=15) for r in ev])
say("")
say("exact:  2cos(2pi/5) = phi - 1 = 1/phi ;  2cos(4pi/5) = -phi")
say("  1/phi = %s   numerically %s" % (phi ** (-1), RR(1 / PHI).str(digits=15)))
say("  -phi  = %s   numerically %s" % (-phi, RR(-PHI).str(digits=15)))
gap_exact = (K(2) - phi) == phi ** (-2)
say("")
say("SPECTRAL GAP of the pentagon = 2 - phi")
say("  2 - phi  = %s" % (K(2) - phi))
say("  phi^(-2) = %s" % (phi ** (-2)))
say("  EQUAL IN ZZ[phi] : %s   value %s"
    % (bool(gap_exact), RR(2 - PHI).str(digits=15)))
rowj("A_pentagon", charpoly=str(ch5), eigenvalues=[float(r) for r in ev],
     gap_exact_in_ZZphi=bool(gap_exact), gap=float(2 - PHI),
     hl_edge=2.0, perron_on_edge=bool(abs(float(ev[0]) - 2.0) < 1e-12))

# ----------------------------------------------------------------- (B)
say("")
say("=" * 78)
say("(B) PENTAGON MATCHING POLYNOMIAL -- the free-fermion / Lee-Yang object")
say("=" * 78)
mu5 = C5.matching_polynomial()
say("mu(C_5)       = %s" % mu5)
say("factored      = %s" % mu5.factor())
say("charpoly - mu = %s   (Godsil: one cycle, factor (-2)^1)" % (ch5 - mu5))
mr = sorted([RR(r) for r, m in mu5.roots(RR, multiplicities=True) for _ in range(m)])[::-1]
say("matching roots = %s" % [r.str(digits=15) for r in mr])
say("")
L = K['y']
y = L.gen()
r_big2 = K(2) + phi
r_sml2 = K(3) - phi
say("claimed: roots are 0, +-sqrt(2+phi), +-sqrt(3-phi)")
say("  2 + phi = %s   -> sqrt = %s" % (r_big2, RR(2 + PHI).sqrt().str(digits=15)))
say("  3 - phi = %s   -> sqrt = %s" % (r_sml2, RR(3 - PHI).sqrt().str(digits=15)))
say("  these are the document's breathing eigenvalues mu_2 = 2+phi, mu_1 = 3-phi")
ratio_exact = (r_big2 / r_sml2) == phi ** 2
say("")
say("RATIO of the two positive matching roots = sqrt((2+phi)/(3-phi))")
say("  (2+phi)/(3-phi) = %s" % (r_big2 / r_sml2))
say("  phi^2           = %s" % (phi ** 2))
say("  EQUAL IN ZZ[phi]: %s  -> the ratio of the roots is EXACTLY phi" % bool(ratio_exact))
say("  numerically      %s" % (RR(2 + PHI).sqrt() / RR(3 - PHI).sqrt()).str(digits=15))
say("")
say("Heilmann-Lieb edge for C_5 (D = 2): 2 sqrt(D-1) = 2")
say("  max |matching root| = %s   inside: %s   short of the edge by %s"
    % (max(abs(r) for r in mr).str(digits=15),
       bool(max(abs(r) for r in mr) < 2),
       (RR(2) - max(abs(r) for r in mr)).str(digits=15)))
rowj("B_matching", mu=str(mu5), godsil_diff=str(ch5 - mu5),
     roots=[float(r) for r in mr],
     ratio_exactly_phi=bool(ratio_exact),
     max_abs_root=float(max(abs(r) for r in mr)),
     hl_edge=2.0, inside=bool(max(abs(r) for r in mr) < 2),
     shortfall=float(2 - max(abs(r) for r in mr)))

# ----------------------------------------------------------------- (C)
say("")
say("=" * 78)
say("(C) GODSIL ON A CYCLE -- the deformation is a rigid shift")
say("=" * 78)
Rp = PolynomialRing(ZZ, 'x')
say("%-6s %-46s %12s" % ("n", "charpoly(C_n) - mu(C_n)", "top root at t=-2"))
for n in [3, 4, 5, 6, 7]:
    Cn = graphs.CycleGraph(n)
    d = Rp(Cn.characteristic_polynomial()) - Rp(Cn.matching_polynomial())
    top = max(RR(r) for r, _ in Cn.characteristic_polynomial().roots(RR))
    say("%-6d %-46s %12s" % (n, d, top.str(digits=12)))
    rowj("C_cycle", n=n, diff=str(d), is_constant_minus_two=bool(d == Rp(-2)),
         top_root=float(top))
say("")
say("so for a cycle P_t = mu + t exactly; the top root reaches the edge 2 only at")
say("t = -2, the endpoint -- the pentagon never leaves the Lee-Yang interval early.")
mu5p = Rp(mu5)
say("%-8s %14s %10s" % ("t", "max root", "<= 2 ?"))
for t in [0.0, -0.5, -1.0, -1.5, -1.9, -2.0]:
    c = [float(v) for v in mu5p.list()]
    c[0] += t
    rts = np.roots(c[::-1])
    mx = float(np.max(rts.real))
    say("%-8.2f %14.9f %10s" % (t, mx, mx <= 2.0 + 1e-12))
    rowj("C_shift", t=float(t), max_root=mx, inside=bool(mx <= 2.0 + 1e-12))

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) THE GOLDEN GRAPH FAMILY vs THE HEILMANN-LIEB EDGE")
say("=" * 78)
FAM = [("P_4 (golden path)", graphs.PathGraph(4)),
       ("C_5 (pentagon)", graphs.CycleGraph(5)),
       ("Petersen", graphs.PetersenGraph()),
       ("dodecahedron", graphs.DodecahedralGraph()),
       ("icosahedron", graphs.IcosahedralGraph())]
say("%-20s %3s %3s %9s %11s %11s %11s"
    % ("graph", "n", "D", "edge", "top eig", "2nd |eig|", "max mu rt"))
for nm, G in FAM:
    n = G.order()
    D = max(G.degree())
    edge = RR(2) * RR(D - 1).sqrt()
    e = sorted([RR(r) for r, m in G.characteristic_polynomial().roots(RR, multiplicities=True)
                for _ in range(m)])[::-1]
    second = max(abs(v) for v in e[1:])
    mrts = [RR(r) for r, m in G.matching_polynomial().roots(RR, multiplicities=True)
            for _ in range(m)]
    mmax = max(abs(r) for r in mrts)
    say("%-20s %3d %3d %9s %11s %11s %11s"
        % (nm, n, D, edge.str(digits=8), e[0].str(digits=8),
           second.str(digits=8), mmax.str(digits=8)))
    rowj("D_family", name=nm, n=n, degree=D, edge=float(edge), top_eig=float(e[0]),
         second_abs_eig=float(second), max_matching_root=float(mmax),
         matching_inside=bool(mmax <= float(edge) + 1e-12),
         gap_second_to_edge=float(edge) - float(second),
         perron_excess=float(e[0]) - float(edge))
say("")
say("%-20s %16s %16s" % ("graph", "edge - 2nd|eig|", "Perron - edge"))
for nm, G in FAM:
    D = max(G.degree())
    edge = RR(2) * RR(D - 1).sqrt()
    e = sorted([RR(r) for r, m in G.characteristic_polynomial().roots(RR, multiplicities=True)
                for _ in range(m)])[::-1]
    second = max(abs(v) for v in e[1:])
    say("%-20s %16s %16s" % (nm, (edge - second).str(digits=12),
                             (e[0] - edge).str(digits=12)))
say("")
say("exact identifications:")
say("  P_4 :  edge - top    = 2 - phi     = phi^(-2)   = %s" % RR(2 - PHI).str(digits=15))
say("  C_5 :  edge - 2nd    = 2 - phi     = phi^(-2)   = %s" % RR(2 - PHI).str(digits=15))
say("  3-regular (Petersen, dodecahedron, and B_2(p) of receipt 316):")
say("         Perron - edge = 3 - 2sqrt2  = (sqrt2-1)^2 = %s"
    % RR(3 - 2 * RR(2).sqrt()).str(digits=15))

# ----------------------------------------------------------------- (E)
say("")
say("=" * 78)
say("(E) RECEIPT-317 DEFORMATION ON THE GOLDEN POLYHEDRA")
say("=" * 78)

def all_cycles(G):
    adj = {v: sorted(G.neighbors(v)) for v in G.vertices(sort=True)}
    res = []
    for s in sorted(adj):
        stack = [([s], {s})]
        while stack:
            path, vis = stack.pop()
            for u in adj[path[-1]]:
                if u < s:
                    continue
                if u == s:
                    if len(path) >= 3 and path[1] < path[-1]:
                        res.append(tuple(path))
                elif u not in vis:
                    stack.append((path + [u], vis | {u}))
    return res

def disjoint_sets(cycles, cap=200000):
    vs = [frozenset(c) for c in cycles]
    out = [[]]
    def rec(start, used, cur):
        if len(out) > cap:
            return
        for i in range(start, len(vs)):
            if not (vs[i] & used):
                cur.append(i)
                out.append(list(cur))
                rec(i + 1, used | vs[i], cur)
                cur.pop()
    rec(0, frozenset(), [])
    return out

say("%-20s %3s %6s %8s %9s %10s %12s"
    % ("graph", "n", "rank", "cycles", "disj sets", "cplx/201", "real all t"))
for nm, G in FAM:
    n = G.order()
    rank = G.size() - G.order() + G.connected_components_number()
    cy = all_cycles(G)
    if len(cy) > 20000:
        say("%-20s %3d %6d %8d  skipped" % (nm, n, rank, len(cy)))
        continue
    ds = disjoint_sets(cy)
    cache = {}
    terms = []
    for S in ds:
        v = frozenset().union(*[frozenset(cy[i]) for i in S]) if S else frozenset()
        if v not in cache:
            rest = [w for w in G.vertices(sort=True) if w not in v]
            cache[v] = Rp(G.subgraph(rest).matching_polynomial()) if rest else Rp(1)
        terms.append((len(S), cache[v]))
    P = sum(Rp((-2) ** k) * m for k, m in terms)
    ok = bool(P == Rp(G.characteristic_polynomial()))
    nbad = 0
    for t in np.linspace(-2.0, 0.0, 201):
        c = [0.0] * (n + 1)
        for k, m in terms:
            tk = float(t) ** k
            for d, co in enumerate(m.list()):
                c[d] += tk * float(co)
        rts = np.roots(np.array(c[::-1]))
        if float(np.max(np.abs(rts.imag) / np.maximum(np.abs(rts), 1e-300))) > 1e-9:
            nbad += 1
    say("%-20s %3d %6d %8d %9d %10d %12s"
        % (nm, n, rank, len(cy), len(ds), nbad, str(nbad == 0)))
    rowj("E_deform", name=nm, n=n, cycle_rank=int(rank), n_cycles=len(cy),
         n_disjoint=len(ds), godsil_exact=ok, n_complex=nbad,
         real_rooted_throughout=bool(nbad == 0))

say("")
say("done")
JSONL.close()
LOG.close()
