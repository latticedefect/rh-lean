"""
316_heilmann_lieb_matching_ramanujan_gap.sage -- 2026-09-11

Receipt 315 established that B_2(p) is a FERROMAGNET (detailed balance 2.6e-16, the
symmetrised S entrywise >= 0) so the Lee-Yang / Lieb-Sokal family applies to it, and
that the Ising Lee-Yang polynomial of the supersingular graph is exactly palindromic
with roots on |z| = 1.  It also registered the negative: those Lee-Yang angles are NOT
the Satake angles (best L2 0.149-0.156 rad at any coupling).

This receipt takes the OTHER member of the same family -- Heilmann-Lieb 1972, the
monomer-dimer theorem -- because its conclusion is the RAMANUJAN INTERVAL itself:

    HEILMANN-LIEB.  For any graph with maximum degree D, every root of the matching
    polynomial mu_G(x) is real and lies in [-2 sqrt(D-1), +2 sqrt(D-1)].

For a (q+1)-regular graph that interval is exactly [-2 sqrt q, +2 sqrt q], i.e. the
Ramanujan bound -- proved with NO Deligne, NO Weil, only ferromagnetic positivity.
Since the adjacency polynomial differs from the matching polynomial only by the CYCLE
terms (Godsil), this localises precisely where the framework's spine leaves the bound.

Predictions registered BEFORE the run; falsifiers named.

(A) GOLDEN PATH.  P_4 is a tree, so mu = charpoly = x^4 - 3x^2 + 1, roots +-phi, +-1/phi.
    Max degree 2 => Heilmann-Lieb interval [-2, 2].
    PREDICT: phi is strictly inside, with gap EXACTLY 2 - phi = phi^{-2}  (F = 2).
    FALSIFIER: 2 - phi != phi^{-2} in ZZ[phi].

(B) SUPERSINGULAR GRAPH.  PREDICT: every matching root of the level-p graph is real and
    inside [-2 sqrt 2, 2 sqrt 2] = [-2.8284, 2.8284], at all four levels, while the
    ADJACENCY spectrum has exactly one root outside it -- the Eisenstein/photon lambda = 3.
    FALSIFIER: a matching root outside the interval, or a second adjacency root outside.

(C) THE GAP LAW.  Record 2 sqrt 2 - max_root(mu) and 3 - 2 sqrt 2 (the photon's excess),
    and log_phi of each; test proximity to integers and to Fibonacci numbers.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "316_heilmann_lieb_matching_ramanujan_gap"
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
PHI = float((1 + sqrt(5.0)) / 2)
FIB = set([1, 2, 3, 5, 8, 13, 21, 34, 55])

# ----------------------------------------------------------------- (A)
say("=" * 78)
say("(A) THE GOLDEN PATH P_4 AND THE HEILMANN-LIEB EDGE")
say("=" * 78)

P4 = graphs.PathGraph(4)
mu4 = P4.matching_polynomial()
ch4 = P4.characteristic_polynomial()
say("mu(P_4)       = %s" % mu4)
say("charpoly(P_4) = %s" % ch4)
say("tree => mu == charpoly : %s" % bool(mu4 == ch4))
Dmax4 = max(P4.degree())
hl4 = 2 * sqrt(RR(Dmax4 - 1))
rts4 = sorted([RR(r) for r, _ in mu4.roots(RR)])
say("max degree = %d   Heilmann-Lieb interval = [-%s, %s]"
    % (Dmax4, hl4.str(digits=15), hl4.str(digits=15)))
say("matching roots = %s" % [r.str(digits=15) for r in rts4])

exact_gap = (K(2) - phi) == phi ** (-2)
say("")
say("EXACT in ZZ[phi]:  2 - phi == phi^(-2)  :  %s" % bool(exact_gap))
say("   2 - phi   = %s" % (K(2) - phi))
say("   phi^(-2)  = %s" % (phi ** (-2)))
say("numerically     :  %s  vs  %s"
    % (RR(2 - PHI).str(digits=15), RR(PHI ** (-2)).str(digits=15)))
rowj("A_golden_path", mu=str(mu4), charpoly=str(ch4), tree_identity=bool(mu4 == ch4),
     max_degree=int(Dmax4), hl_edge=float(hl4),
     matching_roots=[float(r) for r in rts4],
     gap_2_minus_phi=float(2 - PHI), phi_minus_2_power=float(PHI ** (-2)),
     exact_in_ZZphi=bool(exact_gap), fibonacci_exponent=2)

# ----------------------------------------------------------------- (B)(C)
say("")
say("=" * 78)
say("(B)(C) SUPERSINGULAR GRAPHS: matching roots vs adjacency spectrum")
say("=" * 78)

LEVELS = [167, 197, 263, 349]
HL = 2 * sqrt(RR(2))
say("Ramanujan / Heilmann-Lieb edge for q = 2 :  2*sqrt(2) = %s" % HL.str(digits=15))
say("")

for p in LEVELS:
    Bm = BrandtModule(p)
    B = Bm.hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    Bn = np.array(B, dtype=float)

    G = Graph()
    G.add_vertices(range(H))
    loops = 0
    multi = 0
    for i in range(H):
        for j in range(H):
            if i == j:
                if B[i, j] != 0:
                    loops += int(B[i, j])
            elif i < j and (B[i, j] != 0 or B[j, i] != 0):
                m = max(int(B[i, j]), int(B[j, i]))
                if m > 1:
                    multi += 1
                G.add_edge(i, j)

    degs = sorted(set(G.degree()))
    Dmax = max(G.degree())
    mu = G.matching_polynomial()
    mrts = sorted([RR(r) for r, _ in mu.roots(RR, multiplicities=True)])
    nreal = sum(m for _, m in mu.roots(RR, multiplicities=True))
    allreal = (nreal == mu.degree())
    mmax = max([abs(r) for r in mrts])
    hl_p = 2 * sqrt(RR(Dmax - 1))
    inside = bool(mmax <= hl_p + RR(1e-12))

    # B is NOT symmetric; the correct symmetrisation is the reversible one of receipt
    # 315,  S = D^{1/2} B D^{-1/2},  D = diag(w),  w B = 3 w.  S is ISOSPECTRAL to B.
    evv = np.linalg.eig(Bn.T)
    kk = int(np.argmax(evv[0].real))
    wvec = np.abs(evv[1][:, kk].real)
    wvec = wvec / wvec.sum()
    d2 = np.sqrt(wvec)
    S = (d2[:, None] * Bn) / d2[None, :]
    S = (S + S.T) / 2.0
    lam = np.sort(np.linalg.eigvalsh(S))[::-1]
    lam_out = [float(l) for l in lam if abs(l) > float(HL) + 1e-12]

    say("-" * 78)
    say("p = %d   H = %d   simple-graph degrees %s   loops(diag total) %d   "
        "multi-edges %d" % (p, H, degs, loops, multi))
    say("  matching polynomial: degree %d, all roots real: %s, max |root| = %s"
        % (mu.degree(), allreal, mmax.str(digits=15)))
    say("  Heilmann-Lieb edge 2*sqrt(D-1) with D = %d : %s   INSIDE: %s"
        % (Dmax, hl_p.str(digits=15), inside))
    say("  adjacency (symmetrised) eigenvalues outside [-2sqrt2, 2sqrt2] : %s"
        % [round(l, 12) for l in lam_out])
    say("  top adjacency eigenvalues: %s" % [round(float(l), 12) for l in lam[:4]])
    gap = float(HL) - float(mmax)
    excess = float(lam[0]) - float(HL)
    lg_gap = float(np.log(gap) / np.log(PHI)) if gap > 0 else float('nan')
    lg_exc = float(np.log(excess) / np.log(PHI)) if excess > 0 else float('nan')
    say("  GAP  2sqrt2 - max|matching root| = %.15f   log_phi = %.6f  (to int %.4f)"
        % (gap, lg_gap, abs(lg_gap - round(lg_gap))))
    say("  EXCESS  lambda_Eis - 2sqrt2      = %.15f   log_phi = %.6f  (to int %.4f)"
        % (excess, lg_exc, abs(lg_exc - round(lg_exc))))
    rowj("BC_level", p=p, H=H, lam_max=float(lam[0]), degrees=[int(d) for d in degs], loops=loops,
         multi_edges=multi, mu_degree=int(mu.degree()), all_roots_real=bool(allreal),
         max_abs_matching_root=float(mmax), hl_edge=float(hl_p), inside_hl=inside,
         n_adjacency_outside=len(lam_out), adjacency_outside=lam_out,
         top_eigs=[float(l) for l in lam[:4]], gap=gap, excess=excess,
         log_phi_gap=lg_gap, log_phi_excess=lg_exc,
         gap_near_integer=bool(abs(lg_gap - round(lg_gap)) < 0.05),
         excess_near_integer=bool(abs(lg_exc - round(lg_exc)) < 0.05),
         gap_near_fibonacci=bool(round(lg_gap) in FIB or -round(lg_gap) in FIB))

say("")
say("done")

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) THE PHOTON'S EXCESS OVER THE RAMANUJAN EDGE, EXACTLY")
say("=" * 78)
K2 = QuadraticField(2, 'r2')
r2 = K2.gen()
lhs = K2(3) - 2 * r2
rhs = (r2 - 1) ** 2
say("Eisenstein eigenvalue is exactly 3 (constant row sums), edge is 2*sqrt(2).")
say("  3 - 2*sqrt(2)      = %s" % lhs)
say("  (sqrt(2) - 1)^2    = %s" % rhs)
say("  equal in QQ(sqrt2) : %s" % bool(lhs == rhs))
say("  numerically        : %s" % RR(3 - 2 * sqrt(RR(2))).str(digits=15))
say("  silver ratio delta = 1 + sqrt(2) = %s,  delta^(-2) = %s"
    % (RR(1 + sqrt(RR(2))).str(digits=15), RR((1 + sqrt(RR(2))) ** (-2)).str(digits=15)))
say("  so the photon sits OUTSIDE the Heilmann-Lieb interval by exactly delta_silver^(-2),")
say("  the same number at every level -- it is a property of q = 2, not of p.")
rowj("D_photon_excess", excess_exact=str(lhs), silver_sq_inv=str(rhs),
     equal=bool(lhs == rhs), excess_num=float(3 - 2 * np.sqrt(2.0)),
     silver=float(1 + np.sqrt(2.0)), level_independent=True)

# Godsil: charpoly - matching polynomial is carried entirely by the CYCLES.
say("")
say("=" * 78)
say("(E) GODSIL DIFFERENCE: charpoly(A) - mu(G), the cycle content")
say("=" * 78)
for p in LEVELS:
    Bm = BrandtModule(p)
    B = Bm.hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    G = Graph()
    G.add_vertices(range(H))
    for i in range(H):
        for j in range(i + 1, H):
            if B[i, j] != 0 or B[j, i] != 0:
                G.add_edge(i, j)
    mu = G.matching_polynomial()
    ch = G.characteristic_polynomial()
    diff = ch - mu
    say("p = %4d  H = %2d  girth %s  #cycles(basis) %d  deg(charpoly - mu) = %s"
        % (p, H, G.girth(), G.size() - G.order() + G.connected_components_number(),
           diff.degree() if diff != 0 else None))
    say("          charpoly - mu = %s" % diff)
    rowj("E_godsil", p=p, H=H, girth=int(G.girth()), cycle_rank=int(
        G.size() - G.order() + G.connected_components_number()),
        diff=str(diff), diff_degree=int(diff.degree()) if diff != 0 else None,
        is_forest=bool(diff == 0))

say("")
say("done D-E")

JSONL.close()
LOG.close()
