#!/usr/bin/env sage
# =============================================================================
# 091 (the board's #2; stab B's header sealed BEFORE this run): THE DC
# APPROACH LAW — the signed comma aggregate's law in H and |S|, against
# the three registered branches; THE ANTI-RH BRANCH LIVES HERE WITH A
# NUMBER.
#
# THE REGISTERED BRANCHES (stab B, sealed):
#   LATTICE (the physics' call): |S(H)| = |SUM lambda(q)| grows at most
#     POLY-LOG in H (cut-and-project + Baker; 084's hyperuniformity =
#     the fingerprint; 084's DC at H=60: signed sum ~ 4 vs sqrt(N) = 33
#     — already 8x below random).
#   RANDOM: |S(H)| ~ sqrt(N(H)) ~ H^{(|S|-1)/2}.
#   PERSISTENCE (anti-RH, the number): |S(H)|/N(H) -> floor > 0.
#
# PARTS:
#  P (the census, DERIVED then checked): the omega-strata populations =
#    lattice slab volumes. For support T (|T| = t, primes l_p = log p):
#    N_T(H, U) ~ (the t-dim cross-polytope slab volume)
#      vol{x : SUM |x_p| l_p <= H, |SUM x_p l_p| <= U} = U * V_{t-1}(H)
#    at leading order in U (the hyperplane section x volume): the
#    (t-1)-volume of the section {SUM|x_p|l_p <= H} cap {SUM x_p l_p = 0}
#    times 2U/||l||-normalizations — computed below EXACTLY by the
#    simplex decomposition per orthant, vs the measured populations.
#    [This derives 084's -0.8533 as geometry: the census DC =
#    SUM_T (-1)^t N_T / SUM_T N_T.]
#  L (THE LAW, |S| = 3): S(H) = SUM lambda(q) (Liouville, the price
#    tag's sign per 040) over commas 0 < log q <= U at heights H in
#    {30, 40, 50, 60, 80, 100}; reported as |S(H)| vs the three
#    branches; also per-stratum.
#  L5 (the |S| jump): S = {2,3,5,7,11} via MEET-IN-THE-MIDDLE (RAM
#    rule: NO naive 5-grid; side A = {2,3}-lattice sorted, side B =
#    {5,7,11}-lattice; searchsorted windows; chunked accumulation of
#    count + Liouville sum only), H in {25, 32, 40}.
#  W (091b-lite, the telescope's face): the E-PRODUCT WEIGHTED DC at a
#    Lambda-ladder: per comma w_Lam(q) = PROD_p [truncated det-class
#    ladder sum at rungs w <= log(Lam)/log p] — the telescope predicts
#    the weighted DC COLLAPSES with Lambda (058A's face; its failure
#    would contradict the measured 034d/e collapse).
# KILL: the persistence branch confirmed (a floor in |S(H)|/N beyond
# the census) = anti-RH with a number. HONESTY (032): lattice/random
# outcomes are consistency at verified populations, never proof.
# =============================================================================
import numpy as np
import json, os, functools
from itertools import combinations
print = functools.partial(print, flush=True)

OUT = os.path.join(os.path.dirname(__file__), "_out")
U0 = 0.5

print("="*74)
print("091: THE DC APPROACH LAW — census, the H/|S| ladders, the branches")
print("="*74)

L2, L3, L5, L7, L11 = (float(np.log(p)) for p in (2, 3, 5, 7, 11))

def units_3(H):
    """S = {2,3,5} lattice points, 0 < L(q) <= U0, height <= H."""
    A = np.arange(-int(H/L2), int(H/L2)+1)
    B = np.arange(-int(H/L3), int(H/L3)+1)
    C = np.arange(-int(H/L5), int(H/L5)+1)
    AA, BB, CC = np.meshgrid(A, B, C, indexing='ij')
    HT = np.abs(AA)*L2 + np.abs(BB)*L3 + np.abs(CC)*L5
    LQ = AA*L2 + BB*L3 + CC*L5
    keep = (HT <= H) & (LQ > 1e-15) & (LQ <= U0)
    a, b, c = AA[keep], BB[keep], CC[keep]
    Om = np.abs(a) + np.abs(b) + np.abs(c)          # Liouville Omega
    om = (a != 0).astype(int) + (b != 0).astype(int) + (c != 0).astype(int)
    return a, b, c, Om, om

# ---------------- P: the census, derived then checked --------------------------
print("\n[P] the census from slab geometry (per stratum, |S| = 3, H = 60):")
# exact lattice counts per stratum at H = 60
a, b, c, Om, om = units_3(60.0)
meas = {t: int(np.sum(om == t)) for t in (1, 2, 3)}
# derived: per support T of size t, the slab count ~ 2U0 x (the
# (t-1)-dim volume of {sum|x|l <= H} cap {sum x l = 0}) / (cell)
# computed by Monte-Carlo-free simplex algebra for t = 2, 3:
# t = 2 (T = {p, q}): the section is the segment x_p l_p = -x_q l_q,
#   |x_p| l_p + |x_q| l_q <= H -> param s: x_p l_p = s, x_q l_q = -s,
#   2|s| <= H -> length in s: H; density of lattice-slab per unit
#   (s, transverse u = sum x l): Jacobian 1/(l_p l_q): count ~
#   U0 * H / (l_p l_q).
# t = 3: section {sum x_i l_i = 0} of the cross-polytope sum|x_i|l_i
#   <= H: 2-dim area = (3/4) H^2 / (l1 l2 l3) x kappa with kappa from
#   the hexagonal section: for the standard cross-polytope section
#   through 0 perpendicular-projected, the area of {sum|y_i| <= H,
#   sum y_i = 0} (after y_i = x_i l_i, cell = 1/(l1 l2 l3)) is the
#   regular hexagon area = (3/4) H^2 (the central section of the
#   l1-ball by the diagonal hyperplane) -> count ~ U0 * (3/4) H^2
#   / (l1 l2 l3).  [exact leading order; corrections O(H)]
pred2 = {}
tot2 = 0.0
for (lp, lq) in ((L2, L3), (L2, L5), (L3, L5)):
    tot2 += U0*60.0/(lp*lq)
pred3 = U0*0.75*60.0**2/(L2*L3*L5)
print("   measured strata (om = 1, 2, 3): %s" % meas)
print("   derived  strata: om=2: %.0f   om=3: %.0f   (om=1: O(1) —"
      " the two-prime... one-prime commas need log p <= U0: none)"
      % (tot2, pred3))
print("   ratios measured/derived: om=2: %.3f   om=3: %.3f"
      % (meas[2]/tot2, meas[3]/pred3))
print("   => the census DC (-1)^om = (N2 - N3)/(N2 + N3): derived %.4f"
      "  vs 084's measured -0.8533"
      % ((tot2 - pred3)/(tot2 + pred3)))

# ---------------- L: the Liouville law at |S| = 3 ------------------------------
print("\n[L] |S(H)| = |SUM lambda(q)| at |S| = 3, U = 0.5 (the branches:"
      " polylog vs sqrt(N) vs floor):")
print("    H    N(H)    S(H)     |S|/sqrtN   |S|/N      per-stratum S2, S3")
ROWS = []
for H in (30.0, 40.0, 50.0, 60.0, 80.0, 100.0):
    a, b, c, Om, om = units_3(H)
    lam = (-1.0)**Om
    N = len(Om); S = float(np.sum(lam))
    S2 = float(np.sum(lam[om == 2])); S3 = float(np.sum(lam[om == 3]))
    ROWS.append((H, N, S))
    print("  %5.0f  %6d  %+7.1f   %8.3f   %+8.5f     %+6.1f  %+6.1f"
          % (H, N, S, abs(S)/np.sqrt(N), S/N, S2, S3))
Hs = np.array([r[0] for r in ROWS]); Ns = np.array([r[1] for r in ROWS])
Ss = np.array([abs(r[2]) for r in ROWS])
# branch fits: |S| ~ A log^a H  vs  |S| ~ B sqrt(N)
fa, _, _, _ = np.linalg.lstsq(
    np.vstack([np.log(np.log(Hs)), np.ones_like(Hs)]).T,
    np.log(np.maximum(Ss, 0.5)), rcond=None)
print("   lattice fit: |S| ~ log^%.2f H ; random ratio |S|/sqrtN ="
      " %.3f -> %.3f over the ladder" % (fa[0], Ss[0]/np.sqrt(Ns[0]),
                                         Ss[-1]/np.sqrt(Ns[-1])))

# ---------------- L5: the |S| = 5 jump (MITM, RAM-safe) -------------------------
print("\n[L5] |S| = 5 via meet-in-the-middle (count + Liouville only):")
def side(primes_logs, H):
    """lattice of one side: values sum x l, heights, Omega; sorted."""
    grids = [np.arange(-int(H/l), int(H/l)+1) for l in primes_logs]
    mesh = np.meshgrid(*grids, indexing='ij')
    HT = sum(np.abs(m)*l for m, l in zip(mesh, primes_logs))
    keep = HT <= H
    val = sum(m[keep]*l for m, l in zip(mesh, primes_logs))
    Om = sum(np.abs(m[keep]) for m in mesh)
    ix = np.argsort(val)
    return val[ix], Om[ix], HT[keep][ix]
for H in (25.0, 32.0, 40.0):
    vA, OmA, htA = side((L2, L3), H)
    vB, OmB, htB = side((L5, L7, L11), H)
    sgnB = (-1.0)**OmB
    N = 0; S = 0.0
    CH = 4000
    for i0 in range(0, len(vA), CH):
        va = vA[i0:i0+CH]; oa = OmA[i0:i0+CH]; ha = htA[i0:i0+CH]
        lo = np.searchsorted(vB, 1e-15 - va)
        hi = np.searchsorted(vB, U0 - va, side='right')
        for k in range(len(va)):
            if hi[k] <= lo[k]: continue
            hb = htB[lo[k]:hi[k]]
            ok = hb + ha[k] <= H
            n = int(np.sum(ok))
            if n == 0: continue
            N += n
            S += ((-1.0)**oa[k])*float(np.sum(sgnB[lo[k]:hi[k]][ok]))
    print("   H=%4.0f : N = %8d   S = %+9.1f   |S|/sqrtN = %7.3f"
          "   S/N = %+9.6f" % (H, N, S, abs(S)/max(np.sqrt(N), 1),
                               S/max(N, 1)))

# ---------------- W: the E-product weighted DC, Lambda-laddered ----------------
print("\n[W] the telescope's face: E-product weighted DC at |S| = 3,"
      " H = 60, Lambda in {32, 64, 128, inf}:")
a, b, c, Om, om = units_3(60.0)
def trunc_ladder(e, p, lp, Lam):
    """det-class ladder sum for exponent e != 0 at place p, rungs
    w <= W(Lam) = log(Lam)/log p; full telescope -> 0; the truncated
    value = MINUS the tail. e = 0 -> place not in support (weight 1)."""
    if e == 0: return 1.0
    om_ = min(int(e), 0)
    W = int(np.floor(np.log(Lam)/lp)) if np.isfinite(Lam) else None
    # ladder: rung (-om-1) weight -p^om ; rungs w >= -om: (1-1/p) p^-w
    if W is None:
        return 0.0                      # the exact telescope
    s = 0.0
    if -om_-1 <= W: s += -(float(p)**om_)
    wlo = -om_
    if W >= wlo:
        # geometric partial sum (1-1/p) sum_{w=wlo}^{W} p^-w
        q = 1.0/float(p)
        s += (1.0-q)*(q**wlo)*(1.0-q**(W-wlo+1))/(1.0-q)
    return s
for Lam in (32.0, 64.0, 128.0, float('inf')):
    w = np.ones(len(a))
    for (ee, p, lp) in ((a, 2, L2), (b, 3, L3), (c, 5, L5)):
        wp = np.array([trunc_ladder(int(e), p, lp, Lam) for e in ee])
        w = w*wp
    tot = float(np.sum(w)); totabs = float(np.sum(np.abs(w)))
    print("   Lam=%6s : weighted DC = %+10.3e   (sum|w| = %.3e)"
          % (("inf" if not np.isfinite(Lam) else "%.0f" % Lam), tot, totabs))
print("   [registered: the telescope predicts collapse with Lambda;"
      " exact zero at Lam = inf per orbit]")

print("""
[VERDICT — read against stab B's sealed branches] The lattice branch
predicts |S(H)| polylog-flat; the random branch sqrt(N)-growth; the
persistence branch a floor in S/N. The tables above are the law. (032
standing: lattice/random = consistency at these populations; only the
floor branch would be a discovery — the anti-RH number.)""")

json.dump(dict(L3=[[float(x) for x in r] for r in ROWS]),
          open(os.path.join(OUT, "091_dc_approach.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/091_dc_approach.json]")
