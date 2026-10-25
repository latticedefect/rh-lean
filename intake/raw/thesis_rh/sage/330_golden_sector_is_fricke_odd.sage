"""
330_golden_sector_is_fricke_odd.sage -- 2026-09-11

Receipt 329(E): at the levels where B_2 has eigenvalue -phi^2 (67, 73, 103, 193) the
composite Theta = W_p B_2 has eigenvalue +phi^2; at 23 and 67 where B_2 has -phi,
Theta shows 1/phi and -phi.  So the Fricke involution W_p appears to act as -1 on the
golden eigenvectors: THE GOLDEN SECTOR IS THE FRICKE-ODD SECTOR.

At 167 the framework already says "odd space = golden sector" with the split 13/2, and
receipt 328 found the golden factor x^2 + x - 1 there, of degree 2.  Test the
identification EXACTLY across the whole tower.

Predictions registered BEFORE the run; falsifiers named.

(A) PREDICT: at every level p < 400 where charpoly(B_2) has a golden factor
    (x^2 + x - 1 or x^2 + 3x + 1), the Fricke involution W_p acts as -1 on that
    factor's eigenspace -- i.e. the golden eigenvectors are Fricke-ODD.
    FALSIFIER: a golden eigenvector with W_p = +1.

(B) PREDICT: at 167, the Fricke-odd subspace (dimension H- = 2) is EXACTLY the
    x^2 + x - 1 eigenspace: charpoly(B_2 restricted to the odd space) = x^2 + x - 1.

(C) CONVERSE.  Is every Fricke-odd eigenvalue golden?  Record charpoly(B_2 | odd) at
    every level and test whether it is a product of golden factors.  Registered as a
    QUESTION: at levels with large odd dimension this is expected to FAIL, which would
    locate exactly where "odd = golden" holds and where it does not.

(D) THE SIGN.  PREDICT: W_p B_2 has eigenvalue +phi^2 exactly where B_2 has -phi^2 --
    the p-involution flips the sign of the golden eigenvalue.  Exact, via charpoly.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "330_golden_sector_is_fricke_odd"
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

R = PolynomialRing(QQ, 'x')
x = R.gen()
G1 = x ** 2 + x - 1
G2 = x ** 2 + 3 * x + 1
G1p = x ** 2 - x - 1
G2p = x ** 2 - 3 * x + 1
GOLDEN = [G1, G2, G1p, G2p]

say("=" * 78)
say("(A)(C) FRICKE ACTION ON THE GOLDEN EIGENSPACES, AND charpoly(B_2 | odd)")
say("=" * 78)
say("%-6s %5s %4s %4s %-24s %-10s %-40s"
    % ("p", "(5/p)", "H", "H-", "golden factors", "W on them", "charpoly(B_2 | Fricke-odd)"))

all_odd = True
odd_is_golden_levels = []
for p in prime_range(11, 400):
    try:
        Bm = BrandtModule(p)
        B2 = Bm.hecke_matrix(2).change_ring(QQ)
        Wp = Bm.hecke_matrix(p).change_ring(QQ)
    except Exception:
        continue
    H = B2.nrows()
    ch = R(B2.charpoly())
    gold = [g for g in GOLDEN if ch % g == 0]
    # Fricke-odd subspace
    I = identity_matrix(QQ, H)
    odd = (Wp + I).right_kernel()          # W v = -v
    Hm = odd.dimension()
    if Hm > 0:
        Vm = odd.basis_matrix()            # rows span odd space
        # restrict B2 to odd space:  B2 Vm^T = Vm^T M  =>  M = (Vm Vm^T)^{-1} Vm B2 Vm^T
        Gm = Vm * Vm.transpose()
        Mo = Gm.inverse() * Vm * B2 * Vm.transpose()
        cho = R(Mo.charpoly())
    else:
        cho = R(1)
    # W on each golden eigenspace
    wsigns = []
    for g in gold:
        Eg = (g(B2)).right_kernel()        # eigenspace of the golden factor
        Vg = Eg.basis_matrix()
        WV = Vg * Wp.transpose()           # rows: W applied to basis vectors (W symmetric? use transpose-safe)
        # test W v = -v and W v = +v on the whole space
        minus = bool((Vg * Wp + Vg).is_zero()) if False else bool(((Wp * Vg.transpose()) + Vg.transpose()).is_zero())
        plus = bool(((Wp * Vg.transpose()) - Vg.transpose()).is_zero())
        wsigns.append("-1" if minus else ("+1" if plus else "mixed"))
        if not minus:
            all_odd = False
    # is the odd charpoly a product of golden factors only?
    rem = cho
    for g in GOLDEN:
        while rem.degree() >= 2 and rem % g == 0:
            rem = rem // g
    odd_golden = bool(rem.degree() <= 0)
    if Hm > 0 and odd_golden:
        odd_is_golden_levels.append(p)
    leg = int(legendre_symbol(5, p))
    if gold or (Hm > 0 and p in [167, 197, 263, 349, 383]):
        say("%-6d %5d %4d %4d %-24s %-10s %-40s"
            % (p, leg, H, Hm, [str(g) for g in gold], wsigns,
               str(cho.factor()) if Hm > 0 else "-"))
    rowj("A_level", p=p, legendre=leg, golden_prime=bool(leg == -1), H=H, H_minus=Hm,
         golden_factors=[str(g) for g in gold], W_on_golden=wsigns,
         odd_charpoly=str(cho), odd_charpoly_factors=str(cho.factor()) if Hm > 0 else "",
         odd_is_all_golden=odd_golden)

say("")
say("(A) every golden eigenvector is Fricke-odd (W = -1), across the tower: %s" % all_odd)
say("(C) levels where the WHOLE Fricke-odd space is golden: %s" % odd_is_golden_levels)
rowj("AC_summary", all_golden_are_odd=bool(all_odd), odd_all_golden_levels=odd_is_golden_levels)

say("")
say("=" * 78)
say("(B) LEVEL 167")
say("=" * 78)
Bm = BrandtModule(167)
B2 = Bm.hecke_matrix(2).change_ring(QQ)
Wp = Bm.hecke_matrix(167).change_ring(QQ)
H = B2.nrows()
I = identity_matrix(QQ, H)
odd = (Wp + I).right_kernel()
even = (Wp - I).right_kernel()
Vm = odd.basis_matrix()
Mo = (Vm * Vm.transpose()).inverse() * Vm * B2 * Vm.transpose()
say("H = %d   dim even = %d   dim odd = %d   (framework: 13 / 2)" % (H, even.dimension(), odd.dimension()))
say("charpoly(B_2 | odd)  = %s" % R(Mo.charpoly()))
say("equals x^2 + x - 1   : %s" % bool(R(Mo.charpoly()) == G1))
say("charpoly(B_2 | even) factors: %s" % str(R(((even.basis_matrix() * even.basis_matrix().transpose()).inverse()
    * even.basis_matrix() * B2 * even.basis_matrix().transpose()).charpoly()).factor()))
rowj("B_167", H=H, dim_even=even.dimension(), dim_odd=odd.dimension(),
     odd_charpoly=str(R(Mo.charpoly())), odd_is_golden=bool(R(Mo.charpoly()) == G1),
     split_13_2=bool((even.dimension(), odd.dimension()) == (13, 2)))

say("")
say("=" * 78)
say("(D) THE SIGN FLIP:  eigenvalues of W_p B_2 vs B_2 on the golden factors")
say("=" * 78)
say("%-6s %-26s %-26s" % ("p", "golden in B_2", "golden in W_p B_2"))
for p in [23, 67, 73, 103, 107, 167, 191, 193, 199, 251, 383]:
    Bm = BrandtModule(p)
    B2 = Bm.hecke_matrix(2).change_ring(QQ)
    Wp = Bm.hecke_matrix(p).change_ring(QQ)
    chB = R(B2.charpoly())
    chT = R((Wp * B2).charpoly())
    gB = [str(g) for g in GOLDEN if chB % g == 0]
    gT = [str(g) for g in GOLDEN if chT % g == 0]
    say("%-6d %-26s %-26s" % (p, gB, gT))
    rowj("D_sign", p=p, golden_in_B2=gB, golden_in_WB2=gT,
         flipped=bool(sorted(gB) != sorted(gT)))

say("")
say("done")
JSONL.close()
LOG.close()
