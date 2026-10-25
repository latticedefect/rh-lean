"""
328_golden_hecke_eigenvalues.sage -- 2026-09-11

Receipt 327(B) showed, numerically, that at some golden primes the largest cuspidal
Hecke eigenvalue of B_2(p) is exactly phi (p = 23) or phi^2 (p = 67, 73, 193).
Test that EXACTLY, over the whole tower, golden and split alike.

  phi  is the root of  x^2 - x - 1
  phi^2 is the root of x^2 - 3x + 1   -- which is EXACTLY receipt 321's window polynomial
                                          q^2 - 3q + 1, whose roots are phi^{+-2}.

So the same quadratic that bounded the admissible q in 321 is the minimal polynomial of
the golden Hecke eigenvalue here.  Whether that is structure or coincidence is what this
receipt measures.

Predictions registered BEFORE the run; falsifiers named.

(A) EXACT DIVISIBILITY.  For every prime p < 400 compute charpoly(B_2(p)) over ZZ and
    test whether x^2 - x - 1 divides it (eigenvalue phi) and whether x^2 - 3x + 1 divides
    it (eigenvalue phi^2).  PREDICT: exact hits at p = 23 (phi) and 67, 73, 193 (phi^2),
    matching 327's numerics.  FALSIFIER: a numerical hit that is not an exact factor.

(B) DO GOLDEN PRIMES CARRY THEM?  PREDICT registered as a QUESTION: cross-tabulate the
    golden factors against (5/p).  A golden eigenvalue lives in QQ(sqrt 5), so the Hecke
    field must contain QQ(sqrt 5) -- that is a condition on the MODULAR FORMS at level p,
    not obviously on (5/p).  Measured, not assumed.

(C) RAMANUJAN MARGIN.  phi^2 = 2.618034 sits just under 2 sqrt 2 = 2.828427.
    Record the margin 2 sqrt 2 - phi^2 and whether any golden eigenvalue could exceed the
    bound.  A pair with trace phi^2 and norm q = 2 has discriminant phi^4 - 8 = -1.1459 < 0,
    so it IS on the circle.  PREDICT: every golden Hecke eigenvalue found is Ramanujan.

(D) WHICH GOLDEN POWERS OCCUR.  Test x^2 - L_n x + (-1)^n for the Lucas numbers L_n,
    whose roots are phi^n and (-1/phi)^n: n = 1..6.  Which golden powers appear as Hecke
    eigenvalues, at which levels?
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "328_golden_hecke_eigenvalues"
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
x = R.gen()
# SIGN CORRECTION (my error in the first pass of this receipt): the Brandt matrix's
# golden eigenvalues are NEGATIVE golden numbers.  Direct factorisation at p = 23, 67,
# 73, 193 gives x^2 + x - 1 (roots -phi, 1/phi) and x^2 + 3x + 1 (roots -phi^2, -phi^-2).
# The first pass tested x^2 - x - 1 and x^2 - 3x + 1 and so came back nearly empty.
PHI1 = x ** 2 + x - 1          # roots -phi, 1/phi
PHI2 = x ** 2 + 3 * x + 1      # roots -phi^2, -phi^-2  (sign twin of 321's window poly)
say("=" * 78)
say("(A)(B) EXACT GOLDEN FACTORS OF charpoly(B_2(p))")
say("=" * 78)
say("-phi   minimal poly : %s   (roots -phi, 1/phi)" % PHI1)
say("-phi^2 minimal poly : %s   (roots -phi^2, -phi^-2; sign twin of 321's window)" % PHI2)
say("")
say("%-6s %5s %4s %8s %8s %28s"
    % ("p", "(5/p)", "H", "-phi", "-phi^2", "charpoly factors (degrees)"))

hits1, hits2 = [], []
allrows = []
for p in prime_range(11, 400):
    try:
        B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    except Exception:
        continue
    H = B.nrows()
    ch = R(B.charpoly())
    f1 = bool(ch % PHI1 == 0)
    f2 = bool(ch % PHI2 == 0)
    leg = int(legendre_symbol(5, p))
    degs = sorted(g.degree() for g, m in ch.factor() for _ in range(m))
    if f1:
        hits1.append(p)
    if f2:
        hits2.append(p)
    allrows.append((p, leg, H, f1, f2))
    if f1 or f2:
        say("%-6d %5d %4d %8s %8s %28s" % (p, leg, H, f1, f2, degs))
    rowj("A_level", p=p, legendre=leg, golden=bool(leg == -1), H=H,
         has_phi=f1, has_phi_squared=f2, factor_degrees=degs)

say("")
say("levels with eigenvalue -phi   : %s" % hits1)
say("levels with eigenvalue -phi^2 : %s" % hits2)
say("")
n_g = sum(1 for r in allrows if r[1] == -1)
n_s = sum(1 for r in allrows if r[1] == 1)
g1 = sum(1 for r in allrows if r[1] == -1 and r[3])
s1 = sum(1 for r in allrows if r[1] == 1 and r[3])
g2 = sum(1 for r in allrows if r[1] == -1 and r[4])
s2 = sum(1 for r in allrows if r[1] == 1 and r[4])
say("%-18s %8s %10s %10s" % ("class", "n", "has -phi", "has -phi^2"))
say("%-18s %8d %10d %10d" % ("golden (5/p)=-1", n_g, g1, g2))
say("%-18s %8d %10d %10d" % ("split  (5/p)=+1", n_s, s1, s2))
say("")
say("all -phi-levels golden  : %s  (%d of %d)"
    % (all(legendre_symbol(5, q) == -1 for q in hits1),
       sum(1 for q in hits1 if legendre_symbol(5, q) == -1), len(hits1)))
say("all -phi^2-levels golden: %s  (%d of %d)"
    % (all(legendre_symbol(5, q) == -1 for q in hits2),
       sum(1 for q in hits2 if legendre_symbol(5, q) == -1), len(hits2)))
say("")
say("levels carrying BOTH: %s" % sorted(set(hits1) & set(hits2)))
rowj("B_crosstab", n_golden=n_g, n_split=n_s, golden_phi=g1, split_phi=s1,
     golden_phi2=g2, split_phi2=s2, phi_levels=hits1, phi2_levels=hits2,
     all_phi_golden=bool(all(legendre_symbol(5, q) == -1 for q in hits1)),
     all_phi2_golden=bool(all(legendre_symbol(5, q) == -1 for q in hits2)))

# ----------------------------------------------------------------- (C)
say("")
say("=" * 78)
say("(C) RAMANUJAN MARGIN OF THE GOLDEN EIGENVALUES  (q = 2)")
say("=" * 78)
K = NumberField(x ** 2 - x - 1, 'phi')
phi = K.gen()
RRp = RealField(100)
PHIf = RRp((1 + RRp(5).sqrt()) / 2)
bd = 2 * RRp(2).sqrt()
say("Ramanujan bound 2 sqrt q = %s" % bd.str(digits=18))
for nm, val, disc in [("phi", PHIf, PHIf ** 2 - 8),
                      ("phi^2", PHIf ** 2, PHIf ** 4 - 8),
                      ("phi^3", PHIf ** 3, PHIf ** 6 - 8)]:
    on = bool(val < bd)
    say("  lambda = %-6s = %-20s  |lambda| < 2 sqrt 2 : %-6s  disc lambda^2-4q = %s"
        % (nm, val.str(digits=16), on, disc.str(digits=12)))
    rowj("C_margin", name=nm, value=float(val), ramanujan=on, disc=float(disc),
         margin=float(bd - val))
say("")
say("margin 2 sqrt 2 - phi^2 = %s" % (bd - PHIf ** 2).str(digits=18))
say("so phi and phi^2 are legitimate on-circle Satake traces; phi^3 = %s is not."
    % (PHIf ** 3).str(digits=12))

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) WHICH GOLDEN POWERS OCCUR AS HECKE EIGENVALUES")
say("=" * 78)
say("phi^n is a root of x^2 - L_n x + (-1)^n  (L_n = Lucas)")
L = [2, 1, 3, 4, 7, 11, 18]
say("%-10s %-22s %-12s %s" % ("eigenvalue", "min poly", "|value|", "levels p < 400"))
say("(both signs tested: x^2 -+ L_n x + (-1)^n, i.e. eigenvalue +phi^n and -phi^n)")
CH = {}
for p in prime_range(11, 400):
    try:
        CH[p] = R(BrandtModule(p).hecke_matrix(2).change_ring(ZZ).charpoly())
    except Exception:
        pass
for n in range(1, 7):
    for sgn, lab in [(-1, "+phi^%d" % n), (1, "-phi^%d" % n)]:
        poly = x ** 2 + sgn * L[n] * x + (-1) ** n
        lv = [p for p in sorted(CH) if CH[p] % poly == 0]
        ng = sum(1 for q in lv if legendre_symbol(5, q) == -1)
        say("%-6s %-22s %-12s  golden %d/%-3d  %s"
            % (lab, poly, RRp(PHIf ** n).str(digits=10), ng, len(lv), lv))
        rowj("D_power", n=n, sign=lab, min_poly=str(poly), value=float(PHIf ** n),
             levels=lv, n_golden=ng, ramanujan=bool(PHIf ** n < bd),
             all_golden=bool(ng == len(lv)) if lv else None)

say("")
say("done")
JSONL.close()
LOG.close()
