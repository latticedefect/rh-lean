# =============================================================================
# 56_moxness_fold_vs_elser_sloane_R.sage
# Cross-check: does Schmidt-Irwin-Urakhchina (2026) Moxness H4fold block Pi
# reproduce the framework's Elser-Sloane fold R (4.5.2b) on the 240 E8 roots?
#
#   R  = framework 4x8 Elser-Sloane rotation (eq. elser-sloane-rotation-matrix,
#        entries {0,+-1, g, 1/g, g^2}, g = golden).
#   Pi = top 4 rows of the Moxness H4fold (schmidt2026 PDF eq. 1; their Phi=g,
#        their phi=g-1=1/g).
#
# Exact Q(sqrt5). Per root: |R r|^2, |Pi r|^2 (shell norms); shell counts;
# R R^T, Pi Pi^T (conformality scalars); whether Galois(sqrt5->-sqrt5) of the
# R-shells equals the Pi-shells; field norm n*sigma(n) for both.
# Raw tables saved to _out/56_moxness_fold_vs_elser_sloane_R.json.
#
# DATE: 2026-07-01
# =============================================================================

from sage.all import *
from itertools import combinations, product
import json, os

K = QuadraticField(5, 'r5')
r5 = K.gen()
g  = (1 + r5) / 2          # golden ratio  (framework phi; Schmidt Phi)
gi = g - 1                 # 1/g = g-1     (Schmidt phi)
sigma = K.hom([-r5])       # Galois sqrt5 -> -sqrt5  (the Wick rotation)

# --- framework Elser-Sloane R (4.5.2b) --------------------------------------
R = matrix(K, [
    [1,  g,  0, -1,  g,  0,   0,   0],
    [g,  0,  1,  g,  0, -1,   0,   0],
    [0,  1,  g,  0, -1,  g,   0,   0],
    [0,  0,  0,  0,  0,  0, g*g,  gi],
])

# --- Schmidt (2026) Moxness H4fold, top 4 rows Pi ---------------------------
# PDF eq. (1): their Phi = golden = g, their phi = Phi-1 = 1/g = gi.
# Row1 col5 entry is phi^2 = gi*gi (NOT Phi^2) -- see Remark 12.
Pi = matrix(K, [
    [ g,  0,  0,  0, gi*gi,  0,  0,  0],
    [ 0, gi,  1,  0,     0,-gi,  1,  0],
    [ 0,  1,  0, gi,     0,  1,  0,-gi],
    [ 0,  0, gi,  1,     0,  0,-gi,  1],
])

# --- 240 E8 roots (norm^2 = 2) ----------------------------------------------
roots = []
for i, j in combinations(range(8), 2):
    for si, sj in product([1, -1], repeat=2):
        v = [0]*8; v[i], v[j] = si, sj
        roots.append(vector(K, v))
for s in product([1, -1], repeat=8):
    if s.count(-1) % 2 == 0:
        roots.append(vector(K, [K(x)/2 for x in s]))
assert len(roots) == 240, len(roots)
print("E8 roots: %d   (all norm^2=2: %s)" %
      (len(roots), all(sum(x*x for x in r) == 2 for r in roots)))

def shells(M):
    d, per = {}, []
    for r in roots:
        n = sum(x*x for x in (M * r))
        per.append(n); d[n] = d.get(n, 0) + 1
    return d, per

dR, perR   = shells(R)
dPi, perPi = shells(Pi)

def show(name, d):
    print("\n%s -- %d distinct shell norm(s):" % (name, len(d)))
    for k in sorted(d, key=lambda z: AA(z)):
        print("    |proj|^2 = %-12s (~%.6f)   count %d" % (k, float(AA(k)), d[k]))

show("framework R", dR)
show("Schmidt Pi (Moxness)", dPi)

# conformality scalars
RRt, PPt = R*R.transpose(), Pi*Pi.transpose()
R_conf  = (RRt  == RRt[0,0]  * identity_matrix(K, 4))
Pi_conf = (PPt  == PPt[0,0]  * identity_matrix(K, 4))
print("\nR  R^T  = c*I ? %s   c = %s" % (R_conf,  RRt[0,0]))
print("Pi Pi^T = c*I ? %s   c = %s" % (Pi_conf, PPt[0,0]))

# is the Pi shell-set the Galois conjugate of the R shell-set?
galois_match = (set(sigma(k) for k in dR) == set(dPi))
print("\nGalois(sqrt5->-sqrt5) of R-shells == Pi-shells ? %s" % galois_match)

# ratios
def ratio(d):
    ks = sorted(d, key=lambda z: AA(z)); return ks[-1]/ks[0]
print("shell ratio R  = %s (~%.6f)" % (ratio(dR),  float(AA(ratio(dR)))))
print("shell ratio Pi = %s (~%.6f)" % (ratio(dPi), float(AA(ratio(dPi)))))
print("g^2            = %s (~%.6f)" % (g*g, float(AA(g*g))))

# field norm n * sigma(n) over all roots (the 4.5.6 'flattening')
fnR  = sorted(set(QQ((n*sigma(n))) for n in perR))
fnPi = sorted(set(QQ((n*sigma(n))) for n in perPi))
print("\nfield norm n*sigma(n), framework R : %s" % fnR)
print("field norm n*sigma(n), Schmidt  Pi : %s" % fnPi)

# --- save raw ---------------------------------------------------------------
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
raw = {
    "R_shells":        {str(k): int(v) for k, v in dR.items()},
    "Pi_shells":       {str(k): int(v) for k, v in dPi.items()},
    "R_RRt_scalar":    str(RRt[0,0]),  "R_conformal":  bool(R_conf),
    "Pi_PiPit_scalar": str(PPt[0,0]),  "Pi_conformal": bool(Pi_conf),
    "galois_R_shells_eq_Pi_shells": bool(galois_match),
    "ratio_R":  str(ratio(dR)),  "ratio_Pi": str(ratio(dPi)),  "g2": str(g*g),
    "fieldnorm_R":  [str(x) for x in fnR],
    "fieldnorm_Pi": [str(x) for x in fnPi],
}
with open(os.path.join(outdir, "56_moxness_fold_vs_elser_sloane_R.json"), "w") as f:
    json.dump(raw, f, indent=2)
print("\nsaved -> _out/56_moxness_fold_vs_elser_sloane_R.json")
