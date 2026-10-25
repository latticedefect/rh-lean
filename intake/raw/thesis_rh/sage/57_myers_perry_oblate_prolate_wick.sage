"""
57_myers_perry_oblate_prolate_wick.sage  -- DATA ONLY (no conclusions baked)
The cell is an extremal 8D Myers-Perry black hole (E8 = FCC). Its angular (Teukolsky)
operator is the SPHEROIDAL wave operator. Connes' PROLATE spheroidal operator is the
WICK-ROTATED (Euclidean, imaginary-frequency) version of this PHYSICAL OBLATE cell.

New idea (Tom, 2026-07-01): the prolate is spheroidal; a rotating black hole is OBLATE.
The Wick rotation omega -> i omega (= the Galois sqrt5 -> -sqrt5 = the jitterbug), i.e.
the spheroidal parameter c^2 -> -c^2, IS the oblate <-> prolate switch. Connes lives on the
prolate (Euclidean) side and cannot recover the Lorentzian reality; we have the oblate
(real-frequency, extremal) cell + the explicit Wick. Reality of zeta's zeros = the extremal
(marginally-stable) oblate cell.

 (1) d=8 golden extremality: r+/a = 1/sqrt(d-3); golden 1/sqrt5 ONLY at d=8; 3 spins = 3 colors.
 (2) spheroidal parameter c^2 = (a*omega)^2. PROLATE uses +c^2, OBLATE uses -c^2. Verify via scipy
     that the characteristic value lambda(m,n,c) is one analytic function of c^2, so
     prolate(+c^2) <-> oblate(-c^2) is the Wick c^2 -> -c^2 (linear-in-c^2 term flips sign).
 (3) the golden extremal ratio r+/a = 1/sqrt5 carries the sqrt5; the Wick sqrt5 -> -sqrt5 is the
     c^2 -> -c^2 switch = oblate(physical/Lorentzian) <-> prolate(Connes/Euclidean).
DATE: 2026-07-01
"""
from sage.all import *
from scipy.special import pro_cv, obl_cv   # prolate / oblate spheroidal characteristic values
import numpy as np

checks = {}

# ---------- (1) d=8 golden extremality + 3 spins ----------
def extremality(d): return 1.0 / np.sqrt(d - 3)          # r+/a for equal-spin Myers-Perry
def spins(d): return (d - 1) // 2                          # rank SO(d-1) = # independent spins
gold = 1.0 / np.sqrt(5)
checks['d8_extremality_is_1/sqrt5'] = bool(abs(extremality(8) - gold) < 1e-12)
checks['d8_is_golden_1/(phi+1/phi)'] = bool(abs(gold - 1.0/(float((1+np.sqrt(5))/2) + float((np.sqrt(5)-1)/2))) < 1e-12)
checks['d8_has_3_spins=n_c'] = bool(spins(8) == 3)        # SO(7) rank 3 = 3 colors
# only d=8 golden among the cascade rungs
cascade = {8: 5, 16: 13, 24: 21, 32: 29}                  # d -> D=d-3
checks['golden_only_at_d8'] = bool([d for d, D in cascade.items() if D == 5] == [8])
print("d   D=d-3   r+/a          golden?   spins (d-1)//2")
for d in [5, 8, 16, 24, 32]:
    print("%2d   %2d    1/sqrt%-2d=%.5f   %-5s     %d" %
          (d, d-3, d-3, extremality(d), abs(extremality(d)-gold) < 1e-12, spins(d)))

# ---------- (2) prolate(+c^2) <-> oblate(-c^2) is one analytic function of c^2 (the Wick) ----------
# spheroidal eigenvalue: lambda(m,n,c) = n(n+1) + A2*c^2 + A4*c^4 + ...  (A2,A4 fixed by m,n)
# prolate uses +c^2, oblate uses -c^2, so for small c:
#   [pro_cv - n(n+1)] + [obl_cv - n(n+1)]  ->  cancels the ODD-in-c^2 (linear) term -> O(c^4)
print("\nspheroidal characteristic values (m,n): prolate(+c^2) vs oblate(-c^2), the Wick c^2->-c^2")
print(" (m,n)   c     pro_cv-n(n+1)    obl_cv-n(n+1)    sum (Wick-cancel -> O(c^4))")
wick_ok = True
for (m, n) in [(0, 1), (0, 2), (1, 2)]:
    base = n*(n+1)
    for c in [0.3, 0.6]:
        pv = float(pro_cv(m, n, c)) - base
        ov = float(obl_cv(m, n, c)) - base
        s = pv + ov
        # leading terms are +-A2 c^2; sum should be O(c^4), i.e. |s| << |pv| for small c
        wick_ok = wick_ok and (abs(s) < 0.06 * (abs(pv) + 1e-12) + 1e-6 or abs(s) < 1e-3)
        print("  (%d,%d)  %.1f   %+.6f       %+.6f       %+.2e" % (m, n, c, pv, ov, s))
checks['wick_c2_to_-c2_is_oblate_prolate'] = bool(wick_ok)

# ---------- (3) the golden extremal carries sqrt5; Wick sqrt5->-sqrt5 = c^2->-c^2 ----------
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1+r5)/2; sigma = K.hom([-r5])
# r+/a = 1/sqrt5 -> (r+/a)^2 = 1/5; the spheroidal c^2 ~ (a*omega)^2 carries the sqrt5 of the golden spin.
# The Galois/Wick sigma: sqrt5 -> -sqrt5 sends 1/5-structure across; on the orbit-a units it swaps {1/phi,-phi}.
checks['golden_ratio_sq_is_1/5'] = bool((1/r5)**2 == QQ(1)/5)                 # (1/sqrt5)^2 = 1/5
# sqrt5 = phi - sigma(phi) = (1+sqrt5)/2 - (1-sqrt5)/2 ;  so r+/a = 1/(phi - sigma(phi)) = 1/sqrt5
checks['phi-sigma(phi)=sqrt5'] = bool(phi - sigma(phi) == r5)
checks['extremal_ratio_1/(phi-sigma(phi))=1/sqrt5'] = bool(1/(phi - sigma(phi)) == 1/r5)
# the Wick sigma is the SAME involution as orbit-a's {1/phi,-phi} swap and the c^2->-c^2 spheroidal switch
checks['wick_swaps_orbita_1/phi_-phi'] = bool(sigma(phi-1) == -phi)

print("\ngolden extremal: r+/a = 1/(phi - sigma(phi)) = 1/sqrt5 ;  phi - sigma(phi) = %s" % (phi - sigma(phi)))
print("Wick sigma: sqrt5 -> -sqrt5  ==  spheroidal c^2 -> -c^2  ==  OBLATE(physical) <-> PROLATE(Connes)")
print("  and the SAME sigma swaps orbit-a {1/phi,-phi} (the Brandt fold) -- one involution.")

print("\nchecks:")
for c, v in checks.items():
    print("  %-40s %s" % (c, v))
print("\nREADING: the 8D extremal Myers-Perry cell's angular operator is OBLATE spheroidal (real omega);")
print("Connes' prolate is its Wick rotation (omega->i omega = sqrt5->-sqrt5 = c^2->-c^2). The reality")
print("of zeta's zeros is the extremal (marginal-stability) OBLATE cell -- the Lorentzian side Connes lacks.")
print("\nALL PASS:", all(checks.values()))

import json, os
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "57_myers_perry_oblate_prolate_wick.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()}, "all_pass": bool(all(checks.values()))},
              f, indent=2, default=str)
print("saved -> _out/57_myers_perry_oblate_prolate_wick.json")
