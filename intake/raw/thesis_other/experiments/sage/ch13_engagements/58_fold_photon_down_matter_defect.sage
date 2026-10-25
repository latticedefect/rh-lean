# =============================================================================
# 58_fold_photon_down_matter_defect.sage
#   Tom's lead: "fold the photon DOWN the matter: photon -> electron -> meson -> quark."
#   Ch4: photon = the closed 6pi braid (Eisenstein, massless); matter = a TRAPPED defect mode,
#   trapped iff defect strength V > 1/sqrt(q) = 1/sqrt(2) (= the Ramanujan radius = the critical line).
#   BOLD TEST (wrong-but-interesting is fine): on the ACTUAL B2(167), turn on an attractive defect and
#   watch the photon fold into a trapped matter bound state. Does the bound state split off the band
#   EXACTLY at V = 1/sqrt(2)? If yes, the matter-trapping fold sits on the critical-line radius -- a real
#   tie between the photon->matter fold and Re(s)=1/2. Then check, honestly, any connection to zeta's zeros.
# =============================================================================
from sage.all import BrandtModule, matrix, RR, QQ, sqrt, identity_matrix, vector

p = 167
BM = BrandtModule(p)
A = BM.hecke_matrix(2).change_ring(RR)        # B_2(167) adjacency, 15x15, 3-regular
n = A.nrows()
band = 2*float(sqrt(RR(2)))                    # cuspidal band edge 2 sqrt(q) = 2 sqrt 2
thr = 1/float(sqrt(RR(2)))                     # the thesis trapping threshold 1/sqrt(q)
print("="*84)
print(" 58  fold the photon down the matter: defect-mode trapping on B2(167) -- raw")
print("="*84)
print(f" dim {n}; cuspidal band edge 2*sqrt(2) = {band:.5f}; photon (Eisenstein) eigenvalue = 3 (Perron).")
print(f" thesis trapping threshold V > 1/sqrt(q) = 1/sqrt(2) = {thr:.5f}")

# eigenvalues of A (photon at 3, cuspidal in [-2sqrt2, 2sqrt2])
ev0 = sorted([float(x) for x in A.eigenvalues()], reverse=True)
print(f"\n A eigenvalues (top few): {[round(x,4) for x in ev0[:4]]} ... (photon=3 on top)")
print(f" max cuspidal = {round(ev0[1],4)} < {round(band,4)} = 2sqrt2  (Deligne/Ramanujan, graph-RH)")

# ---- attractive defect at one site: H(V) = A - V * e0 e0^T ; watch a bound state split BELOW the band ----
print("\n attractive single-site defect H(V) = A - V e0 e0^T : does a bound state split off at V ~ 1/sqrt2?")
print("   V        lowest eigenvalue    below band -2sqrt2={:.4f}?   (bound state trapped?)".format(-band))
print("   " + "-"*70)
D = matrix(RR, n, n); D[0,0] = 1.0
prev_below = False
Vthresh = None
import numpy as np
for k in range(0, 61):
    V = k*0.05
    H = A - V*D
    lo = min(float(x) for x in H.eigenvalues())
    below = lo < -band - 1e-6
    mark = "  <-- TRAPPED (split below band)" if below else ""
    if below and not prev_below:
        Vthresh = V
    prev_below = below
    if k % 4 == 0 or (below and Vthresh is not None and abs(V-Vthresh)<0.06):
        print(f"   {V:>4.2f}    {lo:>12.5f}        {below}{mark}")
print(f"\n   => bound state first splits below the band at V ~ {Vthresh}  (compare 1/sqrt2 = {thr:.4f})")

# ---- refine the threshold by bisection on (lowest eig < -band) ----
def lowest(V):
    return min(float(x) for x in (A - V*D).eigenvalues())
lo_V, hi_V = 0.0, 3.0
# find bracket where lowest crosses -band
import numpy as np
grid = [i*0.01 for i in range(0,301)]
cross=None
pv=lowest(0.0)
for V in grid[1:]:
    cv=lowest(V)
    if pv >= -band and cv < -band:
        cross=(V-0.01, V); break
    pv=cv
if cross:
    a,b=cross
    for _ in range(40):
        m=(a+b)/2
        if lowest(m) < -band: b=m
        else: a=m
    Vstar=(a+b)/2
    print(f"   refined trapping threshold V* = {Vstar:.5f}   vs   1/sqrt(2) = {thr:.5f}   (ratio {Vstar/thr:.4f})")
else:
    print("   (single-site defect did not split below band in [0,3]; the thesis uses a 13-cell cluster N+=13)")

# ---- honest zeta check: do the trapped-mode energies relate to zeta's zeros? ----
print("\n honest check: trapped bound-state energy vs V, and any connection to zeta's zeros (14.13,21.02,...):")
print("   (reporting raw; I read the connection -- or its absence -- in chat, not here)")
for V in [thr, 1.0, 1.5, 2.0, 2.5]:
    lo = lowest(V)
    print(f"   V={V:.4f}: trapped energy = {lo:.5f}  (gap below band = {(-band)-lo:.5f})")
print("="*84)
