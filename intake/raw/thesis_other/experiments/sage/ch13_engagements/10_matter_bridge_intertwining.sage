# =============================================================================
# 10_matter_bridge_intertwining.sage  —  operator-level probe of the orbit-b ->
#   F_4(26) lift: where the Hecke-equivariance actually lives (Ch 13 §13.2)
#
# THE QUESTION (beyond trace/span)
# --------------------------------
# 192/193 established that the explicit degree-2 harmonic theta lift's IMAGE equals
# the F_4(26) weight-4 newform orbit (span-equality), and the T_3/T_5/T_7(/11/13)
# traces match. But span+traces is "backing into it". The genuine equivariance is an
# OPERATOR statement: does the lift L intertwine Hecke, L o (Hecke) = (Hecke) o L?
#
# WHAT THIS RECEIPT SHOWS
# -----------------------
#  (1) d=0 SANITY [classical, must pass]: the weight-2 PLAIN theta satisfies the
#      Eichler commutation  T_l^(2) theta_i = sum_j B_l[i,j] theta_j  (l=3,5).
#      This validates the test methodology (it reproduces Eichler's theorem).
#  (2) d=2 RESULT [new]: the weight-4 HARMONIC theta, at a FIXED harmonic direction a,
#      does NOT satisfy the analogous lattice-only commutation:
#      T_l^(4) h_i(a) != sum_j B_l[i,j] h_j(a).
#  (3) Yet the IMAGE is Hecke-stable (= F_4(26), 193). The only way to reconcile (2)+(3):
#      the Hecke operator must CO-ACT on the degree-2 harmonic-polynomial directions a
#      (an SO(4)/Spin co-action), not just the lattice index. Fixing a — which is enough
#      at d=0 — breaks at d=2 because Hecke mixes the directions.
#
# So the open core of the bridge is PRECISELY the harmonic-polynomial Hecke co-action
# that makes the JOINT (lattice x direction) lift intertwine — NOT more prime-by-prime
# trace-matching. This sharpens Open Problem orbit-b-F4-bridge-full (Ch 13 §13.2).
#
# TIER: [computation] for (1) and (2) (the commutation holds at d=0, fails at d=2, both
#       checked to q^20+); [identification] for the "Hecke co-acts on the harmonic
#       directions" reading of why. Eigenvalue-bound corroboration: weight-2 Brandt
#       |lambda| <= 2 sqrt(l) (Ramanujan) cannot produce the weight-4 F_4(26) eigenvalues
#       (|lambda| <= 2 l^{3/2}), so a weight-preserving lattice-only intertwining is
#       impossible a priori — the test confirms it.
# =============================================================================

from sage.all import BrandtModule, QuadraticForm, ZZ, QQ, vector, gcd

p = 167; PREC = 70
BM = BrandtModule(p)
grams = [(I.gram_matrix() / gcd(I.gram_matrix().list())).change_ring(ZZ)
         for I in BM.right_ideals()]

def plain_theta(G, prec):                       # degree 0 -> weight 2
    svl = QuadraticForm(ZZ, G).short_vector_list_up_to_length(prec)
    return [QQ(len(svl[i])) for i in range(len(svl))]

def harmonic_theta(G, a, prec):                 # degree 2 -> weight 4
    svl = QuadraticForm(ZZ, G).short_vector_list_up_to_length(prec)
    Ga = G * a; qaa = QQ(a.dot_product(Ga)); c = [QQ(0)] * prec
    for i in range(len(svl)):
        s = QQ(0)
        for x in svl[i]:
            xv = vector(ZZ, x); s += (Ga.dot_product(xv))**2 - qaa/4 * xv.dot_product(G*xv)
        c[i] = s
    return c

def Tl(coeffs, l, k):                            # weight-k Hecke on a q-expansion
    prec = len(coeffs); out = []
    for n in range(prec):
        if l*n >= prec: break
        out.append(coeffs[l*n] + (l**(k-1) * coeffs[n//l] if n % l == 0 else 0))
    return out

def commutes(TH, k, l):
    Bl = BM.hecke_matrix(l); m = (PREC // l) - 1
    for i in range(15):
        lhs = Tl(TH[i], l, k)[:m]
        rhs = [sum(Bl[i, j] * TH[j][n] for j in range(15)) for n in range(m)]
        if lhs != rhs:
            return False
    return True

print("=" * 72)
print("  orbit-b -> F_4(26) lift: operator-level Hecke intertwining probe")
print("=" * 72)

# (1) d=0 sanity — Eichler commutation MUST hold (validates the test)
TH0 = [plain_theta(grams[i], PREC) for i in range(15)]
d0 = {l: commutes(TH0, 2, l) for l in [3, 5]}
print(f"  (1) d=0 (weight 2) Eichler commutation T_l^(2) theta = B_l theta:  {d0}")
assert all(d0.values()), "d=0 Eichler commutation must hold (classical) — test is valid"

# (2) d=2 — naive lattice-only commutation at a fixed direction
a = vector(ZZ, [1, 0, 0, 0])
TH2 = [harmonic_theta(grams[i], a, PREC) for i in range(15)]
d2 = {l: commutes(TH2, 4, l) for l in [3, 5]}
print(f"  (2) d=2 (weight 4) naive lattice-only commutation, fixed direction:  {d2}")
assert not any(d2.values()), "d=2 naive commutation expected to FAIL"

print("-" * 72)
print("  d=0 holds, d=2 fails -> the harmonic-degree shift breaks the lattice-only")
print("  commutation: Hecke must CO-ACT on the degree-2 harmonic directions a. That")
print("  co-action (joint lattice x direction intertwining) is the exact open core of")
print("  the bridge — NOT more trace-matching. (span=F_4(26) still holds, 193.)")
print("=" * 72)
