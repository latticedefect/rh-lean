# 13_walk_counts_ihara_zeta_cavity_lock.sage  (2026-09-03)
# Re-verifies write-up §3, §7, §7b walk-count claims (thesis receipts 11_qm_brandt_arithmetic/sage/24, 41;
# 05_brandt_hamiltonian/sage/04a): the Ihara zeta zeta(u)^{-1} = det(I - uB + 2u^2 I) (Bass-Hashimoto,
# q = 2) and its 28 cuspidal poles on |u| = 1/sqrt2; the closed-walk counts N_m = m [u^m] log zeta(u)
# with and without the Bass factor (1 - u^2)^{|E|-|V|}, to identify the thesis's convention giving
# N_{B_6} = 144; the same N_6 at 163, 173, 181 (the cavity-lock discriminator {117, 159, 141}).
# Numbers only.
from sage.all import *

R = PowerSeriesRing(QQ, 'u', default_prec=10); u = R.gen()
def counts(p, variant):
    T = BrandtModule(p).hecke_matrix(2); n = T.nrows()
    I = identity_matrix(QQ, n)
    detpoly = (I - u*T + 2*u**2*I).det()
    logz = -detpoly.log()
    if variant == 'bass':
        E = sum(T[i,j] for i in range(n) for j in range(i, n))   # undirected edge count, loops once
        logz = logz - (E - n)*(1 - u**2).log()
    return [k*logz[k] for k in range(1, 9)], detpoly

for p in [167, 163, 173, 181]:
    for variant in ['det', 'bass']:
        N, dp = counts(p, variant)
        print("p = %d  variant = %-4s  N_1..N_8 = %s" % (p, variant, N))
    # poles of zeta = roots of det(I - uB + 2u^2 I): |u| for each
    x = polygen(QQ, 'x'); T = BrandtModule(p).hecke_matrix(2); n = T.nrows()
    P = (identity_matrix(QQ, n) - x*T + 2*x**2*identity_matrix(QQ, n)).det()
    rts = P.change_ring(ComplexField(60)).roots(multiplicities=False)
    mods = sorted(set(round(abs(r), 6) for r in rts))
    on_circle = sum(1 for r in rts if abs(abs(r) - 1/sqrt(2.0)) < 1e-6)
    print("   det polynomial degree %d ; distinct |u|: %s ; roots on |u| = 1/sqrt2: %d" % (P.degree(), mods, on_circle))
print()
print("thesis quotes: N_B = {4, 20, 18, 38, 60, 144} at 167 ; N_B6 = 117, 159, 141 at 163, 173, 181")

# ---- the thesis convention (11_qm_brandt_arithmetic/sage/24_spectral_action_seeley_dewitt.sage):
# N_{B_k} = Tr p_k(B), p_0 = I, p_1 = B, p_k = B p_{k-1} - 2 p_{k-2}  (q = 2)
print()
print("thesis convention N_{B_k} = tr p_k(B), p_0 = I, p_1 = B, p_k = B p_{k-1} - 2 p_{k-2}:")
for p in [167, 163, 173, 181, 197, 263, 349]:
    T = BrandtModule(p).hecke_matrix(2); n = T.nrows(); I = identity_matrix(QQ, n)
    pk = [I, T]
    for k in range(2, 9):
        pk.append(T*pk[-1] - 2*pk[-2])
    NB = [pk[k].trace() for k in range(1, 9)]
    print("  p = %3d (dim %2d): N_B1..N_B8 = %s ; sigma_2 = tr B^2 = %d" % (p, n, NB, (T*T).trace()))
print("  expected at 167: [4, 20, 18, 38, 60, 144] ; N_B6 at 163, 173, 181: 117, 159, 141")
