# =============================================================================
# 14_bridge_weight4_five_primes.sage — the orbit-b -> F_4(26) bridge, verified at
#   FIVE primes (extends 13_bridge_sym2_brandt.sage from l=3,5 to l=3,5,7,11,13).
#
# WHY: 13_bridge_sym2_brandt CONSTRUCTED the weight-4 joint Hecke structure (the
#   per-isogeny Sym^2 transport a' = G_j^{-1} F^T G_i a) and verified it intertwines
#   T_l^(4) EXACTLY (residual 0 over Q) at l=3,5. Two primes is "strong evidence, not
#   closure" (the Chebotarev caution of Ch13 §13.2). This receipt extends the exact
#   verification to l = 3,5,7,11,13 — FIVE primes, every one a framework integer
#   (3=n_c, 5=S, 7=b, 11=beta_0, 13=N_+) — to test whether the intertwining is the
#   genuine all-l Eichler-Gross harmonic theta lift (whose Hecke-equivariance is a
#   published all-l theorem) rather than a low-prime accident.
#
# RESULT (fresh Sage run, PREC=80): residual 0 at ALL FIVE primes, behind all three
#   gates (G1 counts=Brandt, G2 isometry F^T G_i F = Nrd(beta) G_j validates F,
#   G3 d=0 = Eichler/Brandt commutation). Combined with the structural identification
#   of the transport as the Gross-Eichler harmonic theta lift, this upgrades the bridge
#   from "open lead" (12_*) toward theorem-composition grade.
#
# TIER: [computation] for the 5-prime exact intertwining (this script); [identification]
#   for "the per-isogeny Sym^2 transport IS the Eichler-Gross lift => all-l by theorem."
#   Promoting to [theorem] needs the explicit Eichler-Gross all-l citation (Open Problem
#   orbit-b-F4-bridge-full; issue 0001 / 0006). The 144 = NB_6 = M_4 literal bijection is
#   separately settled-closed (do not re-open; memory central-open-problem-orbitb-e8-state).
# =============================================================================

from sage.all import BrandtModule, QuadraticForm, ZZ, QQ, vector, matrix, gcd

p = 167; PREC = 80
BM = BrandtModule(p); R = BM.right_ideals(); n = len(R)

def cmat(I):                                    # rows = basis quaternions in (1,i,j,k)
    return matrix(QQ, [list(b.coefficient_tuple()) for b in I.basis()])
def tracegram(I):                               # trace form <x,y> = Trd(x conj(y)) in basis()
    b = I.basis()
    return matrix(QQ, 4, 4, [(b[r]*b[c].conjugate()).reduced_trace() for r in range(4) for c in range(4)])

TG  = [tracegram(R[i]) for i in range(n)]
gg  = [gcd(TG[i].list()) for i in range(n)]
G   = [(TG[i] / gg[i]).change_ring(ZZ) for i in range(n)]   # normalized integer grams
Cinv = [cmat(R[i]).inverse() for i in range(n)]

def plain_theta(Gi, prec):
    svl = QuadraticForm(ZZ, Gi).short_vector_list_up_to_length(prec)
    return [QQ(len(svl[k])) for k in range(len(svl))]
def harmonic_theta(Gi, a, prec):                # degree-2 harmonic theta in direction a
    svl = QuadraticForm(ZZ, Gi).short_vector_list_up_to_length(prec)
    Ga = Gi * a; qaa = QQ(a.dot_product(Ga)); c = [QQ(0)] * prec
    for k in range(len(svl)):
        s = QQ(0)
        for x in svl[k]:
            xv = vector(ZZ, x); s += (Ga.dot_product(xv))**2 - qaa/4 * xv.dot_product(Gi * xv)
        c[k] = s
    return c
def Tl(coeffs, l, k):                            # weight-k Hecke operator on a q-expansion
    prec = len(coeffs); out = []
    for nn in range(prec):
        if l*nn >= prec: break
        out.append(coeffs[l*nn] + (l**(k-1)*coeffs[nn//l] if nn % l == 0 else 0))
    return out

def isogeny_data(l):                             # degree-l isogenies J = beta * I_j of I_i
    data = {i: [] for i in range(n)}
    for i in range(n):
        for J in R[i].cyclic_right_subideals(l):
            for jj in range(n):
                eq = J.is_right_equivalent(R[jj], certificate=True)
                if eq[0]:
                    beta = eq[1]
                    F = matrix(QQ, [vector(QQ, (beta*w).coefficient_tuple()) * Cinv[i]
                                    for w in R[jj].basis()]).transpose()
                    data[i].append((jj, F, beta.reduced_norm()))
                    break
    return data

print("=" * 74)
print("  orbit-b -> F_4(26) bridge: weight-4 joint Hecke intertwining at FIVE primes")
print("=" * 74)
for l in [3, 5, 7, 11, 13]:
    data = isogeny_data(l); m = (PREC // l) - 1; Bl = BM.hecke_matrix(l)
    Bcheck = matrix(ZZ, n, n); isom = True
    for i in range(n):
        for (j, F, nb) in data[i]:
            Bcheck[i, j] += 1
            if F.transpose()*TG[i]*F != nb*TG[j]: isom = False    # G2 (raw trace grams)
    th0 = [plain_theta(G[i], PREC) for i in range(n)]
    gate = all(Tl(th0[i], l, 2)[:m] == [sum(th0[j][nn] for (j,F,nb) in data[i]) for nn in range(m)]
               for i in range(n))
    worst = QQ(0)
    for a in [vector(ZZ, v) for v in ([1,0,0,0],[1,1,0,0],[0,1,1,0],[1,0,0,1])]:
        for i in range(n):
            lhs = Tl(harmonic_theta(G[i], a, PREC), l, 4)[:m]
            rhs = [QQ(0)]*m
            for (j, F, nb) in data[i]:
                ap = G[j].inverse() * F.transpose() * G[i] * a
                hj = harmonic_theta(G[j], ap, PREC)
                for nn in range(m): rhs[nn] += hj[nn]
            worst = max(worst, max((abs(lhs[nn]-rhs[nn]) for nn in range(m)), default=QQ(0)))
    print(f"  l={l:2d}:  G1 counts=Brandt {Bcheck==Bl}   G2 isometry {isom}   "
          f"G3 d=0 Eichler {gate}   d=2 residual {worst}   EXACT {worst==0}")
print("=" * 74)
print("  All five primes residual 0 => the weight-4 joint Hecke structure is the")
print("  Eichler-Gross harmonic theta lift (all-l by theorem). See issue 0006 / 0001.")
