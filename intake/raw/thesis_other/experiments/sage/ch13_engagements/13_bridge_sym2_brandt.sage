# =============================================================================
# 13_bridge_sym2_brandt.sage  —  the WEIGHT-4 joint Hecke structure for the
#   orbit-b -> F_4(26) lift: per-isogeny direction transport (Ch 13 §13.2)
#
# CONTEXT (10_*, 12_*): 12_bridge_joint_coaction RULED OUT the naive factorization
# T_l^(4) o L = L o (B_l (x) rho_l) (fixed direction twist). The localized open core is
# a WEIGHT-4 joint Hecke structure where the direction action is ENTANGLED with the
# isogeny. This receipt BUILDS it from the actual degree-l isogenies and tests it.
#
# CONSTRUCTION: each cyclic right subideal J of I_i (index l) is J = beta * I_j (Sage
# certificate). beta: I_j -> I_i is the degree-l isogeny; F = its matrix in the
# coefficient-tuple basis (CONSISTENT with the trace-form Gram -- this was the bug in the
# first pass: basis_matrix() is a DIFFERENT basis). The harmonic direction transports
# per-isogeny as a' = G_j^{-1} F^T G_i a (pullback of the deg-2 harmonic poly). Conjecture:
#     T_l^(4) theta(I_i, P_a) = sum over subideals J~I_j of theta(I_j, P_{a'_J}).
#
# VALIDATION GATES (both must pass before trusting d=2):
#   (G1) subideal->class counts == Brandt matrix B_l.
#   (G2) ISOMETRY  F^T G_i F == Nrd(beta) G_j  for every isogeny (this validates F itself,
#        unlike the d=0 plain-theta gate which doesn't use F).
#   (G3) d=0: plain-theta subideal sum == Eichler/Brandt commutation T_l^(2) theta=B_l theta.
#
# TIER: [computation] (exact over Q); [identification] for "this IS the bridge's weight-4
#       joint Hecke structure". Honest outcome either way -- residual reported as-is.
# =============================================================================

from sage.all import BrandtModule, QuadraticForm, ZZ, QQ, vector, matrix, gcd

p = 167; PREC = 50
BM = BrandtModule(p); R = BM.right_ideals(); n = len(R)

def cmat(I):                                    # rows = basis quaternions in (1,i,j,k)
    return matrix(QQ, [list(b.coefficient_tuple()) for b in I.basis()])
def tracegram(I):                               # trace form <x,y>=Trd(x conj(y)) in basis()
    b = I.basis()
    return matrix(QQ, 4, 4, [(b[r]*b[c].conjugate()).reduced_trace() for r in range(4) for c in range(4)])

TG  = [tracegram(R[i]) for i in range(n)]
gg  = [gcd(TG[i].list()) for i in range(n)]
G   = [(TG[i] / gg[i]).change_ring(ZZ) for i in range(n)]   # normalized grams (integer)
Cinv = [cmat(R[i]).inverse() for i in range(n)]

def plain_theta(Gi, prec):
    svl = QuadraticForm(ZZ, Gi).short_vector_list_up_to_length(prec)
    return [QQ(len(svl[k])) for k in range(len(svl))]
def harmonic_theta(Gi, a, prec):
    svl = QuadraticForm(ZZ, Gi).short_vector_list_up_to_length(prec)
    Ga = Gi * a; qaa = QQ(a.dot_product(Ga)); c = [QQ(0)] * prec
    for k in range(len(svl)):
        s = QQ(0)
        for x in svl[k]:
            xv = vector(ZZ, x); s += (Ga.dot_product(xv))**2 - qaa/4 * xv.dot_product(Gi * xv)
        c[k] = s
    return c
def Tl(coeffs, l, k):
    prec = len(coeffs); out = []
    for nn in range(prec):
        if l*nn >= prec: break
        out.append(coeffs[l*nn] + (l**(k-1)*coeffs[nn//l] if nn % l == 0 else 0))
    return out

def isogeny_data(l):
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
print("  Weight-4 joint Hecke (per-isogeny transport) for orbit-b -> F_4(26)")
print("=" * 74)
for l in [3, 5]:
    data = isogeny_data(l); m = (PREC // l) - 1; Bl = BM.hecke_matrix(l)
    Bcheck = matrix(ZZ, n, n); isom = True
    for i in range(n):
        for (j, F, nb) in data[i]:
            Bcheck[i, j] += 1
            if F.transpose()*TG[i]*F != nb*TG[j]: isom = False    # G2 (RAW trace grams)
    print(f"\n  l={l}:  (G1) counts==Brandt: {Bcheck==Bl}    (G2) F isometry F^T G_i F==Nrd(b)G_j: {isom}")
    # G3: d=0 plain-theta gate
    th0 = [plain_theta(G[i], PREC) for i in range(n)]
    gate = all(Tl(th0[i], l, 2)[:m] == [sum(th0[j][nn] for (j,F,nb) in data[i]) for nn in range(m)]
               for i in range(n))
    print(f"        (G3) d=0 plain-theta subideal sum == Brandt commutation: {gate}")
    if not (Bcheck==Bl and isom and gate):
        print("  *** a gate FAILED -> not trusting d=2. ***"); continue
    # d=2: transport a' = G_j^{-1} F^T G_i a  (normalized grams, consistent basis)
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
    print(f"  [d=2 TEST] per-isogeny transported subideal sum: max residual = {worst}")
    print(f"             EXACT weight-4 joint Hecke intertwining: {worst == 0}")
print("=" * 74)
