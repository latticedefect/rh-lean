from sage.all import *

# 1. Brandt module at 167: T2, T3 eigenvalues; Tr p6; Frobenius-odd/golden plane; w-signs
B = BrandtModule(167)
T2 = B.hecke_matrix(2)
T3 = B.hecke_matrix(3)
print("dim Brandt", B.dimension())
cp2 = T2.charpoly(); print("charpoly T2 factor", cp2.factor())
ev2 = sorted([abs(r) for r, m in T2.charpoly().roots(RDF) for _ in range(m)])
print("T2 eigen abs (sorted):", [round(x, 5) for x in ev2])
ev3 = sorted([r for r, m in T3.charpoly().roots(RDF) for _ in range(m)])
print("T3 eigen:", [round(x, 4) for x in ev3])
print("2*sqrt(3)=", 2*sqrt(3.0), " max cusp T3 =", max(abs(x) for x in ev3 if abs(x - 4) > 1e-6))

# Tr of Hecke harmonic p_k with p_0=1, p_1=B, p_{k+1}=B p_k - q p_{k-1} (T_{2^k})
def heckeharm(M, q, k):
    P0 = identity_matrix(QQ, M.nrows()); P1 = M
    if k == 0: return P0
    for _ in range(k-1):
        P0, P1 = P1, M*P1 - q*P0
    return P1
for p in [163, 167, 173, 181]:
    Bp = BrandtModule(p).hecke_matrix(2)
    tr = [heckeharm(Bp, 2, k).trace() for k in range(1, 7)]
    print(p, "Tr T_{2^k}, k=1..6:", tr, " vacuum sigma1(64)=", sigma(64))
# Ihara-Bass NB6 per GapSurvival: p6 - p4
print("Tr(p6 - p4) at 167:", heckeharm(T2,2,6).trace() - heckeharm(T2,2,4).trace())

# 2. Weight-2 newforms at 167, Atkin-Lehner signs and genus of X0(167)+
S = CuspForms(Gamma0(167), 2).newforms('a')
for f in S:
    K = f.hecke_eigenvalue_field()
    print("newform deg", K.degree(), "AL sign (w_167):", f.atkin_lehner_eigenvalue(167) if hasattr(f, 'atkin_lehner_eigenvalue') else None)
M = ModularSymbols(Gamma0(167), 2, sign=1).cuspidal_subspace()
W = M.atkin_lehner_operator(167).matrix()
print("dim S2 w=+1 (genus X0(167)+):", (W - 1).kernel().dimension(), " w=-1:", (W + 1).kernel().dimension())

# 3. weight 4 at 167
S4 = CuspForms(Gamma0(167), 4)
print("dim S4(167) =", S4.dimension())
for f in S4.newforms('b'):
    print(" wt4 orbit deg", f.hecke_eigenvalue_field().degree(), "w_167 =", f.atkin_lehner_eigenvalue(167))
