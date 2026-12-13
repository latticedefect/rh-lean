# Quick test (CLAUDE.md "Try it first"): the G2 genus of Coxeter's integral octonions.
# (1) Hecke degrees |K lam(p) K / K| for G2 by Macdonald's formula  q^<2rho,lam> * P_W(1/q) / P_{W_lam}(1/q),
#     for the two dominant coweights that are highest coroots (long and short);
# (2) the Satake trace on the constant function for the 7-dimensional representation of the dual group:
#     sum over the weights mu of V7 (the W-orbit of the small coweight, and 0) of q^<mu, rho>, times q^<lam, rho>;
#     compared with the degree (the zero weight of V7 should give the difference 1);
# (3) Gross's mass zeta(-1) zeta(-5) / 4 against 1/|G2(F_2)| = 1/12096.
# Run: sage -python -I scratch/g2_hecke.py
from sage.all import RootSystem, WeylGroup, QQ, PolynomialRing, bernoulli, var, prod

R = RootSystem(['G', 2])
L = R.ambient_space()
pos = L.positive_roots()
rho = sum(pos) / 2
cor = [a.associated_coroot() for a in pos]
W = L.weyl_group()

q = var('q')
PW = sum(q ** w.length() for w in W)


def stab_poincare(lam):
    return sum(q ** w.length() for w in W if w.action(lam) == lam)


def dominant(v):
    return all(v.scalar(a) >= 0 for a in L.simple_roots())


out = []
for lam in cor:
    if not dominant(lam):
        continue
    two_rho = sum(lam.scalar(a) for a in pos)
    deg = (q ** two_rho * PW.subs(q=1 / q) / stab_poincare(lam).subs(q=1 / q)).simplify_full().expand()
    orbit = {tuple(w.action(lam).to_vector()) for w in W}
    out.append((lam, two_rho, len(orbit), deg))
    print("coweight", lam, " <2rho,lam> =", two_rho, " |W lam| =", len(orbit), " degree =", deg)

# the small coweight: the one with the smaller <2 rho, lam>
lam, two_rho, norb, deg = min(out, key=lambda t: t[1])
orbit, seen = [], set()
for w in W:
    v = w.action(lam)
    t = tuple(v.to_vector())
    if t not in seen:
        seen.add(t)
        orbit.append(v)
weights = orbit + [L.zero()]
chi7 = sum(q ** (mu.scalar(rho)) for mu in weights)
sat = (q ** (lam.scalar(rho)) * chi7).expand()
print("dim V =", len(weights), " <lam, rho> =", lam.scalar(rho))
print("q^<lam,rho> * chi_V(trivial) =", sat)
print("minus the degree            =", (sat - deg).expand())
for p in [2, 3, 5, 7]:
    print("  p =", p, " degree =", deg.subs(q=p), " trace 1+p+...+p^6 =", sum(p ** j for j in range(7)))

mass = abs(bernoulli(2) / 2) * abs(bernoulli(6) / 6) / 4
g2F2 = 2 ** 6 * (2 ** 6 - 1) * (2 ** 2 - 1)
print("Gross mass |zeta(-1) zeta(-5)| / 4 =", mass, "   1/|G2(F_2)| =", QQ(1) / g2F2, "  |G2(F_2)| =", g2F2)
print("VERDICT", "positive" if (sat - deg).expand() == 1 and mass == QQ(1) / g2F2 else "negative")
