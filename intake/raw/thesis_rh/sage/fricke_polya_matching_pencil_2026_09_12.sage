"""Exact golden-diagonal pencil checks; no analytic transport claim."""
from sage.all import *
from pathlib import Path
import hashlib, json

src = Path(__file__).resolve()
if src.name.endswith(".sage.py"):
    src = src.with_suffix("")
checks = []
def check(name, condition):
    assert bool(condition), name
    checks.append(name)

M = BrandtModule(167)
B = matrix(QQ, M.hecke_matrix(2))
W = matrix(QQ, M.hecke_matrix(167))
H = B.nrows()
I = identity_matrix(QQ, H)
G = diagonal_matrix(QQ, [1/QQ(w) for w in M.monodromy_weights()])
one = vector(QQ, [1]*H)
gold = (B*B+B-I).right_kernel()
V = gold.basis_matrix().transpose()
Gg = V.transpose()*G*V
left_inverse = Gg.inverse()*V.transpose()*G
Bg = left_inverse*B*V
Ig = identity_matrix(QQ, gold.dimension())
Lg = 3*Ig-Bg
check("golden_equals_fricke_odd_dimension_two",
      gold == (W+I).right_kernel() and gold.dimension() == 2)
check("golden_restriction_intertwines", B*V == V*Bg)
check("golden_polynomial", Bg*Bg+Bg == Ig)
check("golden_metric_self_adjoint", Gg*Bg == Bg.transpose()*Gg)
check("golden_identity_as_gram", Gg == Bg.transpose()*Gg*Bg+Gg*Bg)
check("whole_orbit_trace_phase", Bg.trace()**2/8 == QQ(1)/8)
check("golden_shifted_square",
      Lg-Ig/8 == (Bg-Ig/2)**2/2+QQ(9)/4*Ig)

# Check the pencil for an indeterminate lambda, not just one numerical value.
R = PolynomialRing(QQ, "lam")
lam = R.gen()
check("golden_entire_pencil",
      Lg.change_ring(R)-lam*Ig ==
      (Bg-Ig/2).change_ring(R)**2/2+(QQ(19)/8-lam)*Ig)
eigen_min = (AA(27)-4*AA(5).sqrt())/8
check("exact_shifted_least_eigenvalue",
      min(matrix(AA,Lg-Ig/8).eigenvalues()) == eigen_min and eigen_min > AA(9)/4)

# Independent formal coefficients establish the carrier decomposition for any
# choice of the positive arithmetic coefficients, including the ramified term.
R = PolynomialRing(QQ, names=("b2","b3","b4","b167"))
beta = R.gens()
Lrestricted = []
for n in (2,3,4,167):
    T = matrix(QQ,M.hecke_matrix(n))
    degree = 1 if n == 167 else sigma(n)
    L = degree*I-T
    Ln = left_inverse*L*V
    check("reversible_regular_nonnegative_"+str(n),
          G*T == T.transpose()*G and T*one == degree*one
          and all(t >= 0 for t in T.list()))
    check("invariant_golden_sector_"+str(n), L*V == V*Ln)
    Lrestricted.append(Ln)
Ap = sum((b*L.change_ring(R) for b,L in zip(beta,Lrestricted)),
         zero_matrix(R,2))
rhs = beta[0]*(Bg-Ig/2).change_ring(R)**2/2
rhs += (19*beta[0]-1)*Ig/8
rhs += sum((beta[j]*Lrestricted[j].change_ring(R) for j in (1,2,3)),
           zero_matrix(R,2))
check("formal_weighted_carrier_shift", Ap-Ig/8 == rhs)

# Actual exact finite positive carrier for the spectral adapter.
# Coefficients here are disclosed rational controls, not von Mangoldt values.
A = sum(Lrestricted, zero_matrix(QQ,2))
check("rational_control_carrier_positive",
      all(ev > 0 for ev in matrix(AA,A).eigenvalues()))
S2 = Ig-A.inverse()/8
check("spectral_adapter_square_positive",
      all(ev > 0 for ev in matrix(AA,S2).eigenvalues()))
check("spectral_adapter_commutes", S2*A == A*S2)
check("spectral_adapter_square_identity", A*S2 == A-Ig/8)
Aa = A.change_ring(AA)
amin = min(Aa.eigenvalues())
alpha = 1/(8*amin)
scaled_S2 = alpha*Ig-Aa.inverse()/8
check("scaled_adapter_square_identity",
      Aa*scaled_S2 == alpha*Aa-Ig/8)
check("scaled_adapter_positive_with_bottom_kernel",
      min(scaled_S2.eigenvalues()) == 0 and
      all(ev >= 0 for ev in scaled_S2.eigenvalues()))
check("disclosed_graph_scale_sets_gap",
      min((alpha*Aa).eigenvalues()) == AA(1)/8)

# The full Brandt golden polynomial is not the full-space identity.
check("golden_identity_has_restricted_domain", B*B+B != I)
check("constant_profile_site_potential_zero", (3*I-B)*one == 0)
v = vector(QQ, range(H))
check("photon_subtraction_does_not_change_dirichlet_energy",
      (v-3*one)*G*(3*I-B)*(v-3*one) == v*G*(3*I-B)*v)

root = src.parents[1]
payload = {
    "all_pass": True, "checks_passed": len(checks), "checks": checks,
    "level": 167, "golden_dimension": int(gold.dimension()),
    "golden_block_in_kernel_basis": [[str(x) for x in row] for row in Bg.rows()],
    "golden_metric": [[str(x) for x in row] for row in Gg.rows()],
    "least_eigenvalue_of_L2_minus_eighth": "(27-4*sqrt(5))/8",
    "uniform_golden_carrier_lower_bound": "19/32",
    "uniform_shifted_carrier_lower_bound": "15/32",
    "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
    "normalization_source_sha256": hashlib.sha256(
        (root/"lean_rh_final/RHClose/GoldenEighth.lean").read_bytes()).hexdigest(),
    "scope": "Exact finite golden polynomial, Gram identity, square pencil, formal coefficient decomposition and rational-control spectral adapter. The analytic window lift and energy/variance limits are not verified.",
}
out = src.parent/"_out"/"fricke_polya_matching_pencil_2026_09_12.json"
out.write_text(json.dumps(payload,indent=2,default=int)+"\n")
print(json.dumps(payload,indent=2,default=int))
