"""Exact square-root adapter on a nonorthogonal level-167 golden basis."""
from sage.all import *
from pathlib import Path
import json, hashlib

src = Path(__file__).resolve()
if src.name.endswith(".sage.py"):
    src = src.with_suffix("")
checks = []
def check(name, claim):
    assert bool(claim), name
    checks.append(name)

M = BrandtModule(167)
B = matrix(QQ, M.hecke_matrix(2))
H = B.nrows()
I = identity_matrix(QQ,H)
G = diagonal_matrix(QQ,[1/QQ(w) for w in M.monodromy_weights()])
V = (B*B+B-I).right_kernel().basis_matrix().transpose()
C = matrix(QQ,[[1,2],[0,3]])
J = V*C
N = J.transpose()*G*J
indices = [2,3,4,167]
# Rational coefficients are exact structural controls; not arithmetic weights.
A = sum(((1 if n==167 else sigma(n))*I-matrix(QQ,M.hecke_matrix(n))
         for n in indices), zero_matrix(QQ,H))
K = J.transpose()*G*A*J
Bg = N.inverse()*J.transpose()*G*B*J
check("golden_basis_dimension_two", J.ncols()==2 and J.rank()==2)
check("nonorthogonal_metric", N[0,1]!=0 and N.is_symmetric())
check("actual_golden_polynomial", Bg*Bg+Bg==identity_matrix(QQ,2))
check("weighted_golden_gram", N==Bg.transpose()*N*Bg+N*Bg)
check("carrier_metric_symmetry", G*A==A.transpose()*G and K.is_symmetric())
check("energy_and_norm_grams_do_not_commute", K*N!=N*K)
check("restricted_carrier_positive", min(matrix(AA,K).eigenvalues())>0)
check("full_carrier_embedding_energy", K==J.transpose()*G*A*J)

def root2(X):
    X=matrix(AA,X)
    check("root_input_symmetric_"+str(len(checks)), X.is_symmetric())
    check("root_input_semidefinite_"+str(len(checks)), min(X.eigenvalues())>=0)
    d=X.det().sqrt()
    R=(X+d*identity_matrix(AA,2))/(X.trace()+2*d).sqrt()
    check("root_square_exact_"+str(len(checks)), R*R==X)
    check("root_positive_"+str(len(checks)), min(R.eigenvalues())>=0)
    return R

R=root2(K)
check("energy_root_invertible", R.det()!=0)
payload_scales=[]
amin=min(matrix(AA,N.inverse()*K).eigenvalues())
for name,alpha in [("unscaled",AA(1)),("bottom_normalized",1/(8*amin))]:
    D=alpha*K-N/8
    Q=root2(D)
    S=R.inverse()*Q
    check(name+"_square_root_cancellation", R*S==Q)
    check(name+"_adapter_congruence", S.transpose()*K*S==D)
    P=PolynomialRing(AA, names=("u0","u1"))
    u=vector(P,P.gens())
    raw=J.change_ring(P)*u
    adapted=J.change_ring(P)*S.change_ring(P)*u
    lhs=adapted*G*A*adapted
    rhs=alpha*(raw*G*A*raw)-(raw*G*raw)/8
    check(name+"_symbolic_full_brandt_energy_identity", lhs==rhs)
    U=matrix(QQ,[[1,0,1],[0,1,-1]])
    check(name+"_all_cross_terms_on_test_coordinates",
          (J*S*U).transpose()*G*A*(J*S*U)==
          alpha*(J*U).transpose()*G*A*(J*U)-(J*U).transpose()*G*(J*U)/8)
    if name=="bottom_normalized":
        check("normalized_shift_has_exact_kernel", D.rank()==1)
    payload_scales.append({
        "name":name,"alpha":str(alpha),"shift_rank":int(D.rank()),
        "adapter_entries":[[str(v) for v in row] for row in S.rows()],
    })

payload={
    "all_pass":True,"checks_passed":len(checks),"checks":checks,
    "level":167,"indices":indices,"coefficients":"all one, rational structural control",
    "basis_change":[[str(v) for v in row] for row in C.rows()],
    "metric":[[str(v) for v in row] for row in N.rows()],
    "energy_gram":[[str(v) for v in row] for row in K.rows()],
    "scales":payload_scales,
    "source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),
    "scope":"Exact algebraic-number identities, including singular shifted Gram at normalized scale. No Pólya quadrature or continuum-window convergence is claimed.",
}
out=src.parent/"_out"/"golden_energy_adapter_2026_09_12.json"
out.write_text(json.dumps(payload,indent=2,default=int)+"\n")
print(json.dumps(payload,indent=2,default=int))
