"""Exact P=251 quartic golden shell for all 69 prime-power teeth.

This is a concrete rational Brandt-matrix certificate.  It tests each
T_n against T_2 and T_3 on the full 22-state module and the four-state
golden restriction, then expresses the restricted tooth as a polynomial
of degree <4 in T_3.  It does not instantiate an all-level Lean tower or
choose a canonical pairing of the four real joint eigenlines.
"""

from sage.all import *
from pathlib import Path
from itertools import combinations
import hashlib
import json
import time


started=time.monotonic()
source=Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source=source.with_suffix("")
project=source.parents[2]
checks=[]


def check(name,condition):
    passed=bool(condition)
    checks.append({"name":name,"passed":passed})
    if not passed or not name.startswith(("tooth_","quartic_polynomial_")):
        print(("PASS " if passed else "FAIL ")+name,flush=True)
    assert passed,name


P=251
Bm=BrandtModule(P)
H=Bm.dimension()
I=identity_matrix(QQ,H)
B2=matrix(QQ,Bm.hecke_matrix(2))
B3=matrix(QQ,Bm.hecke_matrix(3))
W=matrix(QQ,Bm.hecke_matrix(P))
metric=diagonal_matrix(QQ,[QQ(1)/w for w in Bm.monodromy_weights()])
E=(B2*B2+B2-I).right_kernel()
check("Brandt_height_and_golden_dimension",H==22 and E.dimension()==4)
K=matrix(QQ,E.basis()).transpose()
metric4=K.transpose()*metric*K
check("golden_metric_positive",all(metric4[:j,:j].det()>0 for j in range(1,5)))


def restrict(T):
    R=matrix(QQ,[E.coordinate_vector(T*v) for v in E.basis()]).transpose()
    check("tooth_preserves_golden_%s"%len(checks),T*K==K*R)
    return R


G=restrict(B2)
A=restrict(B3)
IW=restrict(W)
I4=identity_matrix(QQ,4)
x=polygen(QQ,"x")
check("golden_quadratic",G*G+G==I4)
check("T3_quartic_irreducible",
      A.charpoly(x)==x**4+2*x**3-2*x**2-3*x+1 and A.charpoly(x).is_irreducible())
quartic_field=NumberField(A.charpoly(x),"z")
check("quartic_field_totally_real_and_only_two_roots_of_unity",
      quartic_field.signature()==(4,0) and quartic_field.discriminant()==725 and
      quartic_field.number_of_roots_of_unity()==2)
z=quartic_field.gen()
golden_subfield_element=1-z-z*z
quartic_autos=quartic_field.automorphisms()
check("quartic_has_golden_subfield_but_no_internal_place_exchange",
      golden_subfield_element*golden_subfield_element+golden_subfield_element==1 and
      len(quartic_autos)==2 and
      all(h(golden_subfield_element)==golden_subfield_element for h in quartic_autos) and
      quartic_field.galois_group().order()==8)
check("joint_metric_selfadjoint",G.transpose()*metric4==metric4*G and
      A.transpose()*metric4==metric4*A)
check("Fricke_minus_on_quartic_shell",W*W==I and IW==-I4 and W*B2==B2*W)

powers=[I4,A,A*A,A*A*A]
columns=matrix(QQ,16,4,lambda row,col:powers[col].list()[row])
check("quartic_power_basis_independent",columns.rank()==4)
matrix_units=[]
for i in range(4):
    for j in range(4):
        U=zero_matrix(QQ,4)
        U[i,j]=1
        matrix_units.append(U)
commutators=[U*A-A*U for U in matrix_units]
comm_map=matrix(QQ,16,16,lambda row,col:commutators[col].list()[row])
check("quartic_T3_full_rational_commutant_has_dimension_four",
      comm_map.right_kernel().dimension()==4)
check("golden_T2_is_polynomial_in_quartic_T3",G==I4-A-A*A)
support=[n for n in range(2,P+1) if len(factor(n))==1]
check("complete_prime_power_support",len(support)==69 and support[-1]==P)

rows=[]
full_tooth_matrices=[]
for n in [1]+support:
    T=matrix(QQ,Bm.hecke_matrix(n))
    full_tooth_matrices.append(T)
    check("tooth_full_commutes_T2_n%s"%n,T*B2==B2*T)
    check("tooth_full_commutes_T3_n%s"%n,T*B3==B3*T)
    R=restrict(T)
    check("tooth_restricted_commutes_T2_T3_n%s"%n,R*G==G*R and R*A==A*R)
    check("tooth_restricted_metric_selfadjoint_n%s"%n,
          R.transpose()*metric4==metric4*R)
    coeff=columns.solve_right(vector(QQ,R.list()))
    check("quartic_polynomial_represents_tooth_n%s"%n,
          sum((coeff[j]*powers[j] for j in range(4)),zero_matrix(QQ,4))==R)
    rows.append({"n":n,"kind":"identity" if n==1 else
                 ("prime" if Integer(n).is_prime() else "prime_power"),
                 "quartic_coefficients_low_to_high":[str(c) for c in coeff],
                 "restricted_charpoly":str(R.charpoly(x)),
                 "restricted_matrix":[[str(c) for c in row] for row in R.rows()]})

check("all_70_concrete_Brandt_teeth_pairwise_commute",
      all(X*Y==Y*X for X,Y in combinations(full_tooth_matrices,2)))
check("all_70_indices_accounted_for",len(rows)==70 and
      rows[0]["quartic_coefficients_low_to_high"]==["1","0","0","0"] and
      rows[-1]["n"]==P and
      rows[-1]["quartic_coefficients_low_to_high"]==["-1","0","0","0"])

inputs=[
    project/"16_riemann_hypothesis/sage/354_p251_real_golden_packet_split.sage",
    project/"04_substrate/sage/_out/216_golden_PQ_shell_sweep.json",
    project/"16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean",
    project/"16_riemann_hypothesis/lean_rh_final/RHClose/PROOF-PATH.md",
]
payload={"P":P,"height":H,"support":support,"golden_dim":4,
         "quartic_field_discriminant":int(quartic_field.discriminant()),
         "quartic_field_signature":list(map(int,quartic_field.signature())),
         "quartic_field_roots_of_unity":int(quartic_field.number_of_roots_of_unity()),
         "quartic_field_automorphisms":len(quartic_autos),
         "quartic_field_galois_closure_order":int(quartic_field.galois_group().order()),
         "rational_T3_commutant_dimension":int(comm_map.right_kernel().dimension()),
         "T2_restricted":[[str(c) for c in row] for row in G.rows()],
         "T3_restricted":[[str(c) for c in row] for row in A.rows()],
         "golden_metric":[[str(c) for c in row] for row in metric4.rows()],
         "tooth_rows":rows,
         "pairwise_full_matrix_commutators_checked":70*69//2,
         "checks":checks,"check_count":len(checks),"all_pass":all(v["passed"] for v in checks),
         "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
         "input_sha256":{str(p.relative_to(project)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
         "seconds":time.monotonic()-started,
         "scope":"Exact all-69 prime-power commutation and quartic shell representation at P=251; "
                 "no canonical real pairing, all-level Lean HeckeTower inhabitant, or RH conclusion."}
output=source.parent/"_out"/"218_p251_quartic_shell_all_teeth.json"
output.write_text(json.dumps(payload,indent=2,default=lambda v:int(v) if isinstance(v,Integer) else str(v))+"\n")
print(json.dumps({"checks":len(checks),"all_pass":payload["all_pass"],
                  "seconds":payload["seconds"],"output":str(output)}))
