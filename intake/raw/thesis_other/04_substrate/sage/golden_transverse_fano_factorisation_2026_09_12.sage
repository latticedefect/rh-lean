"""Exact nested projection, factorisation, colour, and Fano checks; 2026-09-12."""
from sage.all import *
from itertools import combinations
from pathlib import Path
import hashlib
import json

checks = []
def check(name, condition):
    ok = bool(condition)
    checks.append({'name': name, 'passed': ok})
    print(('PASS ' if ok else 'FAIL ') + name, flush=True)
    assert ok, name

K = QuadraticField(5, 's')
s = K.gen()
p = (1+s)/2
lam = 5+s
R = matrix(K, [
    [1,p,0,-1,p,0,0,0],
    [p,0,1,p,0,-1,0,0],
    [0,1,p,0,-1,p,0,0],
    [0,0,0,0,0,0,p*p,1/p]])
S = matrix(K, [[1,0,0,0],[0,1,0,0],[0,0,1,0]])
D = matrix(K, [[1,-1,0],[1,1,-2]])
n = vector(K, [1,1,1])
P = identity_matrix(K,3)-n.column()*n.row()/3
H = R.transpose()/lam
A = D*S*R
expected = matrix(K, [
    [1-p,p,-1,-1-p,p,1,0,0],
    [1+p,p-2,1-2*p,p-1,p+2,-1-2*p,0,0]])
check('golden_relation',p*p==p+1)
check('golden_row_Gram',R*R.transpose()==lam*identity_matrix(K,4))
check('golden_rank_four',R.rank()==4)
check('right_inverse',R*H==identity_matrix(K,4))
check('transverse_rank_two',D.rank()==2)
check('transverse_kernel_is_111',D.right_kernel()==span(K,[n]))
check('transverse_row_Gram',D*D.transpose()==diagonal_matrix(K,[2,6]))
check('transverse_orthogonal_projector',D.transpose()*diagonal_matrix(K,[1/2,1/6])*D==P)
check('composite_explicit_matrix',A==expected)
check('composite_Gram',A*A.transpose()==lam*diagonal_matrix(K,[2,6]))
check('composite_rank_two',A.rank()==2)
Pi4=H*R
Pi2=A.transpose()*diagonal_matrix(K,[1/(2*lam),1/(6*lam)])*A
check('Pi4_orthogonal_projector',Pi4==Pi4.transpose() and Pi4*Pi4==Pi4 and Pi4.rank()==4)
check('Pi2_orthogonal_projector',Pi2==Pi2.transpose() and Pi2*Pi2==Pi2 and Pi2.rank()==2)
check('nested_projection',Pi4*Pi2==Pi2 and Pi2*Pi4==Pi2)
vaxis=R.transpose()*vector(K,[1,1,1,0])
vfourth=R.transpose()*vector(K,[0,0,0,1])
removed=R.right_kernel().basis()+[vaxis,vfourth]
check('six_dimensional_kernel_decomposition',span(K,removed)==A.right_kernel() and len(removed)==6)
check('removed_directions_orthogonal',vaxis*vfourth==0 and all(v*vaxis==0 and v*vfourth==0 for v in R.right_kernel().basis()))
check('factorisation_residual_zero',A*(identity_matrix(K,8)-H*R)==0)
check('factorisation_recovery',A*H==D*S)
counter=zero_matrix(K,2,8)
counter[0,6]=1;counter[1,7]=1
v=vector(K,[0,0,0,0,0,0,1,-p**3])
check('direct_projection_counterexample',R*v==0 and counter*v!=0)
check('counterexample_fails_factorisation',counter*(identity_matrix(K,8)-H*R)!=0)
check('all_three_channels_enter',all(D.column(i)!=0 for i in range(3)))
check('no_single_real_channel_factorisation',all(D.column(j)!=0 for i in range(3) for j in range(3) if j!=i))
# The complex-linear extension has two complex output dimensions (four real).
check('complex_extension_has_complex_rank_two',D.rank()==2)
Z3=zero_matrix(K,3)
I3=identity_matrix(K,3)
J=block_matrix(K,[[Z3,-I3],[I3,Z3]])
W=D.transpose().stack(zero_matrix(K,3,2))
PW=block_matrix(K,[[P,Z3],[Z3,Z3]])
check('complex_structure_squares_to_minus_identity',J*J==-identity_matrix(K,6))
check('real_transverse_plane_is_totally_real',W.augment(J*W).rank()==4)
check('real_transverse_projector_is_not_complex_linear',PW*J!=J*PW)
colour_projectors=[]
for i in range(3):
    C=zero_matrix(K,6)
    C[i,i]=1;C[i+3,i+3]=1
    colour_projectors.append(C)
check('one_colour_planes_are_complex_lines',all(C.rank()==2 and C*J==J*C and C!=PW for C in colour_projectors))

V=VectorSpace(GF(2),3)
pts=[v for v in V if v!=0]
lines={frozenset((tuple(a),tuple(b),tuple(a+b))) for a,b in combinations(pts,2)}
check('Fano_incidence_counts',len(pts)==7 and len(lines)==7)
check('Fano_three_points_per_line',all(len(L)==3 for L in lines))
partitions=[]
for center in pts:
    pairs={frozenset((tuple(x),tuple(x+center))) for x in pts if x!=center}
    flattened=[x for pair in pairs for x in pair]
    partition_ok=(len(pairs)==3 and len(flattened)==6 and len(set(flattened))==6)
    quotient=V.quotient(span(GF(2),[center]))
    check('Fano_pairs_and_quotient_'+''.join(str(x) for x in center),
          partition_ok and quotient.dimension()==2 and quotient.cardinality()==4
          and all(frozenset([tuple(center)]+list(pair)) in lines for pair in pairs))
    partitions.append({'center':list(map(int,center)), 'pairs':[[list(map(int,x)) for x in sorted(pair)] for pair in sorted(pairs,key=lambda z:sorted(z))]})

# Six real projective collinearities force a seventh triple with determinant -2.
A0=vector(QQ,[1,0,0]);B0=vector(QQ,[0,1,0]);C0=vector(QQ,[0,0,1])
D0=A0+B0;E0=A0+C0;F0=B0+C0;G0=A0+B0+C0
six=[(A0,B0,D0),(A0,C0,E0),(B0,C0,F0),(C0,D0,G0),(B0,E0,G0),(A0,F0,G0)]
check('Fano_six_real_projective_line_constraints',all(matrix(QQ,L).det()==0 for L in six))
check('Fano_seventh_real_line_obstruction',matrix(QQ,[D0,E0,F0]).det()==-2)
check('Fano_seventh_line_holds_in_characteristic_two',matrix(GF(2),[D0,E0,F0]).det()==0)

source=Path(__file__).resolve()
if source.name.endswith('.sage.py'):source=source.with_suffix('')
out=source.parent/'_out';out.mkdir(exist_ok=True)
payload={'all_pass':all(c['passed'] for c in checks),'exact_checks':int(len(checks)),
         'checks':checks,'composite_matrix':[[str(x) for x in row] for row in A.rows()],
         'kernel_basis':[[str(x) for x in row] for row in A.right_kernel().basis()],
         'Fano_partitions':partitions,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'scope':'Exact real-linear maps over Q(sqrt(5)) and finite incidence over F_2; no Kerr metric descent or physical colour-frame identification.'}
dest=out/'golden_transverse_fano_factorisation_2026_09_12.json'
dest.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':int(len(checks)),'all_pass':payload['all_pass'],'output':str(dest)}))
