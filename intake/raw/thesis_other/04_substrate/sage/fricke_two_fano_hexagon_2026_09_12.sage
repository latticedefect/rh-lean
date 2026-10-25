"""Two Fano structures, hexagonal carrier, and Fricke intertwiner, 2026-09-12."""
from sage.all import *
from pathlib import Path
from itertools import combinations, product
import json, hashlib

checks=[]
def check(name, condition):
    ok=bool(condition)
    checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

pts=sorted([tuple(v) for v in VectorSpace(GF(2),3) if v!=0])
index={v:i for i,v in enumerate(pts)}
add=lambda a,b:tuple(x+y for x,y in zip(a,b))
P=(GF(2)(0),GF(2)(0),GF(2)(1))
a=(GF(2)(1),GF(2)(0),GF(2)(0))
b=(GF(2)(0),GF(2)(1),GF(2)(0))
c=add(a,b)
tau=lambda v:P if v==P else add(v,P)
lines={frozenset((u,v,add(u,v))) for u,v in combinations(pts,2)}
image=lambda L:{frozenset(tau(v) for v in line) for line in L}
lines2=image(lines)
check('both_incidence_structures_are_Fano',len(lines)==len(lines2)==7 and
      all(sum(u in l and v in l for l in lines2)==1 for u,v in combinations(pts,2)))
check('tau_is_involution',all(tau(tau(v))==v for v in pts))
check('tau_exchanges_distinct_Fano_structures',lines2!=lines and image(lines2)==lines)
check('exactly_three_common_central_lines',len(lines.intersection(lines2))==3 and
      lines.intersection(lines2)=={l for l in lines if P in l})
T=frozenset((a,b,c));Tm=frozenset(tau(v) for v in T)
check('first_triangle_line_only_in_first_structure',T in lines and T not in lines2)
check('opposite_triangle_line_only_in_second_structure',Tm in lines2 and Tm not in lines)

Q=matrix(QQ,2,7)
for v,u in zip([a,b,c],[(1,0),(0,1),(-1,-1)]):
    Q.set_column(index[v],vector(QQ,u))
    Q.set_column(index[tau(v)],-vector(QQ,u))
Tau=matrix(QQ,7,7,lambda i,j:1 if i==index[tau(pts[j])] else 0)
Gtri=matrix(QQ,[[2,-1],[-1,2]])
check('hexagon_carrier_rank_two',Q.rank()==2)
check('antipodal_intertwining',Q*Tau==-Q)
outer=[Q.column(i) for i,v in enumerate(pts) if v!=P]
check('six_equal_radius_vertices',len({tuple(x) for x in outer})==6 and
      all(x.dot_product(Gtri*x)==2 for x in outer))
check('regular_hexagon_distance_counts',
      sorted((u-v).dot_product(Gtri*(u-v)) for u,v in combinations(outer,2))==
      [QQ(2)]*6+[QQ(6)]*6+[QQ(8)]*3)
odd111=vector(QQ,[0]*7)
for v in [a,b,c]:odd111[index[v]]=1;odd111[index[tau(v)]]=-1
check('balanced_three_pair_odd_mode_is_removed',Tau*odd111==-odd111 and Q*odd111==0)

M=BrandtModule(167);B=matrix(QQ,M.hecke_matrix(2));W=matrix(QQ,M.hecke_matrix(167))
V=matrix(QQ,15,2);V[4,0]=1;V[6,0]=-1;V[7,1]=1;V[8,1]=-1
Bg=matrix(QQ,[[0,-1],[-1,-1]])
check('actual_golden_carrier',B*V==V*Bg and W*V==-V)
F=V*Q
check('Fricke_Fano_doublet_intertwiner',F.rank()==2 and W*F==F*Tau)
check('Fricke_odd_sector_is_exactly_golden',
      (W+identity_matrix(QQ,15)).right_kernel()==
      (B*B+B-identity_matrix(QQ,15)).right_kernel())
K=QuadraticField(5,'q',embedding=AA(5).sqrt());q=K.gen()
hlo=(7-q)/2;hhi=(7+q)/2
check('golden_H_characteristic_polynomial',
      (3*identity_matrix(QQ,2)-Bg).charpoly()==polygen(QQ)**2-7*polygen(QQ)+11)
check('golden_H_ratio_is_irrational',(hhi/hlo) not in QQ)
check('harmonic_frequency_ratio_squared_is_irrational',(hhi/hlo)==(27+7*q)/22)

roots=[vector(QQ,r.to_vector()) for r in RootSystem(['E',8]).ambient_space().roots()]
frame=sum((r.column()*r.row() for r in roots),zero_matrix(QQ,8))
check('E8_root_frame_is_60_identity',len(roots)==240 and frame==60*identity_matrix(QQ,8))

zero=(GF(2)(0),)*3
pts8=[zero]+pts
idx8={v:i for i,v in enumerate(pts8)}
tau8=lambda v:zero if v==zero else tau(v)
U8=matrix(QQ,8,8,lambda i,j:1 if i==idx8[tau8(pts8[j])] else 0)
CG=matrix(GF(2),[[1]*8]+[[v[k] for v in pts8] for k in range(3)])
C=CG.row_space();CG2=CG*matrix(GF(2),U8.transpose());C2=CG2.row_space()
check('two_distinct_Hamming_codes_exchanged',C!=C2 and
      (CG2*matrix(GF(2),U8.transpose())).row_space()==C)
check('Hamming_codes_share_dimension_three',C.intersection(C2).dimension()==3)
zroots=[]
for i in range(8):
    for s in [-1,1]:
        z=vector(QQ,8);z[i]=2*s;zroots.append(z)
for word in C:
    support=[i for i in range(8) if word[i]]
    if len(support)==4:
        for signs in product([-1,1],repeat=4):
            z=vector(QQ,8)
            for i,s in zip(support,signs):z[i]=s
            zroots.append(z)
Had=block_diagonal_matrix([matrix(QQ,[[1,1],[1,-1]])]*4)
zr={tuple(z) for z in zroots};zr2={tuple(U8*z) for z in zroots}
check('first_code_roots_are_explicitly_E8',zr=={tuple(Had*r) for r in roots}
      and Had*Had.transpose()==2*identity_matrix(QQ,8))
check('orthogonal_involution_exchanges_two_E8_realizations',
      U8*U8==identity_matrix(QQ,8) and U8.transpose()*U8==identity_matrix(QQ,8)
      and len(zr)==len(zr2)==240 and zr!=zr2)
check('two_E8_realizations_share_112_roots',len(zr.intersection(zr2))==112)
F8=zero_matrix(QQ,15,1).augment(F)
check('E8_coordinate_to_Brandt_intertwiner',F8.rank()==2 and W*F8==F8*U8)

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
out=src.parent/'_out'/'fricke_two_fano_hexagon_2026_09_12.json'
payload={'checks':checks,'all_pass':all(c['passed'] for c in checks),'exact_checks':len(checks),
 'point_order':[list(map(int,v)) for v in pts], 'Q':[[str(x) for x in row] for row in Q.rows()],
 'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
 'scope':'Exact incidence doublet and rank-two parity intertwiner. No preservation of multiplication, metric, Hamiltonian, physical frequency, or spacetime reduction asserted.'}
out.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_pass':payload['all_pass'],'output':str(out)}))
