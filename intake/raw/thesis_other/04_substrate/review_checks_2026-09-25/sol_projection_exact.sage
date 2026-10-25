"""Exact bounded audit of Chapter 4 §§4.4–4.5.2d projections; sage -python."""

from sage.all import *
from itertools import combinations, product
from collections import Counter, defaultdict
from pathlib import Path
import json

here=Path(__file__).resolve().parent
K=QuadraticField(5,'s')
s=K.gen()
phi=(1+s)/2
sigma=K.hom([-s],K)
R=matrix(K,[
 [1,phi,0,-1,phi,0,0,0],
 [phi,0,1,phi,0,-1,0,0],
 [0,1,phi,0,-1,phi,0,0],
 [0,0,0,0,0,0,phi**2,1/phi],
])
Rb=R.apply_map(sigma)
I4=identity_matrix(K,4)
I8=identity_matrix(K,8)
c=5+s
assert R*R.transpose()==c*I4
assert Rb*Rb.transpose()==(5-s)*I4
assert R*Rb.transpose()==0
P=R.transpose()*R/c
Pb=Rb.transpose()*Rb/(5-s)
assert P.rank()==4 and P*P==P and P+Pb==I8

roots=[]
for i,j in combinations(range(8),2):
    for a,b in product((-1,1),repeat=2):
        v=[0]*8;v[i],v[j]=a,b
        roots.append(vector(K,v))
for signs in product((-1,1),repeat=8):
    if signs.count(-1)%2==0:
        roots.append(vector(K,[K(u)/2 for u in signs]))
assert len(roots)==240 and all(v*v==2 for v in roots)
rootindex={tuple(v):i for i,v in enumerate(roots)}
images=[R*v for v in roots]
norms=[u*u for u in images]
shell=[0 if n==4 else 1 if n==4*phi**2 else -1 for n in norms]
assert Counter(shell)=={0:120,1:120}
assert len({tuple(v) for v in images})==240
assert sigma(K(4))==4 and sigma(4*phi**2)==4/phi**2
assert sigma(4*phi**2)!=4
spatial_radii={str(sh):Counter(str(sum(images[i][j]**2 for j in range(3)))
                              for i in range(240) if shell[i]==sh)
               for sh in (0,1)}
assert len(spatial_radii['0'])==len(spatial_radii['1'])==5

# Explicit sign-rule controls in the same coordinate convention.
def root2(i,j,a,b):
    v=[0]*8;v[i],v[j]=a,b
    return vector(K,v)
same_sign_inner=root2(0,5,1,1)
opposite_sign_outer=root2(0,5,1,-1)
assert (R*same_sign_inner)*(R*same_sign_inner)==4
assert (R*opposite_sign_outer)*(R*opposite_sign_outer)==4*phi**2

# Full pair census by original E8 inner product, shell relation, and exact
# projected squared distance; no 20-pair sample is used.
pairs=defaultdict(Counter)
field_norms=defaultdict(set)
examples={}
for i in range(240):
    for j in range(i+1,240):
        ip=roots[i]*roots[j]
        relation='same' if shell[i]==shell[j] else 'cross'
        diff=images[i]-images[j]
        dsq=diff*diff
        key=(int(ip),relation)
        pairs[key][str(dsq)]+=1
        examples.setdefault((key,str(dsq)),[i,j])
        field_norms[int(ip)].add(str(dsq*sigma(dsq)))
assert all((ip,'cross') not in pairs for ip in (-2,))
assert sum(pairs[(-2,'same')].values())==120

# The older five-shell map is distinct from the explicit R map.
Rf=block_matrix(K,1,2,[I4,phi*I4])
cf=1+phi**2
Pf=Rf.transpose()*Rf/cf
assert Pf!=P and matrix(K,list(R.rows())+list(Rf.rows())).rank()==8
five=Counter(str((Rf*v)*(Rf*v)) for v in roots)
assert sorted(five.values())==[24,24,24,24,144]

# Moxness/Schmidt top block and the Wick-conjugate R have matching shell
# multisets and conformal scale. Test the stronger claimed row-space identity.
gi=phi-1
Pi=matrix(K,[
 [phi,0,0,0,gi**2,0,0,0],
 [0,gi,1,0,0,-gi,1,0],
 [0,1,0,gi,0,1,0,-gi],
 [0,0,gi,1,0,0,-gi,1],
])
assert Pi*Pi.transpose()==(5-s)*I4
Ppi=Pi.transpose()*Pi/(5-s)
pi_shells=Counter(str((Pi*v)*(Pi*v)) for v in roots)
assert sorted(pi_shells.values())==[120,120]

# Direct sums of E8 root lattices have roots in one factor only: 480/720,
# with just two radial shell values under block-diagonal copies of R.
direct_sum_shell_counts={str(m):{'inner':m*120,'outer':m*120}
                         for m in (1,2,3)}
tensor_radial_shell_counts={str(m):m+1 for m in (1,2,3)}
assert all(sum(direct_sum_shell_counts[str(m)].values())==240*m
           for m in (1,2,3))
assert all(len({4*(m-k)+4*phi**2*k for k in range(m+1)})==m+1
           for m in (1,2,3))

out={
 'R_rank':int(R.rank()),'R_row_Gram_scale':str(c),
 'R_projector_rank':int(P.rank()),'R_two_shell_counts':{'4':120,'4phi2':120},
 'R_root_images_distinct':240,
 'three_row_spatial_squared_radii_by_shell':{k:dict(v) for k,v in spatial_radii.items()},
 'galois_of_shell_4':str(sigma(K(4))),
 'galois_of_shell_4phi2':str(sigma(4*phi**2)),
 'same_sign_inner_counterexample':list(map(str,same_sign_inner)),
 'opposite_sign_outer_counterexample':list(map(str,opposite_sign_outer)),
 'pair_distance_counts':{f'ip{ip}_{rel}':dict(cnt) for (ip,rel),cnt in pairs.items()},
 'pair_distance_examples':{f'ip{ip}_{rel}_{d}':ij for ((ip,rel),d),ij in examples.items()},
 'distance_field_norms_by_inner_product':{str(ip):sorted(vals) for ip,vals in field_norms.items()},
 'five_shell_map_distinct_projector':True,
 'five_shell_counts':dict(five),
 'Pi_same_row_projector_as_Rbar':bool(Ppi==Pb),
 'Pi_vs_Rbar_projector_difference_rank':int((Ppi-Pb).rank()),
 'Pi_shell_counts':dict(pi_shells),
 'direct_sum_minimal_root_shell_counts':direct_sum_shell_counts,
 'tensor_product_distinct_radial_shell_counts':tensor_radial_shell_counts,
 'E8_plus_E8_kissing':480,'E8_cubed_kissing':720,
 'Barnes_Wall_16_kissing':4320,'Leech_24_kissing':196560,
}
dest=here/'sol_projection_exact.json'
dest.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ('pair_distance_counts','pair_distance_examples')},indent=2))
