"""Exact projection/transport test, not a derived microscopic connection.

Projection matrices: receipt 196. Frame-transport prescription: receipt 190
and the telescoping extension in receipt 203. The frames used here are a
specified proper-cubic gauge on the 12 D3 contact directions embedded in E8.
No acceptance window, eversion dynamics, or RH energy is invented.
"""
from sage.all import *
from itertools import combinations, permutations, product
from pathlib import Path
import json

K = QuadraticField(5, 's5', embedding=AA(5).sqrt())
s5 = K.gen()
phi = (1+s5)/2
phib = (1-s5)/2
I4, I8 = identity_matrix(K, 4), identity_matrix(K, 8)
checks = []
def check(name, condition):
    ok = bool(condition)
    checks.append(dict(name=name, passed=ok))
    if not ok:
        raise AssertionError(name)

def es(a):
    return matrix(K, [[1,a,0,-1,a,0,0,0],
        [a,0,1,a,0,-1,0,0], [0,1,a,0,-1,a,0,0],
        [0,0,0,0,0,0,a*a,1/a]])

maps = {
    'elser_sloane': (es(phi), es(phib)),
    'five_shell': (block_matrix([[I4, phi*I4]]),
                   block_matrix([[I4, phib*I4]])),
    'coordinate_control': (block_matrix([[I4, zero_matrix(K,4)]]),
                            block_matrix([[zero_matrix(K,4), I4]]))}

sites3 = sorted(set(permutations((0,1,1))) |
                set(permutations((0,1,-1))) |
                set(permutations((0,-1,-1))))
sites = [vector(K, list(v)+[0]*5) for v in sites3]
edges = [ij for ij in combinations(range(12),2)
         if sites[ij[0]].dot_product(sites[ij[1]]) == 1]
adj = {i:set() for i in range(12)}
for i,j in edges:
    adj[i].add(j); adj[j].add(i)
check('twelve_D3_contacts_with_24_edges', len(sites)==12 and len(edges)==24)
check('all_contact_edges_are_E8_roots',
      all((sites[j]-sites[i]).norm()**2 == 2 for i,j in edges))

triangles = [list(t) for t in combinations(range(12),3)
             if all(j in adj[i] for i,j in combinations(t,2))]
squares = []
for subset in combinations(range(12),4):
    if all(len(adj[i].intersection(subset))==2 for i in subset):
        order=[subset[0]]
        while len(order)<4:
            order.append(min(adj[order[-1]].intersection(subset)-set(order)))
        squares.append(order)
check('eight_triangles_six_squares',len(triangles)==8 and len(squares)==6)

rotations=[]
for perm in permutations(range(3)):
    for signs in product((-1,1),repeat=3):
        g=zero_matrix(K,3)
        for i in range(3): g[perm[i],i]=signs[i]
        # E8 half-roots require an even number of coordinate sign changes.
        if g.det()==1 and prod(signs)==1: rotations.append(g)
rotations.sort(key=lambda g:tuple(g.list()))
base=vector(K,sites3[0])
frames=[]
for i,v in enumerate(sites3):
    g=identity_matrix(K,3) if i==0 else next(g for g in rotations if g*base==vector(K,v))
    frames.append(block_diagonal_matrix(g,identity_matrix(K,5)))
check('frames_are_proper_E8_lattice_symmetries',
      all(g.transpose()*g==I8 and g.det()==1 for g in frames))
e8_roots={tuple(r.to_vector()) for r in RootSystem(['E',8]).ambient_space().roots()}
check('frames_preserve_all_240_E8_roots',
      all(tuple(g*vector(K,r)) in e8_roots for g in frames for r in e8_roots))

loops=[('triangle',v) for v in triangles]+[('square',v) for v in squares]
loops += [('backtrack',[i,j]) for i,j in edges]
results={}
for name,(R,S) in maps.items():
    cp=(R*R.transpose())[0,0]; cq=(S*S.transpose())[0,0]
    check(name+'_orthogonal_conformal_rows',R*R.transpose()==cp*I4 and
          S*S.transpose()==cq*I4 and R*S.transpose()==0)
    B=R.stack(S); Binv=B.inverse()
    P=R.transpose()*R/cp; Q=S.transpose()*S/cq
    check(name+'_complementary_projectors',P+Q==I8 and P*Q==0)
    rows=[]
    for k,(kind,vertices) in enumerate(loops):
        cycle=vertices+[vertices[0]]
        ts=[frames[j]*frames[i].transpose() for i,j in zip(cycle,cycle[1:])]
        full=I8
        split_full=I8
        compressed=I4
        blocks=[]
        for T in ts:
            full=T*full
            split=B*T*Binv
            split_full=split*split_full
            compressed=split[:4,:4]*compressed
            blocks.append(split)
        check(name+'_full_loop_'+str(k),full==I8 and split_full==I8)
        displacement=sum((sites[j]-sites[i] for i,j in zip(cycle,cycle[1:])),vector(K,8))
        check(name+'_position_loop_'+str(k),displacement==0 and R*displacement==0 and S*displacement==0)
        # Expand all intermediate sector choices, with physical start and end.
        branch_sum=zero_matrix(K,4)
        for middle in product((0,1),repeat=len(ts)-1):
            sectors=(0,)+middle+(0,)
            path=I4
            for idx,T in enumerate(blocks):
                a,b=sectors[idx],sectors[idx+1]
                path=T[4*b:4*b+4,4*a:4*a+4]*path
            branch_sum+=path
        check(name+'_all_sector_paths_'+str(k),branch_sum==I4)
        # Physical compression is an orthogonal contraction after scalar
        # row normalization. Check PSD exactly using all principal minors.
        loss=I4-compressed.transpose()*compressed
        psd=all(loss.matrix_from_rows_and_columns(ii,ii).det()>=0
                for n in range(1,5) for ii in combinations(range(4),n))
        check(name+'_compressed_no_norm_growth_'+str(k),psd)
        rows.append(dict(kind=kind,vertices=vertices,
            compressed_is_identity=bool(compressed==I4),
            compressed_is_minus_identity=bool(compressed==-I4),
            determinant=str(compressed.det()),
            determinant_negative=bool(compressed.det()<0),
            discarded_branch_correction=str(I4-compressed),
            frobenius_identity_defect=float(sum(x*x for x in (I4-compressed).list()))))
    faces=[row for row in rows if row['kind']!='backtrack']
    results[name]=dict(face_loops=len(faces),
        face_compressed_mismatches=sum(not r['compressed_is_identity'] for r in faces),
        face_minus_identity=sum(r['compressed_is_minus_identity'] for r in faces),
        face_negative_determinants=sum(r['determinant_negative'] for r in faces),
        backtrack_mismatches=sum(not r['compressed_is_identity'] for r in rows if r['kind']=='backtrack'),
        loops=rows)

# Existing two-channel transport permits either sign on a link. Such signs
# have their own holonomy, which a linear coordinate split cannot remove.
signed_cycle=triangles[0]+[triangles[0][0]]
signed=[frames[j]*frames[i].transpose() for i,j in zip(signed_cycle,signed_cycle[1:])]
signed[0]=-signed[0]  # Use the same minus sign for the reverse edge.
H=I8
for T in signed: H=T*H
check('imposed_negative_holonomy_is_negative_in_8D',H==-I8)
for name,(R,S) in maps.items():
    B=R.stack(S)
    check(name+'_negative_holonomy_survives_full_coordinate_split',B*H*B.inverse()==-I8)

out=Path(__file__).resolve().parent/'_out'/'elser_sloane_transport_loop_test_2026_09_13.json'
payload=dict(checks=checks,all_pass=all(c['passed'] for c in checks),
    checks_total=len(checks),sites=sites3,results=results,
    scope='Specified pure-frame transport on the D3 contact motif; no physical acceptance window or dynamical connection supplied.')
out.write_text(json.dumps(payload,indent=2,default=lambda obj:int(obj))+'\n')
print(json.dumps(dict(checks_total=len(checks),all_pass=payload['all_pass'],
    results={name:{k:v for k,v in result.items() if k!='loops'} for name,result in results.items()}),indent=2))
print(str(out))
