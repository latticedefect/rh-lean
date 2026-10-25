"""Independent rational-block replay of the H4 metric and spinor calculation.

Q(sqrt(5)) is represented as pairs of FLINT rationals and as 2x2 rational
blocks. The E8 roots are generated directly from their integer/half-integer
coordinates, independently of Sage's RootSystem implementation.
"""
from collections import Counter
from itertools import combinations,product
import hashlib
import json
from pathlib import Path
import time

from flint import fmpq,fmpq_mat
from sympy.combinatorics import Permutation,PermutationGroup

HERE=Path(__file__).resolve().parent
Z=(fmpq(0),fmpq(0));ONE=(fmpq(1),fmpq(0))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return a[0]*b[0]+5*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,c):return a[0]*c,a[1]*c
def total(values):
    out=Z
    for v in values:out=add(out,v)
    return out
def dot(a,b):return total(mul(x,y) for x,y in zip(a,b))
def decode(rows):return [[(fmpq(a),fmpq(b)) for a,b in row] for row in rows]
def field_matvec(A,v):return [total(scale(a,b) for a,b in zip(row,v)) for row in A]
def rational_blocks(A):
    out=fmpq_mat(2*len(A),2*len(A[0]))
    for i,row in enumerate(A):
        for j,(a,b) in enumerate(row):
            out[2*i,2*j]=a;out[2*i,2*j+1]=5*b
            out[2*i+1,2*j]=b;out[2*i+1,2*j+1]=a
    return out
def wedge2(A):
    pairs=list(combinations(range(4),2))
    return [[sub(mul(A[i][a],A[j][b]),mul(A[i][b],A[j][a])) for a,b in pairs] for i,j in pairs]
def invariant_dimension(generators):
    n=len(generators[0]);pairs=[(i,j) for i in range(n) for j in range(i,n)]
    rows=[]
    for g in generators:
        for a,b in pairs:
            row=[]
            for i,j in pairs:
                c=mul(g[i][a],g[j][b])
                if i!=j:c=add(c,mul(g[j][a],g[i][b]))
                if (a,b)==(i,j):c=sub(c,ONE)
                row.append(c)
            rows.append(row)
    rank=rational_blocks(rows).rank()
    assert rank%2==0
    return len(pairs)-rank//2
def qmul(a,b):
    spatial=[]
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
        spatial.append(add(add(mul(a[3],b[i]),mul(b[3],a[i])),sub(mul(a[j],b[k]),mul(a[k],b[j]))))
    return tuple(spatial)+(sub(mul(a[3],b[3]),dot(a[:3],b[:3])),)


def main():
    started=time.monotonic();path=HERE/'h4_window_metric_and_spinor.json';saved=json.loads(path.read_text())
    assert saved['source_sha256']==hashlib.sha256((HERE/'h4_window_metric_and_spinor.py').read_bytes()).hexdigest()
    for name,digest in saved['input_sha256'].items():assert hashlib.sha256((HERE.parent/name).read_bytes()).hexdigest()==digest
    roots=[]
    for i,j in combinations(range(8),2):
        for a,b in product((-1,1),repeat=2):
            v=[fmpq(0)]*8;v[i]=fmpq(a);v[j]=fmpq(b);roots.append(tuple(v))
    for signs in product((-1,1),repeat=8):
        if signs.count(-1)%2==0:roots.append(tuple(fmpq(v,2) for v in signs))
    roots=sorted(roots);lookup={r:i for i,r in enumerate(roots)};rootset=set(roots)
    R=decode(saved['parallel_projection_exact']);P=decode(saved['perpendicular_projection_exact'])
    physical=[decode(g) for g in saved['physical_generators_exact']]
    ambient=[decode(g) for g in saved['ambient_generators_exact']]
    permutations=[]
    for A,O in zip(ambient,physical):
        assert all(b==0 for row in A for a,b in row)
        AQ=fmpq_mat([[a for a,b in row] for row in A])
        images=[tuple(sum(AQ[i,j]*r[j] for j in range(8)) for i in range(8)) for r in roots]
        assert set(images)==rootset
        permutations.append(Permutation([lookup[r] for r in images]))
        assert rational_blocks(R)*rational_blocks(A)==rational_blocks(O)*rational_blocks(R)
        conjugate=[[(a,-b) for a,b in row] for row in O]
        assert rational_blocks(P)*rational_blocks(A)==rational_blocks(conjugate)*rational_blocks(P)
    order=PermutationGroup(permutations).order();assert order==14400
    scalar_dim=invariant_dimension(physical);photon_dim=invariant_dimension([wedge2(g) for g in physical])
    assert scalar_dim==photon_dim==1
    images=[field_matvec(R,r) for r in roots]
    inner=[(r,y) for r,y in zip(roots,images) if dot(y,y)==(fmpq(4),fmpq(0))]
    outer=[(r,y) for r,y in zip(roots,images) if dot(y,y)==(fmpq(6),fmpq(2))]
    assert len(inner)==len(outer)==120
    vertices=[(fmpq(0),)*8]+[r for r,y in outer]
    points=[[Z]*4]+[y for r,y in outer]
    adjacency=[set() for _ in vertices];edges=[]
    for i,j in combinations(range(121),2):
        if tuple(b-a for a,b in zip(vertices[i],vertices[j])) in rootset:
            edges.append((i,j));adjacency[i].add(j);adjacency[j].add(i)
    triangles=[(i,j,k) for i in range(121) for j in adjacency[i] if j>i for k in adjacency[i]&adjacency[j] if k>j]
    H=[[Z]*6 for _ in range(6)];gradient=[[Z]*6 for _ in range(120)];types=Counter()
    pairs=list(combinations(range(4),2))
    for i,j,k in triangles:
        u=[sub(a,b) for a,b in zip(points[j],points[i])];v=[sub(a,b) for a,b in zip(points[k],points[i])]
        area=[scale(sub(mul(u[a],v[b]),mul(u[b],v[a])),fmpq(1,2)) for a,b in pairs]
        for a in range(6):
            for b in range(6):H[a][b]=add(H[a][b],mul(area[a],area[b]))
        if i==0:
            for a in range(6):gradient[j-1][a]=add(gradient[j-1][a],area[a]);gradient[k-1][a]=sub(gradient[k-1][a],area[a])
        long_edges=0
        for a,b in ((i,j),(j,k),(i,k)):
            d=[sub(x,y) for x,y in zip(points[a],points[b])]
            long_edges+=dot(d,d)==(fmpq(6),fmpq(2))
        types[long_edges]+=1
    assert len(edges)==2040 and len(triangles)==12720
    assert all(x==Z for row in gradient for x in row)
    expected=(fmpq(12000),fmpq(4440))
    assert H==[[expected if i==j else Z for j in range(6)] for i in range(6)]
    assert H==decode(saved['star_Hodge_exact'])
    lap=fmpq_mat(120,120)
    for i,j in edges:
        if i==0:continue
        lap[i-1,i-1]+=1;lap[j-1,j-1]+=1;lap[i-1,j-1]-=1;lap[j-1,i-1]-=1
    assert lap.rank()==119
    units=[tuple(scale(a,fmpq(1,2)) for a in y) for r,y in inner];unitset=set(units)
    assert all(qmul(a,b) in unitset for a in units for b in units)
    multiplicity=Z;scalar=Z;orbital_vector=Z
    for q in units:
        inverse=tuple(neg(q[i]) for i in range(3))+(q[3],)
        conjugates=[qmul(qmul(q,u),inverse) for u in units]
        fixed=sum(a==b for a,b in zip(units,conjugates));site=1+fixed
        chi=scale(q[3],2);square=mul(chi,chi)
        multiplicity=add(multiplicity,scale(square,site));scalar=add(scalar,(fmpq(site),fmpq(0)))
        orbital_vector=add(orbital_vector,scale(sub(square,ONE),site))
    assert scale(multiplicity,fmpq(1,120))==(fmpq(17),fmpq(0))
    assert scale(scalar,fmpq(1,120))==(fmpq(10),fmpq(0))
    assert scale(orbital_vector,fmpq(1,120))==(fmpq(7),fmpq(0))
    report={'scope':'independent FLINT rational-block and coordinate replay of the full H4 result',
            'group_order':order,'scalar_invariant_dimension':scalar_dim,'Maxwell_invariant_dimension':photon_dim,
            'star_vertices':121,'star_edges':len(edges),'star_triangles':len(triangles),
            'Hodge_scalar_coefficients':[str(x) for x in expected],
            'free_link_corrector_gradient_exact_zero':True,'free_link_Hessian_rank':119,
            'fundamental_spinor_multiplicity':17,'scalar_orbital_multiplicity':10,'vector_orbital_multiplicity':7,
            'triangle_counts_by_long_edges':dict(types),'all_checks_pass':True,'seconds':time.monotonic()-started,
            'input_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (HERE/'check_h4_window_metric.json').write_text(json.dumps(report,indent=2)+'\n')
    print('PASS independent H4/root/window intertwining, invariant metrics and all star fluxes')
    print('PASS independent 17-channel spinor count; seconds',report['seconds'])


if __name__=='__main__':main()
