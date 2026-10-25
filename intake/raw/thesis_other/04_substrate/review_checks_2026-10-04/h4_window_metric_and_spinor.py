"""Full E8/H4 window symmetry, Maxwell metric closure, and spinor multiplicity.

Uses the exact two-shell projection of receipt 196 and the two generators
already certified in elser_voronoi_spatial_symmetry_check.py. Adds a folded
pair of orthogonal E8-root reflections which mixes the displayed fourth axis.
All calculations are over Q(sqrt(5)); no orientation weights are fitted.
"""
from collections import Counter
from itertools import combinations
import hashlib
import json
from pathlib import Path
import time

from sage.all import QuadraticField,RootSystem,matrix,vector,identity_matrix,QQ,ZZ,SymmetricGroup,PermutationGroup,PolynomialRing

HERE=Path(__file__).resolve().parent
K=QuadraticField(5,'s5');s5=K.gen();phi=(1+s5)/2;phib=(1-s5)/2
R=matrix(K,[[1,phi,0,-1,phi,0,0,0],[phi,0,1,phi,0,-1,0,0],
            [0,1,phi,0,-1,phi,0,0],[0,0,0,0,0,0,phi**2,1/phi]])
P=matrix(K,[[1,phib,0,-1,phib,0,0,0],[phib,0,1,phib,0,-1,0,0],
            [0,1,phib,0,-1,phib,0,0],[0,0,0,0,0,0,phib**2,1/phib]])
I4=identity_matrix(K,4);I8=identity_matrix(K,8)
assert R*P.transpose()==0 and R*R.transpose()==(5+s5)*I4 and P*P.transpose()==(5-s5)*I4
Pr=R.transpose()*R/(5+s5);Pp=P.transpose()*P/(5-s5)
T=s5*(Pr-Pp)
assert all(x in QQ for x in T.list()) and T*T==5*I8
roots=sorted([tuple(K(root[i]) for i in range(8)) for root in RootSystem(['E',8]).ambient_space().roots()])
rootset=set(roots);rootvec=[vector(K,r) for r in roots];rootindex={r:i+1 for i,r in enumerate(roots)}
assert len(rootset)==240 and all(v.dot_product(v)==2 for v in rootvec)


def exterior(A,degree):
    subsets=list(combinations(range(4),degree))
    if degree==0:return matrix(K,[[1]])
    return matrix(K,[[A.matrix_from_rows_and_columns(rows,cols).det() for cols in subsets] for rows in subsets])


def invariant_symmetric_dimension(generators):
    n=generators[0].nrows();indices=list(combinations(range(n),2))+[(i,i) for i in range(n)]
    basis=[]
    for i,j in indices:
        E=matrix(K,n,n);E[i,j]=E[j,i]=1;basis.append(E)
    constraints=matrix(K,[[(g.transpose()*E*g-E)[i,j] for E in basis] for g in generators for i,j in indices])
    return constraints.ncols()-constraints.rank(),constraints.rank()


def quaternion_product(a,b):
    u,v=vector(K,a[:3]),vector(K,b[:3])
    spatial=a[3]*v+b[3]*u+u.cross_product(v)
    return tuple(spatial)+(a[3]*b[3]-u.dot_product(v),)


def field_matrix(A):
    def coefficients(x):
        c=K(x).list();c=c+[QQ(0)]*(2-len(c))
        return list(map(str,c))
    return [[coefficients(A[i,j]) for j in range(A.ncols())] for i in range(A.nrows())]


def main():
    started=time.monotonic()
    generators=[]
    for perm,signs in [((0,2,3,5,1,4),(1,1,1,-1,1,-1)),((1,2,0,4,5,3),(1,1,1,1,1,1))]:
        A=matrix(K,8,8)
        for i in range(6):A[perm[i],i]=signs[i]
        A[6,6]=A[7,7]=1;generators.append(A)
    r=vector(K,[1,0,0,0,0,0,0,1]);partner=(r+T*r)/2
    assert tuple(r) in rootset and tuple(partner) in rootset and r.dot_product(partner)==0
    folded=(I8-r.column()*r.row())*(I8-partner.column()*partner.row())
    assert folded**2==I8 and folded.det()==1
    generators.append(folded)
    physical=[];perpendicular=[];permutations=[];group=SymmetricGroup(240)
    for A in generators:
        assert A.transpose()*A==I8
        images=[tuple(A*v) for v in rootvec];assert set(images)==rootset
        O=R*A*R.transpose()/(5+s5);Q=P*A*P.transpose()/(5-s5)
        assert R*A==O*R and P*A==Q*P
        assert O.transpose()*O==I4 and Q.transpose()*Q==I4
        physical.append(O);perpendicular.append(Q)
        permutations.append(group([rootindex[v] for v in images]))
    order=PermutationGroup(permutations).order()
    assert order==14400
    assert physical[-1].det()==-1 and any(physical[-1][3,j]!=0 for j in range(3))
    n=R*r;assert n.dot_product(n)==4
    assert physical[-1]==I4-n.column()*n.row()/2
    twoforms=[exterior(O,2) for O in physical]
    scalar_dim,scalar_rank=invariant_symmetric_dimension(physical)
    photon_dim,photon_rank=invariant_symmetric_dimension(twoforms)
    assert (scalar_dim,scalar_rank)==(1,9) and (photon_dim,photon_rank)==(1,20)
    hom_dimensions=[]
    for degree in range(5):
        representations=[exterior(O,degree) for O in physical];d=representations[0].nrows()
        constraints=matrix(K,[[W[i,j]*int(mu==nu)-int(i==j)*O[nu,mu]
                              for j in range(d) for nu in range(4)]
                             for O,W in zip(physical,representations) for i in range(d) for mu in range(4)])
        hom_dimensions.append(4*d-constraints.rank())
    assert hom_dimensions==[0,1,0,0,0]
    print('PASS full H4 order',order,'scalar/Maxwell invariant dimensions',scalar_dim,photon_dim,flush=True)

    # Replay acceptance of the origin's known 120-root star with short exact certificates.
    inner=[v for v in rootvec if (R*v).dot_product(R*v)==4]
    outer=[v for v in rootvec if (R*v).dot_product(R*v)==4*phi**2]
    assert len(inner)==len(outer)==120
    largest=K(0)
    for v in outer:
        witness=Pp*v;assert P*witness==P*v
        values=[w.dot_product(witness) for w in rootvec]
        bound=max(values);largest=max(largest,bound)
        assert bound==2/s5 and bound<1
    cert_a=(1+1/s5)/2;cert_b=1/s5
    for v in inner:
        mate=(v+T*v)/2
        assert tuple(mate) in rootset and v.dot_product(mate)==0
        normal=Pp*v;assert normal==cert_a*v-cert_b*mate
        assert normal.dot_product(v)==1+1/s5 and normal.dot_product(v)>cert_a+cert_b
    dual_margin=(1+1/s5)-(cert_a+cert_b);assert dual_margin>0

    # The actual induced root-neighbor star; outer edges are fixed boundary cochains.
    vertices=[vector(K,[0]*8)]+outer;points=[R*v for v in vertices]
    adjacency=[set() for _ in vertices];edges=[]
    for i,j in combinations(range(121),2):
        if tuple(vertices[j]-vertices[i]) in rootset:
            adjacency[i].add(j);adjacency[j].add(i);edges.append((i,j))
    triangles=[(i,j,k) for i in range(121) for j in sorted(adjacency[i]) if j>i
               for k in sorted(adjacency[i]&adjacency[j]) if k>j]
    assert len(adjacency[0])==120
    pair_order=list(combinations(range(4),2));H=matrix(K,6,6);gradient=matrix(K,120,6)
    types=Counter()
    for i,j,k in triangles:
        u=points[j]-points[i];v=points[k]-points[i]
        area=vector(K,[(u[a]*v[b]-u[b]*v[a])/2 for a,b in pair_order])
        H+=area.column()*area.row()
        if i==0:
            for a in range(6):gradient[j-1,a]+=area[a];gradient[k-1,a]-=area[a]
        radii=[(points[q]-points[p]).dot_product(points[q]-points[p]) for p,q in ((i,j),(j,k),(i,k))]
        types[sum(x==4*phi**2 for x in radii)]+=1
    assert gradient==0
    constant=H[0,0];assert H==constant*identity_matrix(K,6) and constant>0
    assert constant/(5+s5)**2==345+33*s5
    radial_hessian=matrix(QQ,120,120)
    for i,j in edges:
        if i==0:continue
        radial_hessian[i-1,i-1]+=1;radial_hessian[j-1,j-1]+=1
        radial_hessian[i-1,j-1]-=1;radial_hessian[j-1,i-1]-=1
    assert radial_hessian.rank()==119
    center_moment=sum((p.column()*p.row() for p in points[1:]),matrix(K,4,4))
    assert center_moment==120*phi**2*I4
    wedge_pairing=matrix(K,6,6)
    for i,pair in enumerate(pair_order):
        complement=tuple(j for j in range(4) if j not in pair);j=pair_order.index(complement)
        seq=pair+complement;sign=(-1)**sum(seq[a]>seq[b] for a in range(4) for b in range(a+1,4))
        wedge_pairing[i,j]=sign
    assert (wedge_pairing*H)**2==constant**2*identity_matrix(K,6)
    print('PASS accepted star',len(vertices),'vertices',len(edges),'edges',len(triangles),'faces; Hodge scalar',constant,flush=True)

    # The normalized actual H4 shell is the binary icosahedral quaternion group.
    units=[tuple((R*v)/2) for v in inner];unitset=set(units)
    assert len(unitset)==120
    assert {tuple((R*v)/(2*phi)) for v in outer}==unitset
    assert all(quaternion_product(x,y) in unitset for x in units for y in units)
    conjugation_rotations=set()
    for q in units:
        inverse=tuple(-q[i] for i in range(3))+(q[3],)
        O=identity_matrix(K,4)
        for j in range(3):
            axis=tuple(K(int(i==j)) for i in range(3))+(K(0),)
            image=quaternion_product(quaternion_product(q,axis),inverse)
            for i in range(4):O[i,j]=image[i]
        conjugation_rotations.add(tuple(O.list()))
    assert len(conjugation_rotations)==60
    assert all(tuple(O.list()) in conjugation_rotations for O in physical[:2])
    counts=Counter(u[3] for u in units);characters=[]
    scalar_multiplicity=K(0);vector_multiplicity=K(0);spinor_multiplicity=K(0)
    for q in units:
        inverse=tuple(-q[i] for i in range(3))+(q[3],)
        images=[quaternion_product(quaternion_product(q,u),inverse) for u in units]
        fixed=sum(x==y for x,y in zip(units,images))
        site_character=1+fixed;chi=2*q[3]
        scalar_multiplicity+=site_character
        vector_multiplicity+=site_character*(chi**2-1)
        spinor_multiplicity+=site_character*chi**2
        if not any(row['real_coordinate']==str(q[3]) for row in characters):
            characters.append({'real_coordinate':str(q[3]),'class_size':counts[q[3]],
                               'fixed_outer_vertices':fixed,'spinor_character':str(chi)})
    scalar_multiplicity/=120;vector_multiplicity/=120;spinor_multiplicity/=120
    assert (scalar_multiplicity,vector_multiplicity,spinor_multiplicity)==(10,7,17)
    assert len(counts)==9 and counts[K(1)]==counts[K(-1)]==1
    levels=sorted(counts,key=lambda x:float(x));basis=[{'kind':'origin_scalar','squared_norm':'1'}]
    for t in levels:basis.append({'kind':'shell_scalar','time_coordinate':str(t),'squared_norm':str(counts[t])})
    for t in levels:
        if t*t!=1:
            selected=[u for u in units if u[3]==t]
            assert sum((vector(K,u[:3]) for u in selected),vector(K,[0]*3))==0
            basis.append({'kind':'radial_Pauli_vector','time_coordinate':str(t),'squared_norm':str(counts[t]*(1-t*t))})
    assert len(basis)==17
    print('PASS fundamental binary-icosahedral spinor multiplicity 17 = 10 scalar + 7 vector channels',flush=True)
    # The geometric involution has a fourth-order spin lift, as required by
    # the Clifford double cover. This is not identified with electromagnetic U(1).
    z=PolynomialRing(K,'z').gen();F=K.extension(z*z+1,'ii');ii=F.gen()
    sx=matrix(F,[[0,1],[1,0]]);sy=matrix(F,[[0,-ii],[ii,0]]);sz=matrix(F,[[1,0],[0,-1]])
    gamma=[-sy.tensor_product(p) for p in (sx,sy,sz)]+[sx.tensor_product(identity_matrix(F,2))]
    chirality=gamma[0]*gamma[1]*gamma[2]*gamma[3]
    lift=chirality*sum((F(n[j]/2)*gamma[j] for j in range(4)),matrix(F,4,4))
    assert lift*lift==-identity_matrix(F,4)
    for j in range(4):
        assert lift*gamma[j]*lift.inverse()==sum((F(physical[-1][i,j])*gamma[i] for i in range(4)),matrix(F,4,4))
    # A homogeneous deformation of the same cell has the Maxwell and Dirac
    # metric g=(F F^T)^-1 after dividing cell energy by the volume factor.
    deformation=matrix(K,[[2,1,0,0],[0,3,1,0],[0,0,2,1],[0,0,0,1]])
    metric=(deformation*deformation.transpose()).inverse()
    photon_deformed=exterior(deformation,2)*H*exterior(deformation,2).transpose()/deformation.det()
    assert photon_deformed==constant*exterior(metric.inverse(),2)/deformation.det()
    payload={'scope':'full two-shell E8/H4 Voronoi-window symmetry and a metric-compatible accepted Maxwell star',
        'parallel_projection':str(R),'perpendicular_projection':str(P),
        'folded_root_pair':[list(map(str,r)),list(map(str,partner))],
        'ambient_generators':[str(g) for g in generators],'physical_generators':[str(g) for g in physical],
        'exact_field_matrix_encoding':'each entry is [a,b] for a+b*sqrt(5)',
        'parallel_projection_exact':field_matrix(R),'perpendicular_projection_exact':field_matrix(P),
        'ambient_generators_exact':[field_matrix(g) for g in generators],
        'physical_generators_exact':[field_matrix(g) for g in physical],
        'star_Hodge_exact':field_matrix(H),'center_second_moment_exact':field_matrix(center_moment),
        'generated_group_order':int(order),'physical_mixed_generator_determinant':str(physical[-1].det()),
        'full_window_preserved_by_root_automorphisms':True,
        'scalar_symmetric_form_invariant_dimension':scalar_dim,'Maxwell_symmetric_form_invariant_dimension':photon_dim,
        'vector_to_Clifford_grade_intertwiner_dimensions':hom_dimensions,
        'origin_star':{'vertices':121,'edges':len(edges),'triangles':len(triangles),
            'outer_degrees':dict(Counter(len(adjacency[i]) for i in range(1,121))),
            'triangle_counts_by_long_edges':dict(types),'Hodge_scalar':str(constant),
            'normalized_Hodge_scalar':str(constant/(5+s5)**2),
            'affine_flux_corrector_gradient_zero':True,'radial_link_Hessian_rank':119,
            'Maxwell_metric_closure_residual':'0','Dirac_center_second_moment_scalar':str(120*phi**2),
            'strict_window_primal_margin':str(1-largest),'inner_root_dual_margin':str(dual_margin)},
        'binary_icosahedral_spinor':{'unit_group_size':120,'site_count':121,'character_classes':characters,
            'outer_shell_matches_normalized_unit_group':True,'conjugation_rotation_group_order':60,
            'earlier_spatial_generators_are_quaternion_conjugations':True,
            'scalar_orbital_multiplicity':10,'vector_orbital_multiplicity':7,'fundamental_spinor_multiplicity':17,
            'Weyl_isotypic_dimension':34,'Dirac_isotypic_dimension':68,'explicit_channel_basis':basis},
        'folded_involution_spin_lift_square':'-I4','spin_lift_vector_covariance_verified':True,
        'homogeneous_coframe_metric':'g=(F*F^T)^(-1); Maxwell H=lambda/det(F)*wedge^2(F*F^T)',
        'homogeneous_deformation_control_exact':True,
        'B2_197_operator_identification_derived':False,
        'selected_14_site_action_replaced_or_recomputed':False,
        'homogenized_operator_existence_proved':False,'Lorentzian_positive_state_constructed':False,
        'physical_C5_extracted':False,'all_exact_checks_pass':True,
        'input_sha256':{str(p.relative_to(HERE.parent)):hashlib.sha256(p.read_bytes()).hexdigest() for p in
            (HERE.parent/'sage/196_elser_sloane_projected_moment_bridge.sage',
             HERE.parent/'review_checks_2026-10-02/elser_voronoi_spatial_symmetry_check.py',
             HERE.parent/'review_checks_2026-10-02/elser_voronoi_window_certificate.py')},
        'seconds':time.monotonic()-started,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (HERE/'h4_window_metric_and_spinor.json').write_text(json.dumps(payload,indent=2)+'\n')


if __name__=='__main__':main()
