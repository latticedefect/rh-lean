"""Compress the existing H4 star Wilson rule and its actual source vertices.

2026-10-04. Exact Q(sqrt(5),i) arithmetic. Reuses the accepted star and
seventeen channel functions of h4_window_metric_and_spinor.py. The hopping
rule, m=2 and r=3 are those of the fourteen-site comparison, now evaluated
on this symmetry-complete star. This is not a replacement of its C5 action.
"""
from itertools import combinations
import hashlib
import importlib.util
import json
from pathlib import Path
import time
import numpy as np

from sage.all import (QQ, BrandtModule, PolynomialRing, diagonal_matrix, identity_matrix,
                      matrix, vector)

HERE = Path(__file__).resolve().parent
THESIS = HERE.parents[1]
source_path = HERE / 'h4_window_metric_and_spinor.py'
spec = importlib.util.spec_from_file_location('h4_prior', source_path)
prior = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
K, s5, phi = prior.K, prior.s5, prior.phi
z = PolynomialRing(K, 'z').gen()
F = K.extension(z*z+1, 'ii')
ii = F.gen()
I2, I4 = identity_matrix(F, 2), identity_matrix(F, 4)
pauli = [matrix(F, [[0,1],[1,0]]), matrix(F, [[0,-ii],[ii,0]]),
         diagonal_matrix(F, [1,-1])]
gamma = [-pauli[1].tensor_product(s) for s in pauli] + [pauli[0].tensor_product(I2)]
gamma5 = gamma[0]*gamma[1]*gamma[2]*gamma[3]


def conjugate(x):
    return sum((F(c)*(-ii)**j for j,c in enumerate(F(x).list())), F(0))


def real_part_exact(x):
    cs=F(x).list()+[K(0)]*2
    assert cs[1]==0
    return K(cs[0])


def dagger(A):
    return A.apply_map(conjugate).transpose()


def encode(A):
    def entry(x):
        cs = F(x).list()+[K(0)]*2
        out = []
        for c in cs[:2]:
            ds = K(c).list()+[QQ(0)]*2
            out.extend(str(d) for d in ds[:2])
        return out
    return [[entry(A[i,j]) for j in range(A.ncols())] for i in range(A.nrows())]


def add_block(A, i, j, B):
    for a in range(4):
        for b in range(4):
            if B[a,b]: A[4*i+a,4*j+b] += B[a,b]


def slash(v):
    return sum((F(v[a])*gamma[a] for a in range(4)), matrix(F,4,4))


def norm_squared(A):
    return real_part_exact(sum((conjugate(x)*x for x in A.list()), F(0)))


def main():
    started = time.monotonic()
    outer = [v for v in prior.rootvec if (prior.R*v).dot_product(prior.R*v)==4*phi**2]
    vertices = [vector(K,[0]*8)]+outer
    points = [prior.R*v for v in vertices]
    units = [p/(2*phi) for p in points]
    levels = sorted(set(q[3] for q in units[1:]), key=float)
    descriptors = [('origin',None)]+[('scalar',t) for t in levels]
    descriptors += [('radial',t) for t in levels if t*t!=1]
    assert len(descriptors)==17
    embedding = matrix(F,484,68,sparse=True)
    for site,q in enumerate(units):
        for a,(kind,t) in enumerate(descriptors):
            if (kind=='origin' and site==0) or (kind=='scalar' and site and q[3]==t):
                b = I2
            elif kind=='radial' and site and q[3]==t:
                b = ii*sum((F(q[j])*pauli[j] for j in range(3)),matrix(F,2,2))
            else: continue
            for chirality in range(2):
                for i in range(2):
                    for j in range(2):
                        embedding[4*site+2*chirality+i,34*chirality+2*a+j]=b[i,j]
    gram = dagger(embedding)*embedding
    norms = [gram[i,i] for i in range(68)]
    assert gram==diagonal_matrix(F,norms) and all(real_part_exact(q)>0 for q in norms)
    left = diagonal_matrix(F,[1/q for q in norms])*dagger(embedding)
    assert left*embedding==identity_matrix(F,68)
    edges = [(i,j) for i,j in combinations(range(121),2)
             if tuple(vertices[j]-vertices[i]) in prior.rootset]
    assert len(edges)==2040
    degree = [0]*121
    for i,j in edges: degree[i]+=1;degree[j]+=1
    full = matrix(F,484,484,sparse=True)
    for i,d in enumerate(degree): add_block(full,i,i,(F(2)+F(d)/4)*I4)
    edge_data = []
    for i,j in edges:
        v = points[j]-points[i]
        forward, backward = (slash(v)-3*I4)/12,(-slash(v)-3*I4)/12
        add_block(full,i,j,forward);add_block(full,j,i,backward)
        edge_data.append((i,j,v,forward,backward))
    action = full*embedding
    reduced = left*action
    assert action==embedding*reduced
    assert left*full==reduced*left
    numeric_inputs={'K':full,'embedding':embedding,'left_inverse':left}
    multiplicity = matrix(K,34,34,lambda i,j:real_part_exact(reduced[2*i,2*j]))
    assert reduced==multiplicity.change_ring(F).tensor_product(I2)
    print('PASS exact invariant Wilson carrier: 484 -> 68 = 34 x 2',flush=True)
    scalar = multiplicity[:17,:17]
    assert multiplicity[17:,17:]==scalar
    scalar_inverse = scalar.inverse()
    schur = scalar-multiplicity[:17,17:]*scalar_inverse*multiplicity[17:,:17]
    cp = schur.charpoly()
    factors = cp.factor()
    minimal = schur.minpoly()
    brandt=matrix(QQ,BrandtModule(197).hecke_matrix(2))
    assert brandt.minpoly()==brandt.charpoly() and brandt.nrows()==17
    print('Schur factor degrees',[(f.degree(),n) for f,n in factors],
          'minimal degree',minimal.degree(),flush=True)
    plusminus = reduced[:34,34:]
    minusplus = reduced[34:,:34]
    inverse_minus = scalar_inverse.change_ring(F).tensor_product(I2)

    def reduce_vertex(vertex):
        applied = vertex*embedding
        result = left*applied
        leakage = applied-embedding*result
        # Differentiate the chiral Schur complement, including its inverse.
        current = (result[:34,:34]-result[:34,34:]*inverse_minus*minusplus
                   -plusminus*inverse_minus*result[34:,:34]
                   +plusminus*inverse_minus*result[34:,34:]*inverse_minus*minusplus)
        spin_components = []
        for spin_basis in [I2]+pauli:
            spin_components.append(matrix(F,17,17,lambda i,j:
                (spin_basis*current[2*i:2*i+2,2*j:2*j+2]).trace()/2))
        assert sum((c.tensor_product(s) for c,s in zip(spin_components,[I2]+pauli)),
                   matrix(F,34,34))==current
        return {'projected_vertex':encode(result),'Schur_vertex':encode(current),
                'Schur_Pauli_components':list(map(encode,spin_components)),
                'outside_carrier_norm_squared':str(norm_squared(leakage)),
                'Schur_component_nonzero':[bool(c) for c in spin_components],
                'Schur_component_commutator_ranks':[int((c*schur-schur*c).rank()) for c in spin_components]}

    magnetic = {}
    for a,b in combinations(range(4),2):
        vertex = matrix(F,484,484,sparse=True)
        for i,j,v,forward,backward in edge_data:
            flux = (points[i][a]*points[j][b]-points[i][b]*points[j][a])/2
            add_block(vertex,i,j,ii*flux*forward)
            add_block(vertex,j,i,-ii*flux*backward)
        magnetic[f'{a}{b}'] = reduce_vertex(vertex)
        numeric_inputs[f'magnetic_{a}{b}']=vertex
        print('magnetic',a,b,'outside norm',magnetic[f'{a}{b}']['outside_carrier_norm_squared'],flush=True)

    metric_path = (THESIS/'10_sm_lagrangian/review_checks_2026-10-03'
                   /'e167_e197_static_metric_tangent_completion.json')
    metric_data = json.loads(metric_path.read_text())
    metric = {}
    for name in ('Ricci','golden_load'):
        h = matrix(K,4,4)
        rows = metric_data[name]['explicit_static_metric_spatial_perturbation']
        for i in range(3):
            for j in range(3): h[i,j]=K(rows[i][j].replace('root5','s5'))
        vertex = matrix(F,484,484,sparse=True)
        mixed = matrix(F,484,484,sparse=True)
        for i,j,v,forward,backward in edge_data:
            df = -slash(h*v)/24
            add_block(vertex,i,j,df);add_block(vertex,j,i,-df)
            xi,xj=points[i],points[j];di,dj=-h*xi/2,-h*xj/2
            area=(xi[1]*xj[2]-xi[2]*xj[1])/2
            da=(di[1]*xj[2]+xi[1]*dj[2]-di[2]*xj[1]-xi[2]*dj[1])/2
            add_block(mixed,i,j,ii*(da*forward+area*df))
            add_block(mixed,j,i,-ii*(da*backward-area*df))
        metric[name]={'h':encode(h),'vertex':reduce_vertex(vertex),
                      'mixed_F12_kernel_vertex':reduce_vertex(mixed),
                      'mixed_scope':'mixed derivative of the full Wilson kernel; its listed Schur image is the linear image of this contact only, not the complete mixed Schur derivative'}
        numeric_inputs[f'coframe_{name}']=vertex
        numeric_inputs[f'mixed_F12_{name}']=mixed
        print('coframe',name,'outside norm',metric[name]['vertex']['outside_carrier_norm_squared'],flush=True)

    r=vector(K,[1,0,0,0,0,0,0,1]);s=(r+prior.T*r)/2
    involution=prior.I8-r.column()*r.row()-s.column()*s.row()
    n=prior.R*r
    spin_lift=gamma5*slash(n/2)
    assert spin_lift*spin_lift==-I4
    index={tuple(v):i for i,v in enumerate(vertices)}
    transformed=matrix(F,484,68,sparse=True)
    for site,v in enumerate(vertices):
        destination=index[tuple(involution*v)]
        block=spin_lift*embedding[4*site:4*site+4,:]
        transformed[4*destination:4*destination+4,:]=block
    compressed_lift=left*transformed
    lift_leakage=transformed-embedding*compressed_lift
    assert full*transformed==transformed*reduced
    print('folded involution outside norm',norm_squared(lift_leakage),flush=True)
    def numerical(A):
        return np.array([[sum(complex(float(c))*1j**j for j,c in enumerate(F(x).list()))
                          for x in row] for row in A.rows()],dtype=np.complex128)
    arrays={name:numerical(A) for name,A in numeric_inputs.items()}
    archive=HERE/'h4_spinor_current_reduction_inputs.npz'
    np.savez_compressed(archive,**arrays)
    payload={'scope':'actual H4-star Wilson kernel and source compression in the existing 17-channel spinor multiplicity carrier',
        'field_encoding':'[a,b,c,d] means a+b*sqrt(5)+i*(c+d*sqrt(5))',
        'action_parameters':{'mass':2,'Wilson_r':3,'hop_denominator':12,
                             'physical_coordinates':'R_parallel*v, as in the prior star'},
        'sites':121,'edges':2040,'channels':[(k,None if t is None else str(t)) for k,t in descriptors],
        'channel_Gram_diagonal':[str(norms[2*i]) for i in range(17)],
        'free_carrier_invariant':True,'Dirac_carrier_dimension':68,'spin_multiplicity_matrix_dimension':34,
        'Wilson_multiplicity_matrix':encode(multiplicity),'fixed_mass_chiral_Schur_matrix':encode(schur),
        'fixed_mass_Schur_characteristic_polynomial':str(cp),
        'fixed_mass_Schur_factors':[[str(f),int(n)] for f,n in factors],
        'fixed_mass_Schur_minimal_polynomial':str(minimal),
        'fixed_mass_Schur_minimal_degree':int(minimal.degree()),
        'B2_197_characteristic_and_minimal_polynomial':str(brandt.charpoly()),
        'B2_197_minimal_degree':17,
        'fixed_mass_Schur_similar_to_affine_B2_197':False,
        'magnetic_sources':magnetic,'coframe_sources':metric,
        'folded_involution_projected':encode(compressed_lift),
        'folded_involution_outside_carrier_norm_squared':str(norm_squared(lift_leakage)),
        'folded_involution_transformed_carrier_free_invariant':True,
        'full_C5_or_physical_g2_extracted':False,'B2_197_identification_established':False,
        'all_exact_checks_pass':True,
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'numerical_archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),
        'numerical_array_sha256':{name:hashlib.sha256(a.tobytes()).hexdigest() for name,a in arrays.items()},
        'input_sha256':{str(p.relative_to(THESIS)):hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in (source_path,metric_path)},
        'seconds':time.monotonic()-started}
    (HERE/'h4_spinor_current_reduction.json').write_text(json.dumps(payload,indent=2)+'\n')
    print('saved complete kernel, six magnetic vertices, two coframe vertices and mixed kernel contacts',
          payload['seconds'],flush=True)


if __name__=='__main__':main()
