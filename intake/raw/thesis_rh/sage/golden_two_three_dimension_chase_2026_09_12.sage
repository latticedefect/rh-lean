"""Exact golden T2/T3 restrictions, phase coefficients, and local factors; 2026-09-12."""
from sage.all import *
from pathlib import Path
import json, hashlib

source = Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source = source.with_suffix('')
checks = []
spiral_rows = []
mp_rows = []
def check(label, value):
    assert bool(value), label
    checks.append(label)

R = PolynomialRing(QQ, 'u')
u = R.gen()
levels = [23, 67, 107, 167, 191, 199, 251, 383]
rows = []
for p in levels:
    module = BrandtModule(p)
    module.hecke_matrix(19, algorithm='brandt')
    B = matrix(QQ, module.hecke_matrix(2, algorithm='brandt'))
    eye = identity_matrix(QQ, B.nrows())
    G = diagonal_matrix(QQ, [1/QQ(w) for w in module.monodromy_weights()])
    J = (B*B+B-eye).right_kernel().basis_matrix().transpose()
    N = J.transpose()*G*J
    left = N.inverse()*J.transpose()*G
    k = J.ncols()
    I = identity_matrix(QQ, k)
    A = left*B*J
    check(str(p)+'_golden_polynomial', A*A+A == I)
    tooth_rows = []
    blocks = {}
    for q in prime_range(2, 20):
        T = matrix(QQ, module.hecke_matrix(q, algorithm='brandt'))
        C = left*T*J
        blocks[int(q)] = C
        label = str(p)+'_'+str(q)
        check(label+'_invariant', T*J == J*C)
        check(label+'_reversible', G*T == T.transpose()*G)
        check(label+'_commutes', A*C == C*A)
        row = {'q': int(q), 'charpoly': str(C.charpoly()),
               'matrix': [[str(x) for x in r] for r in C.rows()]}
        if k == 2:
            tr, det = C.trace(), C.det()
            phase = tr*tr/(4*q)
            factor = (identity_matrix(R,k)-u*C.change_ring(R)+q*u*u*identity_matrix(R,k)).det()
            expected = 1-tr*u+(2*q+det)*u*u-q*tr*u**3+q*q*u**4
            check(label+'_local_factor', factor == expected)
            row.update(trace=str(tr), determinant=str(det), orbit_trace_phase=str(phase),
                       inverse_edge_square=str(QQ(1)/(4*q)), local_factor=str(factor),
                       dimension_from_phase=str(2/phase) if phase else None)
        tooth_rows.append(row)
    C = blocks[3]
    swap = C == -I-A
    same = C == A
    L2, L3 = 3*I-A, 4*I-C
    check(str(p)+'_laplacian_sum_equivalence', (L2+L3 == 8*I) == swap)
    if swap:
        check(str(p)+'_golden_centered_square', (A+I/2)**2 == 5*I/4)
        check(str(p)+'_opposite_centered_parts', C+I/2 == -(A+I/2))
        check(str(p)+'_laplacian_product', L2*L3 == 14*I-A)
        check(str(p)+'_equal_weight_flatness', L2+L3 == 8*I)
    if p == 167:
        centered = 2*A+I
        check('167_centered_square', centered*centered == 5*I)
        check('167_T5_scalar', blocks[5] == -I)
        check('167_T7_shift', blocks[7] == A-2*I)
        check('167_inverse_edge_weighted_pair', L2/8+L3/12 == (19*I-A)/24)
        direct = block_diagonal_matrix([L2,L3])
        swap_blocks = block_matrix([[zero_matrix(QQ,2),I],[I,zero_matrix(QQ,2)]])
        check('167_doubled_swap_involution', swap_blocks**2 == identity_matrix(QQ,4))
        check('167_doubled_centered_anticommutation',
              swap_blocks*(direct-4*identity_matrix(QQ,4))*swap_blocks ==
              -(direct-4*identity_matrix(QQ,4)))
        check('167_summed_charpoly', (L2+L3).charpoly() == (A.charpoly().parent().gen()-8)**2)
        t = A.charpoly().parent().gen()
        check('167_direct_sum_charpoly', direct.charpoly() == (t*t-7*t+11)*(t*t-9*t+19))
        lucas = [ZZ(2),ZZ(1)]
        for j in range(2,13):
            lucas.append(lucas[-1]+lucas[-2])
        for j in range(1,13):
            trj = (A**j).trace()
            check('167_golden_power_trace_'+str(j), trj == (-1)**j*lucas[j])
            spiral_rows.append({'power':int(j),'trace':str(trj)})
        check('167_trace_square_cross_term', A.trace()**2 == (A*A).trace()+2*A.det())
    rows.append({'level':p, 'golden_dimension':k, 'T3_equals_conjugate_T2':bool(swap),
                 'T3_equals_T2':bool(same), 'teeth':tooth_rows})
    print(json.dumps({'level':p,'golden_dimension':k,'swap':bool(swap),'same':bool(same),
                      'T3_charpoly':str(C.charpoly())}, default=int), flush=True)

row167 = next(r for r in rows if r['level']==167)
check('167_swap', row167['T3_equals_conjugate_T2'])
check('167_phases', [r['orbit_trace_phase'] for r in row167['teeth'][:4]] ==
      ['1/8','1/12','1/5','25/28'])
check('167_not_reciprocal_at_5', row167['teeth'][2]['orbit_trace_phase'] !=
      row167['teeth'][2]['inverse_edge_square'])
dimensions = [{'dimension':d, 'spin_count':d//2-1, 'coefficient':str(QQ(2)/d),
               'q_from_inverse_edge':str(QQ(d)/8)} for d in [4,8,16,24,32,40,56]]
for r in dimensions:
    check('dimension_'+str(r['dimension']), QQ(r['coefficient']) == QQ(1)/(r['spin_count']+1))
spin_block = matrix(QQ, [[0,1],[-1,0]])
for d in [4,5,6,7,8,16,24,32]:
    n = (d-1)//2
    residual = d-2*n
    angular = block_diagonal_matrix([spin_block]*n+[zero_matrix(QQ,residual)])
    I = identity_matrix(QQ,d)
    leftover = I+angular*angular
    involution = 2*leftover-I
    label = 'mp_'+str(d)
    check(label+'_projector', leftover*leftover == leftover)
    check(label+'_kernel_rank', leftover.rank() == angular.right_kernel().dimension() == residual)
    check(label+'_annihilation', angular*leftover == 0)
    check(label+'_normalized_trace', leftover.trace()/d == QQ(residual)/d)
    check(label+'_involution', involution*involution == I)
    for j in [1,2,3,4]:
        check(label+'_power_on_kernel_'+str(j), leftover*(angular**j)*leftover == 0)
    mp_rows.append({'dimension':int(d),'spin_planes':int(n),'leftover_dimension':int(residual),
                    'normalized_trace':str(leftover.trace()/d)})
out = {'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
       'arithmetic':'exact rational matrices and polynomials',
       'levels':rows, 'dimension_table':dimensions, 'golden_power_traces':spiral_rows,
       'angular_momentum_projectors':mp_rows, 'checks':checks, 'check_count':len(checks),
       'scope':'Finite listed levels; no all-level, geometric transport, or RH claim.'}
target = source.parent/'_out'/'golden_two_three_dimension_chase_2026_09_12.json'
target.write_text(json.dumps(out, indent=2, default=int)+'\n')
print(json.dumps({'checks':len(checks), 'output':str(target)}), flush=True)
