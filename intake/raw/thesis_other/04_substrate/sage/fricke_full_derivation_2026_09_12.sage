"""Exact Fricke block elimination and coherent-state conditions, 2026-09-12."""
from sage.all import *
from pathlib import Path
import hashlib, json

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
base = src.parent
checks = []
def check(name, condition):
    assert bool(condition), name
    checks.append(name)

inputs = {}
for stem in ['fricke_chiral_lift', 'fricke_dirac_cell_action',
             'fricke_existing_phase_match', 'fricke_chemical_action_match']:
    p = base / '_out' / (stem + '_2026_09_12.json')
    data = json.loads(p.read_text())
    source = base / (stem + '_2026_09_12.sage')
    check(stem + '_source_receipt_matches', data.get('all_pass', True) and
          data['checks_passed'] == len(data['checks']) and
          data['source_sha256'] == hashlib.sha256(source.read_bytes()).hexdigest())
    inputs[p.name] = hashlib.sha256(p.read_bytes()).hexdigest()

module = BrandtModule(167)
B = matrix(QQ, module.hecke_matrix(2))
G = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])
W15 = matrix(QQ, module.hecke_matrix(167))
active = [4, 7, 6, 8]
rest = [i for i in range(15) if i not in active]
A = B.matrix_from_rows_and_columns(active, active)
C = B.matrix_from_rows_and_columns(rest, rest)
L = B.matrix_from_rows_and_columns(active, rest)
K = B.matrix_from_rows_and_columns(rest, active)
Gc = G.matrix_from_rows_and_columns(rest, rest)
I2 = identity_matrix(QQ, 2)
I4 = identity_matrix(QQ, 4)
I11 = identity_matrix(QQ, 11)
X = matrix(QQ, [[0, 1], [1, 0]])
Z = diagonal_matrix(QQ, [1, -1])
Q = Z.tensor_product(I2)
T = matrix(QQ, [[0, 1], [1, 1]])
W = X.tensor_product(I2)
odd = block_matrix([[I2], [-I2]])
even = block_matrix([[I2], [I2]])
check('weighted_block_adjoint', L == K.transpose() * Gc and Gc*C == C.transpose()*Gc)
check('active_hopping_and_golden_polynomial', A == X.tensor_product(T) and T*T-T == I2)
check('odd_subspace_invariant', A*odd == -odd*T and K*odd == 0)
check('even_exits_rank_two', (K*even).rank() == 2)

R = PolynomialRing(QQ, 'z')
z = R.gen()
F = R.fraction_field()
resolvent = (z*I11-C).change_ring(F).inverse()
Sigma = L * resolvent * K
check('environment_inverse_identity', (z*I11-C)*resolvent == I11)
check('self_energy_is_symmetric', Sigma.transpose() == Sigma)
check('self_energy_annihilates_odd_carrier', Sigma*odd == 0)
M = Sigma[:2, :2]
check('self_energy_has_even_block_form', Sigma == block_matrix([[M, M], [M, M]]))
check('golden_channels_mix_in_environment', Sigma*A != A*Sigma)
check('zero_frequency_environment_invertible', (3*I11-C).det() != 0)
Sigma3 = Sigma.apply_map(lambda f: QQ(f(3)))
Rnu = PolynomialRing(QQ, 'nu')
nu = Rnu.gen()
Schur3 = (3*I4-A-Sigma3).change_ring(Rnu)-nu*Q
det3 = (3*I11-C).det()*Schur3.det()
check('full_zero_energy_determinant_from_exact_schur',
      det3 == 36*nu**2*(29*nu**2-165))
Kplus = 3*I2-T-2*Sigma3[:2,:2]
Kminus = 3*I2+T
check('zero_energy_even_block_is_rank_one_laplacian',
      Kplus == QQ(33)/29*matrix(QQ,[[1,-1],[-1,1]]))
check('zero_energy_odd_block', Kminus == matrix(QQ,[[3,1],[1,4]]))
Fcrit = QuadraticField(4785, 'root4785')
critical = Fcrit.gen()/29
ec = vector(Fcrit,[2,-3])
oc = critical*vector(Fcrit,[1,-1])
va = even*ec+odd*oc
vc = (3*I11-C).inverse()*K*va
vfull = vector(Fcrit,15)
for pos, idx in enumerate(active):
    vfull[idx] = va[pos]
for pos, idx in enumerate(rest):
    vfull[idx] = vc[pos]
Q15 = diagonal_matrix(QQ,[1 if i in [4,7] else -1 if i in [6,8] else 0 for i in range(15)])
check('critical_parameter_is_exact', critical**2 == QQ(165)/29)
check('critical_active_parities_solve_both_blocks',
      Kplus*ec-critical*oc == 0 and Kminus*oc-critical*ec == 0)
check('critical_state_solves_full_fifteen_cell_equation',
      (3*identity_matrix(Fcrit,15)-B-critical*Q15)*vfull == 0)

# General block elimination, without computing the full rational inverse.
P = PolynomialRing(F, 'q')
q = P.gen()
Haa = z*I4-A-q*Q
Hcc = (z*I11-C).change_ring(P)
full = block_matrix([[Haa, -L], [-K, Hcc]])
elim = block_matrix([[I4, zero_matrix(P,4,11)],
                     [resolvent*K, I11]])
tri = block_matrix([[Haa-Sigma, -L], [zero_matrix(P,11,4), Hcc]])
check('full_symbolic_block_elimination', full*elim == tri)
check('block_eliminator_unit_determinant', elim.det() == 1)

# Exact Bloch projectors avoid choosing square roots for state amplitudes.
CF = QQbar
ii = CF(-1).sqrt()
root2, root3 = CF(2).sqrt(), CF(3).sqrt()
Xc = X.change_ring(CF)
Yc = matrix(CF, [[0,-ii],[ii,0]])
Zc = Z.change_ring(CF)
I2c = I2.change_ring(CF)
rho111 = (I2c+(Xc+Yc+Zc)/root3)/2
H111 = (Xc+Yc+Zc)/root2
E111 = (CF(3)/2).sqrt()
check('coherent_111_projector', rho111*rho111 == rho111 and rho111.trace() == 1)
check('111_state_is_exact_eigenstate_at_stated_bias', H111*rho111 == E111*rho111)
check('111_population_ratio', rho111[0,0]/rho111[1,1] == 2+root3)
rot = diagonal_matrix(CF, [CF.zeta(16)**(-1), CF.zeta(16)])
Hquarter = rot*H111*rot.conjugate_transpose()
check('same_state_in_quarter_phase_frame', Hquarter == Yc+Zc/root2)
rhoquarter = rot*rho111*rot.conjugate_transpose()
check('quarter_phase_state_remains_stationary', Hquarter*rhoquarter == E111*rhoquarter)
check('quarter_phase_population_preserved', rhoquarter.diagonal() == rho111.diagonal())
check('fixed_bias_limits_flip_probability', QQ(1)/(1+QQ(1)/2) == QQ(2)/3)

payload = {
    'all_pass': True, 'checks_passed': len(checks), 'checks': checks,
    'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest(),
    'input_receipt_sha256': inputs, 'active_order': active, 'complement_order': rest,
    'complement_characteristic_polynomial': str((z*I11-C).det()),
    'self_energy_two_by_two': [[str(x) for x in row] for row in M.rows()],
    'self_energy_at_z3': [[str(x) for x in row] for row in Sigma3.rows()],
    'complement_determinant_at_z3': str((3*I11-C).det()),
    'full_zero_energy_determinant': str(det3),
    'critical_parameter': str(critical),
    'critical_full_zero_vector': [str(x) for x in vfull],
    'scope': 'Exact finite Brandt elimination and conditional active-carrier Bloch state. No shell-to-spinor or Kerr metric identification is asserted.'
}
out = base/'_out'/'fricke_full_derivation_2026_09_12.json'
out.write_text(json.dumps(payload, indent=2, default=int)+'\n')
print(json.dumps(payload, indent=2, default=int))
