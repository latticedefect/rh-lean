"""Conditional canonical-scalar pair production under the adopted Ricci clock.

This receipt tests only the local tangent model
    omega_a(rho)^2 = 3 - (lambda_a(0) + lambda_dot_a(0) rho).
It does not integrate the graph Ricci flow and is not the fixed-frequency
Hartnoll--Yang primon oscillator with omega_p = log(p).
"""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
import hashlib
import json
import io
import sys

class TeeLog:
    def __init__(self, terminal):
        self.terminal = terminal
        self.buffer = io.StringIO()
    def write(self, text):
        self.terminal.write(text)
        self.buffer.write(text)
    def flush(self):
        self.terminal.flush()

tee_log = TeeLog(sys.stdout)
sys.stdout = tee_log

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
out_dir = src.parent / '_out'
out_dir.mkdir(exist_ok=True)

checks = []
def check(name, condition):
    passed = bool(condition)
    checks.append({'name': name, 'passed': passed})
    print(('PASS ' if passed else 'FAIL ') + name)
    assert passed, name

K = QuadraticField(5, 's5')
s5 = K.gen()
RF = RealField(160)

golden = [
    ('negative_golden', (-1-s5)/2),
    ('positive_golden', (-1+s5)/2),
]

def mat2(a, b, c, d):
    return matrix(RF, [[a, b], [c, d]])

def tangent_evolution(lam0, lamdot, endpoint, steps=400):
    """RK4 fundamental matrix for qdot=p, pdot=-omega(rho)^2 q."""
    dt = endpoint / RF(steps)
    M = identity_matrix(RF, 2)
    def A(rho):
        omega2 = RF(3) - (lam0 + lamdot*rho)
        return mat2(0, 1, -omega2, 0)
    rho = RF(0)
    for _ in range(steps):
        k1 = A(rho)*M
        k2 = A(rho+dt/2)*(M+dt*k1/2)
        k3 = A(rho+dt/2)*(M+dt*k2/2)
        k4 = A(rho+dt)*(M+dt*k3)
        M += dt*(k1+2*k2+2*k3+k4)/6
        rho += dt
    return M

rows = []
for name, lam_exact in golden:
    lamdot_exact = 2*(lam_exact+3)/(9*(2*lam_exact+1))
    gamma_exact = -lamdot_exact/(4*(3-lam_exact))
    omega0 = RF(3-lam_exact).sqrt()
    lam0 = RF(lam_exact)
    lamdot = RF(lamdot_exact)
    gamma = RF(gamma_exact)

    check(name+'_positive_frequency_squared', 3-lam_exact > 0)
    check(name+'_gamma_identity', gamma_exact == -(lam_exact+3)/(18*(2*lam_exact+1)*(3-lam_exact)))

    # Initial instantaneous vacuum covariance in canonical (q,p) coordinates.
    C0 = diagonal_matrix(RF, [1/(2*omega0), omega0/2])
    check(name+'_initial_uncertainty_determinant', abs(C0.det()-RF(1)/4) < RF('1e-40'))

    samples = []
    for h_text in ['0.01', '0.005', '0.0025']:
        h = RF(h_text)
        M = tangent_evolution(lam0, lamdot, h)
        C = M*C0*M.transpose()
        omega_h = (RF(3)-(lam0+lamdot*h)).sqrt()
        number = (omega_h*C[0,0] + C[1,1]/omega_h - 1)/2
        ratio = number/(h*h)
        check(name+'_symplectic_det_'+h_text, abs(M.det()-1) < RF('1e-20'))
        check(name+'_uncertainty_det_'+h_text, abs(C.det()-RF(1)/4) < RF('1e-20'))
        samples.append({'h': h_text, 'number': str(number), 'number_over_h2': str(ratio)})

    errors = [abs(RF(s['number_over_h2'])-gamma*gamma) for s in samples]
    check(name+'_quadratic_limit_improves', errors[2] < errors[1] < errors[0])
    check(name+'_quadratic_limit_close', errors[2] < RF('2e-6'))
    rows.append({
        'mode': name,
        'lambda_exact': str(lam_exact),
        'lambda_dot_exact': str(lamdot_exact),
        'omega0': str(omega0),
        'gamma_exact': str(gamma_exact),
        'gamma': str(gamma),
        'gamma_squared': str(gamma*gamma),
        'n_second_derivative_at_zero': str(2*gamma*gamma),
        'samples': samples,
    })

# Load and hash the upstream exact Ricci tangent receipt before using it.
phase_path = out_dir / 'chemical_ricci_relationship.json'
phase_bytes = phase_path.read_bytes()
phase_data = json.loads(phase_bytes)

# Full golden two-mode tangent.  This retains the eigenbasis rotation omitted
# by treating the two instantaneous eigenvalues as independent oscillators.
saved_B = matrix(QQ, [[QQ(x) for x in row] for row in phase_data['brandt']])
saved_Tdot = matrix(QQ, [[QQ(x) for x in row] for row in phase_data['initial']['Tdot']])
saved_pidot = vector(QQ, [QQ(x) for x in phase_data['initial']['pidot']])
BM = BrandtModule(167)
check('saved_B_matches_fresh_Brandt', saved_B == matrix(QQ, BM.hecke_matrix(2)))
monodromy = diagonal_matrix(QQ, BM.monodromy_weights())
degrees = vector(QQ, [sum(saved_B.row(i)) for i in range(saved_B.nrows())])
pi0 = vector(QQ, [degrees[i]/monodromy[i,i] for i in range(saved_B.nrows())])
pi0 /= sum(pi0)
relative_pidot = diagonal_matrix(QQ, [saved_pidot[i]/pi0[i] for i in range(saved_B.nrows())])
Qdot = saved_Tdot + (relative_pidot*saved_B-saved_B*relative_pidot)/2
Vgold = matrix(QQ, 15, 2, lambda i,j:
               (int(i==4)-int(i==6)) if j==0 else (int(i==8)-int(i==7)))
Sgdot_exact = matrix(QQ, [[0, QQ(1)/3], [QQ(1)/3, QQ(2)/9]])
check('symmetric_tangent_preserves_golden_embedding', Qdot*Vgold == Vgold*Sgdot_exact)
check('symmetric_tangent_restriction_exact', Vgold.transpose()*Qdot*Vgold/2 == Sgdot_exact)
Sg0 = matrix(RF, [[0, 1], [1, -1]])
Sgdot = matrix(RF, Sgdot_exact)
K0 = 3*identity_matrix(RF, 2) - Sg0
Kdot = -Sgdot

def symmetric_modes(Kmat):
    # Sage's orthonormal eigenspaces avoid introducing a NumPy dependency in
    # the actual calculation.  Sort by omega^2, then place eigenvectors in U.
    eig = sorted(Kmat.eigenvectors_right(), key=lambda item: RF(item[0]))
    omegas2 = []
    columns = []
    for val, vectors, mult in eig:
        check('coupled_simple_eigenvalue_'+str(len(columns)), mult == 1)
        v = vector(RF, vectors[0])
        v /= v.norm()
        omegas2.append(RF(val))
        columns.append(v)
    return omegas2, matrix(RF, 2, 2, lambda i,j: columns[j][i])

omega2_0, U0 = symmetric_modes(K0)
omega0s = [v.sqrt() for v in omega2_0]
Kdot_eig = U0.transpose()*Kdot*U0
check('coupled_offdiagonal_Kdot_squared_5_over_81', abs(Kdot_eig[0,1]^2-RF(5)/81) < RF('1e-28'))
Cpair = matrix(RF, 2, 2)
for aa in range(2):
    for bb in range(2):
        Cpair[aa,bb] = Kdot_eig[aa,bb]/(2*(omega0s[aa]*omega0s[bb]).sqrt()*(omega0s[aa]+omega0s[bb]))

offdiag_sq_exact = RF(5)/(RF(324)*RF(11).sqrt()*(RF(7)+2*RF(11).sqrt()))
check('coupled_offdiagonal_pair_coefficient', abs(Cpair[0,1]^2-offdiag_sq_exact) < RF('1e-28'))

# The two diagonal entries must reproduce the gamma values above (up to the
# irrelevant sign choice of each normalized eigenvector).
for aa in range(2):
    check('coupled_diagonal_matches_gamma_'+str(aa),
          abs(Cpair[aa,aa]^2-RF(rows[1-aa]['gamma_squared'])) < RF('1e-28'))

predicted_coupled = [sum(Cpair[aa,bb]^2 for bb in range(2)) for aa in range(2)]

def coupled_evolution(endpoint, steps=600):
    dt = endpoint/RF(steps)
    M = identity_matrix(RF, 4)
    I2 = identity_matrix(RF, 2)
    Z2 = zero_matrix(RF, 2)
    def A(rho):
        Krho = K0 + rho*Kdot
        return block_matrix([[Z2, I2], [-Krho, Z2]])
    rho = RF(0)
    for _ in range(steps):
        k1 = A(rho)*M
        k2 = A(rho+dt/2)*(M+dt*k1/2)
        k3 = A(rho+dt/2)*(M+dt*k2/2)
        k4 = A(rho+dt)*(M+dt*k3)
        M += dt*(k1+2*k2+2*k3+k4)/6
        rho += dt
    return M

Cq0 = U0*diagonal_matrix(RF, [1/(2*w) for w in omega0s])*U0.transpose()
Cp0 = U0*diagonal_matrix(RF, [w/2 for w in omega0s])*U0.transpose()
Cfull0 = block_diagonal_matrix(Cq0, Cp0)
J = block_matrix([[zero_matrix(RF,2), identity_matrix(RF,2)],
                  [-identity_matrix(RF,2), zero_matrix(RF,2)]])
coupled_samples = []
for h_text in ['0.01', '0.005', '0.0025']:
    h = RF(h_text)
    M = coupled_evolution(h)
    Cfull = M*Cfull0*M.transpose()
    omega2_h, Uh = symmetric_modes(K0+h*Kdot)
    wh = [v.sqrt() for v in omega2_h]
    T = block_diagonal_matrix(Uh.transpose(), Uh.transpose())
    Ceig = T*Cfull*T.transpose()
    occupations = [(wh[a]*Ceig[a,a] + Ceig[a+2,a+2]/wh[a] - 1)/2 for a in range(2)]
    ratios = [occupations[a]/h^2 for a in range(2)]
    check('coupled_symplectic_'+h_text, max(abs(x) for x in (M.transpose()*J*M-J).list()) < RF('1e-25'))
    check('coupled_uncertainty_determinant_'+h_text, abs(Cfull.det()-RF(1)/16) < RF('1e-20'))
    coupled_samples.append({'h': h_text, 'occupations': [str(v) for v in occupations],
                            'occupation_over_h2': [str(v) for v in ratios]})

for aa in range(2):
    errs = [abs(RF(s['occupation_over_h2'][aa])-predicted_coupled[aa]) for s in coupled_samples]
    check('coupled_quadratic_limit_improves_'+str(aa), errs[2] < errs[1] < errs[0])
    check('coupled_quadratic_limit_close_'+str(aa), errs[2] < RF('3e-6'))

coupled_result = {
    'Sg': [['0','1'],['1','-1']],
    'Sg_dot': [['0','1/3'],['1/3','2/9']],
    'K': '3I-Sg',
    'K_dot': '-Sg_dot',
    'pair_creation_matrix': [[str(Cpair[i,j]) for j in range(2)] for i in range(2)],
    'offdiagonal_squared_exact': '5/(324*sqrt(11)*(7+2*sqrt(11)))',
    'offdiagonal_squared': str(offdiag_sq_exact),
    'predicted_occupation_coefficients': [str(v) for v in predicted_coupled],
    'samples': coupled_samples,
}

# A quadratic oscillator Hamiltonian changes number by 0 or 2, hence preserves
# total number parity even though it need not preserve occupation number.
cutoff = 12
a = matrix(RF, cutoff, cutoff)
for n in range(1, cutoff):
    a[n-1,n] = RF(n).sqrt()
adag = a.transpose()
Nop = adag*a
parity = diagonal_matrix(RF, [(-1)^n for n in range(cutoff)])
pair_generator = a*a + adag*adag
check('pair_generator_preserves_number_parity', pair_generator*parity == parity*pair_generator)
check('pair_generator_does_not_preserve_number', pair_generator*Nop != Nop*pair_generator)
check('vacuum_pair_matrix_element_nonzero', abs(pair_generator[2,0]-RF(2).sqrt()) < RF('1e-40'))

# Selection control: diagonal tangent coefficients for every non-photon mode
# in the saved Ricci phase-velocity receipt.  This comparison does not assert
# a solved 14-mode canonical theory or handle the moving photon zero mode.
diagonal_control = []
for item in phase_data['phase_velocities']:
    la = RF(item['lambda'])
    dl = RF(item['lambda_dot'])
    ga = -dl/(4*(3-la))
    diagonal_control.append({'lambda': str(la), 'lambda_dot': str(dl),
                             'gamma_squared': str(ga*ga), 'golden': bool(item['golden'])})
diagonal_control.sort(key=lambda row: RF(row['gamma_squared']), reverse=True)
check('selection_control_has_14_nonphoton_modes', len(diagonal_control) == 14)
golden_positive_control = next(row for row in diagonal_control
                               if row['golden'] and RF(row['lambda']) > 0)
largest_positive_wild = max((row for row in diagonal_control
                             if (not row['golden']) and RF(row['lambda']) > 0),
                            key=lambda row: RF(row['lambda']))
check('largest_positive_wild_exceeds_golden_diagonal_pair_rate',
      RF(largest_positive_wild['gamma_squared']) > RF(golden_positive_control['gamma_squared']))

payload = {
    'provenance': {
        'sage_version': SAGE_VERSION,
        'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest(),
        'assumption': 'canonical scalar H_a=1/2(p_a^2+omega_a(rho)^2 q_a^2)',
        'clock': 'adopted Ricci parameter rho',
        'frequency_model': 'local tangent only: omega^2=3-(lambda0+lambda_dot*rho)',
        'lambda_dot': '2(lambda+3)/(9(2lambda+1))',
        'scope_limit': 'not an integrated Ricci flow, not Hartnoll-Yang omega_p=log(p), and not microscopic black-hole amplitudes',
        'phase_velocity_source': str(phase_path),
        'phase_velocity_source_sha256': hashlib.sha256(phase_bytes).hexdigest(),
    },
    'golden_modes': rows,
    'coupled_golden_block': coupled_result,
    'all_nonphoton_diagonal_selection_control': diagonal_control,
    'parity_result': {
        'pair_generator_commutes_with_number_parity': True,
        'pair_generator_commutes_with_number': False,
        'vacuum_to_two_particle_matrix_element': 'sqrt(2)',
    },
    'checks': checks,
    'all_checks_passed': all(c['passed'] for c in checks),
}

json_path = out_dir / 'ricci_scalar_pair_production_test.json'
json_path.write_text(json.dumps(payload, indent=2) + '\n')
print('\nCONDITIONAL CANONICAL-SCALAR RESULTS')
for row in rows:
    print(row['mode'])
    print('  lambda_dot =', row['lambda_dot_exact'])
    print('  gamma      =', row['gamma_exact'], '=', row['gamma'])
    print('  gamma^2    =', row['gamma_squared'])
    print("  n''(0)     =", row['n_second_derivative_at_zero'])
    for sample in row['samples']:
        print('  h=%s  n=%s  n/h^2=%s' % (sample['h'], sample['number'], sample['number_over_h2']))
print('\nFULL COUPLED GOLDEN BLOCK')
print('  off-diagonal |C_+-|^2 =', coupled_result['offdiagonal_squared'])
for aa in range(2):
    print('  mode', aa, 'predicted coefficient =', coupled_result['predicted_occupation_coefficients'][aa])
for sample in coupled_samples:
    print('  h=%s  n/h^2=%s' % (sample['h'], sample['occupation_over_h2']))
print('\n14-MODE DIAGONAL SELECTION CONTROL (descending gamma^2)')
for row in diagonal_control:
    print('  lambda=%s  lambda_dot=%s  gamma^2=%s%s' %
          (row['lambda'], row['lambda_dot'], row['gamma_squared'],
           '  GOLDEN' if row['golden'] else ''))
print('  largest positive wild lambda:', largest_positive_wild['lambda'],
      'gamma^2:', largest_positive_wild['gamma_squared'])
print('  positive golden gamma^2:', golden_positive_control['gamma_squared'])
print('CHECKS', len(checks), 'ALL', payload['all_checks_passed'])
print('JSON', json_path)
sys.stdout.flush()
(out_dir / 'ricci_scalar_pair_production_test.log').write_text(tee_log.buffer.getvalue())
