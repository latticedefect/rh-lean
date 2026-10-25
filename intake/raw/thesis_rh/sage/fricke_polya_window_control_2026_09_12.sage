"""Exact signed-window control and weighted jump identity, 2026-09-12."""
from sage.all import *
from pathlib import Path
import hashlib, json

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
checks = []
def check(name, condition):
    assert bool(condition), name
    checks.append(name)

# Three translates of one compact even bump: centers -log(2),0,log(2).
coeff = {-1: QQ(-1), 0: QQ(3), 1: QQ(-1)}
corr = {d: sum(coeff[j]*coeff.get(j+d,0) for j in coeff) for d in range(3)}
check('three_bump_autocorrelation_coefficients', corr == {0:11,1:-6,2:1})
RIF = RealIntervalField(100)
delta = RIF(1)/100
check('smooth_window_fits_x_nine_halves', RIF(2).log()+delta < RIF(QQ(9)/2).log()/2)
check('shift_log_three_has_no_overlap',
      2*delta < RIF(QQ(3)/2).log() and 2*delta < RIF(QQ(4)/3).log())
check('distinct_bump_shifts_do_not_overlap', 2*delta < RIF(2).log())

F = QuadraticField(2, 'sqrt2', embedding=AA(2).sqrt())
s2 = F.gen()
module = BrandtModule(167)
B = matrix(F, module.hecke_matrix(2))
B4 = matrix(F, module.hecke_matrix(4))
I15 = identity_matrix(F,15)
G = diagonal_matrix(F,[1/QQ(w) for w in module.monodromy_weights()])
one = vector(F,[1]*15)
L2 = 3*I15-B
L4 = 7*I15-B4
check('brandt_detailed_balance', G*B == B.transpose()*G)
check('brandt_nonnegative_regular', all(x>=0 for x in B.list()) and B*one == 3*one)
check('prime_power_hecke_recursion', B4 == B*B-2*I15)
check('four_laplacian_polynomial', L4 == 6*L2-L2*L2)
K = (corr[1]/s2)*L2+(corr[2]/2)*L4
check('signed_window_exact_negative_square_identity',
      K == -3*(s2-1)*L2-L2*L2/2)
check('strict_negative_prefactor', 3*(s2-1)>0)
check('only_photon_kernel_in_base_laplacian', L2.rank()==14 and L2*one==0)
check('signed_window_operator_rank_fourteen', K.rank()==14 and K*one==0)
v = vector(F,[1,-1]+[0]*13)
witness = v*G*K*v
check('explicit_negative_quadratic_witness', witness<0)

# Symbolic graph version of WeightedJumpIdentity.weighted_jump_identity.
P = PolynomialRing(QQ, names=tuple(['phi'+str(i) for i in range(15)]+['f'+str(i) for i in range(15)]))
ph = vector(P,P.gens()[:15])
ff = vector(P,P.gens()[15:])
Dp = diagonal_matrix(P,ph)
mu = [QQ(G[i,i]) for i in range(15)]
ground_checks = []
for n in [2,3,4]:
    Tn = matrix(QQ,module.hecke_matrix(n))
    Ln = sigma(n)*identity_matrix(QQ,15)-Tn
    Gn = G.change_ring(QQ)
    vp = Dp*ff
    companion = vector(P,[ph[i]*ff[i]**2 for i in range(15)])
    left = vp*Gn*Ln*vp-ph*Gn*Ln*companion
    right = sum(mu[i]*Tn[i,j]*ph[i]*ph[j]*(ff[i]-ff[j])**2
                for i in range(15) for j in range(15))/2
    check('weighted_jump_identity_hecke_'+str(n), left==right)
    jump_matrix = Dp*Gn*Ln*Dp-diagonal_matrix(P,[ph[i]*(Gn*Ln*ph)[i] for i in range(15)])
    check('weighted_jump_matrix_constant_kernel_'+str(n), jump_matrix*vector(P,[1]*15)==0)
    check('weighted_jump_matrix_is_symmetric_'+str(n), jump_matrix.transpose()==jump_matrix)
    ground_checks.append(n)

root=src.parents[1]
inputs=[src.parent/'343_spectral_triple_reentry.sage',
        root/'lean_rh_final/RHClose/WeightedJumpIdentity.lean']
payload={
    'all_pass':True,'checks_passed':len(checks),'checks':checks,
    'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
    'input_sha256':{str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
    'window_x':'9/2','bump_half_width':'1/100','bump_amplitudes':[-1,3,-1],
    'autocorrelation_div_bump_norm':{str(k):str(v) for k,v in corr.items()},
    'operator_div_log2_bump_norm':'-3*(sqrt(2)-1)*L2 - (1/2)*L2^2',
    'negative_witness_vector':[str(x) for x in v],
    'negative_witness_form_div_log2_bump_norm':str(witness),
    'ground_state_checked_indices':ground_checks,
    'scope':'Exact extension control for the signed autocorrelation-weighted carrier; confirms receipt 343 profile restriction. Weighted jump identity is an existing algebraic identity specialized to finite Brandt operators. No conclusion against RH or the Pólya gap.'
}
out=src.parent/'_out'/'fricke_polya_window_control_2026_09_12.json'
out.write_text(json.dumps(payload,indent=2,default=int)+'\n')
print(json.dumps(payload,indent=2,default=int))
