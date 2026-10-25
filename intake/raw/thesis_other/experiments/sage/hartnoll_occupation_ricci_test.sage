"""Twisted oscillator moments and Ricci-induced response; 2026-09-06."""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
import json, hashlib

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
out = src.parent / '_out'
out.mkdir(exist_ok=True)
checks = []
data = {'sage': SAGE_VERSION, 'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest()}
def check(name, value):
    value = bool(value)
    checks.append({'name': name, 'passed': value})
    print(('PASS ' if value else 'FAIL ') + name, flush=True)
    assert value, name

R = PolynomialRing(QQ, names=('x','z'))
x,z = R.gens()
F = R.fraction_field()
Z = F(1)/((1-x*z)*(1-x/z))
np = x*z/(1-x*z)
nm = (x/z)/(1-x/z)
check('total_number_log_derivative', x*Z.derivative(x)/Z == np+nm)
check('charge_log_derivative', z*Z.derivative(z)/Z == np-nm)
check('plus_phase_response', z*np.derivative(z) == np*(1+np))
check('minus_phase_response', z*nm.derivative(z) == -nm*(1+nm))
check('charge_character_partition', Z == (1+x*z/(1-x*z)+(x/z)/(1-x/z))/(1-x*x))
check('charge_distribution_normalization', ((1-x)/(1+x))*(1+2*x/(1-x)) == 1)

L = PolynomialRing(QQ, names=('u','lam'))
u,lam = L.gens()
FL = L.fraction_field()
den = 1-u*lam+2*u*u
ZL = FL(1)/den
NL = (u*lam-4*u*u)/den
check('weight_two_total_number', u*ZL.derivative(u)/ZL == NL)
check('weight_two_number_susceptibility', NL.derivative(lam) == u*(1-2*u*u)/den**2)
check('local_free_energy_lambda_derivative', -ZL.derivative(lam)/ZL == -u/den)

K = QuadraticField(5,'s5')
s5=K.gen()
uu=QQ(1)/10
rows=[]
CC=ComplexField(200)
RR=RealField(200)
xx=RR(2).sqrt()/10
beta=-xx.log()/RR(2).log()
for name,la in [('negative_golden',(-1-s5)/2),('positive_golden',(-1+s5)/2)]:
    dl=2*(la+3)/(9*(2*la+1))
    de=1-uu*la+2*uu*uu
    nv=(uu*la-4*uu*uu)/de
    dn=uu*(1-2*uu*uu)*dl/de**2
    angle=(RR(la)/(2*RR(2).sqrt())).arccos()
    angle_dot=-RR(dl)/(8-RR(la)**2).sqrt()
    phase=CC(0,angle).exp()
    plus=CC(xx)*phase/(1-CC(xx)*phase)
    minus=CC(xx)/phase/(1-CC(xx)/phase)
    check(name+'_pair_matches_exact_number', abs(plus+minus-CC(nv)) < RR('1e-55'))
    check(name+'_twisted_charge_is_imaginary', abs((plus-minus).real()) < RR('1e-55'))
    check(name+'_individual_number_is_nonreal', abs(plus.imag()) > RR('1e-5'))
    Zsum=CC(0); Nsum=CC(0)
    for m in range(51):
        for n in range(51):
            wt=CC(xx)**(m+n)*phase**(m-n)
            Zsum+=wt
            Nsum+=(m+n)*wt
    check(name+'_direct_fock_trace_number', abs(Nsum/Zsum-CC(nv)) < RR('1e-38'))
    check(name+'_direct_fock_trace_partition', abs(Zsum-CC(1/de)) < RR('1e-40'))
    for h in [RR('1e-8'),RR('5e-9')]:
        def nphase(t):
            return 2*xx*(t.cos()-xx)/(1-2*xx*t.cos()+xx*xx)
        fd=(nphase(angle+h*angle_dot)-nphase(angle-h*angle_dot))/(2*h)
        check(name+'_ricci_number_response_'+str(h),abs(fd-RR(dn)) < RR('1e-17'))
    free_theta=2*xx*angle.sin()/(beta*RR(de))
    check(name+'_unconstrained_phase_free_energy_slope_positive',free_theta>0)
    check(name+'_twisted_density_not_hermitian',abs((xx*phase*CC(de)).imag())>RR('1e-5'))
    check(name+'_born_square_erases_twist',abs((xx*phase).abs()**2-xx**2)<RR('1e-55'))
    rows.append({'mode':name,'lambda_exact':str(la),'lambda_dot_exact':str(dl),
                 'N_twisted_exact':str(nv),'N_twisted':str(RR(nv)),
                 'N_twisted_dot_exact':str(dn),'N_twisted_dot':str(RR(dn)),
                 'n_plus':str(plus),'n_minus':str(minus),
                 'theta':str(angle),'theta_dot':str(angle_dot),'free_energy_theta_derivative':str(free_theta)})
check('negative_golden_total_number_negative',K(rows[0]['N_twisted_exact'])<0)
check('positive_golden_total_number_positive',K(rows[1]['N_twisted_exact'])>0)

Nplus=diagonal_matrix(QQ,[m for m in range(3) for n in range(3)])
Nminus=diagonal_matrix(QQ,[n for m in range(3) for n in range(3)])
H=Nplus+Nminus
Q=Nplus-Nminus
check('free_number_plus_conserved',H*Nplus==Nplus*H and Q*Nplus==Nplus*Q)
check('free_number_minus_conserved',H*Nminus==Nminus*H and Q*Nminus==Nminus*Q)
data.update({'u':str(uu),'x':str(xx),'beta':str(beta),'m_n_cutoff':50,'golden':rows,
             'checks':checks,'all_checks_passed':all(c['passed'] for c in checks)})
data['m_n_cutoff']=int(data['m_n_cutoff'])
(out/'hartnoll_occupation_ricci_test.json').write_text(json.dumps(data,indent=2)+'\n')
for row in rows:
    print(row['mode'],row['N_twisted'],row['N_twisted_dot'],flush=True)
print('CHECKS',len(checks),'ALL',data['all_checks_passed'],flush=True)
