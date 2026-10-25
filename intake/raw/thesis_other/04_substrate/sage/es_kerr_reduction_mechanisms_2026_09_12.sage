"""Exact ES metric, transverse integration and scalar-reduction tests, 2026-09-12."""
from sage.all import *
from pathlib import Path
import hashlib
import json
import sympy as sp

checks = []
def check(name, condition):
    ok = bool(condition)
    checks.append({'name': name, 'passed': ok})
    print(('PASS ' if ok else 'FAIL ') + name, flush=True)
    assert ok, name

K = QuadraticField(5, 'q')
q = K.gen(); phi = (1+q)/2; lam = 5+q
R = matrix(K, [[1,phi,0,-1,phi,0,0,0],
               [phi,0,1,phi,0,-1,0,0],
               [0,1,phi,0,-1,phi,0,0],
               [0,0,0,0,0,0,phi**2,1/phi]])
I4 = identity_matrix(K,4); I8 = identity_matrix(K,8)
P = R.transpose()*R/lam
check('ES_Gram', R*R.transpose() == lam*I4)
check('ES_orthoprojector', P*P == P and P.transpose() == P and P.rank() == 4)
signatures = []
for j in range(8):
    u = I8.column(j); v = R*u
    eta = I8-2*u.column()*u.row()
    C = R*eta*R.transpose()
    check('time_axis_%d_rank_one_identity' % (j+1), C == lam*I4-2*v.column()*v.row())
    ev = lam-2*v.dot_product(v)
    check('time_axis_%d_exceptional_eigenvalue' % (j+1), C*v == ev*v)
    signatures.append({'time_axis':int(j+1), 'exceptional_eigenvalue':str(ev),
                       'signature':('3 positive, 1 zero' if ev == 0 else
                                    ('3 positive, 1 negative' if AA(ev)<0 else '4 positive'))})
check('first_six_time_axes_degenerate', all(R.column(j).dot_product(R.column(j)) == lam/2 for j in range(6)))
check('seventh_time_axis_Lorentzian', lam-2*phi**4 == -2*(1+q))
check('eighth_time_axis_Euclidean', lam-2/phi**2 == 2*(1+q))

eta = diagonal_matrix(K,[1,1,1,1,1,1,-1,1])
k = vector(K,[0,0,0,0,0,0,1,1])
kv = eta*k
fibre = vector(K,[0,0,0,0,0,0,1,-phi**3])
check('axis_null_covector', k.dot_product(kv) == 0)
check('axis_fibre_is_in_kernel', R*fibre == 0)
check('projected_axis_null_vector', R*kv == vector(K,[0,0,0,-2]))

T = PolynomialRing(K,names=('z','a','mu','h'))
z,a,mu,h = T.gens(); F = T.fraction_field()
etaF = matrix(F,eta); kF=vector(F,k); kvF=vector(F,kv)
g = etaF+h*kF.column()*kF.row()
gi = etaF-h*kvF.column()*kvF.row()
check('Kerr_Schild_inverse_identity', g*gi == identity_matrix(F,8))
H = F(mu*z/(z*z+a*a)**3)
RF=matrix(F,R); C=RF*gi*RF.transpose()
check('axis_projected_cometric', C[3,3] == -2*(1+q)-4*h)
check('axis_profile_derivative', H.derivative(z) == mu*(a*a-5*z*z)/(z*z+a*a)**4)
check('axis_extremal_derivative_zero_at_horizon', H.derivative(z)(z=a/q) == 0)
check('two_exterior_points_differ', H(z=1,a=1,mu=1) != H(z=2,a=1,mu=1))

exec(r'''
x,rho,L = sp.symbols('x rho L', positive=True)
for p,expected in [(sp.Rational(5,2),4*sp.pi**2/(3*x)),
                   (sp.Rational(7,2),4*sp.pi**2/(15*x**3))]:
    val = sp.integrate(2*sp.pi**2*rho**3/(x*x+rho*rho)**p,(rho,0,sp.oo))
    check('transverse_integral_power_'+str(p),sp.simplify(val-expected)==0)
window=2*sp.pi**2*(2/(3*x)-1/sp.sqrt(x*x+L*L)+x*x/(3*(x*x+L*L)**sp.Rational(3,2)))
check('finite_window_integral_derivative',sp.simplify(sp.diff(window,L)-2*sp.pi**2*L**3/(x*x+L*L)**sp.Rational(5,2))==0)
check('finite_window_initial_value',sp.simplify(window.subs(L,0))==0)
check('finite_window_infinite_limit',sp.simplify(sp.limit(window,L,sp.oo)-4*sp.pi**2/(3*x))==0)
check('finite_window_large_distance_decay',sp.simplify(sp.limit(x**5*window,x,sp.oo)-sp.pi**2*L**4/2)==0)
check('finite_window_small_distance_decay',sp.simplify(sp.limit(x*window,x,0)-4*sp.pi**2/3)==0)

# Linearized Ricci, with a generic static potential, independently contracted.
t,x1,x2,x3 = sp.symbols('t x1 x2 x3', real=True)
coords=[t,x1,x2,x3]; gamma=sp.symbols('gamma',real=True)
U=sp.Function('U')(x1,x2,x3)
flat=sp.diag(-1,1,1,1); perturb=sp.diag(2*U,2*gamma*U,2*gamma*U,2*gamma*U)
trace=sum(flat[i,i]*perturb[i,i] for i in range(4))
ric=sp.zeros(4)
for i in range(4):
    for j in range(4):
        ric[i,j]=sp.simplify((sum(flat[k,k]*(sp.diff(perturb[k,j],coords[k],coords[i])+sp.diff(perturb[k,i],coords[k],coords[j])-sp.diff(perturb[i,j],coords[k],2)) for k in range(4))-sp.diff(trace,coords[i],coords[j]))/2)
lap=sum(sp.diff(U,v,2) for v in coords[1:])
check('linearized_Rtt',sp.simplify(ric[0,0]+lap)==0)
check('linearized_spatial_Ricci',all(sp.simplify(ric[i,j]-(1-gamma)*sp.diff(U,coords[i],coords[j])+gamma*int(i==j)*lap)==0 for i in range(1,4) for j in range(1,4)))
potential=1/sp.sqrt(x1*x1+x2*x2+x3*x3)
check('outside_source_potential_harmonic',sp.simplify(sum(sp.diff(potential,v,2) for v in coords[1:]))==0)
check('raw_average_nonzero_Ricci_witness',sp.simplify((1-sp.Rational(1,5))*sp.diff(potential,x1,2).subs({x2:0,x3:0,x1:1}))==sp.Rational(8,5))
''')

n=4
raw_spatial=QQ(1)/5
conformal=n*raw_spatial/2
einstein_time=1-conformal
einstein_spatial=raw_spatial+conformal
check('Einstein_frame_linear_vacuum_ratio',einstein_time==einstein_spatial==QQ(3)/5)
check('retained_spin_length_in_Einstein_frame',(QQ(1)/5)/einstein_time==QQ(1)/3)
check('internal_volume_scalar_kinetic_coefficient',n*(n+2)/2==12)
check('Jordan_frame_integration_by_parts',-n*(n+1)+2*n*n==12)
check('Einstein_frame_conformal_kinetic',-QQ(3)*n*n/2+12==-12)

here=Path(__file__).resolve().parent
source=Path(__file__).resolve()
if source.name.endswith('.sage.py'): source=source.with_suffix('')
payload={'checks':checks,'exact_checks':len(checks),'all_pass':all(c['passed'] for c in checks),
         'signatures':signatures,
         'axis_projected_cometric':'C44=-2(1+sqrt(5))-4*mu*z/(z^2+a^2)^3',
         'mass_kernel_integral':'4*pi^2/(3*R)',
         'spin_kernel_integral':'4*pi^2/(15*R^3)',
         'scalar_reduction_action':'R_E-12*(grad sigma)^2',
         'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'scope':'Explicit ES/time alignment; weak-field transverse integration; separately assumed isotropic torus reduction. No derivation of the isolated MP metric into Kerr.'}
out=here/'_out'/'es_kerr_reduction_mechanisms_2026_09_12.json'
out.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'output':str(out)}))
