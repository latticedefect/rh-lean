"""Brandt ground states and source-free perfect-square Kerr exterior, 2026-09-12."""
from sage.all import *
from pathlib import Path
import hashlib
import json
import sympy as sp

checks=[]
def check(name, condition):
    ok=bool(condition)
    checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

module=BrandtModule(167)
B=matrix(QQ,module.hecke_matrix(2)); n=B.nrows()
G=diagonal_matrix(QQ,[1/QQ(w) for w in module.monodromy_weights()])
H=3*identity_matrix(QQ,n)-B
ones=vector(QQ,[1]*n)
check('actual_Brandt_dimension',n==15)
check('positive_Brandt_weights',all(G[i,i]>0 for i in range(n)))
check('nonnegative_transition_weights',all(x>=0 for x in B.list()))
check('Ward_right_kernel',H*ones==0)
check('weighted_self_adjoint',G*H==H.transpose()*G)
check('connected_kernel_dimension',H.rank()==n-1)
check('Ward_left_kernel',ones*G*H==0)

P=PolynomialRing(QQ,names=tuple('s%d'%i for i in range(n))+('lam','shift','eps'))
ss=P.gens()[:n]; lam,shift,eps=P.gens()[n:]
s=vector(P,ss); HP=matrix(P,H); GP=matrix(P,G); o=vector(P,ones)
Hs=HP*s
gamma=vector(P,[sum(B[i,j]*(s[i]-s[j])**2 for j in range(n))/2 for i in range(n)])
check('carre_du_champ_identity',gamma==vector(P,[s[i]*Hs[i] for i in range(n)])-HP*vector(P,[x*x for x in s])/2)
energy=s.dot_product(GP*Hs)
check('weighted_Dirichlet_identity',energy==sum(G[i,i]*B[i,j]*(s[i]-s[j])**2 for i in range(n) for j in range(n))/2)
check('summed_gamma_is_Dirichlet_energy',o.dot_product(GP*gamma)==energy)
Q=Hs-lam*gamma
check('zero_square_Ward_identity',o.dot_product(GP*Q)==-lam*energy)
S=Q.dot_product(GP*Q)/2
check('uniform_fields_have_zero_action',S.subs({ss[i]:shift for i in range(n)})==0)
check('action_has_exact_constant_shift_symmetry',S.subs({ss[i]:ss[i]+shift for i in range(n)})==S)
grad=vector(P,[S.derivative(v) for v in ss])
check('gradient_flow_preserves_weighted_mean',sum(grad)==0)
zero={v:0 for v in ss}
hess=matrix(P,n,n,lambda i,j:grad[i].derivative(ss[j]).subs(zero))
check('uniform_state_Hessian',hess==GP*HP**2)
check('linearized_gradient_flow_operator',GP.inverse()*hess==HP**2)
scaled=S.subs({ss[i]:eps*ss[i] for i in range(n)})
check('quadratic_action_coefficient',scaled.coefficient(eps**2)==Hs.dot_product(GP*Hs)/2)

eigs=H.charpoly().roots(AA,multiplicities=False)
check('exact_nonnegative_spectrum',len(eigs)==15 and sum(e==0 for e in eigs)==1 and all(e>=0 for e in eigs))
gap=min(e for e in eigs if e>0)
root5=AA(5).sqrt(); phi=(1+root5)/2
check('golden_H_eigenvalues',3-1/phi in eigs and 3+phi in eigs)
check('golden_Hessian_eigenvalues',(3-1/phi)**2==(27-7*root5)/2 and (3+phi)**2==(27+7*root5)/2)

exec(r'''
r,c,M,a=sp.symbols('r c M a',real=True)
Delta=r*r-2*M*r+a*a; Sigma=r*r+a*a*c*c
sig=sp.Function('sig')(r,c); aux=sp.Function('aux')(r,c)
coupling=sp.symbols('coupling',real=True)
Omega=sp.exp(coupling*sig)
def L(v):
    return sp.diff(Delta*sp.diff(v,r),r)+sp.diff((1-c*c)*sp.diff(v,c),c)
def dot(v,w):
    return Delta*sp.diff(v,r)*sp.diff(w,r)+(1-c*c)*sp.diff(v,c)*sp.diff(w,c)
def divflux(weight,v):
    return sp.diff(Delta*weight*sp.diff(v,r),r)+sp.diff((1-c*c)*weight*sp.diff(v,c),c)
check('Kerr_exponential_chain_rule',sp.simplify(L(Omega)-coupling*Omega*(L(sig)+coupling*dot(sig,sig)))==0)
E=L(aux)-2*coupling*divflux(aux,sig)
v=aux/Omega**2
check('full_auxiliary_equation_weighted_divergence',sp.simplify(E-divflux(Omega**2,v))==0)
check('weighted_energy_product_rule',sp.simplify(divflux(v*Omega**2,v)-v*divflux(Omega**2,v)-Omega**2*dot(v,v))==0)
check('harmonic_energy_product_rule',sp.simplify(divflux(Omega,Omega)-Omega*L(Omega)-dot(Omega,Omega))==0)

# Stress evaluated from the auxiliary Lagrangian at independent local jets.
ff,W=sp.symbols('ff W',real=True)
sg=sp.symbols('sg0:4',real=True); fg=sp.symbols('fg0:4',real=True)
eta=sp.diag(-1,1,1,1)
cross=sum(eta[i,i]*sg[i]*fg[i] for i in range(4))
sq=sum(eta[i,i]*sg[i]**2 for i in range(4))
lag=-cross+coupling*ff*sq+ff**2/2-W
stress=sp.Matrix(4,4,lambda i,j:fg[i]*sg[j]+fg[j]*sg[i]-2*coupling*ff*sg[i]*sg[j]+eta[i,j]*lag)
onzero={ff:0,W:0,**{x:0 for x in fg}}
check('zero_square_branch_stress_vanishes',stress.subs(onzero)==sp.zeros(4))
kinetic=sp.Matrix([[-2*coupling*ff,1],[1,0]])
check('auxiliary_kinetic_determinant',kinetic.det()==-1)
check('constant_background_kinetic_inertia',kinetic.subs(ff,0).eigenvals()=={sp.Integer(-1):1,sp.Integer(1):1})

rp,rm=sp.symbols('rp rm',real=True)
D=(r-rp)*(r-rm)
primitive=sp.log((r-rp)/(r-rm))/(rp-rm)
check('subextremal_radial_harmonic_primitive',sp.simplify(sp.diff(primitive,r)-1/D)==0)
primitive_ext=-1/(r-M)
check('extremal_radial_harmonic_primitive',sp.simplify(sp.diff(primitive_ext,r)-1/(r-M)**2)==0)
q=sp.symbols('q',real=True)
ingoing_derivative=(q*(rp*rp+rp*rm)-q*(r*r+rp*rm))/D
check('time_dependent_subextremal_horizon_cancellation',sp.simplify(ingoing_derivative+q*(r+rp)/(r-rm))==0)
check('time_dependent_extremal_residual_pole',sp.simplify(ingoing_derivative.subs({rp:M,rm:M})+q*(r+M)/(r-M))==0)

t,z,k,epsilon=sp.symbols('t z k epsilon',real=True)
wave=1+epsilon*sp.sin(k*(t-z))
check('Minkowski_positive_wave_harmonic',sp.simplify(-sp.diff(wave,t,2)+sp.diff(wave,z,2))==0)
w=sp.symbols('w',positive=True)
mode=t*sp.exp(sp.I*w*t)
first=sp.diff(mode,t,2)+w*w*mode
check('fourth_order_secular_mode',sp.simplify(sp.diff(first,t,2)+w*w*first)==0 and sp.simplify(first)!=0)
''', {'sp':sp,'check':check})

source=Path(__file__).resolve()
if source.name.endswith('.sage.py'):source=source.with_suffix('')
here=source.parent
inputs=['194_perfect_square_maxwell_bianchi_completion.sage','202_projection_gravity_clock_test.sage']
payload={'checks':checks,'exact_checks':len(checks),'all_pass':all(x['passed'] for x in checks),
         'Brandt_characteristic_polynomial':str(B.charpoly()),
         'H_gap_minpoly':str(gap.minpoly()),
         'H_gap_decimal':RealField(160)(gap).str(digits=30),
         'Hessian_gap_decimal':RealField(160)(gap**2).str(digits=30),
         'golden_Hessian_eigenvalues':['(27-7*sqrt(5))/2','(27+7*sqrt(5))/2'],
         'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'input_sha256':{name:hashlib.sha256((here/name).read_bytes()).hexdigest() for name in inputs},
         'scope':'Exact graph identities and continuum operator identities. Boundary proofs are in the companion note. Physical dimensional reduction and Lorentzian stability are not certified.'}
out=here/'_out'/'perfect_square_kerr_exterior_2026_09_12.json'
out.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'H_gap':payload['H_gap_decimal'],'output':str(out)}))
