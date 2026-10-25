"""Moving involution about [111], frustrated cycles, and E8 phase test."""
from sage.all import *
from pathlib import Path
import json,hashlib

checks=[]
def check(name,condition):
    ok=bool(condition);checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

K=QuadraticField(3,'s',embedding=AA(3).sqrt());s=K.gen()
n=vector(K,[1,1,1]);u=vector(K,[1,-1,0]);I=identity_matrix(K,3)
P=n.column()*n.row()/3;Q=I-P
A=matrix(K,[[0,-1,1],[1,0,-1],[-1,1,0]])/s
M0=I-u.column()*u.row()
U=M0-P;V=A*M0
check('axis_rotation_generator',A*n==0 and A*A==-Q and A.transpose()==-A)
check('mirror_fixes_axis_and_is_involutive',M0*n==n and M0*M0==I and M0.det()==-1)
check('transverse_reflection_algebra',U*U==Q and V*V==Q and U*V==-A and V*U==A)
R=PolynomialRing(K,names=('c','d','omega'));c,d,omega=R.gens()
Mr=matrix(R,P)+c*matrix(R,U)+d*matrix(R,V)
Ar=matrix(R,A)
Mdot=2*omega*(-d*matrix(R,U)+c*matrix(R,V))
check('moving_involution_square',Mr*Mr==matrix(R,P)+(c*c+d*d)*matrix(R,Q))
check('moving_involution_generator',Mdot==omega*(Ar*Mr-Mr*Ar))
check('moving_involution_kinetic_norm',sum(x*x for x in Mdot.list())==8*omega**2*(c*c+d*d))
T=PolynomialRing(K,names=('c1','s1','c2','s2'));c1,s1,c2,s2=T.gens()
M=lambda cc,ss:matrix(T,P)+cc*matrix(T,U)+ss*matrix(T,V)
check('two_reflections_give_axial_rotation',M(c2,s2)*M(c1,s1)==
      matrix(T,P)+(c1*c2+s1*s2)*matrix(T,Q)+(s2*c1-c2*s1)*matrix(T,A))

e=PolynomialRing(QQ,names=('nv','ne','nf'));nv,ne,nf=e.gens()
check('trivalent_Euler_defect_identity',
      6*nf-2*ne==6*(nv-ne+nf)-2*(3*nv-2*ne))
check('pentagon_is_not_bipartite_hexagon_is',not graphs.CycleGraph(5).is_bipartite()
      and graphs.CycleGraph(6).is_bipartite())
F=QuadraticField(5,'q',embedding=AA(5).sqrt());q=F.gen();phi=(1+q)/2
Adj=matrix(F,graphs.CycleGraph(5).adjacency_matrix())
x=polygen(F)
check('pentagon_has_golden_spectrum',Adj.charpoly()==(x-2)*(x*x+x-1)**2)
check('pentagon_energy_bound_positive',5*(1-phi/2)==5*(3-q)/4 and 5*(1-phi/2)>0)
# A positive-semidefinite spectral shift gives the global lower bound.
check('pentagon_spectral_lower_bound',all(v>=0 for v in (Adj+phi*identity_matrix(F,5)).eigenvalues()))
C5=CyclotomicField(5);z5=C5.gen()
mode=vector(C5,[z5**(2*j) for j in range(5)])
check('twisted_state_saturates_bound',matrix(C5,Adj)*mode==(z5**2+z5**(-2))*mode
      and all(z*z.conjugate()==1 for z in mode)
      and AA(z5**2+z5**(-2))==-AA(phi))
Lap=2*identity_matrix(F,5)-Adj
Hess=2*phi*Lap
wlo=2*q;whi=5+3*q
check('twisted_ground_state_phase_Hessian_spectrum',
      Hess.charpoly()==x*(x-wlo)**2*(x-whi)**2 and wlo>0 and whi>0)
check('phase_wave_frequency_ratio_is_golden',whi/wlo==phi**2)
check('phase_Hessian_has_only_uniform_zero_mode',Hess.rank()==4 and Hess*vector(F,[1]*5)==0)
Z=CyclotomicField(30);z=Z.gen()
check('pentagon_hexagon_difference_is_order_thirty',(z**6/z**5)==z and z.multiplicative_order()==30)
check('primitive_thirtieth_phase_has_degree_eight',z.minpoly()==cyclotomic_polynomial(30)
      and z.minpoly().degree()==8)
WG=WeylGroup(['E',8],prefix='s');sr=WG.simple_reflections()
C=prod(sr[i] for i in WG.index_set());CM=matrix(QQ,C.matrix())
check('actual_E8_Coxeter_order_thirty',C.order()==30)
check('actual_E8_Coxeter_characteristic_polynomial',CM.charpoly()==cyclotomic_polynomial(30))
check('E8_Coxeter_has_no_uniform_fixed_direction',(CM-identity_matrix(QQ,8)).det()!=0)

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
out=src.parent/'_out'/'axial_clock_pentagon_2026_09_12.json'
out.write_text(json.dumps({'checks':checks,'all_pass':all(c['passed'] for c in checks),
 'exact_checks':len(checks),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
 'Coxeter_matrix':[[str(x) for x in row] for row in CM.rows()],
 'scope':'Kinematic axial clock; conditional antialigning loop energy; E8 Coxeter phase comparison. No Kerr metric evolution, wave coupling, Lorentzian time, or golden spiral derived.'},indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_pass':True,'output':str(out)}))
