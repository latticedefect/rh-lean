"""Forward/reversed bulk spin, Kerr orbits and kinetic signature, 2026-09-12."""
from sage.all import *
from pathlib import Path
import json
import hashlib

checks=[]
def check(name, condition):
    ok=bool(condition); checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

P=PolynomialRing(QQ,names=('r','mu','a1','a2','a3','u1','u2','u3','h','mass'))
r,mu,a1,a2,a3,u1,u2,u3,h,mass=P.gens()
aa=[a1,a2,a3]; uu=[u1,u2,u3]
v=vector(P,[1]+[-aa[i]*uu[i] for i in range(3)])
base=diagonal_matrix(P,[-1]+[(r*r+aa[i]**2)*uu[i] for i in range(3)])
g=base+h*v.column()*v.row()
rev={x:-x for x in aa}
gt=g.apply_map(lambda x:x.subs(rev))
T=diagonal_matrix(P,[-1,1,1,1]); F=diagonal_matrix(P,[1,-1,-1,-1])
check('8D_time_pullback_reverses_all_spins',T*g*T==gt)
check('8D_angular_reflection_reverses_all_spins',F*g*F==gt)
check('8D_combined_time_angular_involution',T*F*g*F*T==g)
Delta=prod(r*r+x*x for x in aa)-mu*r
check('8D_horizon_polynomial_unchanged',Delta.subs(rev)==Delta)
check('8D_each_spin_sign_preserves_horizon',all(Delta.subs({x:-x})==Delta for x in aa))
FF=P.fraction_field()
om=vector(FF,[x/(r*r+x*x) for x in aa])
J=vector(FF,[mass*x/3 for x in aa])
check('8D_angular_velocities_reverse',vector(FF,[x.subs(rev) for x in om])==-om)
check('8D_angular_momenta_reverse',vector(FF,[x.subs(rev) for x in J])==-J)
grand=mass-om.dot_product(J)
check('8D_grand_rotational_energy_unchanged',grand.subs(rev)==grand)

Q=PolynomialRing(QQ,names=('r','a','M','E','Lz','carter','m2','c','q','lam','gtt'))
r,a,M,E,Lz,carter,m2,c,q,lam,gtt=Q.gens(); K=Q.fraction_field()
D=r*r-2*M*r+a*a
rad=(E*(r*r+a*a)-a*Lz)**2-D*(m2*r*r+(Lz-a*E)**2+carter)
polar=K(carter-c*c*(a*a*(m2-E*E)+Lz*Lz/(1-c*c)))
reverse={a:-a,Lz:-Lz}
check('Kerr_radial_orbit_potential_pair_invariant',rad.subs(reverse)==rad)
check('Kerr_polar_orbit_potential_pair_invariant',polar.subs(reverse)==polar)
check('reversing_only_spin_changes_generic_radial_orbit',rad.subs({a:-a})!=rad)
check('linear_clock_trial_square_source_is_time_even',lam*q*q*gtt==lam*(-q)**2*gtt)

R=PolynomialRing(QQ,names=('j1','j2','j3','j','omega','kappa','I','f','lam','s11','s12','s21','s22'))
j1,j2,j3,j,omega,kappa,inertia,f,lam,s11,s12,s21,s22=R.gens()
n=vector(R,[1,1,1]); I3=identity_matrix(R,3)
Pn=n.column()*n.row()/3; Pt=I3-Pn
jv=vector(R,[j1,j2,j3]); alignment=kappa*jv.dot_product(Pt*jv)/2
check('balanced_axis_projector',Pt*Pt==Pt and Pt*n==0 and Pt.rank()==2)
check('both_balanced_spin_branches_zero_alignment_energy',alignment.subs({j1:j,j2:j,j3:j})==0 and alignment.subs({j1:-j,j2:-j,j3:-j})==0)
check('bulk_alignment_is_time_reversal_even',alignment.subs({j1:-j1,j2:-j2,j3:-j3})==alignment)
check('alignment_has_no_longitudinal_restoring_force',vector(R,[alignment.derivative(x) for x in (j1,j2,j3)]).dot_product(n)==0)
check('opposite_rotation_grand_terms_equal',-3*omega*j==-3*(-omega)*(-j))
kin=matrix(R,[[-2*lam*f,1],[1,0]])
S=matrix(R,[[s11,s12],[s21,s22]])
check('kinetic_inertia_obstruction_survives_any_real_basis',(S.transpose()*kin*S).det()==-S.det()**2)
kin0=matrix(QQ,[[0,1],[1,0]])
pair=block_diagonal_matrix(kin0,kin0)
check('two_equal_action_branches_have_two_negative_directions',pair.charpoly()==(pair.charpoly().parent().gen()**2-1)**2)
check('time_identified_pair_doubles_kinetic_form',(2*kin0).det()==-4)

here=Path(__file__).resolve().parent; src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
payload={'checks':checks,'exact_checks':len(checks),'all_pass':all(x['passed'] for x in checks),
         'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'scope':'Classical reversal symmetry and conditional two-branch action. No selected time arrow, oscillation law or removal of a physical scalar degree of freedom.'}
out=here/'_out'/'bulk_spin_time_branches_2026_09_12.json'
out.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'output':str(out)}))
