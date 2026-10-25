"""Exact Ricci tensor of a four-dimensional Kerr ansatz with free radial h(r).

The metric and its inverse are inputs, not the Ricci scalar or a vacuum answer.
Independent jets h,h1,h2 implement the chain rule. Date: 2026-09-12.
"""
from sage.all import *
from pathlib import Path
import hashlib
import json
import time

t0=time.time()
P=PolynomialRing(QQ,names=('r','a','c','h','h1','h2'))
r,a,c,h,h1,h2=P.gens()
F=P.fraction_field()
S=r*r+a*a*c*c
A=r*r+a*a
v=1-c*c
D=A-h
g=matrix(F,4,4)
g[0,0]=-1+h/S
g[0,3]=g[3,0]=-a*h*v/S
g[1,1]=S/D
g[2,2]=S/v
g[3,3]=v*(A+a*a*h*v/S)
gi=matrix(F,4,4)
gi[0,0]=-(A*A-a*a*D*v)/(S*D)
gi[0,3]=gi[3,0]=-a*h/(S*D)
gi[1,1]=D/S
gi[2,2]=v/S
gi[3,3]=(D-a*a*v)/(S*D*v)
checks=[]
def check(name,condition):
    ok=bool(condition)
    checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name
check('metric_inverse_exact',g*gi==identity_matrix(F,4))
check('metric_determinant_in_cos_theta_chart',g.det()==-S*S)

def partial(expr,k):
    f=F(expr)
    if k==1:
        return f.derivative(r)+h1*f.derivative(h)+h2*f.derivative(h1)
    if k==2: return f.derivative(c)
    return F(0)

dg={(k,i,j):partial(g[i,j],k) for k in range(4) for i in range(4) for j in range(4)}
Gamma={}
for k in range(4):
    for i in range(4):
        for j in range(i,4):
            val=sum(gi[k,l]*(dg[i,l,j]+dg[j,l,i]-dg[l,i,j]) for l in range(4))/2
            Gamma[k,i,j]=Gamma[k,j,i]=F(val)
print('Christoffel symbols computed',flush=True)
Ric=matrix(F,4,4)
for i in range(4):
    for j in range(i,4):
        val=sum(partial(Gamma[k,i,j],k)-partial(Gamma[k,i,k],j) for k in range(4))
        val+=sum(Gamma[k,i,j]*Gamma[l,k,l]-Gamma[l,i,k]*Gamma[k,l,j] for k in range(4) for l in range(4))
        Ric[i,j]=Ric[j,i]=F(val)
        print('Ricci component '+str((i,j))+' computed',flush=True)
Rsc=F(sum(gi[i,j]*Ric[i,j] for i in range(4) for j in range(4)))
check('Ricci_scalar_from_tensor_is_h2_over_Sigma',Rsc==h2/S)
check('Ricci_cc_from_tensor',Ric[2,2]==(r*h1-h)/(S*v))

# h=C*r entails h1=C=h/r and h2=0. No fitted curvature terms.
vac={h1:h/r,h2:0}
for i in range(4):
    for j in range(i,4):
        check('vacuum_Kerr_component_'+str(i)+str(j),Ric[i,j].subs(vac)==0)

# Full Riemann contraction from those Christoffel symbols, using bivector pairs.
pairs=[(i,j) for i in range(4) for j in range(i+1,4)]
R6=matrix(F,6,6)
for bidx,(i,j) in enumerate(pairs):
    for cidx,(k,l) in enumerate(pairs):
        val=0
        for up in range(4):
            if g[i,up]==0: continue
            rup=partial(Gamma[up,j,l],k)-partial(Gamma[up,j,k],l)
            rup+=sum(Gamma[up,q,k]*Gamma[q,j,l]-Gamma[up,q,l]*Gamma[q,j,k] for q in range(4))
            val+=g[i,up]*rup
        R6[bidx,cidx]=F(val).subs(vac)
check('vacuum_Riemann_pair_symmetry',R6==R6.transpose())
gi2=matrix(F,6,6,lambda p,q:gi[pairs[p][0],pairs[q][0]]*gi[pairs[p][1],pairs[q][1]]
           -gi[pairs[p][0],pairs[q][1]]*gi[pairs[p][1],pairs[q][0]])
curvop=gi2*R6
Kretschmann=F(4*(curvop*curvop).trace())
poly6=r**6-15*r**4*a*a*c*c+15*r*r*a**4*c**4-a**6*c**6
check('Kretschmann_from_full_Riemann_matches_real_Weyl',Kretschmann==12*h*h*poly6/(r*r*S**6))

# Fixed-angle 4D slice of equal-spin D8 Myers-Perry has h=mu*r/(r^2+a^2)^2.
# Take mu=1 here; the scalar is linear in mu, restored in the note.
h8=F(r/A**2)
dh8=h8.derivative(r)
ddh8=dh8.derivative(r)
slice_R=F(Rsc.subs({h:h8,h1:dh8,h2:ddh8}))
check('D8_induced_slice_Ricci_scalar',slice_R==12*r*(r*r-a*a)/(S*A**4))
check('D8_induced_slice_is_not_Ricci_flat',slice_R!=0)
slice_Rcc=F(Ric[2,2].subs({h:h8,h1:dh8,h2:ddh8}))
check('D8_slice_Rcc_never_zero_in_regular_positive_radius_chart',slice_Rcc==-4*r**3/(S*v*A**3))
check('scalar_zero_at_r_eq_a_not_full_vacuum',slice_R.subs({r:a})==0 and slice_Rcc.subs({r:a})!=0)

here=Path(__file__).resolve().parent
out=here/'_out';out.mkdir(exist_ok=True)
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
payload={'checks':checks,'all_pass':all(x['passed'] for x in checks),
         'exact_checks':len(checks),'Ricci_scalar':str(Rsc),
         'Ricci_cc':str(Ric[2,2]),
         'Kretschmann_with_h_equals_2mr':str(Kretschmann),
         'D8_slice_Ricci_scalar_per_mu':str(slice_R),
         'D8_slice_Ricci_cc_per_mu':str(slice_Rcc),
         'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'scope':'Conditional derivation within the displayed 4D metric ansatz; no microscopic selection or Lean formalization.',
         'elapsed_seconds':str(time.time()-t0)}
dest=out/'queens_kerr_radial_vacuum_derivation_2026_09_12.json'
dest.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'output':str(dest)}),flush=True)
