"""Equal-spin D4/D6/D8 horizons and the common-phase near-horizon 2D base.

Exact Schur complement, limits, and 2D curvature. Units a=1 in the algebra;
the companion note restores powers of a and distinguishes G_d.
"""
from sage.all import *
from pathlib import Path
import json
import hashlib

checks=[]; table=[]
def check(name,condition):
    ok=bool(condition)
    checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

for n in (1,2,3):
    d=2*n+2; q=2*n-1
    P=PolynomialRing(AA,names=('r','c'))
    r,c=P.gens(); F=P.fraction_field()
    r0=1/AA(q).sqrt()
    B=r*r+1; S=r*r+c*c; s2=1-c*c
    B0=r0*r0+1
    mu=B0**n/r0
    Delta=B**n-mu*r
    D2=Delta.derivative(r,2)(r=r0)/2
    check('D'+str(d)+'_extremal_double_root',Delta(r=r0)==0 and Delta.derivative(r)(r=r0)==0)
    check('D'+str(d)+'_Delta_quadratic_coefficient',D2==2*n*B0**(n-2))
    H=F(mu*r/(B**(n-1)*S))
    gtt=-1+H
    gtp=-H*s2
    gpp=B*s2+H*s2*s2
    N2=F(-gtt+gtp*gtp/gpp)
    expected=F(Delta*S/(B**n*S+mu*r*s2))
    check('D'+str(d)+'_quotient_lapse_from_Schur_complement',N2==expected)
    grr=F(B**(n-1)*S/Delta)
    radial_limit=F(grr*(r-r0)**2)(r=r0)
    time_limit=F(N2/(r-r0)**2)(r=r0)*(B0**n/D2)**2
    L2=(1+q*c*c)/q**2
    check('D'+str(d)+'_near_horizon_radial_coefficient',radial_limit==L2)
    check('D'+str(d)+'_near_horizon_time_coefficient',time_limit==L2)
    check('D'+str(d)+'_horizon_angular_velocity',1/B0==AA(q)/(q+1))
    # Unit-sphere areas for horizon dimension 2n, evaluated exactly.
    sphere_area=2*pi**((2*n+1)/2)/gamma((2*n+1)/2)
    area=(sphere_area*SR(QQ(B0))**n).simplify_full()
    table.append({'d':int(d),'spin_planes':int(n),
                  'r0_over_a':RealField(160)(r0).str(digits=25),
                  'a_Omega_H':str(QQ(1/B0)),
                  'area_over_a_power_d_minus_2':str(area),
                  'L2_over_a2':str(L2),
                  'a2_R2_equator':int(-2*q*q),
                  'a2_R2_pole':str(QQ(-2*q*q)/(q+1))})

# Derive the 2D base curvature from its metric in (T,R).
P=PolynomialRing(QQ,names=('R','ell2'))
R,ell2=P.gens();F=P.fraction_field()
g=diagonal_matrix(F,[-ell2*R*R,ell2/(R*R)])
gi=g.inverse()
def pd(f,k):return F(f).derivative(R) if k==1 else F(0)
Gamma={(k,i,j):sum(gi[k,l]*(pd(g[l,j],i)+pd(g[l,i],j)-pd(g[i,j],l)) for l in range(2))/2
       for k in range(2) for i in range(2) for j in range(2)}
Ric=matrix(F,2,2,lambda i,j:
           sum(pd(Gamma[k,i,j],k)-pd(Gamma[k,i,k],j) for k in range(2))
           +sum(Gamma[k,i,j]*Gamma[l,k,l]-Gamma[l,i,k]*Gamma[k,l,j] for k in range(2) for l in range(2)))
R2=sum(gi[i,j]*Ric[i,j] for i in range(2) for j in range(2))
check('AdS2_curvature_from_metric',R2==-2/ell2)
check('two_dimensional_Einstein_tensor_zero',Ric-R2*g/2==zero_matrix(F,2))

# The 2D extremal Kerr horizon is a different surface from the 2D radial-time base.
P=PolynomialRing(QQ,'c');c=P.gen();F=P.fraction_field()
E=F((1+c*c)/(1-c*c));G=F(4*(1-c*c)/(1+c*c))
KH=F(-G.derivative(c,2)/(2*E*G)+G.derivative(c)*E.derivative(c)/(4*E*E*G)
      +G.derivative(c)**2/(4*E*G*G))
check('extremal_Kerr_horizon_Gaussian_curvature',KH==2*(1-3*c*c)/(1+c*c)**3)
check('extremal_Kerr_horizon_area_density',E*G==4)

here=Path(__file__).resolve().parent
out=here/'_out';out.mkdir(exist_ok=True)
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
payload={'checks':checks,'all_pass':all(x['passed'] for x in checks),'exact_checks':len(checks),
         'table':table,'a2_K_horizon_4D':str(KH),
         'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'scope':'Separate solution families at fixed spin length a, plus an explicitly defined angular quotient and near-horizon limit; not a time-dependent dimensional-collapse solution.'}
dest=out/'queens_kerr_dimension_limits_2026_09_12.json'
dest.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'output':str(dest)}),flush=True)
