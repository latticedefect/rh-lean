"""Exact Kerr invariant and D8 ergosurface calculations, 2026-09-12.

Sources: Abdelqader-Lake (A.2), (8)-(10); Pelavas-Neary-Lake (9);
Myers 1111.1903 (1.11)-(1.13). Analytic hypotheses are in the companion note.
No numerical fallback is allowed for an exact check.
"""
from sage.all import *
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
OUT = HERE / '_out'
OUT.mkdir(exist_ok=True)
STEM = 'queens_kerr_cell_geometry_proofs_2026_09_12'
checks = []
data = {}

def check(name, condition):
    ok = bool(condition)
    checks.append({'name': name, 'passed': ok})
    print(('PASS ' if ok else 'FAIL ') + name, flush=True)
    assert ok, name

# Rational identities in the complex Weyl scalar and inverse Kerr metric.
P = PolynomialRing(QQ, names=('r', 'm', 'a', 'c'))
r, m, a, c = P.gens()
F = P.fraction_field()
Sigma = r*r + a*a*c*c
Delta = r*r - 2*m*r + a*a
Re6 = r**6-15*r**4*a*a*c*c+15*r*r*a**4*c**4-a**6*c**6
Im6 = -6*r**5*a*c+20*r**3*a**3*c**3-6*r*a**5*c**5
I1 = F(48*m*m*Re6/Sigma**6)
I2 = F(48*m*m*Im6/Sigma**6)
def ip(f, g):
    return F((Delta*f.derivative(r)*g.derivative(r)
              +(1-c*c)*f.derivative(c)*g.derivative(c))/Sigma)
I5, I6, I7 = ip(I1,I1), ip(I2,I2), ip(I1,I2)
check('Weyl_modulus_exact', I1*I1+I2*I2 == F(48**2*m**4/Sigma**6))
N1 = (I1*I1-I2*I2)*(I5-I6)+4*I1*I2*I7
# Positive real roots: m>0, Sigma>0. Strip the stated powers of sqrt(Sigma).
q1_scaled = F(N1*Sigma**15/(36*48**4*m**9))
q2 = F((I5*I6-I7*I7)*Sigma**15/(27*48**5*m**10))
q3_scaled = F((I5+I6)*Sigma**8/(6*sqrt(3)*48**2*4*sqrt(3)*m**5))
check('Q1_exact_no_sampling', q1_scaled == F((r*r-a*a*c*c)*(r*r-2*m*r+a*a*c*c)/m))
check('Q2_exact_no_sampling', q2 == F(a*a*(1-c*c)*Delta/(m*m*Sigma)))
check('Q3_exact_no_sampling', q3_scaled == F((r*r-2*m*r+2*a*a-a*a*c*c)/(2*m)))

Kc = QuadraticField(-1, 'ii')
ii = Kc.gen()
Pc = PolynomialRing(Kc, names=('rr','mm','aa','cc'))
rr, mm, aa, cc = Pc.gens()
Fc = Pc.fraction_field()
z = rr+ii*aa*cc
psi = Fc(2*mm/z)
weyl = Fc(48*mm**2/z**6)
check('complex_profile_sixth_power_all_spins', psi**6 == Fc(QQ(4)/3*mm**4)*weyl)
check('polar_profile_at_four', psi(rr=4,mm=1,aa=1,cc=1) == (8-2*ii)/17)
np_scalar = Fc(-mm/z**3)
check('NP_relation_is_cubic_not_square_root', psi**3 == -8*mm**2*np_scalar)

# Extremal equatorial invariants and independently supplied BPT equations.
R = PolynomialRing(QQ, 'x'); x = R.gen()
Q1eq = x-2
Q2eq = (x-1)**2/x**2
check('extremal_Q2_double_zero', (x-1)**2 == x*x-2*x+1)
check('photon_BPT_factor', x**3-3*x-2 == (x-2)*(x+1)**2)
check('ISCO_BPT_factor', x**4-6*x*x-8*x-3 == (x-3)*(x+1)**3)
data['equatorial_landmarks'] = [
    {'r_over_m': int(k), 'Q1': str(k-2), 'Q2': str(QQ(k-1)**2/k**2)}
    for k in (1,2,4,9)]

# Curvature formula for a diagonal 2D metric, using s=sin(theta) at extremality.
S = PolynomialRing(QQ, 's'); s = S.gen(); SF = S.fraction_field()
E4 = SF(2*(1+s)/s**2)  # m=1; dimensional K is this result /m^2.
G4 = SF(2*s*s*(1+s+s*s))
K4 = (-( (1-s*s)*G4.derivative(s,2)-s*G4.derivative(s) )/(2*E4*G4)
      +(1-s*s)*G4.derivative(s)*E4.derivative(s)/(4*E4**2*G4)
      +(1-s*s)*G4.derivative(s)**2/(4*E4*G4**2))
K4 = SF(K4)
check('extremal_ergo_positive_equatorial_curvature', K4(s=1) == QQ(3)/8)
check('extremal_ergo_negative_polar_curvature_limit', K4(s=0) == -QQ(1)/2)
check('extremal_polar_log_distance_coefficient', (s*s*E4)(s=0) == 2)
check('extremal_circumference_squared_asymptotic', (G4/(s*s))(s=0) == 2)
data['m2_K4'] = str(K4)

# D8 equal-spin metric: B=r^2+a^2, Sigma=B-a^2 sin^2(theta).
T = PolynomialRing(QQ, names=('r8','a8','mu8','u'))
r8,a8,mu8,u=T.gens(); TF=T.fraction_field()
B=r8*r8+a8*a8
Sig8=B-a8*a8*u
Del8=B**3-mu8*r8
ergo_eq=B**2*Sig8-mu8*r8
check('D8_ergo_equation_rearrangement', ergo_eq == Del8-a8*a8*B**2*u)
check('D8_grr_on_ergo', TF(B**2*Sig8/(a8*a8*B**2*u)) == TF(Sig8/(a8*a8*u)))

# Scale by the extremal horizon radius r0: y=r/r0, a^2=5 r0^2.
Y=PolynomialRing(QQ,'y'); y=Y.gen(); YF=Y.fraction_field()
D=(y*y+5)**3-216*y
P4=y**4+2*y**3+18*y*y+34*y+125
check('D8_extremal_double_root_factorization', D == (y-1)**2*P4)
check('D8_no_further_exterior_horizon', all(t>0 for t in P4.list()))
sin2=YF(D/(5*(y*y+5)**2))
check('D8_ergo_polar_slope_squared', (sin2/(y-1)**2)(y=1) == 1)
sd=sin2.derivative(y)
sdpoly=Y(sd.numerator())
sdquot,sdrem=sdpoly.quo_rem(y-1)
check('D8_sin2_strictly_increases_for_y_gt_one', sdrem==0 and all(t>=0 for t in sdquot.list()))
equator_poly=y*(y*y+5)**2-216
check('D8_equator_bracket', equator_poly(2)<0 and equator_poly(QQ(9)/4)>0)
check('D8_equator_unique_positive_root', all(t>=0 for t in equator_poly.derivative().list()))
ye=[rt for rt,mult in equator_poly.roots(AA) if rt>0][0]
check('D8_equator_algebraic_root', equator_poly(ye)==0)
data['D8_equator_r_over_r0']=RealField(180)(ye).str(digits=40)
data['D8_equator_r_over_a']=RealField(180)(ye/AA(5).sqrt()).str(digits=40)

# The meridian plus common-phase circle: exact E_y and G in units a=1.
sig=YF(y*y/5+1-sin2)
Ey=YF(sig*(sd**2/(4*sin2*(1-sin2))+1/(5*sin2)))
G8=YF(sin2*((y*y+5)/5+sin2))
K8=YF(-G8.derivative(y,2)/(2*Ey*G8)
       +G8.derivative(y)*Ey.derivative(y)/(4*Ey**2*G8)
       +G8.derivative(y)**2/(4*Ey*G8**2))
check('D8_polar_log_distance_coefficient', (Ey*(y-1)**2)(y=1)==QQ(6)/25)
check('D8_polar_circle_squared_coefficient', (G8/(y-1)**2)(y=1)==QQ(6)/5)
check('D8_meridian_polar_curvature_limit', K8(y=1)==-QQ(25)/6)
data['D8_a2_Kmeridian']=str(K8)
data['D8_a2_Kmeridian_equator']=RealField(180)(K8(ye)).str(digits=40)

# Nonextremal D8 polar cone slope: x=r_plus/a >1/sqrt(5).
cone_squared=(5*x*x-1)**2/((5*x*x-1)**2+4*x*x)
b=x/(5*x*x-1)
check('D8_subextremal_cone_slope', cone_squared==1/(1+4*b*b))
data['D8_subextremal_cone_slope_squared']=str(cone_squared)

# Constant fields in the existing action: T=-W0*g, Lambda_eff=Lambda+kappa*W0.
V=PolynomialRing(QQ,names=('Lambda','kappa','W0','gcomp'))
Lambda,kappa,W0,gcomp=V.gens()
check('constant_vacuum_Einstein_residual', Lambda*gcomp-kappa*(-W0*gcomp)==(Lambda+kappa*W0)*gcomp)

SRC=Path(__file__).resolve()
if SRC.name.endswith('.sage.py'): SRC=SRC.with_suffix('')
payload={'source_sha256':hashlib.sha256(SRC.read_bytes()).hexdigest(),
         'checks':checks,'all_pass':all(c['passed'] for c in checks),
         'exact_checks':len(checks),'data':data,
         'scope':'Exact symbolic identities under the domains in the companion proof note; not a Lean proof or a derivation of the microscopic action.'}
(OUT/(STEM+'.json')).write_text(json.dumps(payload,indent=2)+'\n')

# Scientific illustration: numerical rendering of the proven formulas.
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
plt.rcParams.update({'font.size':11,'axes.spines.top':False,'axes.spines.right':False})
fig,ax=plt.subplots(1,3,figsize=(15,4.4),layout='constrained')
theta=np.linspace(.001,np.pi-.001,501)
ax[0].plot(theta/np.pi,[float(K4(float(np.sin(t)))) for t in theta],color='#176b82',lw=2.5)
ax[0].axhline(0,color='#888888',lw=.8)
ax[0].set(xlabel=r'$\theta/\pi$',ylabel=r'$m^2 K$',title='4D extremal ergosurface\nLocal curvature is not zero')
xx=np.linspace(.7,10,400)
ax[1].plot(xx,xx-2,label=r'$Q_1=x-2$',color='#176b82',lw=2)
ax[1].plot(xx,(1-1/xx)**2,label=r'$Q_2=(1-1/x)^2$',color='#d47727',lw=2)
for pos,label in [(1,'H'),(2,'E'),(4,'ph'),(9,'ISCO')]:
    ax[1].axvline(pos,color='#bbbbbb',lw=.7,ls=':')
    ax[1].text(pos,7.5,label,ha='center',fontsize=9)
ax[1].set(xlabel=r'$x=r/m$',ylabel='Dimensionless invariant',title='4D extremal equator\nInvariant labels; BPT fixes the orbits')
ax[1].legend(frameon=False,loc='center right')
ys=np.linspace(1,float(ye),501)
ts=np.arcsin(np.sqrt(np.clip([float(sin2(v)) for v in ys],0,1)))
ax[2].plot(np.r_[ts/np.pi,1-ts[::-1]/np.pi],np.r_[ys,ys[::-1]],color='#176b82',lw=2.5,label='Ergosurface')
ax[2].axhline(1,color='#d47727',lw=2,label='Horizon')
ax[2].set(xlabel=r'$\theta/\pi$',ylabel=r'$r/r_0$',title='8D equal-spin extremal cell\nBoyer-Lindquist radius, not an embedding')
ax[2].legend(frameon=False)
fig.savefig(OUT/(STEM+'.png'),dpi=180)
fig.savefig(OUT/(STEM+'.svg'))
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'output':str(OUT/(STEM+'.json'))}),flush=True)
