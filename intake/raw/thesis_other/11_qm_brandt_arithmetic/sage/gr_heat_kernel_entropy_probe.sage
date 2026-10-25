"""Brandt walk/heat transforms, FCC continuum, and Turok quartic entropy; 2026-09-06."""
from sage.all import *
import mpmath as mp
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize_scalar
from pathlib import Path
import json, hashlib, sys
from itertools import combinations, product
from datetime import datetime, timezone

ROOT = Path.cwd()
HERE = ROOT/'thesis_final/11_qm_brandt_arithmetic'
OUT = HERE/'sage/_out'
checks, data = [], {}

def serial(x):
    if isinstance(x, dict): return {str(k):serial(v) for k,v in x.items()}
    if isinstance(x, (tuple,list)): return [serial(v) for v in x]
    if isinstance(x, (str,bool,int,float)) or x is None: return x
    return str(x)

def record(name, ok, evidence=None):
    row={'id':name,'confirmed':bool(ok),'evidence':serial(evidence)}
    checks.append(row)
    print(json.dumps(row),flush=True)

def mm(A):
    return mp.matrix([[mp.mpf(str(RealField(450)(v))) for v in row] for row in A.rows()])

BM=BrandtModule(167)
B=BM.hecke_matrix(2).change_ring(QQ)
n=B.nrows(); Id=identity_matrix(QQ,n); H=3*Id-B
D=diagonal_matrix(QQ,list(BM.monodromy_weights()))
Dh=diagonal_matrix(AA,[AA(d).sqrt() for d in D.diagonal()])
S=Dh.inverse()*B.change_ring(AA)*Dh
record('brandt.symmetric_pairing',S==S.transpose() and B*D==D*B.transpose())
cp=B.charpoly(); R=cp.parent(); x=R.gen()
Nmax=320
polys=[R(1),x]
for j in range(2,Nmax+1): polys.append((x*polys[-1]-2*polys[-2]) % cp)
p_matrices=[polys[j](B) for j in range(25)]
trace_powers=[(B**j).trace() for j in range(15)]
walk=[sum(polys[j][k]*trace_powers[k] for k in range(15)) for j in range(Nmax+1)]
transfer=[2*n,walk[1]]+[walk[j]-2*walk[j-2] for j in range(2,Nmax+1)]
record('walk.initial_sequence',walk[:9]==[15,4,20,18,38,60,144,264,446],walk[:13])
ballot=[]
for m in range(23):
    rhs=sum(((binomial(m,k)-(binomial(m,k-1) if k else 0))*2**k*p_matrices[m-2*k]
             for k in range(m//2+1)),zero_matrix(QQ,n))
    ballot.append(rhs==B**m)
record('walk.ballot_to_moments_exact',all(ballot),{'orders':list(range(23)),'mu2':(B**2).trace(),'mu4':(B**4).trace()})
Uring=PolynomialRing(QQ,'u'); u=Uring.gen()
F=(identity_matrix(Uring,n)*(1+2*u*u)-matrix(Uring,B)*u).det()
PS=PowerSeriesRing(QQ,'u',default_prec=25); Fu=PS(F)
ld=-PS.gen()*Fu.derivative()/Fu
record('walk.U_to_T_logdet_exact',all(ld[j]==transfer[j] for j in range(1,23)),transfer[1:9])
data['walks']={'U_trace':walk[:25],'T_transfer_trace':transfer[:25],
               'H_heat_Taylor':[(-1)**j*(H**j).trace()/factorial(j) for j in range(9)]}

ev=cp.roots(AA,multiplicities=False)
rows=[]
for digits in [70,100]:
    mp.mp.dps=digits
    lambdas=sorted([mp.mpf(str(RealField(450)(v))) for v in ev])
    energies=[3-v for v in lambdas]
    Sm=mm(S)
    def Z(t): return mp.fsum(mp.exp(-t*e) for e in energies)
    for tv in ['0.01','0.1','1','5','10']:
        t=mp.mpf(tv); z=2*mp.sqrt(2)*t
        coeff=[(j+1)*mp.besseli(j+1,z)/(mp.power(2,mp.mpf(j+1)/2)*t) for j in range(Nmax+1)]
        zu=mp.exp(-3*t)*mp.fsum(coeff[j]*int(walk[j]) for j in range(Nmax+1))
        zt=mp.exp(-3*t)*(n*mp.besseli(0,z)+mp.fsum(mp.power(2,-mp.mpf(j)/2)*int(transfer[j])*mp.besseli(j,z) for j in range(1,Nmax+1)))
        mu=3*t
        bound=n*mp.exp(-mu)*mp.power(mu,Nmax+1)/mp.factorial(Nmax+1)/(1-mu/(Nmax+2))
        row={'digits':digits,'t':tv,'Z':str(Z(t)),'U_error':str(abs(zu-Z(t))),
             'T_error':str(abs(zt-Z(t))),'U_analytic_tail_bound':str(bound)}
        if tv in ['0.1','1']:
            Mexp=mp.expm(-t*(3*mp.eye(n)-Sm))
            row['expm_error']=str(abs(sum(Mexp[i,i] for i in range(n))-Z(t)))
        rows.append(row)
    record('heat.bessel_%d_digits'%digits,all(mp.mpf(r['U_error'])<mp.mpf(10)**(-(digits-12)) and mp.mpf(r['T_error'])<mp.mpf(10)**(-(digits-12)) for r in rows if r['digits']==digits),rows[-5:])
data['bessel']=rows
mp.mp.dps=100
trunc=[]
for tv in ['0.01','0.1','1','5']:
    t=mp.mpf(tv)
    for cutoff in [6,12,24,60,160]:
        val=mp.exp(-3*t)*mp.fsum((j+1)*mp.besseli(j+1,2*mp.sqrt(2)*t)/(mp.power(2,mp.mpf(j+1)/2)*t)*int(walk[j]) for j in range(cutoff+1))
        trunc.append({'t':tv,'cutoff':cutoff,'absolute_error':str(abs(val-Z(t)))})
data['truncation']=trunc

proper=[]
for zv,zrefv in [('4','7'),('137.035999084','139')]:
    zv=mp.mpf(zv); zr=mp.mpf(zrefv)
    def integrand(t):
        if t==0: return n*(zv-zr)
        return mp.sign(zv-zr)*mp.exp(-(min(zv,zr)-3)*t)*(-mp.expm1(-abs(zv-zr)*t))*Z(t)/t
    integral=mp.quad(integrand,[0,mp.mpf('.01'),mp.mpf('.1'),1,10,mp.inf])
    direct=mp.fsum(mp.log((zv-v)/(zr-v)) for v in lambdas)
    proper.append({'z':str(zv),'reference':str(zr),'logdet_ratio':str(direct),'proper_time':str(integral),'error':str(abs(integral-direct))})
record('determinant.proper_time',all(mp.mpf(r['error'])<mp.mpf('1e-85') for r in proper),proper)
data['proper_time']=proper

thermal=[]
for tv in ['0.001','0.01','0.1','1','10','100']:
    t=mp.mpf(tv); zz=Z(t); weights=[mp.exp(-t*e)/zz for e in energies]
    mean=mp.fsum(w*e for w,e in zip(weights,energies))
    varE=mp.fsum(w*(e-mean)**2 for w,e in zip(weights,energies))
    entropy=-mp.fsum(w*mp.log(w) for w in weights if w>0)
    ent2=mp.log(zz)+t*mean
    thermal.append({'t':tv,'log_Z':str(mp.log(zz)),'S':str(entropy),'mean_energy':str(mean),'variance':str(varE),
                    'entropy_identity_error':str(abs(entropy-ent2)),'spectral_dimension':str(2*t*mean)})
record('entropy.canonical_identity',all(mp.mpf(r['entropy_identity_error'])<mp.mpf('1e-85') for r in thermal),thermal)
var0=(H**2).trace()/n-(H.trace()/n)**2
record('entropy.short_time_coefficient',var0==QQ(734)/225,{'S_log15_t2':-var0/2,'linear_term':0})
gamma_prime=lambda z:-1+mp.fsum(1/(z-v) for v in lambdas)+122/z
gamma_saddle=mp.findroot(gamma_prime,(137,138))
gamma=lambda z:-z+mp.fsum(mp.log(z-v) for v in lambdas)+122*mp.log(z)
gamma_second=lambda z:-mp.fsum(1/(z-v)**2 for v in lambdas)-122/z**2
record('entropy.legacy_Gamma_not_canonical_logZ',gamma_second(gamma_saddle)<0,
       {'literal_Gamma0_saddle':str(gamma_saddle),'Gamma0':str(gamma(gamma_saddle)),
        'Gamma0_second':str(gamma_second(gamma_saddle)),'canonical_C_if_z_beta':str(gamma_saddle**2*gamma_second(gamma_saddle))})
pi_vec=vector(QQ,[1/d for d in D.diagonal()]); pi_vec=pi_vec/sum(pi_vec)
record('heat.stationary_measure',pi_vec*B==3*pi_vec,{'pi':list(pi_vec)})
stat_entropy=-mp.fsum(mp.mpf(str(v))*mp.log(mp.mpf(str(v))) for v in [RealField(400)(v) for v in pi_vec])
record('constraint.zero_mode_counts',H.right_nullity()==1 and cp.gcd(cp.derivative()).degree()==0,{'single_H_kernel':1,'H_tensor_I_minus_I_tensor_H_kernel':n})
dfloat=np.array([float(v) for v in energies])
def ds(logt):
    t=np.exp(logt); w=np.exp(-t*dfloat)
    return float(2*t*np.dot(dfloat,w)/np.sum(w))
grid=np.linspace(-12,8,2001); ix=int(np.argmax([ds(v) for v in grid]))
opt=minimize_scalar(lambda lt:-ds(lt),bounds=(grid[ix-1],grid[ix+1]),method='bounded')
data['entropy']={'thermal':thermal,'variance_at_zero':var0,'stationary_Shannon':str(stat_entropy),
                  'single_cell_ds_sampled_peak':{'t':float(np.exp(opt.x)),'ds':float(-opt.fun)}}

fcc_vectors=[]
for a,b in combinations(range(3),2):
    for sa,sb in product([-1,1],repeat=2):
        vv=[0]*3; vv[a]=sa; vv[b]=sb; fcc_vectors.append(vector(QQ,vv))
symbol_errors=[]
for theta in [[mp.mpf('.13'),mp.mpf('.27'),mp.mpf('.51')], [mp.mpf('1.1'),mp.mpf('-.3'),mp.mpf('.8')]]:
    explicit=mp.fsum(1-mp.cos(sum(int(v[j])*theta[j] for j in range(3))) for v in fcc_vectors)/2
    closed=6-2*sum(mp.cos(theta[a])*mp.cos(theta[b]) for a,b in combinations(range(3),2))
    symbol_errors.append(abs(explicit-closed))
record('fcc.symbol_from_twelve_hops',max(symbol_errors)<mp.mpf('1e-85'),symbol_errors)
Kring=PolynomialRing(QQ,names=('kx','ky','kz')); kk=vector(Kring,Kring.gens())
q4=sum((vector(Kring,v)*kk)**4 for v in fcc_vectors)/192
gaussian_q4=0
for powers,coefficient in q4.dict().items():
    moment=QQ(1)
    for power in powers:
        moment*=QQ(prod(range(1,int(power),2)))/2**(power//2) if power%2==0 else 0
    gaussian_q4+=coefficient*moment
fcc=[]
for size in [64,96,128]:
    c=np.cos(2*np.pi*np.arange(size)/size)
    sym=6-2*(c[:,None,None]*c[None,:,None]+c[:,None,None]*c[None,None,:]+c[None,:,None]*c[None,None,:])
    for tau in [2,4,8,16]:
        ret=float(np.mean(np.exp(-tau*sym)))
        ratio=float(np.sqrt(2)*ret*(4*np.pi*tau)**1.5)
        fcc.append({'grid':size,'tau':tau,'return':ret,'normalized_heat_ratio':ratio,'tau_times_excess':tau*(ratio-1)})
record('fcc.heat_continuum',all(abs(r['normalized_heat_ratio']-1)<.12 for r in fcc),fcc)
record('fcc.quadrature_convergence',max(abs(a['normalized_heat_ratio']-b['normalized_heat_ratio']) for a,b in zip(fcc[4:8],fcc[8:12]))<1e-10)
record('fcc.leading_lattice_correction',gaussian_q4==QQ(3)/16,{'quartic_dispersion':q4,'a_squared_over_t_coefficient':gaussian_q4})
data['fcc']=fcc

# S^4 scalar spectrum, obtained from harmonic polynomials in five coordinates.
rr=PolynomialRing(QQ,'l'); ell=rr.gen()
deg=(ell+1)*(ell+2)*(2*ell+3)/6
dimdiff=(ell+4)*(ell+3)*(ell+2)*(ell+1)/24-(ell+2)*(ell+1)*ell*(ell-1)/24
record('sphere4.harmonic_multiplicity',deg==dimdiff)
def sphere_norm(t,radius):
    tau=t/radius**2
    cutoff=int(mp.ceil(mp.sqrt(280/tau)))+10
    trace=mp.fsum(mp.mpf((j+1)*(j+2)*(2*j+3))/6*mp.exp(-tau*j*(j+3)) for j in range(cutoff+1))
    return 6*tau**2*trace
sphere=[]
for radius in [1,2,3]:
    for tv in ['0.001','0.0001','0.00001']:
        t=mp.mpf(tv); r=mp.mpf(radius)
        f=sphere_norm(t,r); f2=sphere_norm(t/2,r)
        slope=2*(f2-1)/(t/2)-(f-1)/t
        product=f*Z(t); product2=f2*Z(t/2)
        pslope=2*(product2-n)/(t/2)-(product-n)/t
        sphere.append({'radius':radius,'t':tv,'R':str(12/r**2),'extracted_scalar_a2':str(slope),
                       'expected_scalar_a2':str(2/r**2),'extracted_Brandt_product_a2':str(pslope),
                       'expected_Brandt_product_a2':str(30/r**2-41)})
record('sphere4.curvature_heat_coefficient',all(abs(mp.mpf(r['extracted_scalar_a2'])-mp.mpf(r['expected_scalar_a2']))<mp.mpf('1e-9') for r in sphere if r['t']=='0.00001'),sphere)
record('sphere4.Brandt_product_coefficient',all(abs(mp.mpf(r['extracted_Brandt_product_a2'])-mp.mpf(r['expected_Brandt_product_a2']))<mp.mpf('1e-7') for r in sphere if r['t']=='0.00001'))
data['sphere4']=sphere

induced=[]
for uv in ['1','2','10','100']:
    cutoff=mp.mpf(uv); lower=1/cutoff**2
    integral=mp.quad(lambda t:Z(t)/t**2,[lower,1,10,mp.inf])
    threshold=mp.fsum(cutoff**2 if abs(e)<mp.mpf('1e-90') else
        cutoff**2*mp.exp(-e/cutoff**2)-e*mp.e1(e/cutoff**2) for e in energies)
    induced.append({'UV_cutoff':uv,'internal_mass_scale':1,'heat_integral':str(integral),
                    'threshold_sum':str(threshold),'error':str(abs(integral-threshold)),
                    'inverse_G_induced':str(integral/(12*mp.pi)),
                    'entropy_per_area':str(integral/(48*mp.pi)),
                    'ratio_to_15_cutoff_squared':str(integral/(15*cutoff**2))})
record('induced.scalar_heat_threshold',all(mp.mpf(r['error'])<mp.mpf('1e-80') for r in induced),induced)
cone,area,coef=var('cone area coef')
logZ_cone=4*pi*coef*(1-cone)*area
Scone=(logZ_cone-cone*diff(logZ_cone,cone)).subs(cone=1)
record('induced.conical_entropy_normalization',(Scone/(16*pi*coef*area)).simplify_full()==QQ(1)/4,
       {'entropy_from_conical_EH_term':str(Scone),'inverse_G':str(16*pi*coef)})
data['induced_scalar_model']=induced

mp.mp.dps=100
Iq=mp.quad(lambda y:mp.sqrt(1-y**4),[0,1])
Ibeta=mp.beta(mp.mpf(1)/4,mp.mpf(3)/2)/4
period=mp.ellipk(mp.mpf('0.5'))
C=4*mp.sqrt(6)*Iq
Cpaper=8*period/mp.sqrt(3)
root_upper=mp.exp(mp.j*mp.pi/4); root_lower=mp.exp(-mp.j*mp.pi/4)
cycle=2*mp.quad(lambda y:mp.sqrt(12*(1-y**4))*(root_upper-root_lower),[0,1])
record('turok.flat_constraint_action_contour',abs(-mp.j*cycle-C)<mp.mpf('1e-85'),
       {'action_cycle':str(cycle),'positive_entropy_exponent':str(-mp.j*cycle),'C':str(C)})
phaseA=mp.sqrt(3)*mp.gamma(mp.mpf(1)/4)/(2*mp.sqrt(mp.pi))
countA=4*mp.sqrt(3)*Iq/mp.pi
record('turok.quartic_entropy_coefficient',abs(C-Cpaper)<mp.mpf('1e-85') and abs(Iq-Ibeta)<mp.mpf('1e-85'),
       {'quartic_integral':str(Iq),'C_contour':str(C),'C_paper':str(Cpaper),'error':str(abs(C-Cpaper))})
record('turok.heat_to_phase_volume',abs(phaseA/mp.gamma(mp.mpf(7)/4)-countA)<mp.mpf('1e-85'),
       {'heat_beta_minus_3_over_4_coefficient':str(phaseA),'integrated_density_r_3_over_4_coefficient':str(countA),
        'gravity_entropy_over_phase_volume':str(C/countA),'expected_ratio_pi_sqrt2':str(mp.pi*mp.sqrt(2))})
scale=[]
for rad,cosmo in [(1,1),(16,1),(1,16),(16,16)]:
    sg=C*mp.power(rad,mp.mpf(3)/4)*mp.power(cosmo,-mp.mpf(1)/4)
    count=countA*mp.power(rad,mp.mpf(3)/4)*mp.power(cosmo,-mp.mpf(1)/4)
    scale.append({'r':rad,'Lambda':cosmo,'Sg_over_V_over_Lpl2':str(sg),'phase_volume':str(count),'ratio':str(sg/count)})
data['turok']={'quartic_integral':str(Iq),'C':str(C),'phase_heat_A':str(phaseA),'phase_volume_A':str(countA),'scaling':scale}
shape=[]
shape_slope=-3*mp.gamma(mp.mpf(3)/4)/mp.gamma(mp.mpf(1)/4)
for beta in [mp.mpf('.1'),mp.mpf('.01')]:
    for kappa in [mp.mpf('.0001'),mp.mpf('.00001')]:
        def shape_integral(kap):
            return mp.quad(lambda y:mp.exp(-y**4-3*kap*mp.sqrt(beta)*y*y),[0,1,mp.inf])/(mp.gamma(mp.mpf(1)/4)/4)
        extracted=(shape_integral(kappa)-shape_integral(-kappa))/(2*kappa*mp.sqrt(beta))
        shape.append({'beta':str(beta),'kappa':str(kappa),'derivative_over_sqrt_beta':str(extracted),
                      'expected':str(shape_slope),'error':str(abs(extracted-shape_slope))})
record('turok.minisuperspace_curvature_heat_scaling',max(mp.mpf(r['error']) for r in shape)<mp.mpf('1e-8'),shape)
data['turok']['curvature_shape']=shape

quartic=[]
for mesh in [4096,8192,16384]:
    extent=8.0; spacing=2*extent/(mesh+1)
    coords=np.linspace(-extent+spacing,extent-spacing,mesh)
    kinetic=1/(12*spacing**2)
    diagonal=2*kinetic+coords**4
    off=np.full(mesh-1,-kinetic)
    energies_q=eigh_tridiagonal(diagonal,off,eigvals_only=True,select='v',select_range=(0.0,1500.0),check_finite=False)
    for beta in [.1,.05,.02]:
        zq=float(np.sum(np.exp(-beta*energies_q)))
        zclass=float(phaseA)*beta**(-.75)
        quartic.append({'mesh':mesh,'beta':beta,'modes':len(energies_q),'ground_energy':float(energies_q[0]),
                        'Z_quantum':zq,'Z_phase_space':zclass,'ratio':zq/zclass})
record('turok.quantum_quartic_heat_Weyl_limit',all(abs(r['ratio']-1)<.002 for r in quartic),quartic)
extrap=[]
for j in range(3):
    estimates=[]
    for k in range(2):
        lo,hi=quartic[3*k+j],quartic[3*(k+1)+j]
        spacing_ratio=((int(hi['mesh'])+1)/(int(lo['mesh'])+1))**2
        estimates.append((spacing_ratio*hi['ratio']-lo['ratio'])/(spacing_ratio-1))
    extrap.append({'beta':quartic[j]['beta'],'coarse_pair_ratio':estimates[0],
                   'fine_pair_ratio':estimates[1],'difference':abs(estimates[1]-estimates[0])})
record('turok.quartic_mesh_convergence',max(float(r['difference']) for r in extrap)<1e-6,extrap)
data['quartic_quantum']=quartic
data['quartic_extrapolation']=extrap

source_files=[HERE/'chapter.md',HERE/'gr_derivation.md',HERE/'turok_convergence_synthesis.md',
 HERE/'sage/gr_heat_kernel_entropy_probe.sage',ROOT/'thesis_final/experiments/sage/ch12_cosmology/gravitational_entropy_from_spectral_action.sage',
 ROOT/'thesis_final/experiments/sage/ch14_number_theory/265_heat_kernel_entropy_limit.sage',
 ROOT/'thesis_final/notes/Turok Correspondance/notebooks/32_ir_uv_two_rates_ricci_vs_heat.sage',
 ROOT/'thesis_final/notes/Turok Correspondance/turok papers/2022_turok_boyle_gravitational_entropy_flatness_puzzles_2201.07279.txt',
 ROOT/'thesis_final/Refs/_inbox/1302.4644_cjk_heat_kernel.txt',
 ROOT/'thesis_final/Refs/_inbox/9404039_jacobson_induced_gravity.txt',ROOT/'thesis_final/Refs/papers/jacobson1995.md',
 ROOT/'thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/ChebyshevIhara.lean',
 ROOT/'thesis_final/16_riemann_hypothesis/lean_rh_final/.lake/packages/mathlib/Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean']
payload={'generated_utc':datetime.now(timezone.utc).isoformat(),'sage_version':version(),
 'checks_confirmed':sum(r['confirmed'] for r in checks),'checks_total':len(checks),'checks':checks,'data':serial(data),
 'source_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in source_files},
 'count_semantics':'Checks cover derived identities, numerical convergence, and explicit scope tests; they do not certify a derivation of GR from Brandt arithmetic.'}
target=OUT/'gr_heat_kernel_entropy_probe.json'
target.write_text(json.dumps(payload,indent=2)+'\n')
print('RESULT',payload['checks_confirmed'],payload['checks_total'],target,flush=True)
if not all(r['confirmed'] for r in checks):sys.exit(1)
