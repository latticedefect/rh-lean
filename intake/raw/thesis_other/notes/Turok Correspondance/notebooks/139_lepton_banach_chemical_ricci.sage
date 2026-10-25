"""Lepton Banach contraction, chemical-factor identity and Ricci response, 2026-09-06 (notebook 139; copy of experiments/sage/lepton_banach_chemical_ricci.sage)."""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
import json, hashlib

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
RF = RealField(220)
RI = RealIntervalField(220)
phi = (1+RF(5).sqrt())/2
lnphi = phi.log()
me = RF('0.51099895069')
checks = []
def check(name, condition):
    ok = bool(condition)
    checks.append({'name':name, 'passed':ok})
    assert ok, name

S = PolynomialRing(QQ, ['t','a'])
t,a = S.gens()
K = S.fraction_field()
t,a = K(t),K(a)
u = t/(1+2*t*t)
D = 1-a*t+2*t*t
N = (a*t-4*t*t)/D
check('single_factor_identity', 1-u*a == D/(1+2*t*t))
check('resolvent_twisted_number_identity', a*u/(1-a*u) == (N+4*t*t/(1+2*t*t))/((1-2*t*t)/(1+2*t*t)))
check('fixed_x_phase_response_kernel', u/(1-u*a)**2 == t*(1+2*t*t)/D**2)

def curvature_tangent(B):
    size = B.nrows()
    edges = [(i,j) for i in range(size) for j in range(i+1,size) if B[i,j]]
    graph = Graph([list(range(size)),edges],format='vertices_and_edges')
    P = B/3
    kap = matrix(QQ,size)
    for i,j in edges:
        aa = [k for k in range(size) if B[i,k]]
        bb = [k for k in range(size) if B[j,k]]
        lp = MixedIntegerLinearProgram(maximization=False,solver='PPL')
        f = lp.new_variable(real=True,nonnegative=True)
        lp.set_objective(sum(graph.distance(k,l)*f[k,l] for k in aa for l in bb))
        for k in aa:
            lp.add_constraint(sum(f[k,l] for l in bb) == P[i,k])
        for l in bb:
            lp.add_constraint(sum(f[k,l] for k in aa) == P[j,l])
        lp.solve()
        cost = QQ(lp.get_objective_value())
        plan = lp.get_values(f)
        check('transport_primal_%s_%s_%s'%(size,i,j), all(sum(QQ(plan[k,l]) for l in bb)==P[i,k] for k in aa) and all(sum(QQ(plan[k,l]) for k in aa)==P[j,l] for l in bb))
        kap[i,j] = kap[j,i] = 1-cost
    local = [sum(P[i,j]*kap[i,j] for j in range(size)) for i in range(size)]
    V = matrix(QQ,size,size,lambda i,j:B[i,j]*(local[i]-kap[i,j]))
    check('tangent_rows_%s'%size, V*vector(QQ,[1]*size)==0)
    return V

params = [('muon',263,QQ(144)/13,QQ(3)/13,[0,-1,-22,35,9,-85,-53,116]),
          ('tau',349,QQ(305)/18,QQ(33)/46,[0,-21,-34,-49,89,-103,-116,86])]
rows = []
for name,level,b,c,digits in params:
    BM = BrandtModule(level)
    B = matrix(QQ,BM.hecke_matrix(2))
    size = B.nrows()
    cp = B.charpoly()
    ev = [RF(lam) for lam,mult in cp.roots(AA) for j in range(mult)]
    delta = sum(QQ(digits[k])/240**(k+1) for k in range(8))
    def solve(poly,delta_value=delta,start=b):
        dp = poly.derivative()
        n = RF(start)
        for step in range(150):
            x = phi**n
            nxt = RF(b+delta_value)+RF(c)*(x*dp(x)/poly(x)-size)
            if abs(nxt-n)<RF(2)**(-185):
                return nxt,int(step+1)
            n = nxt
        raise AssertionError('iteration did not converge')
    n,steps = solve(cp)
    x = phi**n
    fp = -RF(c)*lnphi*sum(x*lam/(x-lam)**2 for lam in ev)
    residual = n-RF(b+delta)-RF(c)*sum(lam/(x-lam) for lam in ev)
    check(name+'_fixed_point',abs(residual)<RF(2)**(-175))
    ei = [RI(lam) for lam,mult in cp.roots(AA) for j in range(mult)]
    ni = RI(b-QQ(1)/100,b+QQ(1)/100)
    phii=(1+RI(5).sqrt())/2
    xi=(ni*phii.log()).exp()
    fi=RI(b+delta)+RI(c)*sum(lam/(xi-lam) for lam in ei)
    fpi=-RI(c)*phii.log()*sum(xi*lam/(xi-lam)**2 for lam in ei)
    check(name+'_self_map_interval',fi.lower()>ni.lower() and fi.upper()<ni.upper())
    check(name+'_contraction_interval',max(abs(fpi.lower()),abs(fpi.upper()))<1)
    V=curvature_tangent(B)
    I=identity_matrix(RF,size)
    resolvent=(x*I-matrix(RF,B)).inverse()
    spectral_drive=RF(c)*x*(resolvent*matrix(RF,V)*resolvent).trace()
    ndot=spectral_drive/(1-fp)
    fd_rows=[]
    for eps in [QQ(1)/1000,QQ(1)/10000]:
        np,sp=solve((B+eps*V).charpoly())
        nm,sm=solve((B-eps*V).charpoly())
        fd=(np-nm)/(2*RF(eps))
        fd_rows.append({'h':str(eps),'n_dot':str(fd),'error':str(abs(fd-ndot))})
    check(name+'_implicit_derivative_fd',abs(fd-ndot)<RF('1e-10'))
    tt=2/(x+(x*x-8).sqrt())
    rr=RF(2).sqrt()*tt
    dtot=[1-lam*tt+2*tt*tt for lam in ev]
    number=sum((lam*tt-4*tt*tt)/dd for lam,dd in zip(ev,dtot))
    ss=(number+4*size*tt*tt/(1+2*tt*tt))/((1-2*tt*tt)/(1+2*tt*tt))
    check(name+'_full_resolvent_twist_conversion',abs(ss-sum(lam/(x-lam) for lam in ev))<RF('1e-55'))
    check(name+'_determinant_conversion',abs(prod(1-lam/x for lam in ev)-prod(dtot)/(1+2*tt*tt)**size)<RF('1e-55'))
    def potential(v):
        xx=phi**v
        return (v-RF(b+delta))**2/2-RF(c)/lnphi*sum((1-lam/xx).log() for lam in ev)
    hh=RF('1e-12')
    second=(potential(n+hh)-2*potential(n)+potential(n-hh))/(hh*hh)
    check(name+'_potential_curvature',abs(second-(1-fp))<RF('1e-20'))
    descent=[]
    for initial in [b-QQ(1)/100,b+QQ(1)/100]:
        current=RF(initial)
        sample=[]
        for j in range(5):
            xx=phi**current
            nxt=RF(b+delta)+RF(c)*sum(lam/(xx-lam) for lam in ev)
            check(name+'_potential_descent_%s_%s'%(initial,j),potential(nxt)<potential(current))
            sample.append({'n':str(current),'error':str(abs(current-n)),
                           'potential_excess':str(potential(current)-potential(n))})
            current=nxt
        descent.append(sample)
    cusp=[lam for lam in ev if abs(lam-3)>RF('1e-50')]
    check(name+'_cusp_chemical_band',len(cusp)==size-1 and all(abs(lam)<2*RF(2).sqrt() for lam in cusp))
    starts=[]
    for initial in [b-QQ(1)/100,b+QQ(1)/100]:
        nn,iterations=solve(cp,start=initial)
        check(name+'_basin_'+str(initial),abs(nn-n)<RF('1e-50'))
        starts.append({'start':str(initial),'iterations':iterations})
    n0,_=solve(cp,delta_value=0)
    record={'name':name,'level':int(level),'H':size,'n_star':str(n),'mass_MeV':str(me*x),
            'mass_without_digits_MeV':str(me*phi**n0),'iterations':steps,'starts':starts,
            'F_prime':str(fp),'certified_interval':[str(ni.lower()),str(ni.upper())],
            'certified_F_range':[str(fi.lower()),str(fi.upper())],
            'certified_F_prime_range':[str(fpi.lower()),str(fpi.upper())],
            'potential_second_derivative':str(1-fp),'potential_descent':descent,
            'ricci_partial_F':str(spectral_drive),'ricci_n_dot':str(ndot),
            'ricci_log_mass_dot':str(lnphi*ndot),'ricci_mass_dot_MeV':str(me*x*lnphi*ndot),
            'finite_differences':fd_rows,'euler_t':str(tt),'oscillator_r':str(rr),
            'effective_beta_at_q2':str(-rr.log()/RF(2).log()),
            'Tdot':[[str(a) for a in row] for row in V.rows()]}
    rows.append(record)
    print(json.dumps({k:v for k,v in record.items() if k!='Tdot'}),flush=True)

out={'sage':SAGE_VERSION,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
     'rows':rows,'checks':checks,'all_checks_passed':all(c['passed'] for c in checks),
     'scope':'Original Ch7 mass fixed points; fixed b,c,delta,phi,me. Normalized Ollivier Ricci tangent at each own particle level, loops curvature zero, shortest-path cost. Local response, not a physical-time or microscopic action derivation.'}
(src.parent/'_out'/'139_lepton_banach_chemical_ricci.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_checks_passed':out['all_checks_passed']}))
