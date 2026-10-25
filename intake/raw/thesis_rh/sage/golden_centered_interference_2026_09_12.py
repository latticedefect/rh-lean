"""Compare midpoint-aligned and common-base Polya interference.

Same literal jump norms; different off-diagonal assembly. Floating point,
not an interval proof. No fitted normalization or arithmetic lift claim.
"""
from pathlib import Path
from fractions import Fraction
import json
import numpy as np

HERE = Path(__file__).resolve().parent
source = json.loads((HERE/'_out/golden_cross_prime_interference_2026_09_12.json').read_text())
rs = np.array([[float(Fraction(x)) for x in v]
               for v in source['coefficients_r_plus_s_sqrt5']])
p = np.array(source['recorded_primes'], dtype=float)
shifts = np.log(p)
h = np.sqrt(np.log(p)/np.sqrt(p))/np.sqrt(p)


def phi(w):
    x = np.abs(np.asarray(w))
    ans = np.zeros_like(x)
    for n in range(1, 9):
        ans += (2*np.pi**2*n**4*np.exp(4.5*x)-3*np.pi*n**2*np.exp(2.5*x))*np.exp(-np.pi*n*n*np.exp(2*x))
    return ans


def window(w, radius, freq):
    z = np.asarray(w)/radius
    ans = np.zeros_like(z)
    mask = np.abs(z) < 1
    ans[mask] = np.exp(1-1/(1-z[mask]**2))*np.cos(freq*np.asarray(w)[mask])
    return ans


def probe(step):
    t = np.linspace(-6, 6, round(12/step)+1)
    q = np.full(len(t), t[1]-t[0]);q[[0,-1]] *= .5
    left, right = t[None,:]-shifts[:,None]/2, t[None,:]+shifts[:,None]/2
    pl, pr = phi(left), phi(right)
    weight = np.sqrt(pl*pr)
    common_right = t[None,:]+shifts[:,None]
    common_weight = np.sqrt(phi(t)[None,:]*phi(common_right))
    rho = 4*np.cosh(t/2)*phi(t)
    rows=[]
    for radius in (.35,.7,1.4,2.8):
        for freq in (0.,4.,12.):
            fl,fr = window(left,radius,freq),window(right,radius,freq)
            f0=window(t,radius,freq)
            d = weight*(fr-fl)
            dc = common_weight*(window(common_right,radius,freq)-f0)
            energies = np.sum(q*d*d,axis=1)
            common_energies = np.sum(q*dc*dc,axis=1)
            norm_error = float(np.max(np.abs(energies-common_energies)))
            parity_error = float(np.max(np.abs(d+d[:,::-1])))
            assert norm_error < 2e-10 and parity_error < 2e-12
            X,Y = rs[:,0]@(h[:,None]*d),rs[:,1]@(h[:,None]*d)
            B = float(np.dot(q,X*X+5*Y*Y))
            Xc,Yc=rs[:,0]@(h[:,None]*dc),rs[:,1]@(h[:,None]*dc)
            Bc=float(np.dot(q,Xc*Xc+5*Yc*Yc))
            cross=-2*h[0]*h[1]*np.dot(q,d[0]*d[1])
            W4=np.sqrt(pl[0]*pr[0]*pl[1]*pr[1])
            ratio_edges=(fr[0]-fr[1])**2+(fl[0]-fl[1])**2
            product_edges=(fr[0]-fl[1])**2+(fl[0]-fr[1])**2
            R=float(h[0]*h[1]*np.dot(q*W4,ratio_edges))
            P=float(h[0]*h[1]*np.dot(q*W4,product_edges))
            error=float(abs(cross-R+P))
            assert error < 2e-12
            var=float(np.dot(q*rho,f0*f0)-np.dot(q*rho,f0)**2)
            rows.append(dict(radius=radius,frequency=freq,variance_eighth=var/8,
                             centered_born=B,common_base_born=Bc,
                             centered_cross23=float(cross),ratio_edge_pair=R,product_edge_pair=P,
                             centered_over_variance_eighth=B/(var/8),
                             minus_cross_over_variance_eighth=float(-cross/(var/8)),
                             norm_preservation_error=norm_error,odd_parity_error=parity_error,
                             four_endpoint_identity_error=error))
    return rows


def continuum_probe(nodes, step):
    """Compare the actual archimedean energy and variance in midpoint coordinates."""
    t=np.linspace(-4,4,round(8/step)+1)
    qt=np.full(len(t),t[1]-t[0]);qt[[0,-1]]*=.5
    z,qz=np.polynomial.legendre.leggauss(nodes)
    u=(z+1)*2.5;qu=qz*2.5  # u in (0,5)
    left=t[None,:]-u[:,None]/2;right=t[None,:]+u[:,None]/2
    density=phi(left)*phi(right)
    arch_kernel=np.exp(-u/2)/(-np.expm1(-2*u))
    variance_kernel=np.cosh(t)[None,:]+np.cosh(u[:,None]/2)
    # Literal prime-power support through 167, with the original Lambda(n)/sqrt(n).
    teeth=[];beta=[]
    for prime in range(2,168):
        if all(prime%d for d in range(2,int(prime**.5)+1)):
            n=prime
            while n<=167:
                teeth.append(n);beta.append(np.log(prime)/np.sqrt(n));n*=prime
    a=np.log(np.array(teeth,dtype=float))
    lp=t[None,:]-a[:,None]/2;rp=t[None,:]+a[:,None]/2
    prime_density=phi(lp)*phi(rp)
    rho=4*np.cosh(t/2)*phi(t)
    result=[]
    for radius,freq in ((.35,0.),(.7,0.),(1.4,0.),(1.4,12.)):
        diff=window(right,radius,freq)-window(left,radius,freq)
        squares=density*diff*diff
        arch=float(np.dot(qu*arch_kernel,squares@qt))
        var_edges=float(np.dot(qu,(squares*variance_kernel)@qt))
        fp=window(t,radius,freq)
        var=float(np.dot(qt*rho,fp*fp)-np.dot(qt*rho,fp)**2)/8
        dp=window(rp,radius,freq)-window(lp,radius,freq)
        prime_energy=float(np.dot(beta,(prime_density*dp*dp)@qt))
        result.append(dict(radius=radius,frequency=freq,arch_energy=arch,
                           prime_energy_through_167=prime_energy,variance_eighth=var,
                           variance_from_centered_kernel=var_edges,
                           variance_kernel_error=abs(var-var_edges),
                           arch_over_variance_eighth=arch/var,
                           prime_over_variance_eighth=prime_energy/var,
                           weil_cutoff_over_variance_eighth=(arch+prime_energy-var)/var))
    return result


coarse,fine=probe(.002),probe(.001)
continuum_coarse=continuum_probe(256,.002)
continuum_fine=continuum_probe(512,.001)
report=dict(status='floating-point coordinate comparison, not a canonical arithmetic lift',
            level=167,primes=p.astype(int).tolist(),normalization='a_n/sqrt(n), equal embedding average',
            half_log_ratio=float(np.log(3/2)/2),half_log_product=float(np.log(6)/2),
            max_two_mesh_absolute_difference=max(abs(a[k]-b[k]) for a,b in zip(coarse,fine)
                for k in ('centered_born','centered_cross23','ratio_edge_pair','product_edge_pair')),
            coarse=coarse,fine=fine,continuum_coarse=continuum_coarse,
            continuum_fine=continuum_fine,
            continuum_max_two_mesh_absolute_difference=max(abs(a[k]-b[k])
                for a,b in zip(continuum_coarse,continuum_fine)
                for k in ('arch_energy','prime_energy_through_167','variance_from_centered_kernel')))
(HERE/'_out/golden_centered_interference_2026_09_12.json').write_text(json.dumps(report,indent=2)+'\n')
print('Max two-mesh difference:',report['max_two_mesh_absolute_difference'])
for row in fine:
    print({k:row[k] for k in ('radius','frequency','centered_over_variance_eighth',
                              'minus_cross_over_variance_eighth','odd_parity_error')})
print('Continuum max two-mesh difference:',report['continuum_max_two_mesh_absolute_difference'])
for row in continuum_fine:
    print('Continuum:',row)
