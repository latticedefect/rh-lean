"""Test a specified prime-only signed Fricke pairing without fitted scales."""
from pathlib import Path
import json
import numpy as np

HERE=Path(__file__).resolve().parent
arith=json.loads((HERE/'_out/fricke_full_cusp_pairing_2026_09_12.json').read_text())
reference=json.loads((HERE/'_out/golden_centered_interference_2026_09_12.json').read_text())
teeth=np.array(arith['teeth'],dtype=float)


def phi(w):
    x=np.abs(np.asarray(w));z=np.zeros_like(x)
    for n in range(1,9):
        z+=(2*np.pi**2*n**4*np.exp(4.5*x)-3*np.pi*n**2*np.exp(2.5*x))*np.exp(-np.pi*n*n*np.exp(2*x))
    return z


def bump(w,r,k):
    z=np.asarray(w)/r;out=np.zeros_like(z);mask=np.abs(z)<1
    out[mask]=np.exp(1-1/(1-z[mask]**2))*np.cos(k*np.asarray(w)[mask])
    return out


def von_mangoldt(n):
    for p in range(2,int(n)+1):
        if int(n)%p==0:
            m=int(n)
            while m%p==0:m//=p
            return np.log(p) if m==1 else 0.
    return 0.


def calculate(step):
    t=np.linspace(-6,6,round(12/step)+1)
    q=np.full(len(t),t[1]-t[0]);q[[0,-1]]*=.5
    a=np.log(teeth)
    l=t[None,:]-a[:,None]/2;r=t[None,:]+a[:,None]/2
    beta=np.array([von_mangoldt(n)/np.sqrt(n) for n in teeth])
    scale=np.sqrt(beta[:,None]*phi(l)*phi(r))
    rows=[]
    for ref in reference['continuum_fine']:
        R,k=ref['radius'],ref['frequency']
        v=scale*(bump(r,R,k)-bump(l,R,k))
        C=(v*q)@v.T
        target=ref['arch_energy']-ref['variance_eighth']
        for level in arith['levels']:
            lam=np.array([f['raw_coefficients'] for f in level['forms']])/np.sqrt(teeth)
            omega=np.array([f['harmonic_weight'] for f in level['forms']])
            eps=np.array([f['brandt_fricke_sign'] for f in level['forms']])
            gram=lam.T@(omega[:,None]*lam)
            twisted=lam.T@((omega*eps)[:,None]*lam)
            Q=float(np.sum(gram*C));T=float(np.sum(twisted*C))
            plus=float(np.sum(omega[eps==1]*np.einsum('ij,jk,ik->i',lam[eps==1],C,lam[eps==1])))
            minus=float(np.sum(omega[eps==-1]*np.einsum('ij,jk,ik->i',lam[eps==-1],C,lam[eps==-1])))
            assert abs(Q-plus-minus)<1e-12
            assert abs(T-plus+minus)<1e-12
            assert abs(T)<=Q+1e-12
            assert plus>=-1e-12 and minus>=-1e-12
            unit=ref['variance_eighth']
            rows.append(dict(level=level['level'],radius=R,frequency=k,
                             Q_over_target=Q/unit,T_over_target=T/unit,
                             arch_minus_variance_over_target=target/unit,
                             signed_match_error_over_target=(T-target)/unit,
                             plus_projection_twice_over_target=2*plus/unit,
                             minus_projection_twice_over_target=2*minus/unit,
                             prime_energy_through_167_over_target=ref['prime_energy_through_167']/unit,
                             Q=Q,T=T))
    return rows


coarse,fine=calculate(.002),calculate(.001)
report=dict(status='finite full-cusp numerical test; no limiting identity asserted',
            candidate='T = archimedean energy minus variance/8, with Q matching prime energy',
            levels=[x['level'] for x in arith['levels']],teeth=arith['teeth'],
            normalization=arith['normalization'],
            max_two_mesh_absolute_difference=max(abs(x[k]-y[k]) for x,y in zip(coarse,fine) for k in ('Q','T')),
            results=fine)
(HERE/'_out/fricke_signed_window_test_2026_09_12.json').write_text(json.dumps(report,indent=2)+'\n')
print('Levels:',report['levels'],'mesh difference:',report['max_two_mesh_absolute_difference'])
for row in fine:print(row)
