"""Reciprocal lepton determinant force and coupled graph evolution, 2026-09-06."""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
import json, hashlib
import numpy as np
from scipy.optimize import linprog

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
outdir=src.parent/'_out'
inputs=outdir/'lepton_banach_chemical_ricci.json'
prior=json.loads(inputs.read_text())
checks=[]
def check(name,condition):
    ok=bool(condition); checks.append({'name':name,'passed':ok})
    assert ok,name

RF=RealField(160)
phi=(1+RF(5).sqrt())/2
lnphi=phi.log()
reports=[]
for rec,c,bb,digits in zip(prior['rows'],[QQ(3)/13,QQ(33)/46],
                          [QQ(144)/13,QQ(305)/18],
                          [[0,-1,-22,35,9,-85,-53,116],[0,-21,-34,-49,89,-103,-116,86]]):
    p=int(rec['level']); BM=BrandtModule(p)
    B=matrix(QQ,BM.hecke_matrix(2)); size=B.nrows()
    D=diagonal_matrix(QQ,BM.monodromy_weights())
    C=D.inverse()*B
    check(str(p)+'_symmetric_conductance',C==C.transpose())
    support=[(i,j) for i in range(size) for j in range(i,size) if C[i,j]]
    edge_ids=[e for e,(i,j) in enumerate(support) if i!=j]
    edges=[support[e] for e in edge_ids]
    basis=[]
    for i,j in support:
        E=matrix(QQ,size); E[i,j]=1; E[j,i]=1
        basis.append(E)
    weights=vector(QQ,[C[i,j] for i,j in support])
    degree=vector(QQ,[sum(C.row(i)) for i in range(size)])
    deriv=[]
    for E in basis:
        ed=vector(QQ,[sum(E.row(i)) for i in range(size)])
        deriv.append(3*diagonal_matrix([1/z for z in degree])*E-diagonal_matrix([ed[i]/degree[i] for i in range(size)])*B)
    check(str(p)+'_scale_null',sum((w*A for w,A in zip(weights,deriv)),matrix(QQ,size))==0)
    xq=QQ(200 if p==263 else 3500)
    Rq=(xq*identity_matrix(QQ,size)-B).inverse()
    # n-derivative of (c/log(phi))*Tr(R T_e), cancelling log(phi).
    cross=[-c*xq*(Rq*Rq*A).trace() for A in deriv]
    scalar_cross=[-c*xq*(Rq*A*Rq).trace() for A in deriv]
    check(str(p)+'_reciprocity_exact',cross==scalar_cross and any(z!=0 for z in cross))
    Vinitial=matrix(QQ,rec['Tdot'])
    check(str(p)+'_nonzero_geometric_scalar_mixed_response',(Rq*Vinitial*Rq).trace()!=0)
    root=RF(rec['n_star']); x=phi**root
    R=(x*identity_matrix(RF,size)-matrix(RF,B)).inverse()
    force=vector(RF,[RF(c)/lnphi*(R*matrix(RF,A)).trace() for A in deriv])
    mixed=vector(RF,[-RF(c)*x*(R*R*matrix(RF,A)).trace() for A in deriv])
    h=RF('1e-12')
    Rp=(phi**(root+h)*identity_matrix(RF,size)-matrix(RF,B)).inverse()
    Rm=(phi**(root-h)*identity_matrix(RF,size)-matrix(RF,B)).inverse()
    mixedfd=vector(RF,[RF(c)/lnphi*((Rp-Rm)*matrix(RF,A)).trace()/(2*h) for A in deriv])
    check(str(p)+'_mixed_derivative_fd',max(abs(a-b) for a,b in zip(mixed,mixedfd))<RF('1e-22'))
    check(str(p)+'_force_scale_null',abs(vector(RF,weights)*force)<RF('1e-40'))

    delta=sum(QQ(digits[k])/240**(k+1) for k in range(8))
    Cf=np.array(C,dtype=float)
    bf=np.array([np.array(E,dtype=float) for E in basis])
    w0=np.array(weights,dtype=float)
    ident=np.eye(size)
    cf=float(c); center=float(bb+delta); logphi=float(lnphi)
    graph=Graph([list(range(size)),edges],format='vertices_and_edges')
    plans=[]
    for eid in edge_ids:
        i,j=support[eid]
        aa=np.flatnonzero(Cf[i]>0); zz=np.flatnonzero(Cf[j]>0)
        Aeq=np.zeros((len(aa)+len(zz),len(aa)*len(zz)))
        costs=[]
        for ai,a in enumerate(aa):
            for zi,z in enumerate(zz):
                col=ai*len(zz)+zi
                Aeq[ai,col]=1; Aeq[len(aa)+zi,col]=1
                costs.append(float(graph.distance(int(a),int(z))))
        plans.append((eid,i,j,aa,zz,Aeq,np.array(costs)))

    def state(w,n):
        Cnow=np.einsum('e,eij->ij',w,bf)
        deg=Cnow.sum(axis=1)
        P=Cnow/deg[:,None]; T=3*P
        xx=np.exp(logphi*n)
        inv=np.linalg.inv(xx*ident-T)
        spectral=xx*np.trace(inv)-size
        scalar=n-center-cf*spectral
        # T_e = 3 E_e/d_i - (E_e 1)_i T_ij/d_i.
        ed=bf.sum(axis=2)
        Te=3*bf/deg[None,:,None]-ed[:,:,None]*T[None,:,:]/deg[None,:,None]
        forces=cf/logphi*np.einsum('ij,eji->e',inv,Te)
        sg,ld=np.linalg.slogdet(ident-T/xx)
        assert sg>0
        potential=(n-center)**2/2-cf/logphi*ld
        kap=np.zeros(len(support))
        for eid,i,j,aa,zz,Aeq,cost in plans:
            lp=linprog(cost,A_eq=Aeq,b_eq=np.concatenate([P[i,aa],P[j,zz]]),bounds=(0,None),method='highs')
            assert lp.success
            kap[eid]=1-lp.fun
        return scalar,forces,potential,kap,T,deg

    def equilibrium(T,start):
        n=start
        for k in range(30):
            xx=np.exp(logphi*n)
            nxt=center+cf*(xx*np.trace(np.linalg.inv(xx*ident-T))-size)
            if abs(nxt-n)<1e-13: return nxt
            n=nxt
        return n

    sc,fo,pot,ka,T,deg=state(w0,float(root)+0.001)
    ka-=np.dot(w0,ka)/w0.sum()
    fproj=fo-np.dot(w0,fo)/w0.sum()
    wt=-w0*(ka+fproj)
    nt=-sc/0.1
    rhs=-sc*sc/0.1-np.dot(w0,fproj*fproj)-np.dot(w0,fo*ka)
    chain=sc*nt+np.dot(fo,wt)
    check(str(p)+'_energy_balance',abs(chain-rhs)<1e-15)
    eps=1e-5
    vplus=state(w0+eps*wt,float(root)+0.001+eps*nt)[2]
    vminus=state(w0-eps*wt,float(root)+0.001-eps*nt)[2]
    check(str(p)+'_energy_balance_fd',abs((vplus-vminus)/(2*eps)-rhs)<1e-9)

    runs=[]
    for eta,dt in [(0.,0.02),(1.,0.02),(1.,0.01),(3.,0.02)]:
        eta=float(eta); dt=float(dt)
        w=w0.copy(); n=float(root)+0.001; samples=[]
        count=int(round(1./dt)); max_ward=0.; max_pairing=0.
        min_pi=1.; min_kernel=1.; maxlag=0.
        for step in range(count+1):
            sc,fo,pot,ka,T,deg=state(w,n)
            pi=deg/deg.sum()
            ward=np.max(np.abs(T.sum(axis=1)-3))
            pairing=np.max(np.abs(pi[:,None]*T-(pi[:,None]*T).T))
            max_ward=max(max_ward,ward); max_pairing=max(max_pairing,pairing)
            min_pi=min(min_pi,float(pi.min()))
            sym=np.sqrt(pi)[:,None]*T/np.sqrt(pi)[None,:]
            eig=np.linalg.eigvalsh(sym)
            min_kernel=min(min_kernel,float((1-eig/np.exp(logphi*n)).min()))
            eq=equilibrium(T,n)
            maxlag=max(maxlag,abs(n-eq))
            if step in [0,count//2,count]:
                samples.append({'rho':step*dt,'n':n,'equilibrium_n':eq,'lag':n-eq,'potential':pot,
                                'mass_MeV':float(0.51099895069)*np.exp(logphi*n)})
            if step<count:
                speed=ka+eta*fo
                speed-=np.dot(w,speed)/w.sum()
                w*=np.exp(-dt*speed)
                w*=w0.sum()/w.sum()
                n-=dt*sc/0.1
        check(str(p)+'_positive_weights_%s_%s'%(eta,dt),np.all(w>0))
        check(str(p)+'_Ward_Born_%s_%s'%(eta,dt),max_ward<1e-12 and max_pairing<1e-12 and min_pi>0)
        check(str(p)+'_positive_kernel_%s_%s'%(eta,dt),min_kernel>0)
        runs.append({'eta':eta,'dt':dt,'tau_n':0.1,'samples':samples,'end_weights':w.tolist(),
                     'max_Ward_error':max_ward,'max_pairing_error':max_pairing,'min_pi':min_pi,
                     'min_auxiliary_kernel_eigenvalue':min_kernel,'max_lag':maxlag})
        print(json.dumps({'level':p,'eta':eta,'dt':dt,'end':samples[-1]}),flush=True)
    coarse=runs[1]; fine=runs[2]
    difference=abs(coarse['samples'][-1]['n']-fine['samples'][-1]['n'])
    check(str(p)+'_step_refinement',difference<1e-5)
    backreaction_difference=max(abs(a-b) for a,b in zip(runs[0]['end_weights'],runs[1]['end_weights']))
    check(str(p)+'_backreaction_nonzero',backreaction_difference>1e-10)
    reports.append({'level':p,'support':support,'initial_force':[str(a) for a in force],
                    'mixed_derivative':[str(a) for a in mixed],'exact_mixed_witness':str(next(a for a in cross if a!=0)),
                    'energy_balance':{'derivative':chain,'dissipation_and_Ricci_work':rhs},
                    'runs':runs,'step_refinement_n_difference':difference,
                    'backreaction_max_weight_difference':backreaction_difference})

data={'sage':SAGE_VERSION,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
      'input_sha256':hashlib.sha256(inputs.read_bytes()).hexdigest(),'reports':reports,'checks':checks,
      'all_checks_passed':all(x['passed'] for x in checks),
      'scope':'Conditional auxiliary determinant model. Coupling eta and scalar relaxation time are specified assumptions, not derived cell constants. Ricci recomputed every step; no common gravitational potential or microscopic black-hole action claimed.'}
(outdir/'lepton_cell_backreaction.json').write_text(json.dumps(data,indent=2,default=str)+'\n')
print(json.dumps({'checks':len(checks),'all_checks_passed':data['all_checks_passed']}))
