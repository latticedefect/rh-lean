"""Golden-mode profile forms: exact variance decomposition and interval spectral bounds."""
from sage.all import *
from pathlib import Path
import numpy as np
import json, hashlib, math

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src=src.with_suffix('')
R=RealIntervalField(128)
checks=[]
def check(name,claim):
    assert bool(claim),name
    checks.append(name)
def pp_terms(P):
    for q in prime_range(2,P+1):
        n,e=ZZ(q),1
        while n<=P:
            yield n,q,e
            n*=q
            e+=1
def form(A,G,phi):
    dp=diagonal_matrix(phi)
    return dp*G*A*dp-diagonal_matrix(vector(phi).pairwise_product(G*A*vector(phi)))
def certified_posdef(A,label):
    n=A.nrows()
    L=identity_matrix(R,n)
    piv=[]
    for j in range(n):
        d=A[j,j]-sum(L[j,k]**2*piv[k] for k in range(j))
        check(label+'_pivot_'+str(j),d.lower()>0)
        piv.append(d)
        for i in range(j+1,n):
            L[i,j]=(A[i,j]-sum(L[i,k]*L[j,k]*piv[k] for k in range(j)))/d
    return min(d.lower() for d in piv)

rows=[]
for P in [23,167,383]:
    M=BrandtModule(P)
    M.hecke_matrix(P,algorithm='brandt')
    B=matrix(QQ,M.hecke_matrix(2,algorithm='brandt'))
    h=B.nrows()
    I=identity_matrix(QQ,h)
    mu=vector(QQ,[1/QQ(w) for w in M.monodromy_weights()])
    G=diagonal_matrix(mu)
    W=sum(mu)
    one=vector(QQ,[1]*h)
    P0=one.column()*mu.row()/W
    V=(B*B+B-I).right_kernel().basis_matrix().transpose()
    N=V.transpose()*G*V
    Bg=N.inverse()*V.transpose()*G*B*V
    lam=(AA(5).sqrt()-1)/2
    z=(matrix(AA,Bg)-lam*identity_matrix(AA,2)).right_kernel().basis()[0]
    v=matrix(AA,V)*z
    v/=max(abs(t) for t in v)
    if next(t for t in v if t!=0)<0:
        v=-v
    check(str(P)+'_golden_eigenmode',B*v==lam*v)
    check(str(P)+'_centered_mode',mu*v==0)
    A=zero_matrix(R,h)
    Aq=zero_matrix(QQ,h)
    c,r,cq=R(0),R(0),QQ(0)
    for n,q,e in pp_terms(P):
        T=matrix(QQ,M.hecke_matrix(n,algorithm='brandt'))
        deg=1 if n==P else sigma(n)
        C=N.inverse()*V.transpose()*G*T*V
        check(str(P)+'_'+str(n)+'_invariant',T*V==V*C)
        check(str(P)+'_'+str(n)+'_commutes',C*Bg==Bg*C)
        check(str(P)+'_'+str(n)+'_reversible',G*T==T.transpose()*G)
        check(str(P)+'_'+str(n)+'_photon',T*one==deg*one)
        beta=R(q).log()/R(n).sqrt()
        A+=beta*(deg*I-T).change_ring(R)
        c+=beta*deg
        r+=beta if n==P else R(q).log()*(e+1)
        Aq+=deg*I-T
        cq+=deg
    Rq=Aq-cq*(I-P0)
    for t in [QQ(1)/2,QQ(9)/10]:
        name=str(P)+'_'+str(t)
        phi=vector(AA,one)+t*v
        check(name+'_positive_profile',min(phi)>0)
        Z=mu*phi
        check(name+'_profile_mass',Z==W)
        nu=vector(AA,[mu[i]*phi[i]/Z for i in range(h)])
        Cov=diagonal_matrix(nu)-nu.column()*nu.row()
        D0=form(cq*(I-P0),G,phi)
        check(name+'_meanfield_variance',D0==(cq*Z**2/W)*Cov)
        Dq=form(Aq,G,phi)
        Drem=form(Rq,G,phi)
        check(name+'_exact_decomposition',Dq==D0+Drem)
        check(name+'_constant_kernel',Dq*one==0 and Drem*one==0)
        J=zero_matrix(AA,h,h-1)
        for i in range(h-1):
            J[i,i]=1
            J[h-1,i]=-nu[i]/nu[h-1]
        check(name+'_centered_basis',nu*J==zero_vector(AA,h-1))
        C=J.transpose()*diagonal_matrix(nu)*J
        E=J.change_ring(R).transpose()*form(A,G.change_ring(R),phi.change_ring(R))*J.change_ring(R)/(c*R(Z)**2/R(W))
        Cr=C.change_ring(R)
        cn=np.array(C,dtype=float)
        en=np.array([[float(x.center()) for x in row] for row in E.rows()])
        chol=np.linalg.cholesky(cn)
        H=np.linalg.solve(chol,en)
        H=np.linalg.solve(chol,H.T).T
        ev=np.linalg.eigvalsh((H+H.T)/2)
        lo=QQ(math.floor(float(ev[0])*100000)-1)/100000
        hi=QQ(math.ceil(float(ev[-1])*100000)+1)/100000
        pl=certified_posdef(E-R(lo)*Cr,name+'_lower')
        pu=certified_posdef(R(hi)*Cr-E,name+'_upper')
        row={'level':int(P),'amplitude':str(t),'vertices':h,
             'profile_min':str(R(min(phi))),'profile_max':str(R(max(phi))),
             'normalized_spectrum_enclosure':[str(lo),str(hi)],
             'condition_number_upper_bound':str(hi/lo),
             'theoretical_relative_error_bound':str((1+2*R(t))*r/c),
             'ldl_min_pivots':[str(pl),str(pu)]}
        rows.append(row)
        print(json.dumps(row,default=int),flush=True)

payload={'all_pass':True,'checks_passed':len(checks),'checks':checks,'results':rows,
         'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'profile':'1+t*v, T2*v=((sqrt(5)-1)/2)*v, max(abs(v))=1, first nonzero entry positive',
         'coefficients':'Actual log(q)/sqrt(q^e), all prime powers through P; ramified degree one.',
         'verification':'Exact rational/algebraic identities; 128-bit interval LDL certificates. Double-precision eigenvalues propose bounds only; interval LDL certifies them.',
         'scope':'Fixed positive trial profiles, natural measure mu_i*phi_i/Z. No identification with Polya measure, all-window transfer, or RH proof.'}
(src.parent/'_out'/'golden_profile_variance_2026_09_12.json').write_text(json.dumps(payload,indent=2,default=int)+'\n')
print('checks_passed',len(checks),flush=True)
