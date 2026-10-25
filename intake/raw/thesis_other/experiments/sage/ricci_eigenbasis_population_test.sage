"""Data-only test of instantaneous spectral transport under chemical--Ricci flow."""
from sage.all import *
from pathlib import Path
import hashlib, json
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
here=src.parent; inp=here/'_out'/'chemical_ricci_relationship.json'; saved=json.loads(inp.read_text())
result={'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'input_sha256':hashlib.sha256(inp.read_bytes()).hexdigest(),'checks':[]}
def check(name,c):
    ok=bool(c); result['checks'].append({'name':name,'passed':ok})
    if not ok: raise AssertionError(name)
def rows(M): return [[str(z) for z in r] for r in M.rows()]
def qm(rs): return matrix(QQ,[[QQ(z) for z in r] for r in rs])
BM=BrandtModule(167); B=matrix(QQ,BM.hecke_matrix(2)); n=B.nrows(); I=identity_matrix(QQ,n)
D=diagonal_matrix(QQ,BM.monodromy_weights()); degree=vector(QQ,[sum(B.row(i)) for i in range(n)])
pi=vector(QQ,[degree[i]/D[i,i] for i in range(n)]); pi/=sum(pi)
Tdot=qm(saved['initial']['Tdot']); Wdot=qm(saved['initial']['Wdot'])
pidot=vector(QQ,[QQ(z) for z in saved['initial']['pidot']])
A=diagonal_matrix(QQ,[pidot[i]/pi[i] for i in range(n)])
Q=Tdot+(A*B-B*A)/2; C=B*Q-Q*B
x=B.charpoly().parent().gen(); g=x*x+x-1; rest=B.charpoly()//g
Pg=(rest*rest.inverse_mod(g))(B); Pe=I-Pg; U=I-2*Pg
check('saved_stationary_tangent',pidot*B+pi*Tdot==3*pidot)
check('row_tangent',all(sum(Tdot.row(i))==0 for i in range(n)))
check('eigenvectors_move',not C.is_zero() and C.rank()==14)
check('golden_even_no_mixing',Pe*Q*Pg==0 and Pg*Q*Pe==0)
check('sheet_parity_conserved',U*Q==Q*U)
check('golden_projector_commutes_with_operator',Pg*B==B*Pg)

K=QuadraticField(5,'s'); s=K.gen(); lm=(-1-s)/2; lp=(-1+s)/2; gap=lp-lm
Tg=matrix(K,[[0,1],[1,-1]]); Tgdot=matrix(K,[[0,QQ(2)/9],[QQ(4)/9,QQ(2)/9]])
Ag=diagonal_matrix(K,[QQ(-37)/747,QQ(-203)/747]); Qg=Tgdot+(Ag*Tg-Tg*Ag)/2
Pm=(lp*identity_matrix(K,2)-Tg)/gap; Pp=(Tg-lm*identity_matrix(K,2))/gap
coupling2=(Pm*Qg*Pp*Qg).trace(); generator2=coupling2/gap**2
check('golden_sdot_exact',Qg==matrix(K,[[0,QQ(1)/3],[QQ(1)/3,QQ(2)/9]]))
check('golden_commutator_exact',Tg*Qg-Qg*Tg==matrix(K,[[0,QQ(5)/9],[-QQ(5)/9,0]]))
check('golden_offdiagonal_squared',coupling2==QQ(5)/81)
check('golden_transport_generator_squared',generator2==QQ(1)/81)
def unitvec(lam):
    v=vector(AA,[1,AA(lam)])
    return v/sqrt(v.dot_product(v))
um=unitvec(lm); up=unitvec(lp)
if matrix(AA,[um,up]).det()<0: up=-up
qoff=(um*matrix(AA,Qg)*up.column())[0]; k=qoff/AA(gap)
umr=matrix(AA,1,2,list(um)); upr=matrix(AA,1,2,list(up))
Pmdot=-k*(up.column()*umr+um.column()*upr)
rho_diag=(matrix(AA,Pm)+3*matrix(AA,Pp))/4; psi=(um+up)/sqrt(AA(2))
rho_coh=psi.column()*matrix(AA,1,2,list(psi))
diag_rate=(rho_diag*Pmdot).trace(); coh_rate=(rho_coh*Pmdot).trace()
check('diagonal_population_rate_zero',diag_rate==0)
check('coherent_population_rate_squared',coh_rate**2==AA(QQ(1)/81))

Vg=matrix(QQ,n,2,lambda i,j:(int(i==4)-int(i==6)) if j==0 else (int(i==8)-int(i==7)))
def goldenS(W,RR):
    deg=vector(RR,[sum(W.row(i)) for i in range(n)]); T=3*diagonal_matrix(RR,[1/z for z in deg])*W
    pp=vector(RR,[deg[i]/RR(D[i,i]) for i in range(n)]); pp/=sum(pp)
    V=matrix(RR,Vg); raw=(V.transpose()*V).inverse()*V.transpose()*T*V
    h=diagonal_matrix(RR,[sqrt(pp[4]+pp[6]),sqrt(pp[7]+pp[8])])
    return h*raw*h.inverse()
def projminus(S):
    tr=S.trace(); disc=sqrt(tr*tr-4*S.det()); a=(tr-disc)/2; b=(tr+disc)/2
    return (b*identity_matrix(S.base_ring(),2)-S)/(b-a)
fd=[]
for bits,hq in [(100,QQ(1)/10**4),(200,QQ(1)/10**6)]:
    RR=RealField(bits); h=RR(hq); Br=matrix(RR,B); Wr=matrix(RR,Wdot)
    def normalized(sign):
        W=Br+sign*h*Wr; mass=sum(W[i,j] for i in range(n) for j in range(i+1,n) if B[i,j]!=0)
        return W/mass
    PPm=projminus(goldenS(normalized(-1),RR)); PPp=projminus(goldenS(normalized(1),RR))
    um0=vector(RR,[RR(z) for z in um]); up0=vector(RR,[RR(z) for z in up]); psi0=(um0+up0)/sqrt(RR(2))
    rate=(psi0*((PPp-PPm)/(2*h))*psi0.column())[0]
    leak=(up0*PPp*up0.column())[0]
    rate_err=abs(abs(rate)-RR(1)/9); leak_coeff=leak/(h*h)
    check('finite_difference_coherent_rate_%s'%bits,rate_err<100*h*h)
    check('finite_difference_leakage_%s'%bits,abs(leak_coeff-RR(1)/81)<100*h)
    fd.append({'bits':bits,'h':str(hq),'coherent_rate':str(rate),'coherent_rate_abs_error':str(rate_err),'pure_state_leakage':str(leak),'leakage_over_h2':str(leak_coeff)})

sqrtG=diagonal_matrix(RDF,[sqrt(float(z)) for z in pi]); S=sqrtG*matrix(RDF,B)*sqrtG.inverse(); Sdot=sqrtG*matrix(RDF,Q)*sqrtG.inverse()
ev,V=S.eigenmatrix_right(); O=V.transpose()*Sdot*V; off=O-diagonal_matrix(RDF,[O[i,i] for i in range(n)])
w=vector(RDF,[sqrt(float(z)) for z in pi]); wdot=vector(RDF,[float(pidot[i])/(2*sqrt(float(pi[i]))) for i in range(n)])
result.update({'pi':list(map(str,pi)),'pidot':list(map(str,pidot)),'commutator':{'rank':C.rank(),'s_frobenius':float((S*Sdot-Sdot*S).norm()),'max_eigenbasis_offdiagonal':float(max(abs(z) for z in off.list()))},'sectors':{'golden_to_even_zero':True,'even_to_golden_zero':True},'golden':{'T':rows(Tg),'Tdot_raw':rows(Tgdot),'metric_rates':list(map(str,Ag.diagonal())),'Sdot':rows(Qg),'commutator':rows(Tg*Qg-Qg*Tg),'gap':str(gap),'offdiagonal_squared':str(coupling2),'transport_generator_squared':str(generator2),'diagonal_population_rate':str(diag_rate),'coherent_population_rate':str(coh_rate)},'ward':{'eigenvalue':3,'vector_derivative_norm':float(wdot.norm()),'normalization_derivative':float(w.dot_product(wdot))},'finite_difference':fd})
result['all_checks_passed']=all(z['passed'] for z in result['checks'])
out=here/'_out'/'ricci_eigenbasis_population_test.json'; out.write_text(json.dumps(result,indent=2,default=str)+'\n')
print(json.dumps(result,indent=2,default=str))
