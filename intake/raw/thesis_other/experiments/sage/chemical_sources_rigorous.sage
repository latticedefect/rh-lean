"""Exact source derivatives, controllability, edge perturbations and interval oscillator checks; 2026-09-06."""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
from itertools import combinations
import json, hashlib, time

start=time.monotonic()
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
out=src.parent/'_out'; out.mkdir(exist_ok=True)
data={'sage':SAGE_VERSION,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest()}
checks=[]
def check(name,ok):
    checks.append({'name':name,'passed':bool(ok)})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    if not ok: raise AssertionError(name)
def strings(M): return [[str(x) for x in row] for row in M.rows()]
def projector(B,f):
    p=B.charpoly(); r=p//f
    return (r*r.inverse_mod(f))(B)
qs=[2,3,5,7]
levels={}
for level in [167,173,181,197,263,349,383]:
    BM=BrandtModule(level)
    Ts=[matrix(QQ,BM.hecke_matrix(q)) for q in qs]
    B=Ts[0]; n=B.nrows(); I=identity_matrix(QQ,n)
    D=diagonal_matrix(QQ,BM.monodromy_weights())
    x=B.charpoly().parent().gen(); Pe=projector(B,x-3); Pc=I-Pe
    check('exact_structure_%s'%level,Pe**2==Pe and Pe.trace()==1 and
          all(T*D==D*T.transpose() and T*Pe==(q+1)*Pe and
              all(sum(row)==q+1 for row in T.rows()) and all(a>=0 for a in T.list())
              for T,q in zip(Ts,qs)) and
          all(A*C==C*A for A in Ts for C in Ts))
    result={'dimension':int(n),'sources':[]}
    for u in [QQ(0),QQ(1)/100,QQ(1)/10]:
        check('positive_local_denominators_%s_%s'%(level,u),all(
             1-u*T[i,i]+q*u*u > sum(u*T[i,j] for j in range(n) if i!=j)
             for q,T in zip(qs,Ts) for i in range(n)))
        G=[((1+q*u*u)*I-u*T).inverse() for q,T in zip(qs,Ts)]
        K=[(T-2*q*u*I)*g for T,q,g in zip(Ts,qs,G)]
        F1=[k*g for k,g in zip(K,G)]
        F2=[(k*k-q*g)*g for k,q,g in zip(K,qs,G)]
        check('inverse_series_%s_%s'%(level,u),all(
            ((1+q*u*u)*I-u*T)*g==I and
            ((1+q*u*u)*I-u*T)*a+(2*q*u*I-T)*g==0 and
            ((1+q*u*u)*I-u*T)*b+(2*q*u*I-T)*a+q*g==0
            for q,T,g,a,b in zip(qs,Ts,G,F1,F2)))
        M=prod(G)
        for label,Proj in [('full',I),('cuspidal',Pc)]:
            dim=Proj.trace(); Z=(Proj*M).trace()/dim
            mean=vector(QQ,[(Proj*M*k).trace()/(dim*Z) for k in K])
            cov=matrix(QQ,[[(Proj*M*a*b).trace()/(dim*Z)-mean[i]*mean[j]
                           for j,b in enumerate(K)] for i,a in enumerate(K)])
            Hess=cov+diagonal_matrix(QQ,[(Proj*M*(k*k-2*q*g)).trace()/(dim*Z)
                                         for k,q,g in zip(K,qs,G)])
            def directional(d):
                coeff=[I,zero_matrix(QQ,n),zero_matrix(QQ,n)]
                for j in range(4):
                    local=[G[j],d[j]*F1[j],d[j]**2*F2[j]]
                    coeff=[sum((coeff[k]*local[m-k] for k in range(m+1)),zero_matrix(QQ,n))
                           for m in range(3)]
                z=[(Proj*c).trace()/dim for c in coeff]
                return 2*z[2]/z[0]-(z[1]/z[0])**2
            basis=identity_matrix(QQ,4).rows()
            diag=[directional(v) for v in basis]
            independent=diagonal_matrix(QQ,diag)
            for i,j in combinations(range(4),2):
                independent[i,j]=independent[j,i]=(directional(basis[i]+basis[j])-diag[i]-diag[j])/2
            check('full_hessian_%s_%s_%s'%(level,u,label),independent==Hess)
            minors=[cov.matrix_from_rows_and_columns(idx,idx).det()
                    for k in range(1,5) for idx in combinations(range(4),k)]
            check('score_covariance_PSD_%s_%s_%s'%(level,u,label),all(a>=0 for a in minors))
            result['sources'].append({'u':str(u),'sector':label,'Z':str(Z),
                 'score_covariance':strings(cov),'hessian':strings(Hess),
                 'covariance_principal_minors':list(map(str,minors)),
                 'difference_27_35':str(Hess[0,3]-Hess[1,2])})
    levels[str(level)]=result
    if level==167: B0,D0,Ts0,Pe0,Pc0=B,D,Ts,Pe,Pc
data['levels']=levels
origin={r['sector']:r for r in levels['167']['sources'] if r['u']=='0'}
check('exact_cross_identity_counterexamples',
      origin['full']['difference_27_35']=='-8/225' and
      origin['cuspidal']['difference_27_35']=='-1/98' and
      origin['full']['hessian'][0][1]=='4/25' and
      origin['cuspidal']['hessian'][0][1]=='-57/98')

B,D,Ts,Pe,Pc=B0,D0,Ts0,Pe0,Pc0
n=15; I=identity_matrix(QQ,n); metric=D.inverse()
p=B.charpoly(); x=p.parent().gen(); golden=x*x+x-1
Pg=projector(B,golden); Pw=I-Pe-Pg
kernel=golden(B).right_kernel().basis_matrix().transpose()
independent=kernel*(kernel.transpose()*metric*kernel).inverse()*kernel.transpose()*metric
check('independent_golden_projector',Pg==independent and Pg**2==Pg and Pg.trace()==2)
powers=[B**k for k in range(n)]
span=matrix(QQ,[A.list() for A in powers]).transpose()
check('simple_spectrum_and_polynomial_basis',p.gcd(p.derivative())==1 and span.rank()==n)
polys=[p.parent()(list(span.solve_right(vector(QQ,T.list())))) for T in Ts]
check('exact_joint_hecke_labels',all(f(B)==T for f,T in zip(polys,Ts)))
data['hecke_polynomials']=list(map(str,polys))
site=[]
for v in range(n):
    C=matrix(QQ,n,n); C[v,v]=1
    e=I.column(v)
    reachable=matrix(QQ,[list(A*e) for A in powers]).transpose()
    site.append({'vertex':int(v),'golden_weight':str(Pg[v,v]),
                 'annihilates_golden':bool(C*Pg==0 and Pg*C==0),
                 'commutator_rank':int((B*C-C*B).rank()),
                 'reachable_rank':int(reachable.rank())})
corner=[0,11,12]
check('all_corner_matrix_units',all(
       Pg*matrix(QQ,n,n,{(i,j):1})==0 and matrix(QQ,n,n,{(i,j):1})*Pg==0
       for i in corner for j in corner))
reachable=matrix(QQ,[list(A*I.column(v)) for v in corner for A in powers]).transpose()
check('corner_reachable_space_is_complement',reachable.rank()==13 and Pg*reachable==0)
check('corner_hecke_dressing',all(Pg*A*matrix(QQ,n,n,{(v,v):1})*C==0
      for A in [I]+Ts for C in [I]+Ts for v in corner))
data['vertices']=site
edges=[(i,j) for i in range(n) for j in range(i+1,n) if B[i,j]!=0 or B[j,i]!=0]
U=I-2*Pg
check('sheet_swap_permutation',U**2==I and U.trace()==11 and
      all(a in [0,1] for a in U.list()) and all(sum(row)==1 for row in U.rows()))
edge_data=[]
for i,j in edges:
    v=I.column(i)-I.column(j)
    L=D*v.column()*v.row()
    check('edge_structure_%s_%s'%(i,j),L.rank()==1 and L*Pe==0 and Pe*L==0 and
          metric*L==v.column()*v.row())
    deformed=B-L/10
    reach=matrix(QQ,[list(deformed**k*I.column(0)) for k in range(n)]).transpose()
    edge_data.append({'edge':[int(i),int(j)],'golden_response_trace':str((Pg*L).trace()),
                     'golden_block_rank':int((Pg*L*Pg).rank()),
                     'golden_wild_coupling_rank':int((Pg*L*Pw).rank()),
                     'sheet_swap_commutator_rank':int((U*L-L*U).rank()),
                     'corner_reachable_rank_at_t_1_10':int(reach.rank()),
                     'golden_unchanged':bool(L*Pg==0 and Pg*L==0)})
data['edges']=edge_data
R=PolynomialRing(QQ,'t'); t=R.gen()
for i,j in [(0,1),(2,11),(7,8)]:
    v=I.column(i)-I.column(j); L=D*v.column()*v.row()
    pert=(B.change_ring(R)-t*L.change_ring(R)).charpoly('x')
    cp0=pert.parent()(p); cp1=pert.parent()((B-L).charpoly())
    check('symbolic_rank_one_determinant_%s_%s'%(i,j),pert==cp0+t*(cp1-cp0))
    check('symbolic_photon_%s_%s'%(i,j),pert(3)==0)
    rem=pert%pert.parent()(golden)
    data.setdefault('symbolic_edges',[]).append({'edge':[int(i),int(j)],
          'charpoly':str(pert),'golden_remainder':str(rem)})
    if (i,j)==(7,8):
        xp=pert.parent().gen()
        check('exact_deformed_golden_factor',pert==pert.parent()(p//golden)*(xp*xp+(1+2*t)*xp-1))
check('edge_scan_selection_rule',all((r['golden_wild_coupling_rank']>0)==
      (r['sheet_swap_commutator_rank']>0) for r in edge_data))
check('edge_scan_corner_access',all(r['corner_reachable_rank_at_t_1_10']==
      (15 if r['golden_wild_coupling_rank'] else 13) for r in edge_data))
check('golden_charge',((2*B+I)*Pg)**2==5*Pg and all(T*Pg==Pg*T for T in Ts) and Ts[2]*Pg==-Pg)

roots=p.roots(AA,multiplicities=False)
cusps=[a for a in roots if a!=3]
joint=[[f(a) for f in polys] for a in cusps]
check('exact_tempered_joint_spectrum',len(joint)==14 and all(a*a<4*q for vals in joint for a,q in zip(vals,qs)))
interval_results=[]
for bits,cutoff in [(160,140),(256,220)]:
    RF=RealIntervalField(bits); CF=ComplexIntervalField(bits)
    def radius(a): return a.absolute_diameter()
    for beta in [1,2]:
        closed=[]; fock=[]
        for vals in joint:
            row=[]; frow=[]
            for a,q in zip(vals,qs):
                c=RF(a/(2*AA(q).sqrt())); s=RF((1-(a/(2*AA(q).sqrt()))**2).sqrt())
                r=RF(QQ(q)**(-beta)); den=1-2*r*c+r*r
                z=1/den; dz=-2*r*s/den**2
                row.append((z,dz))
                unit=CF(c,s); power=CF(1); A=CF(0); N=CF(0)
                for k in range(cutoff+1):
                    A+=power; N+=k*power; power*=r*unit
                zf=A.real()**2+A.imag()**2
                df=2*(CF(0,1)*N*A.conjugate()).real()
                tail0=r**(cutoff+1)/(1-r)
                tail1=r**(cutoff+1)*((cutoff+1)-cutoff*r)/(1-r)**2
                err0=2*tail0/(1-r)+tail0**2
                err1=2*(tail1/(1-r)+r*tail0/(1-r)**2+tail0*tail1)
                frow.append((zf+RF(-err0.upper(),err0.upper()),df+RF(-err1.upper(),err1.upper())))
            closed.append(row); fock.append(frow)
        def hessian_pairs(tab):
            Z=sum(prod(pair[0] for pair in row) for row in tab)/14
            first=[sum(prod(row[k][1 if k==i else 0] for k in range(4)) for row in tab)/14 for i in range(4)]
            ans={}
            for i,j in combinations(range(4),2):
                mixed=sum(prod(row[k][1 if k in [i,j] else 0] for k in range(4)) for row in tab)/14
                ans[(i,j)]=mixed/Z-first[i]*first[j]/Z**2
            return ans
        h1,h2=hessian_pairs(closed),hessian_pairs(fock)
        check('interval_fock_hessian_%s_%s'%(bits,beta),all(
             0 in (h1[key]-h2[key]) and radius(h2[key])<RF('1e-30').lower() for key in h1))
        interval_results.append({'bits':int(bits),'cutoff':int(cutoff),'beta':int(beta),
            'pairs':{str((qs[i],qs[j])):{'closed':str(h1[(i,j)]),'fock':str(h2[(i,j)]),
                 'lower':str(h2[(i,j)].lower()),'upper':str(h2[(i,j)].upper()),
                 'diameter':str(radius(h2[(i,j)]))} for i,j in h1}})
data['intervals']=interval_results
data['checks']=checks; data['all_passed']=all(c['passed'] for c in checks)
data['elapsed_seconds']=time.monotonic()-start
(out/'chemical_sources_rigorous.json').write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_passed':data['all_passed'],'elapsed_seconds':data['elapsed_seconds']}),flush=True)
