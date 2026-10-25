"""Joint Hecke gas responses and CM-cell source support; 2026-09-06."""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
import json
import hashlib
import mpmath as mp

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
out = src.parent / '_out'
out.mkdir(exist_ok=True)
data = {'sage': SAGE_VERSION, 'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest()}
checks = []

def check(name, condition):
    ok = bool(condition)
    checks.append({'name': name, 'passed': ok})
    print(('PASS ' if ok else 'FAIL ') + name, flush=True)

def dec(a):
    return str(RealField(160)(a))

def rows(M, exact=False):
    return [[str(a) if exact else dec(a) for a in row] for row in M.rows()]

qs = [2, 3, 5, 7]
levels = {}
for level in [167, 197, 263, 349]:
    BM = BrandtModule(level)
    Ts = [matrix(QQ, BM.hecke_matrix(q)) for q in qs]
    B = Ts[0]
    h = B.nrows()
    I = identity_matrix(QQ, h)
    w = list(BM.monodromy_weights())
    D = diagonal_matrix(QQ, w)
    check('pairing_%s' % level, all(T*D == D*T.transpose() for T in Ts))
    check('commuting_%s' % level, all(A*C == C*A for A in Ts for C in Ts))
    P = B.charpoly()
    x = P.parent().gen()
    rem = P // (x-3)
    Pe = (rem/rem(3))(B)
    Pc = I-Pe
    check('photon_projector_%s' % level,
          Pe*Pe == Pe and Pe.trace() == 1 and all(T*Pe == (q+1)*Pe for T,q in zip(Ts,qs)))
    table = {'dimension': int(h), 'sectors': {}}
    for label, Proj in [('full', I), ('cuspidal', Pc)]:
        dim = Proj.trace()
        tr = vector(QQ, [(Proj*T).trace() for T in Ts])
        gram = matrix(QQ, [[(Proj*A*C).trace() for C in Ts] for A in Ts])
        cov = gram/dim - tr.column()*tr.row()/dim**2
        finite = []
        for u in [QQ(1)/1000, QQ(1)/100, QQ(1)/10]:
            G = [((1+q*u*u)*I-u*T).inverse() for T,q in zip(Ts,qs)]
            K = [(T-2*q*u*I)*g for T,q,g in zip(Ts,qs,G)]
            M = prod(G)
            Z = (Proj*M).trace()/dim
            mean = vector(QQ, [(Proj*M*k).trace()/(dim*Z) for k in K])
            mixed = {(qs[i],qs[j]): (Proj*M*K[i]*K[j]).trace()/(dim*Z)-mean[i]*mean[j]
                     for i in range(4) for j in range(i+1,4)}
            finite.append({'u':str(u), 'Z':dec(Z),
                           'mixed':{str(k):dec(v) for k,v in mixed.items()},
                           'difference_27_35':dec(mixed[(2,7)]-mixed[(3,5)]),
                           'difference_25_37':dec(mixed[(2,5)]-mixed[(3,7)])})
        table['sectors'][label] = {'traces':list(map(str,tr)), 'raw_gram':rows(gram,True),
                                  'origin_covariance':rows(cov,True), 'finite_sources':finite}
    levels[str(level)] = table
    print(json.dumps({'level':int(level), 'dimension':int(h),
                      'origin_covariance':table['sectors']['full']['origin_covariance']}),flush=True)
    if level == 167:
        B167, T167, D167, Pe167, Pc167 = B, Ts, D, Pe, Pc
data['levels'] = levels

I = identity_matrix(QQ,15)
P = B167.charpoly()
x = P.parent().gen()
g = x*x+x-1
rest = P//g
Pg = (rest*rest.inverse_mod(g))(B167)
check('golden_projector', Pg*Pg == Pg and Pg.trace() == 2 and g(B167)*Pg == 0)
check('golden_q5_scalar', T167[2]*Pg == -Pg)
cm = [i for i in range(15) if D167[i,i] != 1]
check('corner_indices', cm == [0,11])
source_records=[]
for i in cm+[12]:
    C = matrix(QQ,15,15)
    C[i,i] = 1
    source_records.append({'vertex':int(i),'commutator_rank':int((B167*C-C*B167).rank()),
                           'annihilates_golden':bool(Pg*C == 0 and C*Pg == 0)})
check('cm_sources_annihilate_golden', all(r['annihilates_golden'] for r in source_records))
for a,b,c in [(QQ(1)/3,QQ(2)/5,0),(2,-5,7)]:
    V=diagonal_matrix(QQ,[a if i==0 else b if i==11 else c if i==12 else 0 for i in range(15)])
    check('corner_source_factor_%s_%s_%s'%(a,b,c), (B167+V).charpoly()%g == 0)
data['cell_sources']=source_records

numerics=[]
for digits in [50,80]:
    mp.mp.dps=digits
    def mpr(a):
        return mp.mpf(str(RealField(4*digits)(a)))
    Ds=[mp.sqrt(mpr(D167[i,i])) for i in range(15)]
    mats=[mp.matrix([[mpr(T[i,j])*Ds[j]/Ds[i] for j in range(15)] for i in range(15)]) for T in T167]
    eig,U=mp.eigsy(mats[0])
    joint=[[sum(U[k,i]*mats[j][k,l]*U[l,i] for k in range(15) for l in range(15))
            for j in range(4)] for i in range(15)]
    cusp=[v for v in joint if abs(v[0]-3)>mp.mpf('1e-30')]
    check('joint_diagonalization_%s'%digits,
          len(cusp)==14 and max(abs((U.T*A*U)[i,j]) for A in mats for i in range(15)
                               for j in range(15) if i!=j)<mp.mpf(10)**(-digits+8))
    u=mp.mpf(1)/100
    for label, vals in [('full',joint),('cuspidal',cusp)]:
        def Z(us):
            return mp.fsum(mp.fprod(1/(1-v[j]*us[j]+qs[j]*us[j]**2) for j in range(4))
                           for v in vals)/len(vals)
        errors=[]
        for i in range(4):
            for j in range(i+1,4):
                def W(a,b):
                    us=[u]*4; us[i]=a; us[j]=b
                    return mp.log(Z(us))
                val=mp.diff(W,(u,u),(1,1))
                saved=mp.mpf(levels['167']['sectors'][label]['finite_sources'][1]['mixed'][str((qs[i],qs[j]))])
                errors.append(abs(val-saved))
        check('fugacity_hessian_%s_%s'%(label,digits),max(errors)<mp.mpf('1e-40'))
        numerics.append({'digits':int(digits),'sector':label,'fugacity_error':str(max(errors))})
    phases=[[mp.acos(v[j]/(2*mp.sqrt(qs[j]))) for j in range(4)] for v in cusp]
    angle_results=[]
    for beta in [1,2]:
        r=[mp.power(q,-beta) for q in qs]
        weights=[mp.fprod(1/(1-2*r[j]*mp.cos(th[j])+r[j]**2) for j in range(4)) for th in phases]
        total=mp.fsum(weights)
        scores=[[-2*r[j]*mp.sin(th[j])/(1-2*r[j]*mp.cos(th[j])+r[j]**2) for j in range(4)] for th in phases]
        mean=[mp.fsum(w*s[j] for w,s in zip(weights,scores))/total for j in range(4)]
        exact=[[mp.fsum(w*s[i]*s[j] for w,s in zip(weights,scores))/total-mean[i]*mean[j]
                for j in range(4)] for i in range(4)]
        errs=[]
        for i,j in [(0,1),(0,3),(1,2)]:
            def W(a,b):
                eta=[mp.mpf(0)]*4; eta[i]=a; eta[j]=b
                return mp.log(mp.fsum(mp.fprod(1/(1-2*r[k]*mp.cos(th[k]+eta[k])+r[k]**2)
                                  for k in range(4)) for th in phases)/14)
            errs.append(abs(mp.diff(W,(0,0),(1,1))-exact[i][j]))
        check('phase_hessian_%s_%s'%(beta,digits),max(errs)<mp.mpf(10)**(-digits+8))
        angle_results.append({'beta':int(beta),'mixed_23':str(exact[0][1]),'mixed_27':str(exact[0][3]),
                              'mixed_35':str(exact[1][2]),'error':str(max(errs))})
    numerics[-1]['phase_results']=angle_results
data['numerical_verification']=numerics
data['checks']=checks
data['all_checks_passed']=all(c['passed'] for c in checks)
(out/'chemical_joint_sources.json').write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps({'all_checks_passed':data['all_checks_passed'],'checks':len(checks),
                  'output':str(out/'chemical_joint_sources.json')}),flush=True)
if not data['all_checks_passed']:
    raise SystemExit(1)
