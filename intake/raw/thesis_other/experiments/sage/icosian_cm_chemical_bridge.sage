"""Exact icosian E8 shells, CM embeddings and golden local factors; 2026-09-06."""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
from collections import Counter
import json, hashlib, time

t0=time.monotonic()
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
out=src.parent/'_out'; out.mkdir(exist_ok=True)
checks=[]; data={'sage':SAGE_VERSION,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest()}
def check(name,ok):
    checks.append({'name':name,'passed':bool(ok)})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    if not ok: raise AssertionError(name)

F=QuadraticField(5,'r5'); r5=F.gen(); tau=(1+r5)/2; sig=1-tau
gal=F.hom([-r5])
H=QuaternionAlgebra(F,-1,-1); i,j,k=H.gens(); half=F(1)/2
basis=[half*(-sig-tau*i-k),half*(-sig*i-tau*j+k),
       half*(i-sig*j-tau*k),half*(-tau*i+j+tau**2*k),
       half*(tau*i+j-tau**2*k),half*(i-tau**2*j+tau*k),
       half*(1-tau**2*i-tau*k),half*(-i-sig*j+tau*k)]
def key(v): return tuple(v.coefficient_tuple())
def flat(v): return vector(QQ,[c for x in key(v) for c in F(x).list()])
M=matrix(QQ,[flat(v) for v in basis]); Mi=M.inverse()
def coords(v): return flat(v)*Mi
def scalar_part(x): return QQ(F(x)[0]-F(x)[1])
def ip(v,w): return scalar_part((v*w.conjugate()+w*v.conjugate())[0])
C=matrix(ZZ,8,8,lambda m,n:ip(basis[m],basis[n]))
check('basis_gram_even_positive_unimodular_rank8',C.det()==1 and
      all(C[:m,:m].det()>0 for m in range(1,9)) and all(C[m,m]==2 for m in range(8)))
check('icosian_lattice_closed_under_multiplication',all(c in ZZ for v in basis for w in basis for c in coords(v*w)))
check('icosian_lattice_contains_one_and_tau',all(c in ZZ for v in [H(1),H(tau)] for c in coords(v)))
def star(v):
    a=[gal(x) for x in key(v)]
    return H([a[0],-a[1],-a[3],-a[2]])
Star=matrix(QQ,[coords(star(v)) for v in basis])
check('star_rational_involution',Star**2==identity_matrix(QQ,8) and abs(Star.det())==1)
data['star_preserves_lattice']=all(c in ZZ for c in Star.list())
check('star_not_E8_metric_isometry',Star*C*Star.transpose()!=C)
data['basis']=[str(v) for v in basis]; data['gram']=[list(map(int,row)) for row in C.rows()]
data['star_matrix']=[list(map(str,row)) for row in Star.rows()]
roots=set(key(v) for v in basis+[-v for v in basis]); frontier=[H(v) for v in roots]
while frontier:
    new=[]
    for v in frontier:
        for b in basis:
            w=v-ip(v,b)*b
            if key(w) not in roots: roots.add(key(w)); new.append(w)
    frontier=new
R=[H(v) for v in sorted(roots)]
check('root_shell_240',len(R)==240 and all(ip(v,v)==2 for v in R))
check('root_shell_norm_split',Counter(v.reduced_norm() for v in R)==Counter({F(1):120,tau**2:120}))
S4=set()
for v in R:
    for w in R:
        if ip(v,w)==0: S4.add(key(v+w))
S4=[H(v) for v in sorted(S4)]
check('second_shell_2160',len(S4)==2160 and all(ip(v,v)==4 for v in S4))
Qform=QuadraticForm(ZZ,C)
rep=Qform.representation_number_list(4)
check('independent_theta_shell_counts',rep[1]==len(R) and rep[2]==len(S4))
data['star_root_images_in_lattice']=sum(all(c in ZZ for c in coords(star(v))) for v in R)
data['star_root_shells']=dict(Counter(str(ip(star(v),star(v))) for v in R))
data['second_shell_norm_counts']=dict(Counter(str(v.reduced_norm()) for v in S4))
a=tau-1
candidates=[v for v in S4 if v.reduced_norm()==2 and v.reduced_trace()==a]
data['golden_candidate_count']=len(candidates)
check('golden_satake_icosian_exists',len(candidates)>0)
alpha=H([a/2,F(1)/2,-tau/2,-1])
check('explicit_golden_witness_in_enumerated_shell',key(alpha) in set(map(key,candidates)))
check('golden_quadratic_relation',alpha**2-a*alpha+2==0)
check('golden_E8_integral_coordinates',all(c in ZZ for c in coords(alpha)))
alpha_star=star(alpha)
Galpha=matrix(QQ,[[ip(H(1),H(1)),ip(H(1),alpha)],[ip(alpha,H(1)),ip(alpha,alpha)]])
Gstar=matrix(QQ,[[ip(H(1),H(1)),ip(H(1),alpha_star)],[ip(alpha_star,H(1)),ip(alpha_star,alpha_star)]])
check('golden_E8_charge_plane_discriminant_minus7',Galpha==matrix(QQ,[[2,-1],[-1,4]]) and Galpha.det()==7)
check('Galois_E8_charge_plane_discriminant_minus8',Gstar==matrix(QQ,[[2,0],[0,4]]) and Gstar.det()==8)
check('Galois_golden_element_lattice_membership',all(c in ZZ for c in coords(alpha_star)))
data['golden_charge_planes']={'alpha_gram':[list(map(str,row)) for row in Galpha.rows()],
 'star_gram':[list(map(str,row)) for row in Gstar.rows()],
 'alpha_star':str(alpha_star),'alpha_star_coordinates':list(map(str,coords(alpha_star)))}
P=PolynomialRing(QQ,'x'); x=P.gen(); f=x**4+x**3+3*x**2+2*x+4
check('golden_quartic_relation',sum((H(c)*alpha**m for m,c in enumerate(f.list())),H(0))==0 and f.is_irreducible())
L=matrix(QQ,[coords(alpha*v) for v in basis])
Lbar=matrix(QQ,[coords(alpha.conjugate()*v) for v in basis])
S=matrix(QQ,[coords(a*v) for v in basis])
check('golden_lattice_multiplication_integral',all(c in ZZ for M0 in [L,Lbar,S] for c in M0.list()))
check('golden_E8_similarity_factor2',L*C*L.transpose()==2*C and L.det()==16)
check('golden_lattice_Euler_relation',L+Lbar==S and L*Lbar==2*identity_matrix(QQ,8) and L**2-S*L+2*identity_matrix(QQ,8)==0)
check('golden_real_multiplication_relation',S**2+S==identity_matrix(QQ,8) and S*C==C*S.transpose())
check('golden_lattice_characteristic_polynomial',P(L.charpoly())==f**2 and P(S.charpoly())==(x*x+x-1)**4)
smith=matrix(ZZ,L).smith_form()[0].diagonal()
check('golden_lattice_index_smith_form',list(smith)==[1,1,1,1,2,2,2,2])
data['lattice_operators']={'left_alpha':[list(map(str,row)) for row in L.rows()],
 'real_multiplication':[list(map(str,row)) for row in S.rows()],
 'charpoly_left_alpha':str(L.charpoly()),'charpoly_real_multiplication':str(S.charpoly()),
 'index':str(abs(L.det())),'smith_diagonal':list(map(str,smith))}
units=[v for v in R if v.reduced_norm()==1]
norm2=[v for v in S4 if v.reduced_norm()==2]
check('norm2_shell_has_600_elements',len(norm2)==600)
remaining=set(map(key,norm2)); orbits=[]
while remaining:
    v=H(min(remaining)); orbit=set(key(v*w) for w in units)
    check('right_unit_orbit_%s'%len(orbits),len(orbit)==120 and orbit<=remaining)
    orbits.append(orbit); remaining-=orbit
check('norm2_five_right_unit_classes',len(orbits)==5)
conjugates=set(key(v*alpha*v.conjugate()) for v in units)
check('golden_60_elements_one_unit_conjugacy_class',conjugates==set(map(key,candidates)))
data['norm2_right_unit_orbits']=[{'size':len(orbit),'golden_trace_count':sum(H(v).reduced_trace()==a for v in orbit)} for orbit in orbits]
K=NumberField(f,'z'); z=K.gen()
check('golden_field_signature_CM',K.signature()==(0,2) and K.is_CM())
az=z+2/z; phiz=az+1
Ocm=[K(1),phiz,z,phiz*z]
Gcm=matrix(QQ,4,4,lambda m,n:(Ocm[m]*Ocm[n]).trace())
check('full_CM_integer_ring_embedded',all(v.is_integral() for v in Ocm) and Gcm.det()==K.discriminant())
check('CM_real_subfield_identified',az**2+az-1==0 and phiz**2-phiz-1==0)
data['CM_order']={'basis':['1','phi','alpha','phi*alpha'],'trace_gram_determinant':str(Gcm.det()),
 'field_discriminant':str(K.discriminant()),'power_basis_index':str(sqrt(f.discriminant()/K.discriminant()))}
check('golden_norm_discriminant41',(a*a-8).norm()==41)
data['golden']={'alpha':str(alpha),'coordinates':list(map(str,coords(alpha))),
 'trace':str(alpha.reduced_trace()),'norm':str(alpha.reduced_norm()),
 'quartic':str(f),'field_discriminant':str(K.discriminant()),
 'polynomial_discriminant':str(f.discriminant()),'signature':list(K.signature()),
 'galois_group':str(K.galois_group()),'candidates':[str(v) for v in candidates]}
conj_counts={}
for target in [a,gal(a),-a,-gal(a)]:
    conj_counts[str(target)]=sum(v.reduced_norm()==2 and v.reduced_trace()==target for v in S4)
data['golden_trace_counts']=conj_counts
check('two_real_places_both_represented',all(n>0 for n in conj_counts.values()))
u=PolynomialRing(F,'u').gen()
check('two_place_Euler_product', (1-a*u+2*u*u)*(1-gal(a)*u+2*u*u)==1+u+3*u*u+2*u**3+4*u**4)
RF=RealField(200); CF=ComplexField(200); phases=[]
for emb in F.embeddings(RF):
    aval=emb(a); disc=8-aval*aval; theta=arccos(aval/(2*RF(2).sqrt()))
    w=(CF(aval)+CF.gen()*CF(disc.sqrt()))/2
    check('phase_identity_place_%s'%len(phases),abs(w/RF(2).sqrt()-exp(CF.gen()*theta))<RF(2)**(-180))
    phases.append({'a':str(aval),'theta':str(theta),'theta_over_pi':str(theta/RF.pi()),'CM_root':str(w)})
data['phases_200bit']=phases

p=R[0]
data['fixed_root']=str(p)
disc_counts={}
for label,shell,norm in [('root',R,2),('second',S4,4)]:
    counts=Counter()
    for qv in shell:
        D=ip(p,qv)**2-2*norm
        if D<0: counts[int(D)]+=1
    disc_counts[label]=dict(sorted(counts.items()))
data['root_pair_discriminants']=disc_counts
check('first_shell_CM_discriminants',set(disc_counts['root'])=={-3,-4})
check('second_shell_CM_discriminants',set(disc_counts['second'])=={-4,-7,-8})
F167=GF(167); F1672=GF(167**2,'b167'); J=PolynomialRing(F167,'j').gen(); cm=[]
for D in [-3,-4,-7,-8,-20]:
    hp=hilbert_class_polynomial(D); modhp=J.parent()(hp)
    roots167=modhp.roots(F1672,multiplicities=False)
    ss=[bool(EllipticCurve(j=v).is_supersingular()) for v in roots167]
    symbol=kronecker(D,167)
    check('CM_reduction_sign_%s'%D, len(roots167)>0 and all(s==(symbol==-1) for s in ss))
    cm.append({'D':D,'class_polynomial':str(hp),'mod167':str(modhp),'j_roots':list(map(str,roots167)),
               'kronecker':int(symbol),'supersingular':ss})
data['CM_reductions']=cm
data['checks']=checks; data['all_pass']=all(c['passed'] for c in checks); data['seconds']=time.monotonic()-t0
(out/'icosian_cm_chemical_bridge.json').write_text(json.dumps(data,indent=2,default=str))
print(json.dumps({'checks':len(checks),'all_pass':data['all_pass'],'golden':data['golden'],
                  'trace_counts':conj_counts,'CM':cm,'seconds':data['seconds']},indent=2,default=str),flush=True)
