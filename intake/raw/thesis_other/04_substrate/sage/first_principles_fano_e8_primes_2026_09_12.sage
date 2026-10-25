"""Fano-to-E8 construction, theta coefficients, Brandt primes and orbit checks."""
from sage.all import *
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import hashlib
import json

checks=[]
def check(name,condition):
    ok=bool(condition)
    checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

pts=list(product([0,1],repeat=3))
nonzero=pts[1:]
G=matrix(GF(2),[[1]*8]+[[x[i] for x in pts] for i in range(3)])
C=G.row_space()
words=[tuple(map(int,c)) for c in C]
weight=Counter(sum(c) for c in words)
check('affine_code_dimension_four',G.rank()==4 and len(words)==16)
check('extended_Hamming_weight_distribution',dict(weight)=={0:1,4:14,8:1})
check('extended_Hamming_self_dual',G*G.transpose()==zero_matrix(GF(2),4))
H=matrix(GF(2),nonzero).transpose()
check('punctured_code_is_Hamming_kernel',H.rank()==3 and all(H*vector(GF(2),c[1:])==0 for c in words))
V=VectorSpace(GF(2),3)
lines={frozenset((tuple(a),tuple(b),tuple(a+b))) for a,b in combinations([V(x) for x in nonzero],2)}
supports={frozenset(pts[i] for i,x in enumerate(c) if x) for c in words if sum(c)==4}
check('Fano_lines_extend_to_seven_tetrads',len(lines)==7 and all(L|{(0,0,0)} in supports for L in lines))
check('fourteen_tetrads_are_Fano_extensions_and_complements',
      supports=={L|{(0,0,0)} for L in lines}|{frozenset(pts)-(L|{(0,0,0)}) for L in lines})

def qc(a):return (a[0],-a[1],-a[2],-a[3])
def qm(a,b):
    a0,a1,a2,a3=a;b0,b1,b2,b3=b
    return (a0*b0-a1*b1-a2*b2-a3*b3,
            a0*b1+a1*b0+a2*b3-a3*b2,
            a0*b2-a1*b3+a2*b0+a3*b1,
            a0*b3+a1*b2-a2*b1+a3*b0)
def om(x,y):
    a,b=x[:4],x[4:];c,d=y[:4],y[4:]
    ac=qm(a,c);db=qm(qc(d),b);da=qm(d,a);bc=qm(b,qc(c))
    return tuple(ac[i]-db[i] for i in range(4))+tuple(da[i]+bc[i] for i in range(4))
ep=[tuple(1 if i==j else 0 for i in range(8)) for j in range(8)]
check('octonion_identity',all(om(ep[0],x)==x and om(x,ep[0])==x for x in ep))
check('octonion_imaginary_squares_minus_one',all(om(x,x)==tuple(-a for a in ep[0]) for x in ep[1:]))
check('octonion_products_have_Fano_xor_labels',all(om(ep[i],ep[j]) in [ep[int(i).__xor__(int(j))],tuple(-a for a in ep[int(i).__xor__(int(j))])] for i,j in combinations(range(1,8),2)))
check('octonions_are_not_associative',om(om(ep[1],ep[2]),ep[4])!=om(ep[1],om(ep[2],ep[4])))
NP=PolynomialRing(QQ,16,'v')
xx=NP.gens()[:8];yy=NP.gens()[8:]
zz=om(xx,yy)
check('octonion_norm_composition_polynomial_identity',sum(a*a for a in zz)==sum(a*a for a in xx)*sum(a*a for a in yy))

Zgens=2*identity_matrix(ZZ,8)
Zgens=Zgens.stack(matrix(ZZ,G))
Zbasis=Zgens.row_module(ZZ).basis_matrix()
Gram=matrix(QQ,Zbasis*Zbasis.transpose())/2
check('Construction_A_integer_preimage_index',abs(Zbasis.det())==16)
check('Construction_A_even_integral',all(x in ZZ for x in Gram.list()) and all(x%2==0 for x in Gram.diagonal()))
check('Construction_A_unimodular',Gram.det()==1)

roots=[]
for i,j in combinations(range(8),2):
    for a,b in product([-1,1],repeat=2):
        v=vector(QQ,8);v[i]=a;v[j]=b;roots.append(v)
for signs in product([-1,1],repeat=8):
    if sum(x==-1 for x in signs)%2==0:roots.append(vector(QQ,signs)/2)
check('standard_E8_root_count',len(roots)==240 and all(v*v==2 for v in roots))
Hb=block_diagonal_matrix([matrix(QQ,[[1,1],[1,-1]])]*4)
check('Hadamard_isometry_scaled',Hb*Hb.transpose()==2*identity_matrix(QQ,8))
zroots=[]
for i in range(8):
    for sign in [-1,1]:
        z=vector(ZZ,8);z[i]=2*sign;zroots.append(z)
for c in words:
    supp=[i for i,x in enumerate(c) if x]
    if len(supp)==4:
        for signs in product([-1,1],repeat=4):
            z=vector(ZZ,8)
            for i,sign in zip(supp,signs):z[i]=sign
            zroots.append(z)
check('code_root_count_16_plus_224',len(zroots)==16+224 and all(z*z==4 for z in zroots))
check('explicit_E8_code_root_isometry',{tuple(Hb*v) for v in roots}=={tuple(z) for z in zroots})
check('root_count_112_plus_128',sum(all(x in ZZ for x in v) for v in roots)==112)

N=12
P=PolynomialRing(ZZ,'t');t=P.gen()
even=sum(t**(k*k) for k in range(-2*isqrt(N)-2,2*isqrt(N)+3) if k%2==0 and k*k<=4*N)
odd=sum(t**(k*k) for k in range(-2*isqrt(N)-2,2*isqrt(N)+3) if k%2!=0 and k*k<=4*N)
theta_z=even**8+14*even**4*odd**4+odd**8
theta_coeffs=[theta_z[4*n] for n in range(N+1)]
check('theta_coefficients_from_code_through_12',theta_coeffs==[1]+[240*sigma(n,3) for n in range(1,N+1)])
prime_shells={str(p):int(theta_coeffs[p]) for p in prime_range(N+1)}
check('prime_shell_coefficients',all(theta_coeffs[p]==240*(1+p**3) for p in prime_range(N+1)))

print('Constructing BrandtModule(167) from quaternion arithmetic.',flush=True)
BM=BrandtModule(167)
B=matrix(ZZ,BM.hecke_matrix(2))
check('Brandt_dimension_fifteen',B.nrows()==15)
check('degree_two_has_three_neighbours',B*vector(ZZ,[1]*15)==vector(ZZ,[3]*15))
check('Brandt_entries_nonnegative',all(x>=0 for x in B.list()))
T=PolynomialRing(ZZ,'T').gen()
cp=B.charpoly(T)
check('golden_factor',cp%(T*T+T-1)==0 and cp%(T-3)==0)
residual=cp//((T-3)*(T*T+T-1))
check('remaining_degree_twelve_irreducible',residual.degree()==12 and residual.is_irreducible())
traces=[ZZ((B**n).trace()) for n in range(1,9)]
check('initial_walk_traces',traces[:6]==[4,50,34,278,284,1844])
primitive=[sum(moebius(d)*traces[n//d-1] for d in divisors(n))/n for n in range(1,9)]
check('primitive_cycle_counts_are_nonnegative_integers',all(x in ZZ and x>=0 for x in primitive))
check('initial_primitive_cycle_counts',primitive[:4]==[4,23,10,57])
PS=PowerSeriesRing(QQ,'u',default_prec=9);u=PS.gen()
detpoly=(identity_matrix(PS,15)-u*matrix(PS,B)).det()
cycle_product=prod((1-u**n)**(-primitive[n-1]) for n in range(1,9))
check('primitive_cycle_Euler_product_through_degree_eight',1/detpoly==cycle_product)
check('prime_167',ZZ(167).is_prime())
check('conditional_genus_residue_selection',167%12==11 and (167+1)/12==14 and 12*14-1==167)
check('quaternion_discriminant',QuaternionAlgebra(QQ,-1,-167).discriminant()==167)
check('supersingular_count_formula',167//12+2==15)
forms=[]
for aa in range(1,isqrt(167//3)+1):
    for bb in range(-aa,aa+1):
        if (bb*bb+167)%(4*aa):continue
        cc=(bb*bb+167)//(4*aa)
        if aa>cc or ((abs(bb)==aa or aa==cc) and bb<0):continue
        forms.append([int(aa),int(bb),int(cc)])
check('imaginary_quadratic_class_number_eleven',len(forms)==11 and all(b*b-4*a*c==-167 for a,b,c in forms))

# Independent exact null-geodesic radial potential at extremal m=a=1.
P=PolynomialRing(QQ,names=('r','b'));r,b=P.gens()
Delta=(r-1)**2
Rnull=((r*r+1)-b)**2-Delta*(b-1)**2
check('retrograde_photon_double_radial_root',Rnull(r=4,b=-7)==0 and Rnull.derivative(r)(r=4,b=-7)==0)
res=Rnull.resultant(Rnull.derivative(r),b).factor()
check('retrograde_photon_radius_factor',P(res)%(r-4)==0)
y=PolynomialRing(QQ,'y').gen()
check('retrograde_ISCO_factor',(y*y)**2-6*y*y-8*y-3==(y-3)*(y+1)**3)

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
out=src.parent/'_out';out.mkdir(exist_ok=True)
payload={'exact_checks':int(len(checks)),'all_pass':all(c['passed'] for c in checks),'checks':checks,
 'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
 'code_weight_distribution':{str(k):int(v) for k,v in weight.items()},
 'Construction_A_Gram':[[int(x) for x in row] for row in Gram],
 'theta_coefficients':[int(x) for x in theta_coeffs],'prime_shells':prime_shells,
 'Brandt_matrix':[[int(x) for x in row] for row in B],
 'Brandt_charpoly':str(cp),'Brandt_degree_twelve_factor':str(residual),
 'walk_traces':[int(x) for x in traces],'primitive_cycle_counts':[int(x) for x in primitive],
 'reduced_forms_discriminant_minus_167':forms,
 'extremal_null_resultant':str(res),
 'scope':'Mathematical constructions and conditional selection; no microscopic Kerr metric, prime selection principle, or physical orbit-cycle identification is assumed proved.'}
dest=out/'first_principles_fano_e8_primes_2026_09_12.json'
dest.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':int(len(checks)),'all_pass':payload['all_pass'],'output':str(dest)}))
