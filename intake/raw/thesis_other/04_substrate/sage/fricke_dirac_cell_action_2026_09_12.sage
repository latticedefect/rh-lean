"""Exact restriction of the existing chiral lift and conditional Dirac dynamics."""
from sage.all import *
from pathlib import Path
import json, hashlib

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
base=src.parent
checks=[]
def check(name, value):
    assert bool(value), name
    checks.append(name)
prior=base/'_out/fricke_chiral_lift_2026_09_12.json'
data=json.loads(prior.read_text())
check('prior chiral receipt matches source', data['source_sha256']==hashlib.sha256((base/'fricke_chiral_lift_2026_09_12.sage').read_bytes()).hexdigest() and data['checks_passed']==21)
fano=json.loads((base/'_out/fricke_two_fano_hexagon_2026_09_12.json').read_text())
pts=[(0,0,0)]+[tuple(p) for p in fano['point_order']]
idx={p:j for j,p in enumerate(pts)}
pairs=[((1,0,0),(1,0,1)),((0,1,0),(0,1,1)),((1,1,0),(1,1,1))]
K=CyclotomicField(8); zeta=K.gen(); ii=zeta**2; rt2=zeta-zeta**3
x=matrix(K,[[0,1],[1,0]]); y=matrix(K,[[0,-ii],[ii,0]]); z=matrix(K,[[1,0],[0,-1]]); I2=matrix(K,[[1,0],[0,1]])
def tensor(fs):
    a=matrix(K,[[1]])
    for f in fs: a=a.tensor_product(f)
    return a
c=[tensor([z]*j+[a]+[I2]*(3-j)) for j in range(4) for a in [x,y]]
I16=identity_matrix(K,16); O16=zero_matrix(K,16)
n=[(c[idx[a]]-c[idx[b]])/rt2 for a,b in pairs]
v=[c[idx[(0,0,1)]]]+[(c[idx[a]]+c[idx[b]])/rt2 for a,b in pairs]
t=c[0]; S=n[0]*n[1]*n[2]
g=[t]+[-ii*a for a in n]
chi=t*S
sig=[1,-1,-1,-1]
check('chosen frame gives Lorentzian Clifford relations',all(g[a]*g[b]+g[b]*g[a]==(2*sig[a]*I16 if a==b else O16) for a in range(4) for b in range(4)))
check('same normalized lift squares to minus one',S*S==-I16 and S.conjugate_transpose()==-S)
check('chapter chirality convention is minus i volume',chi==-ii*g[0]*g[1]*g[2]*g[3] and chi*chi==I16)
k1=ii*v[0]*v[1]; k2=ii*v[2]*v[3]
check('spectator involutions are commuting Hermitian',k1*k1==I16 and k2*k2==I16 and k1*k2==k2*k1 and k1.conjugate_transpose()==k1 and k2.conjugate_transpose()==k2)
Pi=(I16+k1)*(I16+k2)/4
check('spectator projector has rank four',Pi*Pi==Pi and Pi.conjugate_transpose()==Pi and Pi.rank()==4)
check('physical gammas and lift preserve chosen sector',all(Pi*a==a*Pi for a in g+[S,chi]))
sectors=[(I16+e*k1)*(I16+f*k2)/4 for e in [1,-1] for f in [1,-1]]
check('four spectator sectors exhaust the original spinor space',sum(sectors,O16)==I16 and all(P.rank()==4 and P*P==P for P in sectors) and all(sectors[j]*sectors[k]==O16 for j in range(4) for k in range(j)))
g4=[x.tensor_product(I2)]+[(ii*y).tensor_product(a) for a in [x,y,z]]
chi4=z.tensor_product(I2); I4=identity_matrix(K,4); O4=zero_matrix(K,4)
check('existing chapter matrices have the same chirality convention',chi4==-ii*g4[0]*g4[1]*g4[2]*g4[3])
# Solve the actual intertwining equations, using row-major vectorization.
equations=[]
for a,b in list(zip(g,g4))+[(Pi,I4)]:
    for r in range(16):
        for s in range(4):
            row=[K(0)]*64
            for j in range(16): row[4*j+s]+=a[r,j]
            for j in range(4): row[4*r+j]-=b[j,s]
            equations.append(row)
kernel=matrix(K,equations).right_kernel()
check('selected sector has a unique intertwiner up to scale',kernel.dimension()==1)
A=matrix(K,16,4,list(kernel.basis()[0])); gram=A.conjugate_transpose()*A; norm=gram[0,0]
check('intertwiner is injective and scaled isometric',A.rank()==4 and norm!=0 and gram==norm*I4)
J=A/(2*rt2)
check('recorded intertwiner normalization is an isometry',J.conjugate_transpose()*J==I4 and J*J.conjugate_transpose()==Pi)
check('all four gamma matrices are explicitly intertwined',all(a*A==A*b for a,b in zip(g,g4)))
S4=g4[0]*chi4
check('the original lift restricts to gamma0 times chapter chirality',S*A==A*S4 and chi*A==A*chi4)
G8=prod(c)
chir_sign=next(e for e in [1,-1] if G8*A==e*A*chi4)
check('eight dimensional chirality restricts up to a recorded sign',G8*A==chir_sign*A*chi4)
check('Dirac adjoint has the required exchange law',g4[0]*S4.conjugate_transpose()*g4[0]==S4)
check('kinetic bilinear transforms as spatial parity',all(S4*g4[j]*S4==sig[j]*g4[j] for j in range(4)))
check('scalar bilinear is exchange odd',S4*S4==-I4)
check('pseudoscalar bilinear is exchange even',S4*(ii*chi4)*S4==ii*chi4)
check('timelike axial bilinear is exchange odd',S4*(g4[0]*chi4)*S4==-g4[0]*chi4)
check('all Hamiltonian coefficient matrices are Hermitian',all(a.conjugate_transpose()==a for a in [g4[0],ii*S4,chi4]+[g4[0]*a for a in g4[1:]]))
mid=(I16+S)/rt2
check('unitary interpolation leaves the Pin vector action at intermediate angle',mid*t*mid.conjugate_transpose()==S*t and matrix(K,[a.list() for a in c]+[(S*t).list()]).rank()==9)

R=PolynomialRing(K,names=('ms','mp','h','p1','p2','p3','a','b')); ms,mp,h,p1,p2,p3,a,b=R.gens()
G0=g4[0].change_ring(R); C=chi4.change_ring(R); T=S4.change_ring(R); I=I4.change_ring(R)
alpha=[(g4[0]*g4[j]).change_ring(R) for j in range(1,4)]
H0=ms*G0+ii*mp*T-h*C
E2=ms**2+mp**2+h**2
check('rest Hamiltonian squares to the scalar energy',H0*H0==E2*I)
H=H0+sum((p*q for p,q in zip([p1,p2,p3],alpha)),zero_matrix(R,4))
Htrans=-ms*G0+ii*mp*T+h*C-sum((p*q for p,q in zip([p1,p2,p3],alpha)),zero_matrix(R,4))
check('full momentum Hamiltonian is covariant with specified background signs',-T*H*T==Htrans)
check('exact Fricke generator commutator isolates scalar mass and axial bias',H0*T-T*H0==2*ms*C+2*h*G0)
check('obstruction matrices are independent',matrix(K,[chi4.list(),g4[0].list()]).rank()==2)
Pp=(I+C)/2; Pm=(I-C)/2
V=a*I-ii*b*H0; Vdag=a*I+ii*b*H0
check('general propagator norm follows from a squared plus E squared b squared',Vdag*V==(a*a+E2*b*b)*I)
check('chirality transition probability numerator is scalar',Pp*Vdag*Pm*V*Pp==b*b*(ms*ms+mp*mp)*Pp)
U=a*I+b*T
check('pure pseudoscalar propagator is a rotation by the same lift',(a*I-b*T)*U==(a*a+b*b)*I)
check('pure exchange chirality expectation follows double angle',Pp*(a*I-b*T)*C*U*Pp==(a*a-b*b)*Pp)
for sign in [1,-1]:
    Pe=(I4+sign*ii*S4)/2
    check('energy sign %s has no diagonal chirality in pure model'%sign,Pe*Pe==Pe and Pe*chi4*Pe==O4)
Mplus=(ms+ii*mp)*(I+C)/2+(ms-ii*mp)*(I-C)/2
check('complex chiral mass equals scalar plus pseudoscalar mass',Mplus==ms*I+ii*mp*C)
check('mass covariance sends complex M to minus conjugate M',T*Mplus*T==-ms*I+ii*mp*C)

mod=BrandtModule(167); B=matrix(QQ,mod.hecke_matrix(2)); W=matrix(QQ,mod.hecke_matrix(167))
weights=mod.monodromy_weights(); metric=diagonal_matrix(QQ,[1/q for q in weights]); Cverts=[0,1,2,11]
check('actual Fricke fixes all four named chiral vertices',W.matrix_from_rows_and_columns(Cverts,Cverts)==identity_matrix(QQ,4) and all(W.column(j)==identity_matrix(QQ,15).column(j) for j in Cverts))
check('four vertex truncation is not a Brandt invariant space',any(B[j,k]!=0 for j in Cverts for k in range(15) if k not in Cverts))
check('full Brandt kinetic factor has weighted Fricke symmetry',B.transpose()*metric==metric*B and W.transpose()*metric*W==metric and W*B==B*W)
payload={'all_pass':True,'checks_passed':len(checks),'checks':checks,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'input_receipt_sha256':hashlib.sha256(prior.read_bytes()).hexdigest(),
         'field':str(K),'point_order':pts,'intertwiner_rows':[[str(q) for q in row] for row in A.rows()],
         'intertwiner_norm_squared':str(norm),'eight_to_four_chirality_sign':int(chir_sign),
         'scope':'Exact Clifford restriction and conditional constant-coefficient Dirac action. No microscopic field selection, pseudoscalar coefficient, physical clock state or Kerr rate is derived.'}
out=base/'_out/fricke_dirac_cell_action_2026_09_12.json';out.write_text(json.dumps(payload,indent=2,default=int)+'\n')
print(json.dumps({k:v for k,v in payload.items() if k!='intertwiner_rows'},indent=2,default=int))
