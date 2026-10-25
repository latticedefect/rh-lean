"""Exact checks for the Dirac-generated involution; physical time is conditional.

Uses the actual oriented Brandt triple of Chapter 5, receipts 34 and 36.
General exponential identities are proved in the accompanying mathematical note.
"""
import json
import hashlib
from pathlib import Path

checks = []
def check(name, claim):
    assert claim, name
    checks.append(name)

module = BrandtModule(167)
B = matrix(QQ, module.hecke_matrix(2))
Wv = matrix(QQ, module.hecke_matrix(167))
n = B.nrows()
Iv = identity_matrix(QQ, n)
H = 3*Iv-B
mu = [1/QQ(x) for x in module.monodromy_weights()]
Gv = diagonal_matrix(QQ, mu)
edges = [(i,j) for i in range(n) for j in range(n) if i != j and B[i,j]]
edge_index = {e:k for k,e in enumerate(edges)}
m = len(edges)
d = matrix(QQ, m, n)
ge = []
for k,(i,j) in enumerate(edges):
    d[k,i],d[k,j] = -1,1
    ge.append(mu[i]*B[i,j]/2)
Ge = diagonal_matrix(QQ, ge)
dstar = Gv.inverse()*d.transpose()*Ge
D = block_matrix([[zero_matrix(QQ,n),dstar],[d,zero_matrix(QQ,m)]])
G = block_diagonal_matrix([Gv,Ge])
gamma = block_diagonal_matrix([Iv,-identity_matrix(QQ,m)])
check('53 dimensional triple', n == 15 and m == 38)
check('Dirac square is the Brandt Hamiltonian on vertices', dstar*d == H)
check('weighted self adjointness', D.transpose()*G == G*D)
check('grading involution', gamma^2 == identity_matrix(QQ,n+m))
check('Dirac anticommutes with grading', gamma*D == -D*gamma)
check('Dirac square commutes with grading', gamma*D^2 == D^2*gamma)
check('14 nonzero mode pairs and 25 zero directions', d.rank() == 14 and D.right_nullity() == 25)

tau = [next(i for i in range(n) if Wv[i,j]) for j in range(n)]
We = matrix(QQ,m,m)
Re = matrix(QQ,m,m)
for k,(i,j) in enumerate(edges):
    We[edge_index[(tau[i],tau[j])],k] = 1
    Re[edge_index[(j,i)],k] = 1
Uw = block_diagonal_matrix([Wv,We])
Jlin = block_diagonal_matrix([Iv,-Re])
check('Fricke lift commutes with Dirac and grading', Uw*D == D*Uw and Uw*gamma == gamma*Uw)
check('real structure linear part commutes with real D and gamma', Jlin*D == D*Jlin and Jlin*gamma == gamma*Jlin)
check('real structure is weighted antiunitary involution', Jlin^2 == identity_matrix(QQ,n+m) and Jlin.transpose()*G*Jlin == G)

K = QuadraticField(-1, 'ii')
ii = K.gen()
Dc,gc = D.change_ring(K),gamma.change_ring(K)
velocity = -2*ii*Dc*gc
check('involution velocity is weighted self adjoint', velocity.conjugate_transpose()*G == G*velocity)
check('squared velocity is four times Dirac square', velocity^2 == 4*Dc^2)
check('fixed dimensionless speed norm', (D^2).trace() == 82 and (velocity^2).trace() == 328)
a = [QQ(i == 0) for i in range(n)]
pi_a = diagonal_matrix(K, a + [a[i] for i,j in edges])
check('original grading commutes with algebra', gc*pi_a == pi_a*gc)
check('moving grading obstruction identity', velocity*pi_a-pi_a*velocity == -2*ii*(Dc*pi_a-pi_a*Dc)*gc)
check('moving grading obstruction is nonzero', velocity*pi_a != pi_a*velocity)

V = matrix(QQ,n,2)
V[4,0],V[6,0],V[7,1],V[8,1] = 1,-1,1,-1
Bg = matrix(QQ,[[0,-1],[-1,-1]])
Hg = 3*identity_matrix(QQ,2)-Bg
check('actual golden sector embedding', B*V == V*Bg and Wv*V == -V)
x = polygen(QQ)
check('golden squared Dirac polynomial', Hg.charpoly() == x^2-7*x+11)
F = QuadraticField(5,'s5')
s5 = F.gen()
hp,hm,phi = (7+s5)/2,(7-s5)/2,(1+s5)/2
check('actual Dirac frequency ratio is not phi', hp/hm != phi^2)

# Every positive vertex eigenvalue h gives D_h=sqrt(h)*sigma_x.
# Verify the universal reflection block over an exact polynomial quotient.
P = PolynomialRing(K, names=('c','s'))
c,s = P.gens()
Q = P.quotient(P.ideal(c^2+s^2-1), names=('cc','ss'))
cc,ss = Q.gens()
sx = matrix(Q,[[0,1],[1,0]])
sy = matrix(Q,[[0,-ii],[ii,0]])
sz = matrix(Q,[[1,0],[0,-1]])
mirror = cc*sz-ss*sy
check('universal rotating block is an involution', mirror^2 == identity_matrix(Q,2))
check('universal rotating block anticommutes with Dirac direction', mirror*sx == -sx*mirror)
T = diagonal_matrix(Q,[1,ii])
Ti = diagonal_matrix(Q,[1,-ii])
check('constant unitary turns block into real planar reflection', Ti*mirror*T == cc*sz-ss*sx)

src = Path(__file__)
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
receipt = {
    'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest(),
    'checks_passed': len(checks),
    'checks': checks,
    'hilbert_dimension': int(n+m),
    'dirac_kernel_dimension': int(D.right_nullity()),
    'golden_frequency_ratio': str(sqrt(AA(hp/hm))),
    'status': 'Exact finite checks; exponential identities proved analytically in note. D as physical time generator and spatial axial identification remain additional hypotheses.'
}
out = src.parent/'_out'/src.with_suffix('.json').name
out.write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt, indent=2))
