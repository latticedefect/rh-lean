# Quick test 3: (a) Moxness fold shells vs the record's GoldenIcosian.units (Def_RH_Lattice_IcosianGroup: type1 ++ type2 ++
# type3, coordinates (a + b phi)/2); (b) the record's E8Fold (simple-root coords, Bourbaki order, cartanE8, goldE8) carried
# to Moxness's SRE coordinates by his simple roots E8srm (7) under the node map pi; is Moxness's fold the goldE8 fold?
import itertools
from collections import Counter
K.<r5> = QuadraticField(5); P=(1+r5)/2; p=(r5-1)/2
H = matrix(K, [[P,0,0,0,p^2,0,0,0],[0,p,1,0,0,-p,1,0],[0,1,0,p,0,1,0,-p],[0,0,p,1,0,0,-p,1],
               [p^2,0,0,0,P,0,0,0],[0,-p,1,0,0,p,1,0],[0,1,0,-p,0,1,0,p],[0,0,-p,1,0,0,p,1]])
top=H[:4,:]
roots=[]
for i,j in itertools.combinations(range(8),2):
    for a in (1,-1):
        for b in (1,-1):
            v=[0]*8; v[i]=a; v[j]=b; roots.append(vector(K,v))
for s in itertools.product((1,-1),repeat=8):
    if sum(1 for x in s if x>0)%2==0: roots.append(vector(K,[x/2 for x in s]))
# record units
Z = lambda a,b: (K(a)+K(b)*P)/2
zero,one,hf,phiH,phiInvH = Z(0,0),Z(2,0),Z(1,0),Z(0,1),Z(-1,1)
units=set()
for i in range(4):
    for sg in (1,-1):
        v=[zero]*4; v[i]=sg*one; units.add(tuple(v))
for s in itertools.product((1,-1),repeat=4): units.add(tuple(x*hf for x in s))
evenPerms=[[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
for sig in evenPerms:
    for s1,s2,s3 in itertools.product((1,-1),repeat=3):
        vals=[zero, s1*hf, s2*phiInvH, s3*phiH]
        units.add(tuple(vals[i] for i in sig))
print("record units:", len(units))
outer=[v for v in roots if (top*v)*(top*v)==4]; inner=[v for v in roots if (top*v)*(top*v)!=4]
print("fold(outer)/2 == units:", set(tuple(top*v/2) for v in outer)==units, "| fold(inner)/(2phi) == units:", set(tuple(top*v/(2*p)) for v in inner)==units)
print("so fold(v) in {2u} for 120 roots and {2 phi u} for the other 120; injective:", len(set(tuple(top*v) for v in roots))==240)
# which roots are outer?  integer vs half-integer
print("outer: integer roots", sum(1 for v in outer if all(x in ZZ for x in v)), "half-integer", sum(1 for v in outer if not all(x in ZZ for x in v)))
# (b) the record's E8Fold in SRE coordinates
cart = matrix(ZZ,[[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],
                  [0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
G = matrix(ZZ,[[0,0,0,0,1,-1,0,0],[0,-1,0,1,0,0,0,-1],[0,0,0,0,1,0,-1,0],[0,0,0,0,1,0,0,-1],[0,-1,0,1,0,0,0,0],
               [-1,-1,0,1,1,-1,0,0],[0,-1,-1,1,1,0,-1,0],[0,-1,0,0,1,0,0,-1]])
C = matrix(ZZ,[[0,1,0,0,0,0,0,-1],[0,0,1,0,0,0,0,-1],[1,1,0,0,0,0,0,-1],[0,1,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],
               [0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,-1]])
print("goldE8 = C^6 + C^24:", G == C^6 + C^24, "| golden G^2+G-1=0:", G^2+G-1==0)
srm = matrix(QQ,[[1,-1,0,0,0,0,0,0],[0,1,-1,0,0,0,0,0],[0,0,1,-1,0,0,0,0],[0,0,0,1,-1,0,0,0],
                 [-1/2]*8,[0,0,0,0,0,1,1,0],[0,0,0,0,1,-1,0,0],[0,0,0,0,0,1,-1,0]])
pi=[4,7,5,6,3,2,1,0]
S = matrix(QQ,[srm.row(pi[i]) for i in range(8)])
print("S S^T == cartanE8:", S*S.transpose()==cart)
GS = S.transpose()*G*(S.transpose()).inverse()     # G in SRE coordinates
print("G_SRE:", GS.rows())
print("G_SRE golden:", GS^2+GS-1==0, "| symmetric (orthonormal coords):", GS==GS.transpose())
GK = GS.change_ring(K)
Uphi = (GK - p).right_kernel(); Wphi = (GK + P).right_kernel()
kt = top.right_kernel()
print("ker(fold top) == (-Phi)-eigenspace of G_SRE:", kt == Wphi, "| == phi^-1-eigenspace:", kt == Uphi)
recshell = Counter(); 
for v in roots:
    c = (S.transpose()).inverse()*vector(QQ,list(v))   # simple-root coordinates
    g = c*cart*(G*c)
    recshell[(g, (top*v)*(top*v))]+=1
print("(record <v,Gv>, Moxness |fold v|^2) joint counts:", dict(recshell))
# search: is there a Coxeter element of some ordering whose golden operator has ker = ker(top)?  test all W(E8) is too big;
# test the H-eigen-splitting instead: Moxness's H commutes with G_SRE?
print("H commutes with G_SRE:", H*GK == GK*H)
# the fold relation top(v) = sigma(v1+v2) + phi tau(v1-v2)
sig = matrix(K,[[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]]); tau = matrix(K,[[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]])
I4=identity_matrix(K,4)
print("top == [sig + phi tau | sig - phi tau]:", top == block_matrix([[sig+p*tau, sig-p*tau]],subdivide=False))
