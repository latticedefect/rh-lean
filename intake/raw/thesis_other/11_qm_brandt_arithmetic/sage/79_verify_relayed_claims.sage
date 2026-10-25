from itertools import product as iproduct
R = RealField(200); C = ComplexField(200)

# ---- build E8 exactly
roots = []
for i in range(8):
    for j in range(i+1,8):
        for si in [1,-1]:
            for sj in [1,-1]:
                v=[0]*8; v[i]=si; v[j]=sj; roots.append(vector(QQ,v))
for sg in iproduct([1,-1],repeat=8):
    if prod(sg)==1: roots.append(vector(QQ,[s/2 for s in sg]))
S = set(tuple(r) for r in roots)
print("CLAIM 1: 240 roots, all norm^2 2, closed under negation")
print("  count            :", len(roots), " distinct:", len(S)==240)
print("  all norm^2 = 2   :", all(r.dot_product(r)==2 for r in roots))
print("  closed under neg (ALL 240, not a sample):", all(tuple(-r) in S for r in roots))

# ---- Coxeter + M + the two shells
def refl(v):
    M=identity_matrix(QQ,8)
    for i in range(8):
        e=vector(QQ,[1 if k==i else 0 for k in range(8)])
        M[:,i]=(e-2*v.dot_product(e)/v.dot_product(v)*v).column()
    return M
a=[vector(QQ,[1,-1,-1,-1,-1,-1,-1,1])/2, vector(QQ,[1,1,0,0,0,0,0,0])]
for k in range(6):
    v=[0]*8; v[k]=-1; v[k+1]=1; a.append(vector(QQ,v))
Cox=identity_matrix(QQ,8)
for v in a: Cox=Cox*refl(v)
M = Cox**6 + Cox**(-6)
phi=(1+R(5).sqrt())/2
P=(M.change_ring(R)+phi*identity_matrix(R,8))/R(5).sqrt()
par=[ (P*vector(R,r)).norm()**2 for r in roots ]
lo=min(par); hi=max(par)
inner=[r for r,p in zip(roots,par) if abs(p-lo)<R(10)**-30]
outer=[r for r,p in zip(roots,par) if abs(p-hi)<R(10)**-30]
print()
print("CLAIM 2: two shells of 120")
print("  inner/outer counts:", len(inner), len(outer), " total", len(inner)+len(outer))

# ---- CLAIM 3: is each shell a 600-cell? (I asserted this from an agent report)
print()
print("CLAIM 3: 600-cell vertex figure -- inner products with a fixed member")
Pin = [ P*vector(R,r) for r in inner ]
v0 = Pin[0]; n0 = v0.norm()
from collections import Counter
cnt = Counter()
for w in Pin:
    c = (v0.dot_product(w))/(n0*w.norm())
    cnt[ R(c).str(digits=7) ] += 1
for k in sorted(cnt, key=lambda z: float(z)):
    print("   cos = %-12s  multiplicity %d" % (k, cnt[k]))
print("  sum of multiplicities:", sum(cnt.values()))
print("  number of distinct values:", len(cnt), " (a 600-cell has 9)")
print("  phi/2 =", (phi/2).str(digits=7))

# ---- CLAIM 4: the group orders I quoted from memory
print()
print("CLAIM 4: group orders quoted in the thesis")
J2 = 2**7 * 3**3 * 5**2 * 7
print("  2^7 * 3^3 * 5^2 * 7 =", J2, "  == 604800 ?", J2==604800)
print("  2 * that            =", 2*J2, "  == 1209600 ?", 2*J2==1209600)
print("  1209600 / 120960    =", QQ(1209600)/120960)
print("  604800  / 37800     =", QQ(604800)/37800)
print("  1209600 / 196560    =", QQ(1209600)/196560, " (not an integer -> not transitive)")
