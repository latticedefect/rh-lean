load('/tmp/oct2_defs.sage') if False else None
from itertools import product as iproduct
LINES=[(1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)]
def cyc(t):
    a,b,c=t; return {(a,b,c),(b,c,a),(c,a,b)}
POS=set(); NEG=set()
for L in LINES:
    for t in cyc(L): POS.add(t); NEG.add((t[1],t[0],t[2]))
def omul(x,y):
    z=[0]*8
    for i in range(8):
        if x[i]==0: continue
        for j in range(8):
            if y[j]==0: continue
            c=x[i]*y[j]
            if i==0: z[j]+=c
            elif j==0: z[i]+=c
            elif i==j: z[0]-=c
            else:
                for k in range(1,8):
                    if (i,j,k) in POS: z[k]+=c; break
                    if (i,j,k) in NEG: z[k]-=c; break
    return vector(QQ,z)
e=[vector(QQ,[1 if k==i else 0 for k in range(8)]) for i in range(8)]
kirmse=[]
for L in LINES:
    kirmse.append(frozenset((0,)+L)); kirmse.append(frozenset(set(range(1,8))-set(L)))
def sw(i,swap): return swap if i==0 else (0 if i==swap else i)
us=[]
for i in range(8):
    for s in [1,-1]: us.append(s*e[i])
for S in kirmse:
    supp=sorted(sw(i,1) for i in S)
    for sg in iproduct([1,-1],repeat=4):
        v=[0]*8
        for t,idx in enumerate(supp): v[idx]=QQ(sg[t])/2
        us.append(vector(QQ,v))
Uset=set(tuple(u) for u in us)
print("octavian units:",len(us)," closed:", all(tuple(omul(x,y)) in Uset for x in us[::7] for y in us[::11]))

# --- roots of THIS E_8 : units scaled to norm 2
# simple roots via a generic functional
w=vector(QQ,[1,3,9,27,81,243,729,2187])
pos=[r for r in us if w.dot_product(r)>0]
print("positive roots:",len(pos))
pset=set(tuple(p) for p in pos)
simple=[]
for r in pos:
    dec=False
    for a in pos:
        b=tuple(r-a)
        if b in pset: dec=True; break
    if not dec: simple.append(r)
print("simple roots found:",len(simple))
def refl(v):
    M=identity_matrix(QQ,8)
    for i in range(8):
        ei=vector(QQ,[1 if k==i else 0 for k in range(8)])
        M[:,i]=(ei-2*v.dot_product(ei)/v.dot_product(v)*v).column()
    return M
Cox=identity_matrix(QQ,8)
for v in simple: Cox=Cox*refl(v)
h=min(k for k in range(1,60) if Cox**k==identity_matrix(QQ,8))
print("Coxeter order:",h,"  charpoly = Phi_30 :", Cox.charpoly()==cyclotomic_polynomial(30))
M=Cox**6+Cox**(-6)
print("M^2 + M - I = 0 :", M*M+M-identity_matrix(QQ,8)==0)
R=RealField(140); phi=(1+R(5).sqrt())/2
P=(M.change_ring(R)+phi*identity_matrix(R,8))/R(5).sqrt()
par=[(P*vector(R,u)).norm()**2 for u in us]
lo,hi=min(par),max(par)
A=[u for u,p in zip(us,par) if abs(p-lo)<R(10)**-25]
B=[u for u,p in zip(us,par) if abs(p-hi)<R(10)**-25]
print("shells: %d + %d   (par norms %s , %s)"%(len(A),len(B),lo.str(digits=12),hi.str(digits=12)))
Aset=set(tuple(x) for x in A); Bset=set(tuple(x) for x in B)
def rate(X,Y,T):
    hit=tot=0
    for x in X:
        for y in Y:
            tot+=1
            if tuple(omul(x,y)) in T: hit+=1
    return hit,tot
print()
print("=== does the fold respect octonion multiplication? ===")
for nm,X,Y,T in [("A*A -> A",A,A,Aset),("A*A -> B",A,A,Bset),
                 ("B*B -> A",B,B,Aset),("B*B -> B",B,B,Bset),
                 ("A*B -> A",A,B,Aset),("A*B -> B",A,B,Bset)]:
    h_,t_=rate(X,Y,T)
    print("  %-10s %5d / %5d   = %s" % (nm,h_,t_,(QQ(h_)/t_ if t_ else 0)))

print()
print("=== is the fold PROJECTIVE (lossless split) or COMPRESSIVE (loses data)? ===")
tr=[( (P*vector(R,u)).norm()**2 + ((identity_matrix(R,8)-P)*vector(R,u)).norm()**2 ) for u in us]
print("  trace ||par||^2+||perp||^2 : min %s max %s  (= ||u||^2 = 1)" % (min(tr).str(digits=12), max(tr).str(digits=12)))
pr=[ ((P*vector(R,u)).norm()**2)*(((identity_matrix(R,8)-P)*vector(R,u)).norm()**2) for u in us]
print("  product  : min %s max %s  (constant => perp determined by par)" % (min(pr).str(digits=12), max(pr).str(digits=12)))
mn=min((P*vector(R,u)).norm() for u in us)
print("  min ||par|| over the 240 units : %s  -> injective, nothing collapses" % mn.str(digits=12))

print()
print("=== does the fold see the OCTONION basis structure? ===")
basis=[u for u in us if sum(1 for c in u if c!=0)==1]
halves=[u for u in us if sum(1 for c in u if c!=0)==4]
print("  basis units +-e_i : %d   half-integer units : %d" % (len(basis), len(halves)))
for nm,S in [("basis +-e_i", basis), ("half-integer", halves)]:
    a=sum(1 for u in S if tuple(u) in Aset); b=sum(1 for u in S if tuple(u) in Bset)
    print("    %-14s shell A: %3d   shell B: %3d   split %s" % (nm, a, b, QQ(a)/(a+b)))
print()
print("  the real unit +1 and -1 : shells",
      [("A" if tuple(u) in Aset else "B") for u in us if u==e[0] or u==-e[0]])
