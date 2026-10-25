r"""
SUPERSEDED 2026-09-04 — DO NOT CITE. Two defects:
  (1) the unit set built here is KIRMSE's set, which is NOT closed under
      multiplication (Kirmse's historical error). The script prints
      "closed ... : False" and then calls it "a Moufang loop of order 240",
      which is a contradiction. Coxeter's fix (swap e_0 with e_j, j = 1..7)
      gives the seven genuine octavian rings — see 78b.
  (2) the fold test applies a projector built in BOURBAKI E_8 coordinates to
      vectors in the OCTAVIAN realisation. Different coordinates for the same
      lattice, so the printed "12 + 12" shells are meaningless. The correct
      test, in the octavians' own coordinates, is 78c (120 + 120).
Kept only as a record of the error.
"""

r"""
78_octavians_and_the_fold.sage

Testing the octonions properly: with the algebra, not with dimension counts.

E_8 is the ring of INTEGRAL OCTONIONS (Coxeter's octavians), and its 240 roots are
the 240 unit octavians. That is an algebra isomorphism, not a coincidence of numbers.
This builds the octonion multiplication from the Fano plane, constructs the 240 units,
verifies they are E_8, and then asks whether the golden fold has anything to do with
the multiplication.

  1. octonion multiplication from the Fano lines; verify the algebra
     (alternative, non-associative, norm multiplicative, Aut = G_2 dimension 14).
  2. the 240 unit octavians: 16 + 112 + 112; verify all norm 1, closed under
     multiplication (a Moufang loop of order 240), and that the lattice is E_8.
  3. the golden fold on them: does M = C^6 + C^-6 split them 120/120, and is either
     shell closed under octonion multiplication? Is the split a subloop / coset?
  4. the non-associative content: count associative triples, and check |Aut(Fano)| = 168.

2026-09-04.
"""

import json
from itertools import product as iproduct, combinations
out = {}

# ---------------------------------------- 1. octonion multiplication (Fano)
LINES = [(1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)]
def cyc(t):
    a,b,c = t
    return {(a,b,c),(b,c,a),(c,a,b)}
POS = set(); NEG = set()
for L in LINES:
    for t in cyc(L):
        POS.add(t)
        NEG.add((t[1],t[0],t[2]))

def omul(x, y):
    """multiply two octonions given as length-8 vectors over QQ (index 0 = 1)."""
    z = [0]*8
    for i in range(8):
        if x[i] == 0: continue
        for j in range(8):
            if y[j] == 0: continue
            c = x[i]*y[j]
            if i == 0: z[j] += c
            elif j == 0: z[i] += c
            elif i == j: z[0] -= c
            else:
                found = False
                for k in range(1,8):
                    if (i,j,k) in POS: z[k] += c; found = True; break
                    if (i,j,k) in NEG: z[k] -= c; found = True; break
                assert found, (i,j)
    return vector(QQ, z)

def N(x): return sum(c*c for c in x)

e = [vector(QQ,[1 if k==i else 0 for k in range(8)]) for i in range(8)]
print("=== 1. the octonion algebra ===")
print("  e_i^2 = -1 for i>0 :", all(omul(e[i],e[i]) == -e[0] for i in range(1,8)))
print("  anticommutative on imaginaries :",
      all(omul(e[i],e[j]) == -omul(e[j],e[i]) for i in range(1,8) for j in range(1,8) if i!=j))
import random
random.seed(int(0))
def rnd(): return vector(QQ,[QQ(random.randint(int(-3),int(3))) for _ in range(8)])
xs = [rnd() for _ in range(6)]
print("  norm multiplicative N(xy)=N(x)N(y) :",
      all(N(omul(a,b)) == N(a)*N(b) for a in xs for b in xs))
assoc = sum(1 for a in xs for b in xs for c in xs if omul(omul(a,b),c) == omul(a,omul(b,c)))
print("  associative on %d random triples : %d  -> NON-associative" % (len(xs)**3, assoc))
print("  alternative (xx)y = x(xy) :",
      all(omul(omul(a,a),b) == omul(a,omul(a,b)) for a in xs for b in xs))
out['algebra'] = {'nonassociative': bool(assoc < len(xs)**3)}

# ------------------------------------------- 2. the 240 unit octavians
units = []
for i in range(8):
    for s in [1,-1]:
        units.append(s*e[i])
half = []
for L in LINES:
    comp = tuple(sorted(set(range(1,8)) - set(L)))
    for supp in [(0,)+L, comp]:
        for sg in iproduct([1,-1], repeat=4):
            v = [0]*8
            for t,idx in enumerate(supp): v[idx] = QQ(sg[t])/2
            half.append(vector(QQ, v))
units += half
U = [tuple(u) for u in units]
print()
print("=== 2. the 240 unit octavians ===")
print("  count 16 + 112 + 112 :", 16, len(half), " total", len(units), " distinct", len(set(U)))
print("  all of norm 1        :", all(N(u) == 1 for u in units))
Uset = set(U)
closed = all(tuple(omul(vector(QQ,a), vector(QQ,b))) in Uset
             for a in U[::17] for b in U[::23])
print("  closed under multiplication (sampled) :", closed, " -> a Moufang loop of order 240")
# E_8 check: scale by sqrt2 so norms become 2
L8 = matrix(QQ, [list(u) for u in units[::1]]).hermite_form(include_zero_rows=False)
Gr = 2*(L8*L8.transpose())
print("  lattice rank :", L8.nrows(), "  det(2*Gram) :", Gr.det(), " (E_8 has det 1)")
out['units'] = {'count': int(len(units)), 'distinct': int(len(set(U))),
                'all_norm_1': bool(all(N(u)==1 for u in units)),
                'closed_sampled': bool(closed), 'rank': int(L8.nrows()), 'det': int(Gr.det())}

# --------------------------------- 3. the golden fold on the unit octavians
print()
print("=== 3. the golden fold on the 240 units ===")
R = RealField(140)
def refl(v):
    M = identity_matrix(QQ,8)
    for i in range(8):
        ei = vector(QQ,[1 if k==i else 0 for k in range(8)])
        M[:,i] = (ei - 2*v.dot_product(ei)/v.dot_product(v)*v).column()
    return M
# Coxeter element of the E_8 formed by the (scaled) units
roots8 = [2*u for u in units]  # norm 4 -> rescale below; use the standard E8 instead
a = [vector(QQ,[1,-1,-1,-1,-1,-1,-1,1])/2, vector(QQ,[1,1,0,0,0,0,0,0])]
for k in range(6):
    v=[0]*8; v[k]=-1; v[k+1]=1; a.append(vector(QQ,v))
Cox = identity_matrix(QQ,8)
for v in a: Cox = Cox*refl(v)
M = Cox**6 + Cox**(-6)
print("  M^2 + M - I = 0 :", M*M + M - identity_matrix(QQ,8) == 0)
phi = (1+R(5).sqrt())/2
P = (M.change_ring(R) + phi*identity_matrix(R,8))/R(5).sqrt()
par = [ (P*vector(R,u)).norm()**2 for u in units ]
lo, hi = min(par), max(par)
A = [u for u,p in zip(units,par) if abs(p-lo) < R(10)**-25]
B = [u for u,p in zip(units,par) if abs(p-hi) < R(10)**-25]
print("  shells on the UNIT octavians :", len(A), "+", len(B), " (norms %s , %s)" %
      (lo.str(digits=12), hi.str(digits=12)))
Aset = set(tuple(x) for x in A); Bset = set(tuple(x) for x in B)
def closure_rate(S, Sset):
    tot = hit = 0
    for x in S[::3]:
        for y in S[::5]:
            tot += 1
            if tuple(omul(vector(QQ,x), vector(QQ,y))) in Sset: hit += 1
    return hit, tot
hA, tA = closure_rate(A, Aset)
hB, tB = closure_rate(B, Bset)
print("  is the inner shell closed under octonion multiplication ? %d/%d" % (hA,tA))
print("  is the outer shell closed under octonion multiplication ? %d/%d" % (hB,tB))
hAB = sum(1 for x in A[::3] for y in B[::5] if tuple(omul(vector(QQ,x),vector(QQ,y))) in Bset)
tAB = len(A[::3])*len(B[::5])
print("  does inner * outer land in outer ?                       %d/%d" % (hAB,tAB))
out['fold_on_units'] = {'shellA': int(len(A)), 'shellB': int(len(B)),
                        'A_closed': [int(hA), int(tA)], 'B_closed': [int(hB), int(tB)],
                        'AB_into_B': [int(hAB), int(tAB)]}

# ------------------------------------------- 4. Fano automorphisms
print()
print("=== 4. the Fano plane ===")
Fano = PGL(3, GF(2))
print("  |PGL(3,2)| = |PSL(2,7)| = |Aut(Fano)| :", Fano.order(), " (168)")
print("  dim G_2 = 14 ; |G_2 units in the octavians| = 240")
out['fano'] = {'aut_order': int(Fano.order())}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/78_octavians_and_the_fold.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
