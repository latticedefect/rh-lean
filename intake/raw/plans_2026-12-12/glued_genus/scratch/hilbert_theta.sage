# Copied 2026-12-12 unchanged below this line from another session's scratchpad (/private/tmp/claude-501/s/824713970963/scratchpad/hilbert_theta.sage), read end to end before copying; rerun output in hilbert_theta.out.
# Build the icosian ring J (= E8), find its Euclidean form, then try to glue three copies of J
# with a twist h of quaternion norm 2 (Turyn-type) and test whether the result is the Leech lattice.
from itertools import permutations, product
K.<r5> = QuadraticField(5)
phi = (1 + r5) / 2
sig = (1 - r5) / 2
Q.<i, j, k> = QuaternionAlgebra(K, -1, -1)

def quat(c): return c[0] + c[1]*i + c[2]*j + c[3]*k

units = set()
for s in product([1, -1], repeat=1):
    pass
base = []
for pos in range(4):
    for sg in (1, -1):
        c = [0]*4; c[pos] = sg; base.append(c)
for sg in product((1, -1), repeat=4):
    base.append([x/2 for x in sg])
even = [p for p in permutations(range(4)) if Permutation([x+1 for x in p]).sign() == 1]
for p in even:
    for sg in product((1, -1), repeat=3):
        vals = [0, sg[0]*1, sg[1]*sig, sg[2]*phi]
        c = [0]*4
        for a, b in zip(range(4), p): c[b] = vals[a]
        base.append([x/2 for x in c])
U = [quat(c) for c in base]
assert len(set(U)) == 120 and all(u.reduced_norm() == 1 for u in U)
assert all(u*v in set(U) for u in U for v in U), "not a group"
print("120 unit icosians: closed under multiplication, all of norm 1")

# coordinates: element -> 8 integers (twice each coefficient, in the basis 1, phi of Z[phi])
def coords(x):
    out = []
    for c in list(x):
        a, b = (2*c).vector()          # 2c = a + b*r5 ... convert to basis 1, phi
        # c' = a + b r5 = (a - b) + 2b phi
        out += [a - b, 2*b]
    return vector(QQ, out)
def from_coords(v):
    cs = []
    for t in range(4):
        cs.append((v[2*t] + v[2*t+1]*phi) / 2)
    return quat(cs)

gens = [coords(u) for u in U] + [coords(phi*u) for u in U]
M = matrix(QQ, gens)
d = M.denominator(); B = (d*M).change_ring(ZZ).echelon_form(); B = B[:B.rank()] / d
assert B.nrows() == 8
J = [from_coords(b) for b in B.rows()]
print("J has Z-rank", len(J))

def bil(x, y):   # quaternion bilinear form, values in K
    return (x*y.conjugate() + y*x.conjugate())[0] if False else (x*y.conjugate()).reduced_trace()

# search a rational functional f(a + b*phi) = alpha*a + beta*b making J even unimodular with 240 roots
def gram(fn):
    return matrix(QQ, 8, 8, [fn(bil(x, y)) for x in J for y in J])
def ab(c):   # c in K -> (a, b) with c = a + b phi
    v = c.vector(); return (v[0] - v[1], 2*v[1])
found = None
for alpha in [1, 2, QQ(1)/2]:
    for beta in [0, 1, -1, 2, -2, QQ(1)/2, -QQ(1)/2]:
        fn = lambda c, al=alpha, be=beta: al*ab(c)[0] + be*ab(c)[1]
        G = gram(fn)
        if G.is_positive_definite() and G.det() == 1 and all(G[t, t] % 2 == 0 for t in range(8)) and G in MatrixSpace(ZZ, 8):
            n2 = pari(G).qfminim(2, 0)[0]
            print(f"  form alpha={alpha}, beta={beta}: det 1, even, vectors of norm 2: {n2}")
            if n2 == 240 and found is None: found = (alpha, beta, G.change_ring(ZZ), fn)
assert found, "no E8 form found"
alpha, beta, GJ, fn = found
print("E8 form on J: f(a + b*phi) =", alpha, "* a +", beta, "* b")

# coordinates of an element of J in the Z-basis J
Binv = B.inverse()
def jcoords(x): return coords(x) * Binv

# twists: elements h of J with quaternion norm exactly 2 (2 is inert in Z[phi])
cands = []
short = pari(GJ).qfminim(8, 10**6)[2]           # vectors with E8 norm <= 8, one of each pair
for col in range(short.ncols() if hasattr(short, 'ncols') else len(short[0])):
    pass
vecs = matrix(ZZ, short).columns()
for v in vecs:
    for s in (1, -1):
        x = sum(int(s*c)*b for c, b in zip(v, J))
        if x.reduced_norm() == 2: cands.append(x)
print("elements of norm 2 found:", len(cands))

F2 = GF(2)
def mod2(x): return vector(F2, [int(c) % 2 for c in jcoords(x)])
def ideal_mod2(h, side):
    rows = [mod2(b*h if side == 'left' else h*b) for b in J]
    return matrix(F2, rows).row_space()

def try_twist(h, side):
    A = ideal_mod2(h, side); Ab = ideal_mod2(h.conjugate(), side)
    # W = {(x,y,z) in F2^24 : x+y in A, y+z in A, x+y+z in Ab}
    V = VectorSpace(F2, 24)
    def proj_cond(S):   # matrix whose kernel is S (as 8-dim space conditions)
        return S.basis_matrix().right_kernel_matrix() if S.dimension() < 8 else matrix(F2, 0, 8)
    CA = A.complement() if False else None
    PA = matrix(F2, A.basis_matrix()).right_kernel_matrix()   # rows c with c.a = 0 for a in A
    PAb = matrix(F2, Ab.basis_matrix()).right_kernel_matrix()
    I8 = identity_matrix(F2, 8); Z8 = zero_matrix(F2, 8)
    # membership s in A  <=>  PA_perp... use annihilator: s in A iff N s = 0 where N spans annihilator of A
    NA = matrix(F2, A.basis_matrix()).right_kernel_matrix().right_kernel_matrix() if False else None
    annA = A.basis_matrix().right_kernel_matrix()      # rows orthogonal to A under dot product
    annAb = Ab.basis_matrix().right_kernel_matrix()
    # since dot product pairing on F2^8: s in A iff annA * s = 0 (A = annihilator of annA)
    rows = []
    for r in annA.rows():  rows.append(list(r) + list(r) + [0]*8)          # x+y in A
    for r in annA.rows():  rows.append([0]*8 + list(r) + list(r))          # y+z in A
    for r in annAb.rows(): rows.append(list(r) + list(r) + list(r))        # x+y+z in Ab
    C = matrix(F2, rows)
    W = C.right_kernel()
    gensL = [vector(ZZ, [int(c) for c in w]) for w in W.basis()] + [2*e for e in identity_matrix(ZZ, 24).rows()]
    L = matrix(ZZ, gensL).echelon_form(); L = L[:24]
    G3 = block_diagonal_matrix([GJ, GJ, GJ])
    GL = L * G3 * L.transpose() / 2
    if GL not in MatrixSpace(ZZ, 24) or GL.det() != 1: return None
    GL = GL.change_ring(ZZ)
    if any(GL[t, t] % 2 for t in range(24)): return None
    n2 = pari(GL).qfminim(2, 0)[0]
    if n2 != 0: return ("even unimodular, has roots", n2)
    n4 = pari(GL).qfminim(4, 0)[0]
    return ("even unimodular, no roots: Leech", n4)


import time, numpy as np
from scipy.signal import convolve
t0 = time.time()
TMAX = 24                                   # trace bound on Q(v) = N(x)+N(y)+N(z)
Nst = [[bil(x, y)/2 for y in J] for x in J]
G1 = matrix(QQ, 8, 8, [ab(Nst[s][t])[0] for s in range(8) for t in range(8)])
G2 = matrix(QQ, 8, 8, [ab(Nst[s][t])[1] for s in range(8) for t in range(8)])
TJ = 2*G1 + G2                              # Tr(N(x))
assert (2*TJ) in MatrixSpace(ZZ, 8, 8)
res = pari((2*TJ).change_ring(ZZ)).qfminim(2*TMAX, 10**8)
V = matrix(ZZ, res[2]).transpose().rows() if res[0] > 0 else []
vecs = [vector(ZZ, [0]*8)] + V + [-v for v in V]
print("J vectors with Tr(N) <=", TMAX, ":", len(vecs))
A_OFF, B_OFF = 0, 3*TMAX
AMAX, BW = TMAX, 6*TMAX
r = np.zeros((256, AMAX+1, BW+1), dtype=np.int64)
for v in vecs:
    a = v*G1*v; b = v*G2*v; c = int(sum((int(x) % 2) << t for t, x in enumerate(v)))
    assert a in ZZ and b in ZZ and 2*a + b <= TMAX
    r[c, int(a), int(b) + B_OFF] += 1
print("coset tables built (%.1fs)" % (time.time()-t0))

def W_of(h, side='left'):
    A = ideal_mod2(h, side); Ab = ideal_mod2(h.conjugate(), side)
    annA = A.basis_matrix().right_kernel_matrix(); annAb = Ab.basis_matrix().right_kernel_matrix()
    rows = [list(q)+list(q)+[0]*8 for q in annA.rows()] + [[0]*8+list(q)+list(q) for q in annA.rows()] + [list(q)*3 for q in annAb.rows()]
    out = []
    for w in matrix(F2, rows).right_kernel():
        bits = [int(x) for x in w]
        out.append(tuple(sum(bits[8*m + t] << t for t in range(8)) for m in range(3)))
    return out

def theta(h):
    shape = (3*AMAX + 1, 3*BW + 1)               # full linear convolution of three tables, no wrap-around
    FR = np.fft.rfft2(r, s=shape, axes=(1, 2))    # transform every coset table once
    acc = np.zeros(FR.shape[1:], dtype=np.complex128)
    for (c1, c2, c3) in W_of(h):
        acc += FR[c1] * FR[c2] * FR[c3]
    total = np.fft.irfft2(acc, s=shape)
    rounded = np.rint(total)
    print("  max distance from an integer:", float(np.max(np.abs(total - rounded))))
    out = {}
    for a in range(shape[0]):
        for bb in range(shape[1]):
            n = int(rounded[a, bb])
            if n:
                b = bb - 3*B_OFF
                if 2*a + b <= TMAX: out[(a, b)] = n
    return out

hg = (phi**-2 + i - phi**2*k)/2; hr = 1 + i
tg = theta(hg); tr = theta(hr)
print("theta series done (%.1fs)" % (time.time()-t0))
save({'gold': tg, 'plain': tr, 'TMAX': TMAX}, 'hilbert_theta.sobj')
print("all Q(v) in 2*Z[phi] (golden):", all(a % 2 == 0 and b % 2 == 0 for (a, b) in tg))
print("all Q(v) in 2*Z[phi] (plain): ", all(a % 2 == 0 and b % 2 == 0 for (a, b) in tr))

for name, t in (("golden", tg), ("plain", tr)):
    for B in (12, 14, 16):
        tot = sum(n for (a, b), n in t.items() if 2*a + b <= B) - 1
        print(f"check {name}: nonzero vectors with Tr(Q) <= {B}: {tot}")
