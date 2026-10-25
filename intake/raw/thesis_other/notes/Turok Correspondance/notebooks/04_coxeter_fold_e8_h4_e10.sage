# 04_coxeter_fold_e8_h4_e10.sage  (2026-09-03)
# Boyle-Mygdalas (arXiv:2601.07769) fold E8 -> H4 by pairing commuting simple
# reflections (their rho_1 = R4 R8, rho_2 = R3 R5, rho_3 = R2 R6, rho_4 = R1 R7,
# Fig. 4; their node numbering is not printed). Computed here, in Bourbaki
# numbering, on the thesis's receipts:
#   04_substrate/sage/31_elser_sloane_rotation_derivation.sage  (R, exponents)
#   04_substrate/sage/56_moxness_fold_vs_elser_sloane_R.sage    (R conformal,
#        shells {4, 6+2 sqrt5}, field norm 16)
# Outputs: (1) all perfect matchings of commuting E8 simple reflections whose
# products satisfy the H4 Coxeter relations; (2) charpoly of the E8 Coxeter
# element and of the folded element rho_1 rho_2 rho_3 rho_4, factored over
# Q(sqrt5); (3) the two H4-invariant 4-planes, root-projection shells on each,
# compared with the thesis R; (4) Coxeter polynomials of E8, E9 = affine E8,
# E10 = II_{9,1}; Lehmer's number; the palindromic fold Q(mu) of their App. B;
# (5) the conjugacy question left open by (3): single-root-reflection
# stabiliser sizes of rowspace(R) and of each ker q_+(C_f) block, and a
# bounded (depth <= 3, all 240 E8 root reflections) word search for w in
# W(E8) with w . ker q_+ = rowspace(R).
from sage.all import *
from itertools import combinations
import sys
import time

K = QuadraticField(5, 'r5'); r5 = K.gen(); g = (1 + r5)/2; gi = g - 1
sigma = K.hom([-r5])

# ---------- E8 in ambient coordinates (Bourbaki) ----------
L = RootSystem(['E', 8]).ambient_space()
alpha = [vector(K, a.to_vector()) for a in L.simple_roots()]
roots = [vector(K, r.to_vector()) for r in L.roots()]
A = CartanMatrix(['E', 8])
print("E8 simple roots (ambient, Bourbaki numbering):")
for i, a in enumerate(alpha, 1):
    print("  alpha_%d = %s   norm %s" % (i, list(a), a*a))
print("Dynkin adjacency (i,j) with A_ij = -1:",
      [(i+1, j+1) for i in range(8) for j in range(i+1, 8) if A[i, j] == -1])
print("number of roots:", len(roots))

I8 = identity_matrix(K, 8)
def refl(a):
    return I8 - 2 * a.column() * a.row() / (a*a)
R = [refl(a) for a in alpha]

def order(M, cap=60):
    P = I8
    for k in range(1, cap+1):
        P = P * M
        if P == I8:
            return k
    return oo

# ---------- (1) enumerate commuting perfect matchings, test H4 ----------
def matchings(nodes):
    if not nodes:
        yield []
        return
    a = nodes[0]
    for b in nodes[1:]:
        rest = [x for x in nodes if x not in (a, b)]
        for m in matchings(rest):
            yield [(a, b)] + m

def is_H4(orders):
    # orders: 4x4 symmetric matrix of orders of rho_i rho_j (i != j)
    # H4 Coxeter diagram: a path with labels 5,3,3 ; all other pairs commute
    multiset = sorted(orders[i][j] for i in range(4) for j in range(i+1, 4))
    if multiset != [2, 2, 2, 3, 3, 5]:
        return False
    # path check: degrees (in the graph of non-commuting pairs) are 1,2,2,1
    deg = [sum(1 for j in range(4) if j != i and orders[i][j] > 2) for i in range(4)]
    return sorted(deg) == [1, 1, 2, 2]

H4_matchings = []
n_comm = 0
for m in matchings(list(range(8))):
    if any(A[a, b] != 0 for a, b in m):
        continue
    n_comm += 1
    rho = [R[a] * R[b] for a, b in m]
    orders = [[order(rho[i] * rho[j]) if i != j else 1 for j in range(4)] for i in range(4)]
    if is_H4(orders):
        H4_matchings.append((m, orders))
print("\ncommuting perfect matchings of the 8 simple reflections:", n_comm)
print("of which fold to H4:", len(H4_matchings))
for m, orders in H4_matchings:
    print("  pairs", [(a+1, b+1) for a, b in m], " orders(rho_i rho_j) =", orders)

# ---------- (2) Coxeter elements ----------
x = polygen(K, 'x')
C = prod(R)                     # R1 R2 ... R8
chi_E8 = C.charpoly(x)
print("\nE8 Coxeter element  charpoly:", chi_E8)
print("  == cyclotomic Phi_30:", chi_E8 == cyclotomic_polynomial(30)(x))
print("  order:", order(C))
fac = chi_E8.factor()
print("  factored over Q(sqrt5):", fac)
quartics = [f for f, e in fac]
# identify which quartic carries the H4 exponents {1,11,19,29}: trace = 2cos(12°)+2cos(132°) = 1/g
CC = ComplexField(60)
for q in quartics:
    rts = [CC(z) for z in q.change_ring(CC).roots(multiplicities=False)]
    args = sorted(int(round(float(30*float(arg(z))/(2*float(pi))))) % 30 for z in rts)
    print("  quartic", q, "  exponents", args, "  -x^3 coeff =", -q[3])

# ---------- (3) the fold: invariant 4-planes and root shells ----------
def path_order(m, orders):
    # order the four generators along the H4 path 5-3-3, starting at the 5-edge end
    ends = [i for i in range(4) if sum(1 for j in range(4) if j != i and orders[i][j] > 2) == 1]
    start = [i for i in ends if any(orders[i][j] == 5 for j in range(4) if j != i)][0]
    seq = [start]
    while len(seq) < 4:
        nxt = [j for j in range(4) if j not in seq and orders[seq[-1]][j] > 2][0]
        seq.append(nxt)
    return seq

Rthesis = matrix(K, [
    [1,  g,  0, -1,  g,  0,   0,   0],
    [g,  0,  1,  g,  0, -1,   0,   0],
    [0,  1,  g,  0, -1,  g,   0,   0],
    [0,  0,  0,  0,  0,  0, g*g,  gi],
])
VR = Rthesis.row_space()
print("\nthesis R (receipt 31/56): R R^T =", (Rthesis*Rthesis.transpose())[0,0], "* I ;",
      "R R^T scalar:", Rthesis*Rthesis.transpose() == (5 + r5)*identity_matrix(K, 4))

def shells(P):
    d = {}
    for r in roots:
        n = (P*r) * (P*r)
        d[n] = d.get(n, 0) + 1
    return d

def orth_proj(V):
    B = V.basis_matrix().transpose()          # 8 x 4
    return B * (B.transpose()*B).inverse() * B.transpose()

print("\nthesis R as orthogonal projection onto its row space: shells",
      shells(orth_proj(VR)))

for m, orders in H4_matchings:
    seq = path_order(m, orders)
    rho = [R[m[i][0]] * R[m[i][1]] for i in seq]
    Cf = prod(rho)
    chi_f = Cf.charpoly(x)
    print("\nfold", [(m[i][0]+1, m[i][1]+1) for i in seq],
          " (path order, 5-edge first); charpoly(rho1 rho2 rho3 rho4) == Phi_30:",
          chi_f == cyclotomic_polynomial(30)(x), " order", order(Cf))
    for q in quartics:
        V = (q(Cf)).right_kernel()
        P = orth_proj(V)
        stable = all((V.basis_matrix()*rh.transpose()).row_space() == V for rh in rho)
        sh = shells(P)
        print("   block ker q(Cf), q =", q, ": dim", V.dimension(), " rho-stable", stable,
              " root shells", sh, " equals rowspace(R):", V == VR,
              " equals Galois(rowspace R):", V == Rthesis.apply_map(sigma).row_space())

# ---------- (4) E8, E9, E10 Coxeter polynomials; Lehmer ----------
def coxeter_charpoly_from_cartan(Am):
    n = Am.nrows()
    y = polygen(QQ, 'y')
    In = identity_matrix(QQ, n)
    S = []
    for i in range(n):
        Mi = copy(In)
        for j in range(n):
            Mi[i, j] -= Am[i, j]      # s_i(alpha_j) = alpha_j - A_ij alpha_i
        S.append(Mi)
    Cx = prod(S)
    return Cx.charpoly(y)

def T_cartan(p, q, r):
    # T_{p,q,r} tree: three arms of lengths p-1,q-1,r-1 from a centre; E8 = T_{2,3,5}, E9 = T_{2,3,6}, E10 = T_{2,3,7}
    n = p + q + r - 2
    M = 2*identity_matrix(ZZ, n)
    idx = 1
    for arm in (p-1, q-1, r-1):
        prev = 0
        for k in range(arm):
            M[prev, idx] = -1; M[idx, prev] = -1
            prev = idx; idx += 1
    return M

for name, (p, q, r) in [("E8 = T(2,3,5)", (2,3,5)), ("E9 = affine E8 = T(2,3,6)", (2,3,6)),
                        ("E10 = II_{9,1} = T(2,3,7)", (2,3,7))]:
    Am = T_cartan(p, q, r)
    chi = coxeter_charpoly_from_cartan(Am)
    print("\n%s: Cartan det = %s ; Coxeter charpoly = %s" % (name, Am.det(), chi))
    print("   factored:", chi.factor())
    rr = chi.change_ring(RealField(60)).roots(multiplicities=False)
    if rr:
        print("   largest real root:", max(rr))

chi10 = coxeter_charpoly_from_cartan(T_cartan(2,3,7))
y = chi10.parent().gen()
lehmer = y^10 + y^9 - y^7 - y^6 - y^5 - y^4 - y^3 + y + 1
print("\nE10 Coxeter charpoly == Lehmer's polynomial:", chi10 == lehmer)
lam0 = max(lehmer.change_ring(RealField(80)).roots(multiplicities=False))
print("Lehmer's number lambda_0 =", lam0)
# palindromic fold: chi(y) = y^5 Q(mu), mu = y + 1/y
mu = polygen(QQ, 'mu')
Rmu = PolynomialRing(QQ, 'mu')
def fold_palindromic(chi):
    d = chi.degree(); h = d // 2
    Q = Rmu(0)
    rem = chi
    for k in range(h, -1, -1):
        c = rem[h + k]
        # (y + 1/y)^k * y^h contributes to y^{h+k}; subtract c*(y^2+1)^k*y^{h-k}
        Q += c * mu**k
        rem = rem - c * (y**2 + 1)**k * y**(h - k)
    assert rem == 0, rem
    return Q
Q10 = fold_palindromic(lehmer)
print("Q(mu) with chi = y^5 Q(y + 1/y):", Q10)
print("  == their App. B  mu^5 + mu^4 - 5mu^3 - 5mu^2 + 4mu + 3:",
      Q10 == mu**5 + mu**4 - 5*mu**3 - 5*mu**2 + 4*mu + 3)
mu0 = max(Q10.change_ring(RealField(80)).roots(multiplicities=False))
print("  mu_0 =", mu0, "  lambda_0 + 1/lambda_0 =", lam0 + 1/lam0)
print("\nthesis reading Ch4 §4.5.6 (number only): phi^(1/3) =", RealField(60)(g)**(1/RealField(60)(3)),
      "  ratio lambda_0 / phi^(1/3) =", RealField(60)(lam0) / RealField(60)(g)**(1/RealField(60)(3)))
print("cyclotomic Phi_30 folded, Q_30(mu):", fold_palindromic(cyclotomic_polynomial(30)(y)),
      " factored over Q(sqrt5):", fold_palindromic(cyclotomic_polynomial(30)(y)).change_ring(K).factor())

# ---- PSLQ: integer relations among lambda_0, phi, 1 (added 2026-09-03; thesis T16 audit) ----
import mpmath
mpmath.mp.dps = 60
lam0_mp = mpmath.mpf(str(RealField(220)(lam0)))
phi_mp = (1 + mpmath.sqrt(5))/2
rel = mpmath.pslq([lam0_mp, phi_mp, mpmath.mpf(1)], maxcoeff=10**6, maxsteps=10**6)
print("PSLQ relation a*lambda_0 + b*phi + c = 0 with |coeffs| <= 1e6:", rel)
rel2 = mpmath.pslq([lam0_mp, phi_mp**(mpmath.mpf(1)/3), mpmath.mpf(1)], maxcoeff=10**6, maxsteps=10**6)
print("PSLQ relation among lambda_0, phi^(1/3), 1:", rel2)
print("lambda_0 - phi^(1/3) =", lam0_mp - phi_mp**(mpmath.mpf(1)/3))

# ---------- (5) conjugacy question: is rowspace(R) = w . ker q_+(Cf) for some w in W(E8)? ----------
Rall = [refl(a) for a in roots]   # all 240 root reflections

def act_R(Rm, V):
    return (V.basis_matrix() * Rm).row_space()

def canon_key(V):
    Mk = V.basis_matrix().echelon_form()
    return tuple(tuple(c.list()) for row in Mk for c in row)

m0, orders0 = H4_matchings[0]
seq0 = path_order(m0, orders0)
rho0 = [R[m0[i][0]] * R[m0[i][1]] for i in seq0]
Cf0 = prod(rho0)
Vblocks = [(quartics[0](Cf0)).right_kernel(), (quartics[1](Cf0)).right_kernel()]

target_key = canon_key(VR)
stab_VR = [i for i, Rm in enumerate(Rall) if act_R(Rm, VR) == VR]
print("\nstabiliser (single root reflections, of 240) of rowspace(R):", len(stab_VR))
stab_blocks = []
for idx, V in enumerate(Vblocks):
    stab_V = [i for i, Rm in enumerate(Rall) if act_R(Rm, V) == V]
    stab_blocks.append(stab_V)
    print("stabiliser (single root reflections, of 240) of ker q_%d(Cf):" % idx, len(stab_V),
          " equal count to rowspace(R):", len(stab_V) == len(stab_VR))

def bfs_search(V_start, max_depth=3, time_budget=150):
    t0 = time.time()
    start_key = canon_key(V_start)
    if start_key == target_key:
        return []
    seen = {start_key}
    frontier = [(V_start, [])]
    for depth in range(1, max_depth + 1):
        new_frontier = []
        for V, word in frontier:
            for i, Rm in enumerate(Rall):
                if time.time() - t0 > time_budget:
                    return None
                Vn = act_R(Rm, V)
                k = canon_key(Vn)
                if k == target_key:
                    return word + [i]
                if k not in seen:
                    seen.add(k)
                    new_frontier.append((Vn, word + [i]))
        frontier = new_frontier
    return None

print("\nbounded word search (products of <= 3 of the 240 E8 root reflections)"
      " for w with w . ker q_+(Cf) = rowspace(R):")
for idx, V in enumerate(Vblocks):
    t_start = time.time()
    w_word = bfs_search(V, max_depth=3, time_budget=150)
    elapsed = time.time() - t_start
    if w_word is None:
        print("  ker q_%d: no w found within depth <= 3, %.1fs (not resolved)" % (idx, elapsed))
    else:
        w_mat = Rall[w_word[0]]
        for i in w_word[1:]:
            w_mat = w_mat * Rall[i]
        orthogonal = (w_mat * w_mat.transpose() == I8)
        matches = (V.basis_matrix() * w_mat).row_space() == VR
        print("  ker q_%d: w = product of root reflections at indices %s, length %d, found in %.1fs" %
              (idx, w_word, len(w_word), elapsed))
        print("    roots used:", [list(roots[i]) for i in w_word])
        print("    w orthogonal (w w^T = I):", orthogonal, " det(w) =", w_mat.det(),
              " w . ker q_%d == rowspace(R):" % idx, matches)
