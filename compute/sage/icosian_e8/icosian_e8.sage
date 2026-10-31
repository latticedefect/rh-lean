# icosian_e8: the icosian ring (Z-span of the 120 unit quaternions of (-1,-1) over Q(sqrt5)) with the golden-twisted
# norm alpha + beta*sqrt5 -> alpha + beta is the E8 lattice. Emits the data of Certificates/Cert_icosianE8.lean.
# Usage: sage compute/sage/icosian_e8/icosian_e8.sage <out_dir>
import sys
from itertools import product, permutations
OUT = sys.argv[1]
K.<s5> = QuadraticField(5); phi = (1+s5)/2; phib = (1-s5)/2
Q.<i,j,k> = QuaternionAlgebra(K, -1, -1)
E = [Q(1), i, j, k]
units = set()
for e in E:
    for sg in [1,-1]: units.add(sg*e)
for sg in product([1,-1], repeat=4):
    units.add((Q(sg[0]) + sg[1]*i + sg[2]*j + sg[3]*k)/2)
base = [0, 1, phib, phi]
evenperms = [p for p in permutations(range(4)) if Permutation([x+1 for x in p]).signature() == 1]
for p in evenperms:
    for sg in product([1,-1], repeat=3):
        c = [base[0], sg[0]*base[1], sg[1]*base[2], sg[2]*base[3]]
        units.add(sum(c[t]*E[p[t]] for t in range(4))/2)
units = sorted(units, key=lambda q: str(q.coefficient_tuple()))
assert len(units) == 120 and all(u.reduced_norm() == 1 for u in units)
def vec2(q):   # doubled coordinates in the Q-basis {1, phi} x {1, i, j, k}: (a0, b0, a1, b1, a2, b2, a3, b3), q_t = a_t + b_t*phi
    out = []
    for c in q.coefficient_tuple():
        a, b = K(c).vector(); out += [2*(a - b), 2*(2*b)]
    return [ZZ(x) for x in out]
Uz = matrix(ZZ, [vec2(u) for u in units])               # 120 x 8
H, T = Uz.hermite_form(transformation=True, include_zero_rows=True)
Bz = H[:8]; D = T[:8]                                    # basis rows and Bz = D * Uz
assert D * Uz == Bz and Bz.rank() == 8
C = Uz * Bz.inverse(); assert C in MatrixSpace(ZZ, 120, 8); C = matrix(ZZ, C)   # Uz = C * Bz
Qf = block_diagonal_matrix([matrix(ZZ, [[1,1],[1,2]])]*4)
G2 = Bz * Qf * Bz.transpose(); assert all(x % 2 == 0 for x in G2.list())
G = G2 / 2; G = matrix(ZZ, G)                            # 2*G = Bz Qf Bz^T  (doubled coordinates: N = (1/4) v Qf v^T, polar form 2x)
E8 = matrix(ZZ, CartanMatrix(['E', 8]))
U = QuadraticForm(ZZ, G).is_globally_equivalent_to(QuadraticForm(ZZ, E8), return_matrix=True)
assert U is not False
U = matrix(ZZ, U); V = U.inverse(); assert V in MatrixSpace(ZZ, 8, 8); V = matrix(ZZ, V)
assert U.transpose() * G * U == E8 and G.det() == 1 and G.is_positive_definite()
def lm(M): return '!![' + '; '.join(', '.join(str(x) for x in r) for r in M.rows()) + ']'
lines = ['def Uz : Matrix (Fin 120) (Fin 8) ℤ := ' + lm(Uz), 'def Bz : Matrix (Fin 8) (Fin 8) ℤ := ' + lm(Bz),
         'def C : Matrix (Fin 120) (Fin 8) ℤ := ' + lm(C), 'def D : Matrix (Fin 8) (Fin 120) ℤ := ' + lm(D),
         'def G : Matrix (Fin 8) (Fin 8) ℤ := ' + lm(G), 'def U : Matrix (Fin 8) (Fin 8) ℤ := ' + lm(U),
         'def V : Matrix (Fin 8) (Fin 8) ℤ := ' + lm(V)]
open(OUT + '/data.lean', 'w').write('\n'.join(lines) + '\n')
import json
json.dump({'units': int(120), 'G': [list(map(int, r)) for r in G.rows()], 'det_G': int(G.det()), 'pos_def': bool(G.is_positive_definite()),
           'max_abs_D': int(max(abs(x) for x in D.list())), 'max_abs_C': int(max(abs(x) for x in C.list()))},
          open(OUT + '/summary.json', 'w'), indent=1)
print('ok: 120 units, Gram det', G.det(), 'pos def', G.is_positive_definite(), 'isometric to E8; max|D|', max(abs(x) for x in D.list()))
