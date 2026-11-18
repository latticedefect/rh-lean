"""The sheet swap W at p = 167 in the icosian frame, with time along [111] (2026-10-29).

Exact arithmetic in Q(sqrt5). The quaternion algebra ramified at 167 and infinity is B = (-3, -167); its j = 0
cell has CM by Z[omega], u = sqrt(-3), and Frobenius v with v^2 = -167, uv = -vu. After base change,
B (x) Q(sqrt5) = (-1,-1)_{Q(sqrt5)} (LIVE_PROOF bit 11, receipt 136). Send u to i + j + k (the [111] axis).

Checks registered before running:
 T1  The plane perpendicular to [111] in Im H holds exactly 6 unit icosians; the plane perpendicular to i holds 4.
 T2  Elements pi' of the icosian ring I in the [111]-perpendicular plane with reduced norm 167 exist.
 T3  For some pi', the whole maximal order O0 of B (Sage's basis) maps into I under u -> i+j+k, v -> pi'.
 T4  Conjugation by pi' does not map I to itself (167 is inert in Z[phi]) and is not in H4.
 T5  For such pi', I meet pi' I pi'^-1 equals the image of O0 (x) Z[phi], has Z-index 167^2 in I, and is
     normalised by pi' (an Eichler order of level (167); conjugation by pi' swaps the two maximal orders).
 T6  H4's involutions g with g[111] = -[111]: none is a hyperplane reflection.
Outputs: sheet_swap_icosian.json, SheetSwapIcosian.lean (core Lean, kernel-checked by `decide`).
"""
import itertools, json
from collections import Counter
K.<s5> = QuadraticField(5); phi = (1 + s5)/2; iphi = phi - 1
H.<I,J,Kq> = QuaternionAlgebra(K, -1, -1)
quat = lambda a: a[0] + a[1]*I + a[2]*J + a[3]*Kq
coords = lambda x: list(x.coefficient_tuple())
R = {}
# unit icosians
U = []
for a in range(4):
    for s in (1, -1):
        v = [0]*4; v[a] = s; U.append(quat(v))
for s in itertools.product((1, -1), repeat=4): U.append(quat([x/2 for x in s]))
even = [g for g in itertools.permutations(range(4)) if Permutation([x+1 for x in g]).sign() == 1]
for g in even:
    for s in itertools.product((1, -1), repeat=3):
        base = [0, s[0], s[1]*phi, s[2]*iphi]; U.append(quat([base[g[m]]/2 for m in range(4)]))
U = sorted(set(U), key=str); assert len(U) == 120 and all(x.reduced_norm() == 1 for x in U)
def half_int(a):                                   # is 2a in Z[phi]?  returns (p, q) with 2a = p + q*phi
    c0, c1 = (2*a).list(); p, q = c0 - c1, 2*c1
    return (ZZ(p), ZZ(q)) if p in ZZ and q in ZZ else None
def ivec(x):
    out = []
    for a in coords(x):
        pq = half_int(a); assert pq is not None; out += list(pq)
    return vector(ZZ, out)
from_ivec = lambda v: quat([(v[2*m] + v[2*m+1]*phi)/2 for m in range(4)])
Umat = matrix(ZZ, [ivec(x) for x in U])
E, T = Umat.echelon_form(transformation=True); Bas = E[:E.rank()]; Tbas = T[:E.rank()]
assert Bas.nrows() == 8 and Tbas*Umat == Bas
BasT = Bas.transpose()
def in_ring(x):
    if any(half_int(a) is None for a in coords(x)): return False
    return all(c in ZZ for c in BasT.solve_right(ivec(x)))
def coeffs(x): return vector(ZZ, BasT.solve_right(ivec(x)))
assert all(in_ring(a*b) for a in U for b in U[::7])
R['icosian_Z_rank'] = 8
# T1, T2
def plane(conds, label):
    C = matrix(ZZ, conds); Lk = (Bas*C.transpose()).left_kernel().basis_matrix(); S = Lk*Bas
    els = [from_ivec(r) for r in S.rows()]
    bil = lambda x, y: ((x + y).reduced_norm() - x.reduced_norm() - y.reduced_norm())/2
    G = matrix(QQ, 4, 4, lambda a, b: 2*bil(els[a], els[b]).trace()); assert G.denominator() == 1
    units = pari(G.change_ring(ZZ)).qfminim(4)[0]
    res = pari(G.change_ring(ZZ)).qfminim(668); hits = []
    for col in range(res[2].ncols()):
        c = vector(ZZ, [ZZ(res[2][r, col]) for r in range(4)])
        x = sum(ci*e for ci, e in zip(c, els))
        if x.reduced_norm() == 167: hits += [x, -x]
    R[label] = {'units_in_plane': int(units), 'norm167_elements': len(hits)}
    return sorted(hits, key=str)
hexp = plane([[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,0,1,0,1,0],[0,0,0,1,0,1,0,1]], 'plane_perp_111')
sqp  = plane([[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0]], 'plane_perp_i')
u3 = I + J + Kq
assert all(x*u3 == -u3*x and x**2 == -167 for x in hexp)
# T3
B.<u,v,uv> = QuaternionAlgebra(QQ, -3, -167); O0 = B.maximal_order(); assert B.ramified_primes() == [167]
img = lambda b, pv: (lambda c: c[0] + c[1]*u3 + c[2]*pv + c[3]*u3*pv)(b.coefficient_tuple())
good = [x for x in hexp if all(in_ring(img(b, x)) for b in O0.basis())]
R['O0_basis'] = [str(b) for b in O0.basis()]; R['embeddings_of_O0'] = len(good)
# T4, T5
def ivec_q(y):                                      # rational doubled coordinates
    out = []
    for a in coords(y):
        c0, c1 = (2*a).list(); out += [c0 - c1, 2*c1]
    return vector(QQ, out)
from_ivec_q = lambda vq: quat([(vq[2*m] + vq[2*m+1]*phi)/2 for m in range(4)])
Imat = Bas.change_ring(QQ)
def hnf(A):
    d = lcm([z.denominator() for z in A.list()]); return (d*A).change_ring(ZZ).echelon_form(), d
def lat_eq(A, Bm):
    (a, da), (b, db) = hnf(A), hnf(Bm); return da == db and a == b
def conj_basis(x, A): xi = x**(-1); return matrix(QQ, [ivec_q(x*from_ivec_q(r)*xi) for r in A.rows()])
def meet(A, Bm):
    d = lcm([z.denominator() for z in A.list() + Bm.list()])
    M = (d*A).change_ring(ZZ).row_module().intersection((d*Bm).change_ring(ZZ).row_module())
    return M.basis_matrix().change_ring(QQ)/d
sheets = set(); t5 = []
for x in good:
    Ip = conj_basis(x, Imat); Int = meet(Imat, Ip)
    O0img = matrix(QQ, [ivec_q(img(b, x)*w) for b in O0.basis() for w in (1, phi)])
    sheets.add(tuple(hnf(Ip)[0].list()))
    t5.append({'second_sheet_equals_I': lat_eq(Ip, Imat),
               'intersection_equals_O0_image': lat_eq(Int, O0img),
               'index_in_I': int(abs(Int.det()/Imat.det())),
               'pi_normalises_intersection': lat_eq(conj_basis(x, Int), Int),
               'pi_maps_second_sheet_back_to_I': lat_eq(conj_basis(x, Ip), Imat)})
R['T5_per_embedding'] = t5; R['distinct_second_sheets'] = len(sheets)
x0 = good[0]
# T4 / T6: H4
RR4 = RealField(80); emb_r = [e for e in K.embeddings(RR4) if e(s5) > 0][0]
def mat(f): return matrix(RR4, [[emb_r(a) for a in coords(f(e))] for e in (H(1), I, J, Kq)]).transpose()
mats = {}
for a in U:
    for b in U:
        for bar in (False, True):
            M = mat((lambda e, a=a, b=b: a*e.conjugate()*b) if bar else (lambda e, a=a, b=b: a*e*b))
            mats[tuple(round(float(z), 9) for z in M.list())] = M
tvec = vector(RR4, [0, 1, 1, 1])
inv = [M for M in mats.values() if (M*tvec + tvec).norm() < 1e-12 and (M*M - 1).norm() < 1e-12]
neg = lambda M: sum(1 for e in M.change_ring(RDF).eigenvalues() if abs(e + 1) < 1e-6)
C0 = mat(lambda e: x0*e*x0**(-1))
R['H4_order'] = len(mats)
R['H4_time_reversing_involutions_by_minus1_count'] = {str(k): v for k, v in sorted(Counter(neg(M) for M in inv).items())}
R['conj_by_pi_in_H4'] = any((C0 - M).norm() < 1e-12 for M in mats.values()); R['conj_by_pi_minus1_count'] = neg(C0)
R['pi_prime_example'] = str(x0)
# non-membership witness for the Lean file: a basis vector b with pi' b pi'^-1 outside (1/2)Z[phi]^4
D = lambda y: [half_int(a) for a in coords(y)]                    # doubled coordinates (p, q) per component
wit = None
for r in Bas.rows():
    y = x0*from_ivec(r)*x0**(-1)
    if any(half_int(a) is None for a in coords(y)): wit = r; break
assert wit is not None
json.dump(R, default=lambda o: int(o) if o in ZZ else str(o), fp=open('sheet_swap_icosian.json', 'w'), indent=1, sort_keys=True); print(json.dumps(R, indent=1, sort_keys=True, default=lambda o: int(o) if o in ZZ else str(o)))
# ---------------- Lean data ----------------
def zp(p, q): return f"⟨{p}, {q}⟩"
def lq(v): return "⟨" + ", ".join(zp(v[2*m], v[2*m+1]) for m in range(4)) + "⟩"
def lints(v): return "[" + ", ".join(str(z) for z in v) + "]"
piwit_l = lints(coeffs(x0))
o0rel = []
for b in O0.basis():
    c = b.coefficient_tuple(); m = lcm([QQ(z).denominator() for z in c]); o0rel.append([ZZ(m*z) for z in c] + [m])
o0rel_l = ",\n  ".join(lints(r) for r in o0rel)
units_l = ",\n  ".join(lq(ivec(x)) for x in U)
bas_l = ",\n  ".join(lq(r) for r in Bas.rows())
uw_l = ",\n  ".join(lints(coeffs(x)) for x in U)
bw_l = ",\n  ".join(lints(row) for row in Tbas.rows())
o0 = [img(b, x0) for b in O0.basis()]
o0_l = ",\n  ".join(lq(ivec(y)) for y in o0); o0w_l = ",\n  ".join(lints(coeffs(y)) for y in o0)
lean = open('SheetSwapIcosian.lean.in').read()
for k, val in {'UNITS': units_l, 'BASIS': bas_l, 'UNIT_WITNESS': uw_l, 'BASIS_WITNESS': bw_l,
               'PI': lq(ivec(x0)), 'PIWIT': piwit_l, 'O0REL': o0rel_l, 'O0IMG': o0_l, 'O0WIT': o0w_l, 'WIT': lq(wit)}.items():
    lean = lean.replace('@' + k + '@', val)
open('SheetSwapIcosian.lean', 'w').write(lean); print("wrote SheetSwapIcosian.lean")
