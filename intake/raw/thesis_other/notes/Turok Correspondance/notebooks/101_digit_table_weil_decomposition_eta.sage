# 101_digit_table_weil_decomposition_eta.sage  (2026-09-04)
# (a) The 8 digit slots k = 1..8 as cells (k mod 4, k mod 3) of a 4x3 table on Z/4 x Z/3 (CRT); the four holes;
#     row sums R_a and column sums C_b; the time-corner rhs = Z/4-DFT of R, the space-corner rhs = C.
# (b) The Weil representation on C[Z/12] splits under the two negations N4, N3 into ee(6) + eo(3) + oe(2) + oo(1);
#     oo is spanned by v_eta = e1 - e5 - e7 + e11 (the Kronecker symbol (12/n)); Euler: theta_{6,1} - theta_{6,5} = eta.
#     rho(S), rho(T) commute with N4, N3.  Projections of the digit vector c onto the four pieces.
# (c) The full DFT c^(m), m in Z/12, in Z[zeta12]: axis values (constraints) vs off-axis values (free).
# (d) Theta_c(tau) = sum_k c_k theta_{6,k}(tau) as a series in x = q^{1/24}; its eta-component (63/2) eta; the
#     remainder; Theta_c / eta.  <c, v_eta> = c1 - c5 - c7 for all sixteen particles.
# (e) Brandt theta scan: B_n[0,0], B_n[11,11], B_n[0,11] at level 167 for n <= 60 against the rhs integers.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
c = [1,-2,16,-8,-97,113,35,-26]
rhs = [32,122,243,-625,-145,-147,28,-125]
# ---------- (a) the 4x3 table
cell = {k: (k % 4, k % 3) for k in range(12)}
tab = {cell[k]: (c[k-1] if 1 <= k <= 8 else None) for k in range(12)}
holes = sorted(ab for ab, v in tab.items() if v is None)
print("=== (a) the digit table on Z/4 x Z/3 (rows a = k mod 4, cols b = k mod 3); '.' = hole ===")
for a in range(4):
    print("  a=%d :" % a, ["%5s" % (tab[(a,b)] if tab[(a,b)] is not None else ".") for b in range(3)])
print("  holes (a,b):", holes, " = slots", sorted(k for k in range(12) if not (1 <= k <= 8)))
R = [sum(tab[(a,b)] or 0 for b in range(3)) for a in range(4)]
C = [sum(tab[(a,b)] or 0 for a in range(4)) for b in range(3)]
print("  row sums R_a (a = 0..3) :", R, "   column sums C_b (b = 0..2):", C, "   sum R = sum C =", sum(R), sum(C))
K.<z> = CyclotomicField(12); i_ = z^3; w = z^4
gR = lambda a_: sum(R[a]*i_^(a*a_) for a in range(4))       # Z/4-DFT of R at frequency a_
print("  Z/4-DFT of R: g(1) =", gR(0), " g(-1) =", gR(2), " g(i) =", gR(1), " g(-i) =", gR(3))
print("  matches rhs [32, 122, -145 - 147 i]:", [gR(0) == 32, gR(2) == 122, gR(1) == -145 - 147*i_])
print("  columns = mod-3 rows: C_1 = 28 :", C[1] == 28, " C_2 = -125 :", C[2] == -125, " C_0 = 129 :", C[0] == 129)
rec["table"] = {"rows": {str(a): [tab[(a,b)] for b in range(3)] for a in range(4)}, "holes": holes, "R": R, "C": C,
                "dft_matches": [bool(gR(0) == 32), bool(gR(2) == 122), bool(gR(1) == -145 - 147*i_)], "C_matches": [bool(C[1]==28), bool(C[2]==-125)]}
# ---------- (b) the Weil representation and the four pieces
N = 12
Sw = matrix(K, N, N, lambda m,k: z^(-(m*k)))
K24.<y> = CyclotomicField(24)
Tw = diagonal_matrix(K24, [y^((m*m) % 24) for m in range(N)])       # e(m^2/24)
N4 = matrix(ZZ, N, N, lambda m,k: 1 if (k % 4 == (-m) % 4 and k % 3 == m % 3) else 0)   # (a,b) -> (-a,b)
N3 = matrix(ZZ, N, N, lambda m,k: 1 if (k % 4 == m % 4 and k % 3 == (-m) % 3) else 0)   # (a,b) -> (a,-b)
print("\n=== (b) Weil representation: negations commute with rho(S), rho(T) ===")
print("  N4 N3 = N3 N4:", N4*N3 == N3*N4, "  [S,N4]=0:", Sw*N4 == N4*Sw, " [S,N3]=0:", Sw*N3 == N3*Sw,
      " [T,N4]=0:", Tw*N4.change_ring(K24) == N4.change_ring(K24)*Tw, " [T,N3]=0:", Tw*N3.change_ring(K24) == N3.change_ring(K24)*Tw)
I12 = identity_matrix(QQ, N)
Pee = (I12 + N4)*(I12 + N3)/4; Peo = (I12 + N4)*(I12 - N3)/4; Poe = (I12 - N4)*(I12 + N3)/4; Poo = (I12 - N4)*(I12 - N3)/4
dims = [P.rank() for P in (Pee, Peo, Poe, Poo)]
print("  dims ee, eo, oe, oo =", dims, "  sum =", sum(dims))
veta = vector(QQ, [1 if m in (1,11) else (-1 if m in (5,7) else 0) for m in range(N)])
print("  v_eta = (12/n) on n mod 12 :", list(veta), "   Poo v_eta = v_eta:", Poo*veta == veta, "  oo = <v_eta>:", Poo.rank() == 1)
Sv = Sw*veta.change_ring(K); Tv = Tw*veta.change_ring(K24)
lamS = Sv[1]/veta[1]; lamT = Tv[1]/veta[1]
print("  rho(S) v_eta = lambda v_eta:", Sv == lamS*veta.change_ring(K), " lambda_S =", lamS, " (|lambda|^2 =", lamS*lamS.conjugate(), ")")
print("  rho(T) v_eta = mu v_eta   :", Tv == lamT*veta.change_ring(K24), " mu_T =", lamT, " = e(1/24):", lamT == y)
cv = vector(QQ, [c[m-1] if 1 <= m <= 8 else 0 for m in range(N)])
parts = {"ee": Pee*cv, "eo": Peo*cv, "oe": Poe*cv, "oo": Poo*cv}
print("  digit vector on Z/12 :", list(cv))
for k_, v in parts.items(): print("   c_%s = %s   |.|^2 = %s" % (k_, list(v), v*v))
print("  <c, v_eta> = c1 - c5 - c7 =", cv*veta, "   c_oo = (<c,v_eta>/4) v_eta:", parts["oo"] == (cv*veta/4)*veta)
print("  |c|^2 =", cv*cv, " = sum of piece norms:", sum(v*v for v in parts.values()) == cv*cv)
rec["weil"] = {"dims": dims, "S_eigen_on_eta": str(lamS), "T_eigen_on_eta": str(lamT), "c_pieces": {k_: [str(x) for x in v] for k_, v in parts.items()},
               "piece_norms": {k_: str(v*v) for k_, v in parts.items()}, "c_dot_veta": int(cv*veta)}
# ---------- (c) full DFT: axes vs off-axis
print("\n=== (c) c^(m) = sum_k c_k zeta12^{mk} for all m; axes {0,3,6,9} u {0,4,8} are the constraints ===")
ax = {0,3,6,9,4,8}
dft = {}
for m in range(N):
    v = sum(c[k-1]*z^(m*k) for k in range(1,9)); dft[m] = v
    nm = v*v.conjugate()
    print("  m=%2d %s : %-40s  |.|^2 = %s" % (m, "axis " if m in ax else "free ", v, nm))
rec["dft"] = {int(m): str(v) for m, v in dft.items()}
# ---------- (d) theta series
print("\n=== (d) Theta_c(tau) = sum_k c_k theta_{6,k}(tau), x = q^{1/24} ===")
PS.<x> = PowerSeriesRing(ZZ, default_prec=700)
M = 700
def th(m):   # theta_{6,m}(tau, 0) = sum_{r = m mod 12} x^{r^2}
    s = PS(0)
    for r in range(-30, 31):
        if r % 12 == m % 12 and r*r < M: s += x^(r*r)
    return s + O(x^M)
eta = x * prod((1 - x^(24*n)) for n in range(1, 30)) + O(x^M)
euler = (th(1) - th(5)) - eta
print("  Euler: theta_{6,1} - theta_{6,5} = eta  (to x^%d):" % M, euler.is_zero() or euler.valuation() >= M)
Theta_c = sum(c[k-1]*th(k) for k in range(1,9))
eta_part = (cv*veta/4) * (th(1) - th(5) - th(7) + th(11))
rest = Theta_c - eta_part
print("  eta-component of Theta_c = (<c,v_eta>/4) * 2 eta = (%s) eta" % (cv*veta/2))
print("  Theta_c            :", Theta_c.add_bigoh(200))
print("  Theta_c - (63/2)eta:", (rest).add_bigoh(200))
ratio = Theta_c / eta
print("  Theta_c / eta      :", ratio.add_bigoh(120))
rec["theta"] = {"Theta_c_first": str(Theta_c.add_bigoh(200)), "ratio_first": str(ratio.add_bigoh(120)), "euler_ok": bool(euler.is_zero() or euler.valuation() >= M)}
# <c, v_eta> for all sixteen particles (digit vectors of notebook 31)
P16 = {"alpha":c, "pi":[32,-51,-116,20,13,-69,82,85], "p":[37,-86,-37,37,119,55,-120,35], "n":[-76,19,-55,64,-15,68,115,56],
 "Lambda":[81,-19,-80,89,25,-48,0,-80], "K":[24,103,-1,64,21,65,-87,59], "J/psi":[116,-70,-81,-50,-97,36,93,-9],
 "Xi0":[28,9,94,79,-71,94,91,-63], "Omega":[-23,-67,-13,-25,-100,-84,-3,-31], "Sigma+":[-112,38,-80,37,103,-48,136,3],
 "u":[94,-101,13,-12,99,105,-73,39], "d":[33,75,7,106,14,62,-72,41], "s":[57,60,-8,56,-35,-33,-65,-106],
 "b":[11,-91,-25,85,42,-109,-28,-32], "Z":[45,-44,-27,55,111,101,-51,-47], "H":[6,-1,-5,-2,-1,4,-3,3]}
etac = {nm: cc[0] - cc[4] - cc[6] for nm, cc in P16.items()}
print("  <c, v_eta> = c1 - c5 - c7 per particle:", etac)
rec["eta_component_all"] = etac
# ---------- (e) Brandt theta scan at the corner cells
print("\n=== (e) Brandt matrices at 167: B_n[0,0] (time cell), B_n[11,11] (space cell), B_n[0,11], n <= 60 ===")
Bm = BrandtModule(167)
targets = {32,122,145,147,28,125,243,625,34,96,111,51,129,63}
hits = []
line = []
for n in range(1, 61):
    Bn = Bm.hecke_matrix(n)
    a, b_, ab = int(Bn[0,0]), int(Bn[11,11]), int(Bn[0,11])
    line.append((n, a, b_, ab))
    for lab, v in (("B_n[0,0]", a), ("B_n[11,11]", b_), ("B_n[0,11]", ab)):
        if abs(v) in targets: hits.append((n, lab, v))
print("  n : B[0,0], B[11,11], B[0,11] ->", [(n,a,b_,ab) for n,a,b_,ab in line if n <= 24])
print("  entries equal to a rhs/margin integer:", hits if hits else "none")
rec["brandt_scan"] = {"first24": line[:24], "hits": hits}
with open(os.path.join(OUT,"101_digit_table_weil_decomposition_eta.json"),"w") as fh: json.dump(rec, fh, indent=1, default=str)

# ---------- (f) the blind spot of the six character rows, and how the derivative rows close it
print("\n=== (f) the six character rows vs the eta direction ===")
A = matrix(ZZ, [[1,1,1,1,1,1,1,1],[-1,1,-1,1,-1,1,-1,1],[1,2,3,4,5,6,7,8],[1,-2,3,-4,5,-6,7,-8],
                [0,-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,-1,0],[1,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,1]])
Achar = A.matrix_from_rows([0,1,4,5,6,7])          # the six character rows
ker = Achar.right_kernel()
print("  rank of the six character rows:", Achar.rank(), "  kernel dim:", ker.dimension())
print("  kernel basis (on slots 1..8):", ker.basis())
veta8 = vector(ZZ, [1,0,0,0,-1,0,-1,0])
print("  e1 - e5 - e7 (v_eta on the slots) in the kernel:", veta8 in ker)
# the second kernel direction, orthogonal to v_eta8 inside the kernel
B2 = [v for v in ker.basis()]
Kq = ker.change_ring(QQ); other = None
for v in Kq.basis():
    u = v - (v*veta8/(veta8*veta8))*veta8
    if u != 0: other = u; break
print("  a kernel vector orthogonal to v_eta:", other, "  ->", other*veta8 == 0)
# how the derivative rows see the kernel
for lab, r in (("g'(1)", A[2]), ("g'(-1)", A[3])):
    print("  <%s, v_eta> = %s ; <%s, other> = %s" % (lab, r*veta8, lab, r*other))
# express <c, v_eta> = u . rhs  with u = A^{-T} v_eta
u = A.transpose().solve_right(veta8)
print("  u = A^{-T} v_eta =", u, "   u . rhs =", u*vector(ZZ, rhs), " (= 63)")
print("  in words: c1 - c5 - c7 = " + " + ".join("(%s)*%s" % (u[j], lab) for j, lab in enumerate(["g(1)","g(-1)","g'(1)","g'(-1)","Re g(i)","Im g(i)","mod3_1","mod3_2"]) if u[j] != 0))
# which Weil piece does the second kernel direction live in (on Z/12, extended by zero)?
o12 = vector(QQ, [other[m-1] if 1 <= m <= 8 else 0 for m in range(12)])
print("  second kernel direction on Z/12:", list(o12), "  pieces |.|^2: ee %s eo %s oe %s oo %s" % ((Pee*o12)*(Pee*o12), (Peo*o12)*(Peo*o12), (Poe*o12)*(Poe*o12), (Poo*o12)*(Poo*o12)))
rec["blind_spot"] = {"char_rank": int(Achar.rank()), "kernel_dim": int(ker.dimension()), "kernel_basis": [[int(x) for x in v] for v in ker.basis()],
                     "veta_in_kernel": bool(veta8 in ker), "u": [str(x) for x in u], "other": [str(x) for x in other]}
with open(os.path.join(OUT,"101_digit_table_weil_decomposition_eta.json"),"w") as fh: json.dump(rec, fh, indent=1, default=str)
