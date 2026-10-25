# 99_weil_representation_and_the_corner_forms.sage  (2026-09-04)
# (1) Weil representation of Mp_2(Z) on C[Z/12] for the quadratic module (Z/12, q(x) = x^2/24)
#     (= disc form of the rank-1 lattice <12>; = the index-6 Jacobi theta module Z/2N, x^2/4N, N = 6):
#     rho(S) = c * (zeta12^{-mk}), rho(T) = diag e(q(m)).  Compare the DFT rows of A with rows of rho(S).
# (2) Discriminant forms of A_3 (= D_3, FCC), A_2, A_2(-1) from their Gram matrices, vs the subgroup forms
#     of (Z/12, x^2/24) on <3> = Z/4 and <4> = Z/3; orthogonality of the two subgroups.
# (3) Data: q(m) on the corner characters; isotropic elements; signature mod 8.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
K.<z> = CyclotomicField(24)      # need e(1/24)
z12 = z^2
def e(r): return z^(ZZ(24*QQ(r)) % 24) if (24*QQ(r)) in ZZ else None
# ---- (1) the Weil S-matrix on Z/12 and the DFT rows of A
N = 12
Sw = matrix(K, N, N, lambda m,k: z12^(-(m*k)))         # up to the scalar e(-sig/8)/sqrt(12)
q = lambda m: QQ(m*m)/24
Tw = diagonal_matrix(K, [e(q(m)) for m in range(N)])
A = matrix(ZZ, [[1,1,1,1,1,1,1,1],[-1,1,-1,1,-1,1,-1,1],[1,2,3,4,5,6,7,8],[1,-2,3,-4,5,-6,7,-8],
                [0,-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,-1,0],[1,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,1]])
def Srow(m): return vector(K, [Sw[m, (-k) % N] for k in range(1,9)])   # = zeta12^{mk} on slots 1..8
w = z12^4; i_ = z12^3
ids = {
 "A row1 = S-row m=0":  vector(K,A[0]) == Srow(0),
 "A row2 = S-row m=6":  vector(K,A[1]) == Srow(6),
 "A row5 = Re S-row m=3": vector(K,A[4]) == (Srow(3)+Srow(9))/2,
 "A row6 = Im S-row m=3": vector(K,A[5]) == (Srow(3)-Srow(9))/(2*i_),
 "A row7 = (S0 + w^-1 S4 + w^-2 S8)/3": vector(K,A[6]) == (Srow(0)+w^(-1)*Srow(4)+w^(-2)*Srow(8))/3,
 "A row8 = (S0 + w^-2 S4 + w^-4 S8)/3": vector(K,A[7]) == (Srow(0)+w^(-2)*Srow(4)+w^(-4)*Srow(8))/3,
}
for k_,v in ids.items(): print("  ", k_, ":", v)
rec["A_rows_are_WeilS_rows"] = {k_: bool(v) for k_,v in ids.items()}
# Weil relations sanity (up to the scalar): (S T)^3 ~ S^2 ~ central; check S^2 = N * (permutation m -> -m)
P = matrix(K, N, N, lambda m,k: 1 if (m + k) % N == 0 else 0)
print("  S^2 = 12 * (m -> -m):", Sw^2 == N*P, "   S^4 = 144 I:", Sw^4 == N^2*identity_matrix(K,N))
rec["S2_is_12_times_negation"] = bool(Sw^2 == N*P)
# Gauss sum -> the scalar e(-sig/8)/sqrt(N): sum_m e(q(m)) = sqrt(N) e(sig/8)
G = sum(e(q(m)) for m in range(N)); Gc = CC(G)
print("  Gauss sum sum e(m^2/24) =", Gc, "  |G|^2 =", (G*G.conjugate()), "  arg/2pi =", (Gc.arg()/(2*pi)).n(30))
rec["gauss_sum"] = {"abs2": str(G*G.conjugate()), "arg_over_2pi": str((Gc.arg()/(2*pi)).n(30))}

# ---- (2) discriminant forms
def disc_form(Gm, label):
    Gm = matrix(ZZ, Gm); n = Gm.nrows(); Ginv = Gm.inverse()
    D, U, V = Gm.smith_form()          # D = U G V
    inv = [D[j,j] for j in range(n) if D[j,j] != 1]
    # generators of L'/L: columns of Ginv * (basis) -- take the dual basis vectors and reduce
    dual = [Ginv.row(j) for j in range(n)]
    # enumerate the finite group L'/L by all combinations mod 1 (small groups only)
    from itertools import product
    elems = set()
    for coeffs in product(range(max(inv) if inv else 1), repeat=n):
        v = sum(c*d for c,d in zip(coeffs, dual))
        elems.add(tuple(QQ(x) - floor(QQ(x)) for x in v))
    qs = {}
    for v in elems:
        vv = vector(QQ, v); qq = (vv*Gm*vv)/2; qs[v] = qq - floor(qq)
    vals = sorted(qs.values())
    print("  %s : |L'/L| = %d, invariants %s, q-values (mod 1) %s" % (label, len(elems), inv, vals))
    return {"order": len(elems), "invariants": [int(x) for x in inv], "qvals": [str(x) for x in vals]}
A3 = [[2,-1,0],[-1,2,-1],[0,-1,2]]
A2 = [[2,-1],[-1,2]]
A2m = [[-2,1],[1,-2]]
L12 = [[12]]
rec["disc"] = {"A3": disc_form(A3,"A_3 = D_3 (FCC)"), "A2": disc_form(A2,"A_2"), "A2(-1)": disc_form(A2m,"A_2(-1)"),
               "<12>": disc_form(L12,"<12> rank 1"), "A3+A2(-1)": disc_form(block_diagonal_matrix(matrix(A3),matrix(A2m)), "A_3 + A_2(-1)")}
sub4 = sorted(set((q(m) - floor(q(m))) for m in (0,3,6,9)))
sub3 = sorted(set((q(m) - floor(q(m))) for m in (0,4,8)))
print("  (Z/12, x^2/24) on <3> = Z/4 : q-values", sub4, "   on <4> = Z/3 : q-values", sub3)
b = lambda x,y: QQ(x*y)/12
print("  b(3,4) = 3*4/12 =", b(3,4), " (integer => the two subgroups are orthogonal):", b(3,4) in ZZ)
rec["sub_forms"] = {"Z4_on_<3>": [str(x) for x in sub4], "Z3_on_<4>": [str(x) for x in sub3], "orthogonal": bool(b(3,4) in ZZ)}
print("  q on the corner characters m = 0,3,4,6,8,9 :", [(m, q(m) - floor(q(m))) for m in (0,3,4,6,8,9)])
print("  isotropic elements of (Z/12, x^2/24):", [m for m in range(12) if q(m) in ZZ])
rec["q_on_corner_chars"] = {int(m): str(q(m)-floor(q(m))) for m in (0,3,4,6,8,9)}
rec["isotropic"] = [m for m in range(12) if q(m) in ZZ]
# signature mod 8 of <12>: 1 ; of A3 + A2(-1): 3 - 2 = 1
print("  signature: <12> -> 1 ; A_3 + A_2(-1) -> 3 - 2 = 1 ; both = 1 mod 8")
print("  index-N Jacobi module Z/2N with q = x^2/4N : 2N = 12 => N = 6 ; x^2/24 matches:", QQ(1)/(4*6) == QQ(1)/24)
rec["jacobi_index"] = 6
with open(os.path.join(OUT,"99_weil_representation_and_the_corner_forms.json"),"w") as fh: json.dump(rec, fh, indent=1, default=str)

# ---- (4) the DFT fixes only the bilinear form b(x,y) = xy/12; the two quadratic refinements
qp = lambda m: QQ(m*(m+12))/24        # the other refinement with the same b
print("  refinement q'(x) = x(x+12)/24 well defined mod 1:", all(((qp(m+12)-qp(m)) in ZZ) for m in range(12)),
      " ; same bilinear form as q:", all(((qp(m+k)-qp(m)-qp(k)) - (q(m+k)-q(m)-q(k))) in ZZ for m in range(12) for k in range(12)))
sub4p = sorted(set((qp(m) - floor(qp(m))) for m in (0,3,6,9))); sub3p = sorted(set((qp(m) - floor(qp(m))) for m in (0,4,8)))
print("  q' on <3> = Z/4 :", sub4p, "  (disc <-4> has q = -x^2/8: [0, 7/8, 1/2]) ; q' on <4> = Z/3 :", sub3p, " (= A_2(-1) again)")
rec["disc"]["<-4>"] = disc_form([[-4]], "<-4> rank 1")
rec["disc"]["<-4>+A2(-1)"] = disc_form(block_diagonal_matrix(matrix([[-4]]),matrix(A2m)), "<-4> + A_2(-1)")
Gp = sum(e(qp(m)) for m in range(N)); print("  Gauss sum for q': arg/2pi =", (CC(Gp).arg()/(2*pi)).n(30), " => signature 5 mod 8 (vs 1 for q)")
rec["refinements"] = {"q=x^2/24": "disc<12> = disc(A3 + A2(-1)), sig 1", "q'=x(x+12)/24": "disc(<-4> + A2(-1)), sig 5", "same_S_matrix": True}
with open(os.path.join(OUT,"99_weil_representation_and_the_corner_forms.json"),"w") as fh: json.dump(rec, fh, indent=1, default=str)
