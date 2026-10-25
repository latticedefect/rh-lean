# 98_digit_rows_are_modular_characters.sage  (2026-09-04)
# The eight rows of the alpha vacuum-digit constraint matrix A (Ch6 s6.4, Lean
# DetAForcedMatrix.lean) written as characters of Z/12 = SL_2(Z)^ab, sorted by
# which corner stabiliser (Stab(i) = <S> = Z/4, Stab(rho) = <ST> = Z/6) they kill.
# Also: the abelianisation of SL_2(Z) via GAP, the images of S, T, ST, (ST)^2, -1,
# the digit-parity and Wick maps on the character index, and determinants of the
# alternative row systems for the record.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
rec = {}

# 1. the Lean matrix, digits, rhs
A = matrix(ZZ, [
 [ 1, 1, 1, 1, 1, 1, 1, 1],
 [-1, 1,-1, 1,-1, 1,-1, 1],
 [ 1, 2, 3, 4, 5, 6, 7, 8],
 [ 1,-2, 3,-4, 5,-6, 7,-8],
 [ 0,-1, 0, 1, 0,-1, 0, 1],
 [ 1, 0,-1, 0, 1, 0,-1, 0],
 [ 1, 0, 0, 1, 0, 0, 1, 0],
 [ 0, 1, 0, 0, 1, 0, 0, 1]])
c   = vector(ZZ, [1,-2,16,-8,-97,113,35,-26])
rhs = vector(ZZ, [32,122,243,-625,-145,-147,28,-125])
print("det A =", A.det(), "   A*c == rhs:", A*c == rhs)
rec["detA"] = int(A.det()); rec["Ac_eq_rhs"] = bool(A*c == rhs)

# 2. Z/12 characters on slots k = 1..8:  chi_m(k) = zeta12^(m k)
K.<z> = CyclotomicField(12)
def chi(m): return vector(K, [z^(m*k) for k in range(1,9)])
w = z^4          # omega = e^{2 pi i/3}
i_ = z^3         # i
print("z^4 = omega:", w^2 + w + 1 == 0, "  z^3 = i:", i_^2 == -1)
row = {r: vector(K, A[r]) for r in range(8)}
checks = {
 "row1 = chi_0"            : row[0] == chi(0),
 "row2 = chi_6"            : row[1] == chi(6),
 "row5 = Re chi_3"         : row[4] == (chi(3) + chi(9))/2,
 "row6 = Im chi_3"         : row[5] == (chi(3) - chi(9))/(2*i_),
 "row7 = (chi_0 + w^-1 chi_4 + w^-2 chi_8)/3": row[6] == (chi(0) + w^(-1)*chi(4) + w^(-2)*chi(8))/3,
 "row8 = (chi_0 + w^-2 chi_4 + w^-4 chi_8)/3": row[7] == (chi(0) + w^(-2)*chi(4) + w^(-4)*chi(8))/3,
}
for k_, v in checks.items(): print("  ", k_, ":", v)
rec["row_identities"] = {k_: bool(v) for k_, v in checks.items()}
# derivative rows: g'(1), g'(-1) = sum k c_k, sum k (-1)^k c_k  -> "m = 0 and m = 6 with multiplicity"
print("row3 = k*chi_0:", row[2] == vector(K, [k*z^(0*k) for k in range(1,9)]),
      " row4 = -k*chi_6:", row[3] == vector(K, [-k*z^(6*k) for k in range(1,9)]))

# 3. SL_2(Z) = <S,T | S^4, S^2 = (ST)^3>  abelianisation via GAP
F = libgap.FreeGroup("S","T"); S_, T_ = F.GeneratorsOfGroup()
G = F / [S_^4, S_^2 * (S_*T_)^-3]
ab = G.AbelianInvariants()
print("AbelianInvariants(SL_2(Z)) =", ab)
rec["abelian_invariants"] = [int(x) for x in ab]
# explicit map to Z/12 (additive): 4s = 0, 2s = 3(s+t)  =>  s = -3t, t of order 12
s_img, t_img = Mod(-3,12), Mod(1,12)
imgs = {"S": s_img, "T": t_img, "ST": s_img+t_img, "(ST)^2": 2*(s_img+t_img), "-1 = S^2": 2*s_img, "(ST)^3": 3*(s_img+t_img)}
print("images in Z/12:", {k_: int(v) for k_, v in imgs.items()})
print("relations hold: 4S=0:", 4*s_img == 0, "  2S = 3(ST):", 2*s_img == 3*(s_img+t_img), "  S^2 = (ST)^3:", imgs["-1 = S^2"] == imgs["(ST)^3"])
rec["images_Z12"] = {k_: int(v) for k_, v in imgs.items()}
subS  = sorted({int(j*s_img) for j in range(4)})
subST = sorted({int(j*(s_img+t_img)) for j in range(6)})
subR  = sorted({int(j*2*(s_img+t_img)) for j in range(3)})
print("<S> ->", subS, " <ST> ->", subST, " <(ST)^2> ->", subR, " <S> cap <ST> ->", sorted(set(subS)&set(subST)))
rec["subgroups"] = {"S": subS, "ST": subST, "rot": subR}

# 4. the corner stabilisers as matrices
Sm = matrix(ZZ, [[0,-1],[1,0]]); Tm = matrix(ZZ, [[1,1],[0,1]]); STm = Sm*Tm
def act(M, tau): return (M[0,0]*tau + M[0,1])/(M[1,0]*tau + M[1,1])
tau_i = K(i_); tau_rho = K(w)
print("S fixes i:", act(Sm, tau_i) == tau_i, " ST fixes rho:", act(STm, tau_rho) == tau_rho,
      " ord S =", Sm.multiplicative_order(), " ord ST =", STm.multiplicative_order(), " (ST)^3 = -I:", STm^3 == -identity_matrix(2))
rec["stabilisers"] = {"S_fixes_i": bool(act(Sm,tau_i)==tau_i), "ST_fixes_rho": bool(act(STm,tau_rho)==tau_rho),
                      "ord_S": int(Sm.multiplicative_order()), "ord_ST": int(STm.multiplicative_order())}

# 5. which characters kill which corner:  chi_m(g) = z^(m * img(g))
def kills(m, gimg): return z^(m*int(gimg)) == 1
tab = []
for m in range(12):
    tab.append((m, kills(m, imgs["S"]), kills(m, imgs["(ST)^2"]), kills(m, imgs["-1 = S^2"]), m in (0,3,6,9), m in (0,4,8)))
print("\n m | trivial on <S>=Stab(i) | trivial on <(ST)^2>=rot(rho) | trivial on -1 | used as time-cell row | used as space-cell row")
for t in tab: print("%2d | %5s | %5s | %5s | %5s | %5s" % t)
rec["character_table"] = [[int(t[0])] + [bool(x) for x in t[1:]] for t in tab]
rec["time_rows_eq_chars_trivial_on_rot"]  = all((m in (0,3,6,9)) == kills(m, imgs["(ST)^2"]) for m in range(12))
rec["space_rows_eq_chars_trivial_on_S"]   = all((m in (0,4,8))   == kills(m, imgs["S"])      for m in range(12))
print("rows {0,3,6,9} == characters trivial on the rho-rotation Z/3:", rec["time_rows_eq_chars_trivial_on_rot"])
print("rows {0,4,8}   == characters trivial on S = Stab(i):", rec["space_rows_eq_chars_trivial_on_S"])

# 6. digit parity and Wick on the character index
par = all(vector(K,[(-1)^k*chi(m)[k-1] for k in range(1,9)]) == chi(m+6) for m in range(12))
wick= all(vector(K,[i_^k*chi(m)[k-1] for k in range(1,9)]) == chi(m+3) for m in range(12))
print("c_k -> (-1)^k c_k  is m -> m+6  (image of -1 = S^2):", par, "   c_k -> i^k c_k is m -> m+3 (image of S^-1 = S^3):", wick)
rec["parity_is_m_plus_6"] = bool(par); rec["wick_is_m_plus_3"] = bool(wick)

# 7. determinants of alternative row systems (record only)
def realrows(ms):
    rows = []
    for m in ms:
        if m in (0,6): rows.append(chi(m))
        else:
            rows.append((chi(m)+chi(12-m))/2); rows.append((chi(m)-chi(12-m))/(2*i_))
    return rows
def det_of(rows):
    M = matrix(K, rows)
    return M.det() if M.nrows()==8 else None
alts = {
 "thesis (corner chars + g' at {1,-1})": A.det(),
 "corner chars {0,6,3,4} + chi_2 (Re,Im)": det_of(realrows([0,6,3,4,2])),
 "corner chars {0,6,3,4} + chi_1 (Re,Im)": det_of(realrows([0,6,3,4,1])),
 "Stab(i) chars {0,6,3} + g'(1),g'(-1) + chi_2": det_of(realrows([0,6,3]) + [row[2],row[3]] + realrows([2])),
 "Stab(rho) chars {0,4} + chi_2 + chi_1 + chi_6": det_of(realrows([0,4,2,1]) + [row[1]]),
}
for k_, v in alts.items():
    vv = (QQ(v) if v in QQ else v) if v is not None else None
    print("  det[%s] = %s" % (k_, vv)); alts[k_] = str(vv)
rec["alt_dets"] = alts

# 8. sector labels of the rows by corner
sectors = {"time-cell rows (chars trivial on rot(rho))": {"g(1)":32, "g(-1)":122, "Re g(i)":-145, "Im g(i)":-147},
           "space-cell rows (chars trivial on S)": {"mod3_1":28, "mod3_2":-125},
           "centre rows (g' at +-1 = Stab(i) cap Stab(rho))": {"g'(1)":243, "g'(-1)":-625}}
print(json.dumps(sectors, indent=1, default=int)); rec["sectors"] = sectors
with open(os.path.join(OUT, "98_digit_rows_are_modular_characters.json"), "w") as fh: json.dump(rec, fh, indent=1, default=int)
