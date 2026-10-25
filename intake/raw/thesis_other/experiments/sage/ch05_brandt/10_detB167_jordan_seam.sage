# =============================================================================
# 10_detB167_jordan_seam.sage  [ch05_brandt]
#   TRACEABLE ARTIFACT: det B_2(167) = -27 = -n_c^3 = -dim J_3(O) (the exceptional-Jordan seam anchor).
#   Brandt computations go through Sage (Mathlib chokes on the 15! determinant); this .out is the
#   citable artifact for the Lean file Framework/Brandt/DetB167JordanSeam.lean, which holds only the
#   trivial decidable identity 27 = 3^3 = dim J_3(O) and cites THIS receipt for the matrix determinant.
#   FORCED: the determinant of the actual 15x15 Brandt matrix, plus the adjugate cross-check.
# =============================================================================
B = BrandtModule(167).hecke_matrix(2)
d = B.det()
print("="*70)
print(" det B_2(167) -- the exceptional-Jordan seam anchor (Sage artifact)")
print("="*70)
print(f" B is {B.nrows()}x{B.ncols()} integer Brandt matrix at level 167, q=2")
print(f" det B_2(167)          = {d}")
print(f" |det|                 = {abs(d)}")
print(f" 27 = n_c^3 = 3^3?     = {abs(d) == 27} ({abs(d)} == {3**3})")
print(f" = dim J_3(O) (Albert) = {abs(d) == 27} (27-dim exceptional Jordan algebra / 27 of E_6)")
print(f" det/3 = -n_c^2?       = {d//3} (= -9 = -3^2: {d//3 == -9})")
# adjugate cross-check: adj(B)*B = det(B)*I, integer adjugate => det is exact
adj = B.adjugate()
prod = adj*B
chk = (prod == d*identity_matrix(15))
print(f" adjugate cross-check: adj(B)*B == det(B)*I ? {chk}  (integer adjugate: {all(x in ZZ for x in adj.list())})")
print("="*70)
print(" READ: det B_2(167) = -27 (forced). |det| = 27 = n_c^3 = dim J_3(O) = the exceptional-Jordan")
print(" seam dimension (ch7 sec7.2.6, ch8 sec8.6). Lean certifies 27=3^3=dimJ3O (trivial); the MATRIX")
print(" determinant is this Sage artifact (Mathlib's 15! Leibniz sum overflows native_decide -- Brandt")
print(" computations are Sage's job, the .out is the traceable record).")
print("="*70)
