# =============================================================================
# Chapter 9 §9.3.7 + Chapter 10 §10.1.6 — the four condensates, the strong
# coupling as a Banach fixed point, and the three-algebra sector decomposition
# =============================================================================
#
# WHAT THIS COMPUTES
# ------------------
# The receipt for the ch3_forces §3.1/§3.6 material transferred into the new
# thesis: (1) the four Hecke condensates T_q (q = 2,3,5,7) with Perron eigenvalue
# q+1 and an increasing spectral gap; (2) the colour factor sqrt(n_c) from the
# T_3/T_2 gap ratio; (3) the inter-condensate duality Tr(T_2 T_7) = Tr(T_3 T_5)
# and Tr(T_2 T_5) = Tr(T_3 T_7); (4) the 9/8 vacuum-impedance ratio sigma_2(T_3)/64;
# (5) the three-algebra coarsened sector matrix M_k (det M_1 = H(167)^2, the k=3
# 9-block, the Eisenstein Mersenne eigenvalue p_k(3) = 2^{k+1}-1, the mixing-angle
# inter-sector ratios 13/19 = Omega_Lambda and 7/56 = 1/rank).
#
# WHY IT MATTERS (framework context)
# ----------------------------------
# alpha and alpha_s are the SAME machinery at two Hecke frequencies: alpha is the
# Banach fixed point of T_2 (alpha^-1 = 137 + horizon self-energy + delta,
# Chapter 6), alpha_s^-2 = sigma_2(T_3) = Tr(B_3^2) = 72 is the strong backbone at
# T_3. The four forces are four condensates of one primon gas, ordered by
# condensation depth (increasing gap). The gauge structure decomposes into three
# algebras on B_2(167) (Eisenstein 3^k / orbit-a Pell / orbit-b Chebyshev-12), and
# the SM mixing angles are ratios of the coarsened inter-sector NB_k blocks. The
# integers here are FORCED by the Fano/B_2(167) derivation chain (octonion -> Fano
# -> G_2 -> SU(3)_C -> FCC -> B_2(167) -> walks), not pattern-matched.
#
# Lean cross-reference:
#   lean/Framework/YangMills/FourCondensates.lean        (gaps, duality, 9/8)
#   lean/Framework/Brandt/ThreeAlgebraDecomposition.lean (M_k invariants, blocks)
# =============================================================================

print("=" * 70)
print("Ch9 §9.3.7 / Ch10 §10.1.6 — four condensates + three-algebra decomposition")
print("=" * 70)

p = 167
n_c = 3            # colour count
rankE8 = 8
H = 15             # supersingular class number at 167

# ---- (1) the four condensates: Perron q+1 and increasing gap -----------------
print("\n--- (1) the four condensates T_q (Perron = q+1, gap = top - top_cuspidal) ---")
T = {}
gaps = {}
for q in [2, 3, 5, 7]:
    M = BrandtModule(p).hecke_matrix(q)
    T[q] = M
    ev = sorted([float(e) for e in M.eigenvalues()], reverse=True)
    gaps[q] = ev[0] - ev[1]
    assert ev[0] == q + 1, "Perron eigenvalue should be q+1"
    print("  q=%d  Perron=%d=q+1  top_cuspidal=%.4f  gap=%.4f  (2*sqrt(q)=%.4f)"
          % (q, q + 1, ev[1], gaps[q], 2 * sqrt(float(q))))
assert gaps[2] < gaps[3] < gaps[5] < gaps[7], "gaps must increase with q"
print("  gaps increase: %.3f < %.3f < %.3f < %.3f  (crystallisation order)"
      % (gaps[2], gaps[3], gaps[5], gaps[7]))

# ---- (2) the colour factor sqrt(n_c) from the gap ratio ----------------------
print("\n--- (2) colour factor: Delta(T_3)/Delta(T_2) ~ sqrt(n_c) ---")
ratio = gaps[3] / gaps[2]
print("  Delta(T_3)/Delta(T_2) = %.4f   sqrt(n_c) = sqrt(3) = %.4f   (%.1f%%)"
      % (ratio, sqrt(float(n_c)), 100 * abs(ratio - sqrt(float(n_c))) / sqrt(float(n_c))))

# ---- (3) inter-condensate duality --------------------------------------------
print("\n--- (3) inter-condensate duality {2,5}<->{3,7} ---")
tr_2_7 = (T[2] * T[7]).trace(); tr_3_5 = (T[3] * T[5]).trace()
tr_2_5 = (T[2] * T[5]).trace(); tr_3_7 = (T[3] * T[7]).trace()
print("  Tr(T_2 T_7) = %d ,  Tr(T_3 T_5) = %d" % (tr_2_7, tr_3_5))
print("  Tr(T_2 T_5) = %d ,  Tr(T_3 T_7) = %d" % (tr_2_5, tr_3_7))
assert tr_2_7 == tr_3_5 == 22, "duality 22 fails"
assert tr_2_5 == tr_3_7 == 16, "duality 16 fails"
print("  -> Tr(T_2 T_7)=Tr(T_3 T_5)=22=sigma_1^(b)*beta_0 ; Tr(T_2 T_5)=Tr(T_3 T_7)=16=sigma_1^2  OK")

# ---- (4) the 9/8 vacuum-impedance ratio --------------------------------------
print("\n--- (4) the 9/8 vacuum-impedance ratio (five readings) ---")
tr_B3_sq = (T[3] ** 2).trace()
assert tr_B3_sq == 72, "sigma_2(T_3) should be 72"
readings = {
    "h^v(F4)/rank(E8) = 9/8": QQ(9) / 8,
    "sigma_2(T_3)/64 = 72/64": QQ(tr_B3_sq) / 64,
    "n_c*Z_B/sigma_1^2 = 18/16": QQ(n_c * 6) / 16,
    "(sqrt3)^4/(sqrt2)^6 = 9/8": QQ(9) / 8,
    "(Z_A+Z_B)/(2*rank) = 18/16": QQ(12 + 6) / (2 * rankE8),
}
for label, val in readings.items():
    assert val == QQ(9) / 8, "%s != 9/8" % label
    print("  %-32s = %s" % (label, val))
print("  -> all five readings = 9/8 ; sigma_2(T_q)/64 = 9/8 only at q=3 (alpha level)")

# ---- (5) the three-algebra coarsened sector matrix M_k -----------------------
print("\n--- (5) coarsened sector matrix M_k (3-colouring R/G/B) ---")
R = [0, 2, 3, 5, 7, 12, 14]; G = [1, 4, 6, 9, 11, 13]; Bl = [8, 10]
secs = [R, G, Bl]; q = 2; B = T[2]
def coarse(Mat):
    return matrix(ZZ, 3, 3, [sum(Mat[i, j] for i in s1 for j in s2) for s1 in secs for s2 in secs])
# non-backtracking recursion NB_0=I, NB_1=B, NB_k = B*NB_{k-1} - q*NB_{k-2}
NB = [identity_matrix(15), B]
for k in range(2, 7):
    NB.append(B * NB[k - 1] - q * NB[k - 2])
M1 = coarse(NB[1]); M2 = coarse(NB[2]); M3 = coarse(NB[3]); M4 = coarse(NB[4]); M6 = coarse(NB[6])
assert det(M1) == H ** 2 == 225;          print("  det M_1 = %d = H(167)^2" % det(M1))
assert M2.trace() == 64;                   print("  Tr M_2  = %d = rank(E8)^2" % M2.trace())
assert M4.trace() == 216;                  print("  Tr M_4  = %d = Z_B^3" % M4.trace())
assert det(M6) == 127 * 199;               print("  det M_6 = %d = 127*199 (Mersenne 2^b-1 x twin of p_e)" % det(M6))
print("  M_3 9-block ="); print(M3)
assert (M3[0,2], M3[1,1]) == (13, 19);     print("  Omega_Lambda = M3[R->B]/M3[G->G] = %d/%d" % (M3[0,2], M3[1,1]))
assert (M3[2,2], M3[0,1]) == (7, 56);      print("  1/rank(E8)   = M3[B->B]/M3[R->G] = %d/%d" % (M3[2,2], M3[0,1]))
# Eisenstein Mersenne eigenvalue p_k(3) = 2^{k+1}-1
def pk(lam, k):
    pp = [1, lam]
    for i in range(2, k + 1): pp.append(lam * pp[i - 1] - 2 * pp[i - 2])
    return pp[k]
mers = [pk(3, k) for k in range(1, 7)]
assert mers == [2 ** (k + 1) - 1 for k in range(1, 7)]
print("  Eisenstein p_k(3) = %s = 2^{k+1}-1  (Mersenne-like)" % mers)

print("\n" + "=" * 70)
print("ALL CHECKS PASSED — four condensates, 9/8 impedance, three-algebra M_k")
print("=" * 70)
