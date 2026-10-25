# =============================================================================
# Chapter 5 §5.5 — the 42-dim Brandt module orientation split (6+7=Z_B+b=N_+)
# and the matter phonon polynomial Q_b(3-W).
# =============================================================================
#
# TWO refinements of the 15-dim picture, both from ch1_part2 §1.6.
#
# (A) ORIENTATION SPLIT. BrandtModule(p, 2) (auxiliary level 2) is larger than
# the 15-dim supersingular-j module: dim = 1 + 2g(X_0(p)) + orient(p). At 167:
# 42 = 1 + 28 + 13 = n_c·dim(G_2) (fresh_start/54). The T_2 spectrum is
#   1 Eisenstein (λ=5)  +  14 cuspidal (a_p+2)  +  14 mirror (a_p-2)  +  orient(±1).
# The orient(±1) multiplicities are framework constants at EVERY level, and the
# matrix is prime-dependent (dims 42/49/66/87):
#   167: (+1,-1) = (6,7)   = (Z_B, b),    sum 13 = N_+        [asymmetric]
#   197: (+1,-1) = (8,8)   = (rank, rank), sum 16 = σ_1²      [symmetric]
#   263: (+1,-1) = (10,11) = (mod_deg, β_0), sum 21 = n_c·b   [asymmetric]
#   349: (+1,-1) = (15,15) = (H(167),H(167)), sum 30 = h(E_8) [symmetric]
# (NB: count ±1 multiplicities via charpoly factorization, NOT .eigenvalues() —
# the latter mis-handles the irrational a_p±2 part and reports 0.)
#
# (B) MATTER PHONON POLYNOMIAL. With Hamiltonian H = 3I - B_2(167), phonon
# frequencies-squared are ω² = 3 - λ. The orbit-b matter dispersion is
# Q_phonon(W) = Q_b(3 - W); by Vieta:
#   trace  Σ ω²_i = 36 - p_1^(b) = 36 - 2 = 34 = σ_3(167)   (total matter phonon energy)
#   det    Π ω²_i = Q_b(3) = 8217 = n_c²·β_0·ord(19 mod 167).
# The photon (Eisenstein λ=3 → ω²=0) is the Goldstone/kernel of H (identification-
# tier; the elastic-moduli/phonon derivation is open, fresh_start T9/Weakness #9).
#
# TIER: computation-grade for the splits and trace/det; identification-grade for
# the photon=Goldstone and interface/frustration readings.
# =============================================================================

R.<T> = ZZ[]

print("[A] Orientation split of BrandtModule(p, 2), via charpoly factorization:")
for p in [167, 197, 263, 349]:
    H = BrandtModule(p, 2).hecke_matrix(2)
    cp = R(H.charpoly())
    g = CuspForms(Gamma0(p), 2).dimension()
    mp = sum(e for f, e in cp.factor() if f == T - 1)
    mm = sum(e for f, e in cp.factor() if f == T + 1)
    me = sum(e for f, e in cp.factor() if f == T - 5)
    print("  p=%3d: dim=%2d = 1 + 2*%d + %d ; Eisenstein λ=5 mult=%d ; orient (+1,-1)=(%d,%d), sum=%d"
          % (p, H.nrows(), g, mp+mm, me, mp, mm, mp+mm))
assert sum(e for f,e in R(BrandtModule(167,2).hecke_matrix(2).charpoly()).factor() if f==T-1) == 6
assert sum(e for f,e in R(BrandtModule(167,2).hecke_matrix(2).charpoly()).factor() if f==T+1) == 7
print("  -> 167: (6,7) = (Z_B, b), sum 13 = N_+  (confirmed; 42 = n_c·dim G_2)")

print("\n[B] Matter phonon polynomial Q_phonon(W) = Q_b(3 - W):")
B = BrandtModule(167).hecke_matrix(2)
charpoly = R(B.charpoly())
Qb = charpoly // ((T - 3) * (T^2 + T - 1))
Qphonon = Qb(3 - T)
trace = -Qphonon.list()[11]              # sum of the 12 roots = -coeff(W^11)
det = Qphonon(0)                         # product of roots = Q_b(3)
print("  Q_phonon(W) leading terms: W^12 + (%d) W^11 + ..." % Qphonon.list()[11])
print("  trace Σω² = %d  (= σ_3(167) = Tr(B^3) = %d)" % (trace, (B^3).trace()))
print("  det   Πω² = Q_b(3) = %d = %s" % (det, factor(det)))
assert trace == 34 == (B^3).trace(), "phonon trace must be σ_3 = 34"
assert det == 8217, "phonon det must be Q_b(3) = 8217"
print("  -> total matter phonon energy = σ_3; photon (ω²=0) = Goldstone/kernel of H=3I-B.")
