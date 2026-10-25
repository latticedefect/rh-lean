# =============================================================================
# Chapter 4 §4.6.5 — The mode gas is a blackbody: the Brandt partition function
# Z_p(q) = Σ_i 1/(1 - q λ_i) has EXACTLY Bose-Einstein mode occupations.
# =============================================================================
#
# WHY THIS RECEIPT EXISTS (the narrative role)
# --------------------------------------------
# Energy is a Kerr-primon flip (Chapter 4); the causal refinement of
# fresh_start/29 is: flip (energy) -> the STATISTICS of the flips (thermal /
# Boltzmann) -> the shear it induces (EM); a trapped flip -> resonance (matter).
# A flipping black hole is therefore intrinsically thermal — its horizon
# flip-microstates are the Bekenstein-Hawking entropy (Chapter 12 §12.4.1).
#
# fresh_start/35 §J (script 118) makes the thermal rung EXACT: the SAME partition
# function that gives α, the g-2, and the masses,
#     Z_p(q) = Σ_i 1/(1 - q λ_i)          (λ_i = eigenvalues of B_2(167)),
# is a bosonic oscillator gas (the Hartnoll-Yang primon gas: a Fock space of
# H(167)=15 bosonic modes). Its mode occupation
#     n_i = q λ_i / (1 - q λ_i)
# equals the Planck / Bose-Einstein law 1/(e^{ε_i} - 1) IDENTICALLY, with mode
# energy ε_i = -ln(q λ_i): indeed e^{ε_i} = 1/(q λ_i), so
#     1/(e^{ε_i}-1) = 1/(1/(qλ_i) - 1) = qλ_i/(1 - qλ_i) = n_i.   (exact)
# The photon = the Eisenstein λ=3 mode = the SOFTEST (lowest-ε) mode; Z_p
# diverges as q -> 1/3 — Bose-Einstein CONDENSATION onto the photon mode. At the
# physical off-resonance coupling q = α ≈ 1/137, Z_p ≈ H(167) = 15.
#
# This is the framework's "blackbody IR": the IR thermal spectrum of the flip
# statistics is an exact Planck blackbody. The flip RATE sets the temperature
# (Wien); the chiral [111] lattice converts mechanical flip -> photon
# (piezoelectric, α the coupling); the never-stopping jitterbug is a time
# quasicrystal whose emission IS this blackbody (fresh_start/35 §J.2-J.4).
#
# TIER: the Bose-Einstein occupation is computation-grade (an exact identity,
# here confirmed numerically on the REAL B_2(167) spectrum to ~1e-13); Wien /
# piezoelectric / time-crystal are identification-grade readings on top of it.
# =============================================================================

B = BrandtModule(167).hecke_matrix(2)
ev = sorted(B.change_ring(RDF).eigenvalues())     # real eigenvalues of the 15x15
print("B_2(167) eigenvalues (15):")
print("   ", [round(x, 4) for x in ev])
photon = max(ev)
print("photon = largest eigenvalue = %.6f  (Eisenstein λ=3, the softest mode)" % photon)
assert abs(photon - 3.0) < 1e-9

# --- the Bose-Einstein identity on every POSITIVE mode, at off-resonance q ----
q = 0.1                                            # off-resonance (q < 1/3)
print("\nat flip-coupling q = %.3f  (off-resonance):" % q)
print("   %8s %12s %14s %14s %10s" % ("λ", "ε=-ln(qλ)", "n=qλ/(1-qλ)", "1/(e^ε-1)", "|diff|"))
worst = 0.0
for lam in sorted([x for x in ev if x > 1e-9], reverse=True):
    ql = q * lam
    n_occ = ql / (1 - ql)
    eps = -log(ql)
    planck = 1.0 / (exp(eps) - 1.0)
    d = abs(n_occ - planck)
    worst = max(worst, d)
    print("   %8.4f %12.5f %14.8f %14.8f %10.1e" % (lam, eps, n_occ, planck, d))
print("max |occupation - Planck| over positive modes = %.2e  -> occupation IS Bose-Einstein"
      % worst)
assert worst < 1e-10, "mode occupation must equal the Planck/Bose-Einstein law exactly"

# softest mode = photon: lowest ε among positive modes ------------------------
eps_photon = -log(q * photon)
eps_others = [-log(q * x) for x in ev if x > 1e-9 and abs(x - photon) > 1e-9]
print("\nphoton ε = %.5f is the minimum positive-mode ε? %s"
      % (eps_photon, eps_photon < min(eps_others)))
assert eps_photon < min(eps_others)

# --- Z_p: ~15 modes off-resonance; condensation onto the photon as q -> 1/3 ---
def Zp(qq):
    return sum(1.0 / (1 - qq * lam) for lam in ev)
print("\nZ_p(q) = Σ 1/(1 - q λ_i):")
for qq in [0.001, 1/137, 0.1, 0.30, 0.32, 0.3330]:
    print("   q = %.5f -> Z_p = %12.3f" % (float(qq), Zp(float(qq))))
print("  -> Z_p ≈ H(167) = 15 at small/physical q; diverges as q -> 1/3 (BEC onto the photon).")
assert abs(Zp(1/137) - 15) < 0.5         # near the mode count at the physical coupling
assert Zp(0.3330) > 1000                  # photon term 1/(1-3q) blows up near 1/3

print("\n-> The same Z_p that gives α IS a Planck blackbody: flip statistics -> exact")
print("   Bose-Einstein occupation, photon = Eisenstein condensate. The thermal/IR rung.")
