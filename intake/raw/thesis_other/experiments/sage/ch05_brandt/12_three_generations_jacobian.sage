# =============================================================================
# Chapter 7 §7.3.3 — why EXACTLY three generations: the three resonance types are
# the three "skip-one-Jacobian-piece" rules, and the fourth is arithmetically empty.
# =============================================================================
#
# The Milestone-1 vacuum-resonance derivation (old §1.8) builds the lepton tower
# {197,263,349} above the vacuum 167 by matching each charged-lepton level to one
# of three vacuum invariants. Those three invariants are exactly "H(167) minus one
# Jacobian piece" of the three-piece decomposition J_0(167) ~ Eisenstein(1) ⊕
# orbit-a(2) ⊕ orbit-b(12), H = 1+2+12 = 15:
#   R_2 target = N_+ = H - dim(orbit-a)    = 15 - 2  = 13   (skip orbit-a)
#   R_3 target = g   = H - dim(Eisenstein) = 15 - 1  = 14   (skip Eisenstein)
#   R_4 target =       H - dim(orbit-b)     = 15 - 12 = 3 = n_c   (skip orbit-b)
# (R_1, the electron's rational-newform self-resonance, operates on the harmonic
# level's own Jacobian, not on a vacuum subtraction — a structurally distinct 4th
# type that is NOT a skip-one-piece rule.)
#
# THREE GENERATIONS because three of the four rules are realized at E_8 Coxeter-slot
# primes and the fourth (R_4, skip orbit-b, target h = n_c = 3) is arithmetically
# EMPTY: no prime with H(p) in {17,19,23,29} = {m_5,m_6,m_7,m_8} has
# h(Q(sqrt-p)) = 3. The tower terminates not by fiat but because the fourth
# Jacobian-piece resonance has no solution. Combined with R_1 (electron), that is
# exactly three charged-lepton generations.
#
# TIER: computation-grade (exact class numbers + Eichler-Deuring H(p)); the
# resonance/Jacobian-piece reading is identification-grade.
# =============================================================================

def Hp(p):  # Eichler-Deuring supersingular count = class number of B(p,∞)
    return (p - 1)//12 + (2 if p % 12 == 11 else (1 if p % 12 in (5, 7) else 0))

H = 15  # H(167) = 1 + 2 + 12
print("J_0(167) ~ Eisenstein(1) ⊕ orbit-a(2) ⊕ orbit-b(12), H(167) = %d" % (1+2+12))
print("\nThe four 'skip one Jacobian piece' resonance targets H - dim(piece):")
print("  R_2  (skip orbit-a)   : H - 2  = %2d = N_+      (muon target)" % (H-2))
print("  R_3  (skip Eisenstein) : H - 1  = %2d = g(X_0)   (tau target)" % (H-1))
print("  R_4  (skip orbit-b)    : H - 12 = %2d = n_c      (candidate)" % (H-12))
assert (H-2, H-1, H-12) == (13, 14, 3)

# Which targets are realized at an E_8 Coxeter-slot prime (H(p) in {17,19,23,29})?
slots = (17, 19, 23, 29)   # = {m_5, m_6, m_7, m_8}, the E_8 Coxeter exponents > H(167)
print("\nRealization at Coxeter-slot primes (H(p) in {17,19,23,29}):")
for target, name in [(13, "R_2=N_+"), (14, "R_3=g"), (3, "R_4=n_c")]:
    hits = [p for p in primes(16, 800) if Hp(p) in slots and QuadraticField(-p).class_number() == target]
    print("  %s (h=%2d): primes = %s" % (name, target, hits if hits else "NONE (arithmetically empty)"))
r4 = [p for p in primes(16, 800) if Hp(p) in slots and QuadraticField(-p).class_number() == 3]
assert r4 == [], "R_4 (skip orbit-b) must be empty at Coxeter slots"
print("\n-> R_2, R_3 realized (muon 263, tau 349); R_4 EMPTY; + R_1 self-resonance (electron 197).")
print("   Exactly THREE generations: three skip-one-piece rules with the fourth vacuous, plus R_1.")
