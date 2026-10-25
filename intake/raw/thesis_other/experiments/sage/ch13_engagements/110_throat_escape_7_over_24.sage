# =============================================================================
# 110_throat_escape_7_over_24.sage
#   DATA-FIRST (Tom: "model the Kerr and look at the data"). Tom pulled Yan-Guo-Chen 2021
#   (EPJC 81:847, "Observability of zero-angular-momentum sources near Kerr"). Its headline,
#   EXACT and published (their line 203 / eq 4.9): the escape probability of a zero-angular-momentum
#   photon from the EXTREMAL Kerr throat (NHEK) is
#                       P_esc = 7/24 ≈ 29.17%,  INDEPENDENT of the NHEK radius.
#   This is a pure throat invariant from real GR -- and it lands on framework integers. This receipt
#   states the arithmetic FORCED and lays out the honest framework reading (no overclaim).
#
#   FORCED (the equalities are exact rationals; they hold or they don't):
#     (1) 7/24 = b/(2*Z_A) = b*kappa_c  where b=7 (Fano frustration), Z_A=12 (FCC kissing),
#         kappa_c = 1/24 = 1/(2*Z_A) (the Wilson-Dirac chiral point, fresh_start/38 / thesis 10.3).
#     (2) the COMPLEMENT (capture) = 1 - 7/24 = 17/24. 17 = H(197) (electron class number / 8th E8
#         Coxeter exponent m_8). So throat photon: 7/24 escape, 17/24 captured, 7+17=24=2*Z_A.
#     (3) cross-check the framework's OWN throat number: receipt 107's photon imaginary frequency
#         i*(1/2)log q lives at q=2; and 24 = the cavity/chiral modulus (NB_6=144=Z_A^2, kappa_c=1/24).
#         the alpha-leak picture (Ch6): of NB_6=144 closed modes, exactly b=7 are Fano-frustrated.
#
#   HONEST TIER: (1)(2) are exact integer identities (computation/theorem-grade) BETWEEN a published GR
#   result (7/24, Yan-Guo-Chen, real calc) and framework integers (b, Z_A, kappa_c, H(197)). The
#   IDENTIFICATION (throat photon-escape = framework Fano-frustration leak) is [identification] -- a
#   genuine numerical coincidence on load-bearing integers, NOT a derivation that the framework PREDICTS
#   7/24. Flagging it as a forced data point worth chasing, not a closure. Roles need care: the paper's
#   7 ESCAPE vs the framework's b=7 BLOCKED are complementary framings of the same count -- noted, not resolved.
# =============================================================================
from sage.all import *

print("="*84)
print(" 110  extremal-Kerr throat photon escape = 7/24 (Yan-Guo-Chen 2021) on framework integers")
print("="*84)

# framework integers
b      = 7          # Fano frustration / 16D Kerr spin count / the 'blocked' modes (144-7=137)
Z_A    = 12         # FCC kissing number
n_c    = 3          # colors
kappa_c = QQ(1)/24  # Wilson-Dirac chiral point = 1/(2 Z_A) (fresh_start/38, thesis 10.3)
H197   = 17         # electron class number = 8th E8 Coxeter exponent m_8
NB6    = 144        # = Z_A^2, the cavity walk count

P_esc = QQ(7)/24    # the published exact throat escape probability

print(f"\n published (Yan-Guo-Chen 2021, EPJC 81:847, eq 4.9): P_esc(extremal NHEK) = {P_esc} = {float(P_esc)*100:.2f}%  (radius-independent)")

print(f"\n [1] FORCED identities:")
print(f"     b/(2*Z_A)        = {QQ(b)/(2*Z_A)}   == 7/24 ? {QQ(b)/(2*Z_A) == P_esc}")
print(f"     b*kappa_c        = {b*kappa_c}   == 7/24 ? {b*kappa_c == P_esc}   (kappa_c=1/24=1/(2 Z_A))")
print(f"     => throat photon escape = (Fano frustration b) x (chiral point kappa_c) = b/(2 Z_A). FORCED.")

print(f"\n [2] the complement (capture):")
P_cap = 1 - P_esc
print(f"     1 - 7/24 = {P_cap}   numerator {P_cap.numerator()} = H(197) = m_8 (8th E8 Coxeter exp)? {P_cap.numerator()==H197}")
print(f"     => escape 7 (=b) + capture 17 (=H(197)) = {P_esc.numerator()+P_cap.numerator()} = 24 = 2*Z_A = 1/kappa_c. FORCED.")

print(f"\n [3] framework cross-checks (the 24 and the 7 are load-bearing elsewhere):")
print(f"     1/kappa_c           = {1/kappa_c}  = 24 = 2*Z_A         (Wilson-Dirac chiral point)")
print(f"     NB_6                = {NB6} = Z_A^2 = {Z_A**2}            (cavity walk count; alpha: 144-b=137)")
print(f"     alpha-leak (Ch6): of NB_6={NB6} closed modes, exactly b={b} Fano-frustrated -> 144-7=137=alpha^-1")
print(f"     so the SAME b=7 that blocks alpha's cavity is the throat's 7/24 photon escape numerator.")

print("\n" + "="*84)
print(" READ (forced where rational):")
print(f"   * 7/24 = b/(2 Z_A) = b*kappa_c EXACTLY: a PUBLISHED extremal-Kerr-throat invariant (real GR,")
print(f"     radius-independent) sits on framework integers b=7, Z_A=12, kappa_c=1/24.")
print(f"   * escape 7 (=b) + capture 17 (=H(197)=m_8) = 24 = 2 Z_A = 1/kappa_c.")
print(" HONEST TIER: exact integer identities between a published GR number and framework integers")
print("   (computation-grade); the throat-escape = Fano-frustration-leak reading is [identification], a")
print("   genuine coincidence on load-bearing integers -- NOT a claim the framework derives 7/24. A forced")
print("   data point (Tom's 'look at the data' paying off), worth a derivation attempt; roles (7 escape vs")
print("   b=7 blocked = complementary framings) noted, not resolved. Builds on rcpt 107 (throat photon) + Ch6.")
print("="*84)
