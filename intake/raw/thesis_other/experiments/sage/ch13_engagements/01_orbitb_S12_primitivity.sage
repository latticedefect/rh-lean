# =============================================================================
# Chapter 13 §13.2 — orbit-b is a single S_12-Galois orbit (central open problem).
# =============================================================================
# The orbit-b polynomial Q_b(T) (degree 12, the minimal polynomial of the orbit-b
# T_2-eigenvalue of B_2(167)) is IRREDUCIBLE over Q and its Galois group is the FULL
# symmetric group S_12 (order 12! = 479001600). Irreducibility => orbit-b is a single
# Galois orbit => the orbit-b <-> E8 bridge cannot be element-wise/local (no proper
# 12-block partition survives the Galois action); it must be collective (a theta/Howe
# correspondence). This is the structural content of the framework's central open problem.
#
# NOTE: Q_b mod ell is NOT irreducible for most ell (it factors mod 2,3,7,11,13; only
# mod 5 irreducible) — that is EXPECTED for a Galois-S_12 polynomial (Chebotarev: a
# 12-cycle has density 1/12). The "irreducible at every ell" statement in the old probe
# 97 was about the T_ell CHARACTERISTIC polynomials (a different family), not Q_b mod ell.
# TIER: computation-grade (Galois group), supporting the identification-tier open problem.
# =============================================================================

R.<T> = QQ[]
Qb = (T^12 - 2*T^11 - 17*T^10 + 33*T^9 + 103*T^8 - 189*T^7 - 277*T^6
      + 447*T^5 + 363*T^4 - 433*T^3 - 205*T^2 + 120*T + 9)

print("Q_b degree:", Qb.degree(), " irreducible over Q:", Qb.is_irreducible())
assert Qb.is_irreducible()

G = Qb.galois_group()
print("Galois group order:", G.order())
assert G.order() == factorial(12) == 479001600
print("  = 12! = 479001600  -> full S_12 (no proper subfield; orbit-b is primitive)")

# framework-constant evaluations (cross-check Q_b is the right polynomial)
assert Qb(0) == 9 and Qb(2) == 13 and Qb(-1) == 1
print("Q_b(0)=9, Q_b(2)=13=N_+, Q_b(-1)=1 (frustration conservation) — Q_b confirmed.")
print("\norbit-b S_12-primitivity verified: single Galois orbit, the bridge must be collective.")
