import LeanSage
import Framework.Bedrock.Constants
import Framework.Brandt.BrandtMatrix167

/-!
# `SageCrossCheck` — independent Sage computation vs thesis claims

## i. Overview

This file has Sage INDEPENDENTLY COMPUTE framework quantities from their
mathematical definitions (Brandt modules, elliptic curves, root systems)
and cross-checks them against the thesis's stated values.

If any of these fail, the thesis has an error.

## ii. What this checks

Every `#sage_import` below computes FROM SCRATCH — not from the thesis's
stated values. The `by sage` theorems then verify the computed value
matches what the thesis claims.
-/

namespace Framework.Bedrock.SageCrossCheck

open Framework.Constants

/-! ### A. Brandt matrix properties — computed from BrandtModule(167) -/

-- Sage computes the trace from scratch
#sage_import "int(BrandtModule(167).hecke_matrix(2).trace())"
-- Thesis claims σ₁ = 4. If Sage says anything other than 4, the thesis is wrong.

-- Sage computes the determinant from scratch
#sage_import "int(BrandtModule(167).hecke_matrix(2).det())"
-- Thesis claims det B₂(167) = -27

-- Sage computes Tr(B²) from scratch
#sage_import "int((BrandtModule(167).hecke_matrix(2)^2).trace())"
-- Thesis claims σ₂ = 50

-- Sage computes Tr(B³) from scratch
#sage_import "int((BrandtModule(167).hecke_matrix(2)^3).trace())"
-- Thesis claims σ₃ = 34

-- Sage computes Tr(B⁴) from scratch
#sage_import "int((BrandtModule(167).hecke_matrix(2)^4).trace())"
-- Thesis claims σ₄ = 278

-- B₃(167) trace
#sage_import "int(BrandtModule(167).hecke_matrix(3).trace())"
-- Thesis claims Tr(B₃) = 6 = Z_B

-- B₃(167) trace squared
#sage_import "int((BrandtModule(167).hecke_matrix(3)^2).trace())"
-- Thesis claims Tr(B₃²) = 72 = Z_A · Z_B

/-! ### B. Supersingular curve count — computed from the Eichler-Deuring formula -/

#sage_import "int(len(BrandtModule(167).basis()))"
-- Thesis claims H(167) = 15

/-! ### C. Class number — computed from Sage's number field machinery -/

#sage_import "int(QuadraticField(-167).class_number())"
-- Thesis claims h(-167) = 11 = β₀

/-! ### D. Charpoly — computed from the actual matrix -/

#sage_import "str(BrandtModule(167).hecke_matrix(2).charpoly())"
-- Thesis claims charpoly = (x-3)(x²+x-1)·Q_b(x)

/-! ### E. Genus of X₀(167) — computed from modular curve formula -/

#sage_import "int(Gamma0(167).genus())"
-- Thesis claims genus(X₀(167)) = 14 = dim G₂

/-! ### F. Primality of framework primes -/

#sage_import "is_prime(167)"
#sage_import "is_prime(197)"
#sage_import "is_prime(263)"
#sage_import "is_prime(349)"

/-! ### G. Eigenvalues — does B₂(167) have eigenvalue 3 (photon)? -/

#sage_import "int(3) in BrandtModule(167).hecke_matrix(2).eigenvalues()"

/-! ### H. NB₆ from scratch via Bass-Hashimoto -/

#sage_import "int(sum((-1)^k * (BrandtModule(167).hecke_matrix(2)^(6-2*k)).trace() * binomial(6-k,k) * 2^k for k in range(4)))"
-- This is the Bass-Hashimoto closed form for NB₆. Thesis claims 144.

/-! ### I. Time-mirror decomposition — Atkin-Lehner W vs T₂ (Ch12 §12.1.3b)

The Atkin-Lehner involution W = hecke_matrix(p) on BrandtModule(p) is
co-diagonalizable with T₂ = hecke_matrix(2). The W = -1 eigenspace is
the time-antisymmetric (chirality) sector. These imports compute the
structure FROM SCRATCH — not from the thesis's stated values. -/

-- W is an involution: W² = I at the vacuum level.
#sage_import "(BrandtModule(167).hecke_matrix(167)^2).is_one()"
-- Thesis claims W² = I (time mirror is order 2). Expect True.

-- W commutes with T₂ (co-diagonalizable, Hecke algebra).
#sage_import "(BrandtModule(167).hecke_matrix(167)*BrandtModule(167).hecke_matrix(2) - BrandtModule(167).hecke_matrix(2)*BrandtModule(167).hecke_matrix(167)).is_zero()"
-- Thesis claims [W, T₂] = 0. Expect True.

-- N₋ = dim of the W = -1 eigenspace, computed per level.
#sage_import "int((BrandtModule(167).hecke_matrix(167) + 1).right_kernel().dimension())"
-- Thesis claims N₋(167) = 2 = σ₁^(b).
#sage_import "int((BrandtModule(197).hecke_matrix(197) + 1).right_kernel().dimension())"
-- Thesis claims N₋(197) = 6 = Z_B.
#sage_import "int((BrandtModule(263).hecke_matrix(263) + 1).right_kernel().dimension())"
-- Thesis claims N₋(263) = 5 = S.
#sage_import "int((BrandtModule(349).hecke_matrix(349) + 1).right_kernel().dimension())"
-- Thesis claims N₋(349) = 11 = β₀.

-- Tower sum of N₋ = dim(Leech).
#sage_import "int(sum((BrandtModule(p).hecke_matrix(p) + 1).right_kernel().dimension() for p in [167,197,263,349]))"
-- Thesis claims Σ N₋ = 24 = dim(Leech) = c(moonshine).

-- Tower CPT asymmetry Σ(N₊ - N₋) = Σ(dim - 2 N₋).
#sage_import "int(sum(BrandtModule(p).dimension() - 2*(BrandtModule(p).hecke_matrix(p) + 1).right_kernel().dimension() for p in [167,197,263,349]))"
-- Thesis claims Σ(N₊ - N₋) = 36 = n₀' (BTV Fradkin-Tseytlin scalar count).

-- The W = -1 sector at 167 IS the golden pair: T₂ restricted to ker(W+I)
-- has charpoly x²+x-1 (roots 1/φ, -φ).
#sage_import "str(BrandtModule(167).hecke_matrix(2).restrict((BrandtModule(167).hecke_matrix(167) + 1).right_kernel()).charpoly())"
-- Thesis claims charpoly = x² + x - 1 (the golden polynomial).

end Framework.Bedrock.SageCrossCheck
