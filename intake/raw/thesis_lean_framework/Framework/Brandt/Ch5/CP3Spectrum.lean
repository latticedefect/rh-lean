import Framework.Bedrock.Constants
import Mathlib.Tactic.NormNum

/-!
# Ch5 §5.2.4 — CP³ Laplace spectrum and Hodge verification

## The object

The 8D Kerr cell's horizon is CP³ with isometry SU(4). Its Laplace-Beltrami
spectrum has multiplicities `dim_k = (k+1)²(k+2)²(2k+3)/12`. The first
non-trivial mode `dim₁ = 15 = H(167)` — the supersingular curve count IS
the first CP³ vibrational mode.

The second mode `dim₂ = 84 = Z_A · b` matches the Hodge number
`h^{4,3}(P⁸[3]) = C(9,3) = 84` of the cubic sevenfold via the
Jacobian-ring Hilbert series.

## Dependency graph

Imports `Constants` (for H_167, Z_A, b, dim_G2).
Feeds downstream to the CP³ horizon reading throughout Ch 5–10.

## Thesis reference

Chapter 5 §5.2.4. Sage: `05_brandt_hamiltonian/sage/02b_cp3_hodge_verification.sage`.
-/

namespace Framework.Brandt.Ch5

open Framework.Constants

/-- CP³ Fubini-Study Laplace multiplicity at mode k.
    `dim_k = (k+1)²(k+2)²(2k+3)/12` — the dimension of the SU(4)
    irreducible representation (k,0,k). -/
def cp3Mult (k : ℕ) : ℕ := (k + 1) ^ 2 * (k + 2) ^ 2 * (2 * k + 3) / 12

/-- Griffiths primitive Hodge number for degree-d=3 (cubic) hypersurface
    of dimension n: `h^{n-q,q}_prim = C(n+2, (q+1)·3 - (n+2))`. -/
def cubicHodgePrim (n q : ℕ) : ℕ :=
  Nat.choose (n + 2) ((q + 1) * 3 - (n + 2))

-- ════════════════════════════════════════════════════════════════════
-- CP³ Laplace multiplicities
-- ════════════════════════════════════════════════════════════════════

theorem dim0 : cp3Mult 0 = 1 := by unfold cp3Mult; native_decide
theorem dim1 : cp3Mult 1 = 15 := by unfold cp3Mult; native_decide
theorem dim2 : cp3Mult 2 = 84 := by unfold cp3Mult; native_decide
theorem dim3 : cp3Mult 3 = 300 := by unfold cp3Mult; native_decide

theorem dim1_eq_H167 : cp3Mult 1 = H_167 := by unfold cp3Mult; native_decide
theorem dim2_eq_ZA_mul_b : cp3Mult 2 = Z_A * b := by unfold cp3Mult; native_decide

-- ════════════════════════════════════════════════════════════════════
-- SU(4) ⊃ U(3) branching
-- ════════════════════════════════════════════════════════════════════

theorem su4_adjoint : 4 ^ 2 - 1 = H_167 := by native_decide
theorem branch_15_eq_1_plus_14 : H_167 = 1 + dim_G2 := by native_decide
theorem cuspidal_su3 : dim_G2 = 8 + 3 + 3 := by native_decide

-- ════════════════════════════════════════════════════════════════════
-- Hodge verification: cubic sevenfold P⁸[3]
-- h^{4,3} = C(9,3) = 84,  h^{5,2} = C(9,0) = 1
-- ════════════════════════════════════════════════════════════════════

theorem hodge_43 : cubicHodgePrim 7 3 = 84 := by unfold cubicHodgePrim; native_decide
theorem hodge_52 : cubicHodgePrim 7 2 = 1 := by unfold cubicHodgePrim; native_decide
theorem hodge_matches_cp3 : cubicHodgePrim 7 3 = cp3Mult 2 := by
  unfold cubicHodgePrim cp3Mult; native_decide

theorem hodge_cubic_fourfold : cubicHodgePrim 4 2 = 20 := by
  unfold cubicHodgePrim; native_decide

end Framework.Brandt.Ch5
