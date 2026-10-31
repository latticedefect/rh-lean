-- NEW statement (no source): written 2026-10-26 for Gate A from dag/plans/2026-10-26_lean_candidates.md item 2;
-- mathematics fixed by compute/receipts/2026-10-26_fricke_parity/RESULTS.md (S = s₊ + s₋, D = s₊ − s₋),
-- compute/receipts/2026-10-26_sector_split/RESULTS.md (W = B(p) has eigenvalue +ε_f) and
-- compute/receipts/2026-10-26_gross_waldspurger/RESULTS.md (D(n) = Σ_f w_f ε_f λ_f(n), ε_f the B(p) eigenvalue);
-- statement only, by sorry. Not generated: there is no source declaration; a solution will need one.
-- Binders, hypotheses and the first five conclusions copied from the sealed
-- Theorems/Thm_RH_BrandtTower_exists_cusp_spectral_data_full.lean; added: `ε` and the last three conclusions.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_exists_cusp_spectral_data_signed
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **Spectral data with the Fricke sign.** As `exists_cusp_spectral_data_full` (weights `w_f ≥ 0` with
`Σ w_f = ⟨P,P⟩`, eigenvalue sequences `λ_f` with `λ_f(1) = 1` and the Deligne bound, `⟨P, T(n) P⟩ = Σ_f w_f λ_f(n)` for
`n ≥ 1`, for `P` orthogonal to the photon), and in addition signs `ε_f ∈ {1, −1}` with `λ_f(p) = ε_f` (the eigenvalue
of the level involution `W = T p`) such that the dual coefficients `D(n) = ⟨P, T(n) W P⟩` are the signed sums
`Σ_f w_f ε_f λ_f(n)` for `n ≥ 1`. `W` is the tower's own field `T p` (`T_level_sq : T p * T p = 1`, `T_level_comm`,
self-adjoint by `eichler`); no extra operator is assumed. Splitting `f` by `ε_f` gives `S = s₊ + s₋`, `D = s₊ − s₋`.
Convention (blind read-back 2026-10-26): `ε_f` is by definition the eigenvalue of `T p` (the Hecke eigenvalue `a_p` on the
quaternion side), which the `sector_split` receipt measured to equal the root number of `L(f, s)`; it is `−w_p`, the
negative of the Atkin–Lehner eigenvalue `w_p`. Read "Fricke sign" as the `T p` eigenvalue, not as `w_p`. -/
@[blueprint "thm:brandt-spectral-data-signed"]
theorem exists_cusp_spectral_data_signed (hH : 0 < B.H) (P : Fin B.H → ℂ)
    (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ) (ε : Fin m → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ)) ∧
      (∀ f, ε f = 1 ∨ ε f = -1) ∧
      (∀ f, lam f p = ε f) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ (B.T p *ᵥ P)) = ((∑ f, w f * ε f * lam f n : ℝ) : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_exists_cusp_spectral_data_signed.solution

end BrandtTower

end

end RH
