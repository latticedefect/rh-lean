import SpherePacking.MagicFunction.PolyFourierCoeffBound
import SpherePacking.ModularForms.EisensteinBase

/-!
# `RemainderDiscipline` — the explicit-constant remainder template

Wraps the package's polynomial-Fourier-coefficient remainder bound
(`SpherePacking.MagicFunction.PolyFourierCoeffBound`): given a Fourier series with `O(n^k)`
coefficients, `DivDiscBound` is the explicit constant bounding the ratio `‖f / Δ‖` (Fourier-tail
sum over the discriminant product), and `DivDiscBoundOfPolyFourierCoeff` is the uniform decay
estimate that produces it — polynomial coefficient bound + geometric comparison + log-sum
product positivity ⟹ uniform exponential decay with a computable constant. `norm_φ₀_le` is the
package's concrete instance: an explicit `C₀` bounding `φ₀` on `Im z > 1/2`.

`sigma_bound` (the divisor-sum bound `σ_k(n) ≤ n^{k+1}` used as `sigma_bound 3 n` throughout the
package's coefficient estimates) is imported from `SpherePacking.ModularForms.EisensteinBase` —
**not** `SpherePacking.ForMathlib.SigmaBounds`, which only holds the specialized
`sigma_three_le_pow_four`/`sigma_five_le_pow_six` corollaries (namespaced under
`SpherePacking.ForMathlib`); the general `sigma_bound` used by `norm_A_E_coeff_le` and friends
lives at root scope in `EisensteinBase.lean`.

`DivDiscBound_pos` (positivity of `DivDiscBound`) is **not wrapped**: it is declared without the
`public` marker in the package source (`PolyFourierCoeffBound.lean:389`), so it is
module-private and unreachable by import — confirmed by `#check`/`lean_run_code` returning
`unknown identifier`, not merely a naming mismatch. This is the discipline for W3's summability
gap: the template exists, is computable, and is instantiated once (`norm_φ₀_le`); the positivity
half of the template stays internal to the package.

Statements are wrappers over package theorems; fillers adjust name resolution only, reported
verbatim.
-/

namespace ClassicalRH.Confluence.RemainderDiscipline

open Filter Asymptotics

/-- **The remainder-template constant**: the Fourier-tail sum over the discriminant product,
bounding `‖f / Δ‖` for `f` with `O(n^k)`-coefficient Fourier series (package
`MagicFunction.PolyFourierCoeffBound.DivDiscBound`, re-exported). -/
noncomputable def DivDiscBound (c : ℤ → ℂ) (n₀ : ℤ) : ℝ :=
  MagicFunction.PolyFourierCoeffBound.DivDiscBound c n₀

/-- **The uniform-decay bound**: polynomial coefficient growth + geometric comparison + log-sum
product positivity ⟹ a uniform exponential-decay estimate on `‖f / Δ‖` with the explicit
constant `DivDiscBound` (package
`MagicFunction.PolyFourierCoeffBound.DivDiscBoundOfPolyFourierCoeff`). -/
theorem DivDiscBoundOfPolyFourierCoeff (z : UpperHalfPlane) (hz : 1 / 2 < z.im) (c : ℤ → ℂ)
    (n₀ : ℤ)
    (hcsum : Summable fun i : ℕ => MagicFunction.PolyFourierCoeffBound.fouterm c (z : ℂ) (i + n₀))
    (k : ℕ) (hpoly : c =O[atTop] fun n : ℤ => (n ^ k : ℝ)) (f : UpperHalfPlane → ℂ)
    (hf : ∀ x : UpperHalfPlane,
      f x = ∑' n : ℕ, MagicFunction.PolyFourierCoeffBound.fouterm c (x : ℂ) (n + n₀)) :
    ‖f z / Δ z‖ ≤ DivDiscBound c n₀ * Real.exp (-Real.pi * ((n₀ : ℝ) - 2) * z.im) :=
  MagicFunction.PolyFourierCoeffBound.DivDiscBoundOfPolyFourierCoeff z hz c n₀ hcsum k hpoly f hf

/-- **The instantiated remainder bound for `φ₀`**: an explicit `C₀ > 0` with `‖φ₀ z‖ ≤ C₀ ·
exp(-2π·Im z)` on `Im z > 1/2` (package `MagicFunction.PolyFourierCoeffBound.norm_φ₀_le`). -/
theorem norm_φ₀_le : ∃ C₀ > 0, ∀ z : UpperHalfPlane, 1 / 2 < z.im →
    ‖φ₀ z‖ ≤ C₀ * Real.exp (-2 * Real.pi * z.im) :=
  MagicFunction.PolyFourierCoeffBound.norm_φ₀_le

/-- **The divisor-sum bound** `σ_k(n) ≤ n^{k+1}` (package `sigma_bound`, root scope,
`SpherePacking.ModularForms.EisensteinBase`). -/
theorem sigma_bound (k n : ℕ) : (ArithmeticFunction.sigma k) n ≤ n ^ (k + 1) :=
  _root_.sigma_bound k n

end ClassicalRH.Confluence.RemainderDiscipline
