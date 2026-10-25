import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Deligne 1974 — Ramanujan-Petersson for weight ≥ 2

Théorème (8.2), p. 302 of:
  P. Deligne, *La conjecture de Weil. I*,
  Publ. Math. IHÉS **43** (1974), 273–307.

For f a cuspidal newform of weight k ≥ 2 on Γ₀(N), and p a prime not dividing N:
  |a_p(f)| ≤ 2 · p^{(k-1)/2}.

At weight k = 2: |a_p(f)| ≤ 2√p.

## Status of the weight-2 bound in this file

At weight 2 the Ramanujan–Petersson bound is the **Hasse–Weil bound**: by the
Eichler–Shimura relation the Hecke eigenvalue `a_p(f)` is the *trace of
Frobenius* acting on the 2-dimensional ℓ-adic representation attached to `f`
(equivalently, on the Tate module of the associated modular abelian variety),
so its local L-factor is `(1 − α p⁻ˢ)(1 − β p⁻ˢ)` with `α β = p`. The Weil
conjectures for weight 2 (Hasse 1936 for the genus-1 case, Deligne 1974 in
general) say the Frobenius eigenvalues have modulus `√p`, whence
`|a_p(f)| = |α + β| ≤ |α| + |β| = 2√p`.

We therefore no longer assert the bound directly. The genuinely-missing input
— absent from mathlib v4.29.1 — is the structural Eichler–Shimura/Weil fact
that `a_p(f)` is a sum of two Frobenius eigenvalues of modulus `√p`; this is
isolated as the single axiom `eichler_shimura`. The bound `weight_two_bound`
is then **derived** from it (triangle inequality), so it is a `theorem`, not an
`axiom`. The companion file `Framework.NumberTheory.HasseFromCurves` proves,
axiom-free, the genus-1 point-count bound `|q − #{y²=f(x)}| < 15√q` from the
Stepanov/RHCurves capstone (the elementary Hasse–Weil bound with the Stepanov
constant 5·deg; the sharp constant 2 is exactly the depth supplied by
`eichler_shimura`).
-/

namespace Framework.NumberTheory.DeligneRamanujan

/-- A cuspidal newform of weight k ≥ 2 for Γ₀(N). -/
structure CuspidalNewform where
  level : ℕ
  weight : ℕ
  weight_ge_two : 2 ≤ weight

/-- The Hecke eigenvalue a_p(f) at prime p. -/
opaque heckeEigenvalue (f : CuspidalNewform) (p : ℕ) : ℝ

/-- **Eichler–Shimura relation + Weil/Hasse bound** (the single weight-2 input
    that is genuinely absent from mathlib v4.29.1).

    For a cuspidal newform `f` of weight 2 and a prime `p` of good reduction
    (`p ∤ level`), the Hecke eigenvalue `a_p(f) = heckeEigenvalue f p` is the
    **trace of Frobenius**: there exist Frobenius eigenvalues `α, β ∈ ℂ` with

    * `α · β = p`                 (determinant of Frobenius = `p`, the weight-2
                                   normalisation, from the cyclotomic character),
    * `‖α‖ = ‖β‖ = √p`            (Weil/Hasse: the eigenvalues lie on the circle
                                   of radius `√p`),
    * `a_p(f) = α + β`            (Eichler–Shimura: the Hecke eigenvalue is the
                                   trace on the associated 2-dimensional Galois
                                   representation / Tate module).

    This packages exactly the published content of Eichler–Shimura (1957) and
    the Weil conjectures at weight 2 (Hasse 1936 / Deligne 1974). The *bound*
    `|a_p(f)| ≤ 2√p` is no longer assumed — it is derived below. -/
axiom eichler_shimura (f : CuspidalNewform) (hk : f.weight = 2) (p : ℕ)
    (hp : Nat.Prime p) (hcoprime : ¬ p ∣ f.level) :
    ∃ α β : ℂ, α * β = (p : ℂ) ∧ ‖α‖ = Real.sqrt p ∧ ‖β‖ = Real.sqrt p ∧
      ((heckeEigenvalue f p : ℝ) : ℂ) = α + β

/-- Deligne 1974, Théorème 8.2, specialized to weight 2:
    `|a_p(f)| ≤ 2√p` for `f` cuspidal of weight 2 and `p` prime not dividing the
    level. Now a **theorem**, derived from `eichler_shimura` (the trace `α + β`
    of two Frobenius eigenvalues of modulus `√p`) by the triangle inequality:
    `|a_p| = ‖α + β‖ ≤ ‖α‖ + ‖β‖ = √p + √p = 2√p`. -/
theorem weight_two_bound (f : CuspidalNewform) (hk : f.weight = 2) (p : ℕ)
    (hp : Nat.Prime p) (hcoprime : ¬ p ∣ f.level) :
    |heckeEigenvalue f p| ≤ 2 * Real.sqrt (p : ℝ) := by
  obtain ⟨α, β, _hαβ, hα, hβ, htr⟩ := eichler_shimura f hk p hp hcoprime
  have hreal : |heckeEigenvalue f p| = ‖((heckeEigenvalue f p : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hreal, htr]
  calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
    _ = Real.sqrt p + Real.sqrt p := by rw [hα, hβ]
    _ = 2 * Real.sqrt (p : ℝ) := by ring

end Framework.NumberTheory.DeligneRamanujan
