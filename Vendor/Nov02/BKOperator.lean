-- VENDORED from intake/raw/plans_2026-11-02/berrykeating/BKOperator.lean@24718412 (whole file; commit 24718412, a self-adjoint operator with the Berry-Keating property gives RH): the module laid out at Gate A as Plans.Nov02.BKOperator, minus the
-- declarations frozen in [], namespaces {'RH.Plans.BerryKeating': 'RH.BerryKeating', 'RH.Plans.LaxMilgram': 'RH.LaxMilgram', 'RH.Plans.LPMargin': 'RH.LPMargin'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit30. Do not edit; regenerate.
import Mathlib

/-!
# Hilbert–Pólya for an UNBOUNDED self-adjoint operator (2026-11-02)
Tom: "we have the complex operator stuff in matlib now as well".

`intake/processed/plans_2026-10-29/closing_shot/S03_Operator.lean` has Hilbert–Pólya for a bounded operator `E →L[ℂ] E`. The
Berry–Keating `H = ½(xp + px)` is unbounded, so the right frame is Mathlib's partially defined operators `E →ₗ.[ℂ] E`
(`LinearPMap`) with the unbounded adjoint `A†` and `IsSelfAdjoint A ↔ A† = A` (`Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`).

* `eigenvalue_real_of_isSelfAdjoint_vendored`: an eigenvalue of an unbounded self-adjoint operator (eigenvector in its domain) is real;
* `riemannHypothesis_of_berryKeating_vendored`: if a self-adjoint `A` has, for every nontrivial zero `ρ`, an eigenvector with eigenvalue
  `−i(ρ − ½)` (the Berry–Keating normalisation `ρ = ½ + iE`), then Mathlib's `RiemannHypothesis`.

Straight: the bare Berry–Keating `H` on `L²(0, ∞)` is self-adjoint with purely continuous spectrum `ℝ` (Mellin, `BerryKeating.lean`:
`mellin_dilate_vendored`), so it has no eigenvectors and cannot supply `hspec`. The missing data is the boundary condition / space that
makes the spectrum discrete and equal to the zeros — the open problem. This file is the receiving end for it.
-/

namespace RH.BerryKeating.Operator

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An eigenvalue of an unbounded self-adjoint operator is real. -/
theorem eigenvalue_real_of_isSelfAdjoint_vendored {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    {μ : ℂ} (v : A.domain) (hv : (v : E) ≠ 0) (hAv : A v = μ • (v : E)) : μ.im = 0 := by
  have hfa := LinearPMap.adjoint_isFormalAdjoint (T := A) hA.dense_domain
  rw [show A.adjoint = A from hA] at hfa
  have h := hfa v v
  rw [hAv, inner_smul_left, inner_smul_right] at h
  have hvv : ⟪(v : E), (v : E)⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  have hc : (starRingEnd ℂ) μ = μ := mul_right_cancel₀ hvv h
  exact Complex.conj_eq_iff_im.mp hc

/-- **Hilbert–Pólya, unbounded, Berry–Keating normalisation.** Every nontrivial zero `ρ` an eigenvalue `−i(ρ − ½)` of a
self-adjoint `A` ⟹ `RiemannHypothesis`. -/
theorem riemannHypothesis_of_berryKeating_vendored (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ∃ v : A.domain, (v : E) ≠ 0 ∧ A v = (-Complex.I * (s - 1 / 2)) • (v : E)) :
    RiemannHypothesis := by
  intro s hz htriv h1
  obtain ⟨v, hv, hAv⟩ := hspec s hz htriv h1
  have h := eigenvalue_real_of_isSelfAdjoint_vendored hA v hv hAv
  simp at h
  linarith

end RH.BerryKeating.Operator
