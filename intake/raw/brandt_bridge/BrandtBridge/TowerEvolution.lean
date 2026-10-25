import Mathlib
import BrandtBridge.Target

/-!
# Lemma A: the tower evolution and the signal bound (2026-10-20)

Port of `openai-math/lean/OAI/Bridge/HilbertPolya.lean` to the Mathlib-only tree (2026-10-25). Only the tower part is
ported: `Tower`, `Tower.evolution`, `Tower.evolution_coe`, `coefficient_bound`, `LemmaA`, `signal_isBigO_of_lemmaA`.
OpenAI's `signal η (fun _ => 1) c x` is replaced by the clean `T.signal c x` for `T : Target`.
**Not ported:** `rpow_isBigO_rpow_of_le`, `probePair_of_lemmaA`, `zeta_ne_zero_of_lemmaA`,
`trivial_of_zero_of_re_nonpos`, `riemannHypothesis_of_lemmaA` (they run through OpenAI's
`HalfFill.probePair_of_signal_small` / `ForceHalf.rh_of_probePair_half` / `DeBruijnLadder` chain).

Tom's finish: (1) the Brandt tower is self-adjoint at every level (Eichler, exact); (2) **Lemma A**:
the tower converges to the zeros; (3)–(4) the limit is self-adjoint and realizes the zeros. Lemma A is stated in the
target's `signal` variable (the Gaussian-smoothed inverse Mellin transform of `1/L`, `Target.signal`).

* **Born from Eichler, proved.** For a self-adjoint `A_k`, `exp(i t A_k)` is unitary
  (`Tower.evolution`, via `selfAdjoint.expUnitary`). So every tower matrix coefficient
  `⟪u, e^{i t A_k} v⟫` is bounded by `‖u‖‖v‖`, at every level and every time
  (`coefficient_bound`).
* **Lemma A, in the signal variable.** At time `t = log x` the level-`k` coefficient is
  `∑_j ū_j v_j x^{iλ_j}` over the eigenvalues `λ_j` of `A_k`. The explicit formula writes
  `x^{−½−c}·signal(x)` as a sum of `x^{ρ−½}` over the zeros `ρ`. `LemmaA Tw T c` says the second is
  the limit in `k` of the first, with tower vectors of bounded norm and independent of `x`. So the
  eigenvalue `λ` matches `γ` in `ρ = ½ + iγ`.
* **No limit operator is needed.** The unitary bound is uniform in `k`, so it survives the limit
  (`signal_isBigO_of_lemmaA`). Strong-resolvent convergence, and self-adjointness of a limit
  operator, never enter: they are replaced by the uniform bound plus one identity.

Open: `LemmaA Tw T c` for the target. It is exactly as strong as the zero-freeness it gives: the signal bound at `½`
is the zero statement for the target.
-/

namespace BrandtBridge

noncomputable section
open Filter Asymptotics Topology
open scoped Classical InnerProductSpace

namespace Bridge.HilbertPolya

/-- **The Brandt tower**: one self-adjoint operator per level (Eichler). -/
structure Tower (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  A : ℕ → E →L[ℂ] E
  selfAdjoint : ∀ k, IsSelfAdjoint (A k)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Born, from Eichler.** The level-`k` evolution `exp(i t A_k)` is unitary. -/
def Tower.evolution (T : Tower E) (k : ℕ) (t : ℝ) : unitary (E →L[ℂ] E) :=
  selfAdjoint.expUnitary ⟨(t : ℂ) • T.A k,
    IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])
      (T.selfAdjoint k)⟩

theorem Tower.evolution_coe (T : Tower E) (k : ℕ) (t : ℝ) :
    (T.evolution k t : E →L[ℂ] E) = NormedSpace.exp (Complex.I • ((t : ℂ) • T.A k)) :=
  selfAdjoint.expUnitary_coe _

/-- **Every tower matrix coefficient is bounded by the vector norms**, at every level and time. -/
theorem coefficient_bound (T : Tower E) (k : ℕ) (t : ℝ) (u v : E) :
    ‖⟪u, (T.evolution k t : E →L[ℂ] E) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
  calc ‖⟪u, (T.evolution k t : E →L[ℂ] E) v⟫_ℂ‖
      ≤ ‖u‖ * ‖(T.evolution k t : E →L[ℂ] E) v‖ := norm_inner_le_norm _ _
    _ = ‖u‖ * ‖v‖ := by rw [Unitary.norm_map]

/-- **Lemma A for one target, in the signal variable.** The signal of `T` at `x`, divided by
`x^{½+c}`, is the limit in `k` of tower matrix coefficients at time `log x`, with vectors of
bounded norm that do not depend on `x`. -/
def LemmaA (Tw : Tower E) (T : Target) (c : ℝ) : Prop :=
  ∃ (u v : ℕ → E) (B : ℝ), (∀ k, ‖u k‖ ≤ B ∧ ‖v k‖ ≤ B) ∧
    ∀ᶠ x in atTop, Tendsto (fun k => ((x ^ (1 / 2 + c) : ℝ) : ℂ) *
        ⟪u k, (Tw.evolution k (Real.log x) : E →L[ℂ] E) (v k)⟫_ℂ) atTop
      (𝓝 (T.signal c x))

/-- **The unitary bound survives the limit.** Lemma A bounds the target's signal by `x^{½+c}`. -/
theorem signal_isBigO_of_lemmaA {Tw : Tower E} {T : Target} {c : ℝ} (h : LemmaA Tw T c) :
    T.signal c =O[atTop] (fun x : ℝ => x ^ (1 / 2 + c)) := by
  obtain ⟨u, v, B, hB, hlim⟩ := h
  apply IsBigO.of_bound (B * B)
  filter_upwards [hlim, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hpos : 0 ≤ x ^ (1 / 2 + c) := Real.rpow_nonneg hx0 _
  rw [Real.norm_of_nonneg hpos]
  apply le_of_tendsto' hx.norm
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hpos
  calc _ ≤ ‖u k‖ * ‖v k‖ := coefficient_bound Tw k _ _ _
    _ ≤ B * B := mul_le_mul (hB k).1 (hB k).2 (norm_nonneg _) ((norm_nonneg _).trans (hB k).1)

end Bridge.HilbertPolya

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.HilbertPolya.coefficient_bound
#print axioms BrandtBridge.Bridge.HilbertPolya.signal_isBigO_of_lemmaA
