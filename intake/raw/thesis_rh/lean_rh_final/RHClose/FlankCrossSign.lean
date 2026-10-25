import RiemannHypothesis.TheClose
import RiemannHypothesis.PairGramExpansion

/-!
# FlankCrossSign -- the width step with a SIGN in place of Cauchy-Schwarz

`Main.riemann_hypothesis_of_step_closure` is the sharpest close the tree proves: the base is
discharged unconditionally (`TheClose.stability_unconditional_band`) and the whole residual is
`StepClosure c`, i.e. at every rung a cutoff `χ` with

* (i) flank positivity: `0 ≤ W_{x₂}(g·(1−χ))` for every window `g` at `x₂`;
* (ii) the Schur bound `B² ≤ A·D` between the interior piece `g·χ` and the flank `g·(1−χ)`.

But `FlankStep.stability_step` consumes (i) and (ii) only through `flank_schur_nonneg`, whose
conclusion is `0 ≤ A + 2B + D`.  The interior term `A = W_{x₂}(g·χ)` is already nonnegative
without any new hypothesis: `g·χ` is a window at the NARROWER level (`isWindow_mul_cutoff`) and
the Weil form is level-independent on it (`weilForm_eq_of_isWindow_le`).  So with `A ≥ 0` and
`D ≥ 0` in hand, the Schur bound can be replaced by the strictly weaker

* (ii') `0 ≤ B`, the interior-flank cross term is nonnegative.

This file carries that variant end to end: the step, the ladder, and RH from the unconditional
base with `StepClosureSign c` as the only residual.  It also extracts the explicit formula for
`B`, which until now lived as an internal `have` inside `PairGramExpansion.weilForm_pencil`'s
proof:

`B(g₁,g₂) = 2 M₀(g₁) M₀(g₂) + (1/π) ∫₀^∞ ĝ₁ ĝ₂ k − 2 Σ_{n ≤ x} Λ(n) n^{-1/2} C(g₁,g₂)(log n)`

with `C` the symmetrized cross-correlation.  That is the object a proof of (ii') has to control:
an archimedean part against a prime part, with the interior and flank supports disjoint except
on the collar where `χ` turns over.

NOT proved here: (i) or (ii') at any rung.  This is a reformulation of the residual, not a
discharge of it — the same status as `TheClose.StepClosure`, with a sign in place of a bound.
-/

namespace RHClose.FlankCrossSign

open scoped BigOperators ArithmeticFunction
open RiemannHypothesis
open RiemannHypothesis.PairGramExpansion
open RiemannHypothesis.WidthInduction

noncomputable section

/-! ## The explicit cross term -/

/-- **The polarized Weil form, explicitly.**  Extracted from the `hB` step inside
`PairGramExpansion.weilForm_pencil`, where it was inaccessible. -/
theorem weilFormBilinear_eq (x : ℝ) (hx : 1 < x) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) :
    PairGram.weilFormBilinear x g₁ g₂ =
      2 * poleMoment g₁ * poleMoment g₂
        + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ),
            cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)
        - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            Λ n / Real.sqrt (n : ℝ) * crossCorr g₁ g₂ (Real.log (n : ℝ)) := by
  have hone : (fun w => g₁ w + g₂ w) = fun w => g₁ w + 1 * g₂ w := by
    funext w; ring
  unfold PairGram.weilFormBilinear
  rw [hone]
  unfold weilForm
  rw [poleMoment_pencil h₁ h₂ 1, archLeg_pencil x hx h₁ h₂ 1,
    primeComb_pencil (x' := x) h₁ h₂ 1]
  ring

/-! ## The step with a sign -/

/-- **The flank step with the cross term only signed.**  Stability at the narrower level,
flank positivity, and `0 ≤ B` give stability at the wider level.  No Cauchy-Schwarz. -/
theorem stability_step_of_cross_nonneg {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h12 : x₁ ≤ x₂)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχe : ∀ w, χ (-w) = χ w)
    (hχs : ∀ w, Real.log x₁ / 2 < |w| → χ w = 0)
    (hstab₁ : ∀ g : ℝ → ℝ, IsWindow x₁ g → 0 ≤ weilForm x₁ g)
    (hflank : ∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ (fun w => g w * (1 - χ w)))
    (hcross : ∀ g : ℝ → ℝ, IsWindow x₂ g →
      0 ≤ PairGram.weilFormBilinear x₂ (fun w => g w * χ w) (fun w => g w * (1 - χ w))) :
    ∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ g := by
  intro g hg
  have hx₂ : 1 < x₂ := lt_of_lt_of_le hx₁ h12
  have hg₁x₁ : IsWindow x₁ (fun w => g w * χ w) := isWindow_mul_cutoff hg hχ hχe hχs
  have hg₁x₂ : IsWindow x₂ (fun w => g w * χ w) := isWindow_mono hx₁ h12 hg₁x₁
  have hg₂x₂ : IsWindow x₂ (fun w => g w * (1 - χ w)) := isWindow_mul_one_sub_cutoff hg hχ hχe
  have hA : 0 ≤ weilForm x₂ (fun w => g w * χ w) := by
    rw [weilForm_eq_of_isWindow_le hx₁ h12 hg₁x₁]
    exact hstab₁ _ hg₁x₁
  have hD : 0 ≤ weilForm x₂ (fun w => g w * (1 - χ w)) := hflank g hg
  have hB : 0 ≤ PairGram.weilFormBilinear x₂ (fun w => g w * χ w)
      (fun w => g w * (1 - χ w)) := hcross g hg
  have hpencil := weilForm_pencil x₂ hx₂ hg₁x₂ hg₂x₂ 1
  simp only [one_pow, mul_one, one_mul] at hpencil
  have hgeq : (fun w => g w * χ w + (g w * (1 - χ w))) = g := by
    funext w; ring
  rw [hgeq] at hpencil
  linarith

/-! ## The residual, named -/

/-- **The signed step condition**: the same cutoff clause as `WidthInduction.StepCondition`,
flank positivity, and the cross term nonnegative. -/
def StepConditionSign (x₁ x₂ : ℝ) : Prop :=
  ∃ χ : ℝ → ℝ, (ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ w, χ (-w) = χ w) ∧
      (∀ w, Real.log x₁ / 2 < |w| → χ w = 0) ∧ (∀ w, |w| ≤ Real.log x₁ / 4 → χ w = 1)) ∧
    (∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ (fun w => g w * (1 - χ w))) ∧
    (∀ g : ℝ → ℝ, IsWindow x₂ g →
      0 ≤ PairGram.weilFormBilinear x₂ (fun w => g w * χ w) (fun w => g w * (1 - χ w)))

/-- Stability climbs one signed step. -/
theorem stabilityAt_of_stepSign {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h12 : x₁ ≤ x₂)
    (h1 : StabilityAt x₁) (hstep : StepConditionSign x₁ x₂) : StabilityAt x₂ := by
  obtain ⟨χ, ⟨hχ, hχe, hχs, _⟩, hflank, hcross⟩ := hstep
  exact stability_step_of_cross_nonneg hx₁ h12 hχ hχe hχs h1 hflank hcross

/-- Stability climbs the whole ladder on signed steps. -/
theorem stabilityAt_rung_sign {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 ≤ c) (hbase : StabilityAt x₀)
    (hstep : ∀ n, StepConditionSign (rung x₀ c n) (rung x₀ c (n + 1))) :
    ∀ n, StabilityAt (rung x₀ c n) := by
  have hx₀' : (0 : ℝ) < x₀ := by linarith
  intro n
  induction n with
  | zero => rw [rung_zero]; exact hbase
  | succ n ih =>
      have hx₁ : 1 < rung x₀ c n := rung_gt_one hx₀ hc n
      have h12 : rung x₀ c n ≤ rung x₀ c (n + 1) := rung_mono hx₀' hc n
      exact stabilityAt_of_stepSign hx₁ h12 ih (hstep n)

/-- **Base + signed step ⟹ Stability everywhere.** -/
theorem stabilityHypothesis_of_base_and_stepSign {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 < c)
    (hbase : ∀ x, 1 < x → x ≤ x₀ → StabilityAt x)
    (hstep : ∀ n, StepConditionSign (rung x₀ c n) (rung x₀ c (n + 1))) :
    StabilityHypothesis := by
  intro x hx g hg
  have hbase₀ : StabilityAt x₀ := hbase x₀ hx₀ le_rfl
  have hladder : ∀ n, StabilityAt (rung x₀ c n) := stabilityAt_rung_sign hx₀ hc.le hbase₀ hstep
  obtain ⟨n, hn⟩ := exists_rung_ge (lt_trans one_pos hx₀) hc x
  exact stabilityAt_of_le hx hn (hladder n) g hg

/-- The signed residual along every ladder of ratio `c`. -/
def StepClosureSign (c : ℝ) : Prop :=
  ∀ x₀ : ℝ, 1 < x₀ → ∀ n : ℕ, StepConditionSign (rung x₀ c n) (rung x₀ c (n + 1))

/-- **RH from the signed step alone.**  The base is `TheClose.stability_unconditional_band`,
which needs no hypothesis, no certificate and no numerics; the entire residual is
`StepClosureSign c`: at every rung, flank positivity and a NONNEGATIVE interior-flank cross
term.  This is an ALTERNATIVE to `TheClose.StepClosure`, not a weakening of it: `0 ≤ B` and
`B² ≤ A·D` are incomparable conditions, and neither implies the other.  What the sign version
drops is any magnitude control on `B` — only its sign is needed, because `A` and `D` are already
nonnegative here. -/
theorem rh_of_stepClosureSign {c : ℝ} (hc : 1 < c) (h : StepClosureSign c) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨X₀, hX₀, hband⟩ := TheClose.stability_unconditional_band
  have hx₀gt1 : (1 : ℝ) < (1 + X₀) / 2 := by linarith
  have hx₀ltX₀ : (1 + X₀) / 2 < X₀ := by linarith
  have hbase : ∀ x : ℝ, 1 < x → x ≤ (1 + X₀) / 2 → StabilityAt x :=
    fun x hx hxx₀ => hband x hx (lt_of_le_of_lt hxx₀ hx₀ltX₀)
  exact TheSwing.stability_iff_rh.mp
    (stabilityHypothesis_of_base_and_stepSign hx₀gt1 hc hbase (h ((1 + X₀) / 2) hx₀gt1))

#print axioms weilFormBilinear_eq
#print axioms stability_step_of_cross_nonneg
#print axioms stabilityAt_of_stepSign
#print axioms stabilityAt_rung_sign
#print axioms stabilityHypothesis_of_base_and_stepSign
#print axioms rh_of_stepClosureSign

end

end RHClose.FlankCrossSign
