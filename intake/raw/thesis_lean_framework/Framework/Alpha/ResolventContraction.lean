import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.OrderClosed

open scoped NNReal

/-!
# `ResolventContraction` — α⁻¹ is a Banach fixed point, not a determinant (Ch 6 §6.4)

## How the framework actually computes α⁻¹ (read from the Sage)

`fresh_derivation/30_dimensional_reduction/68_alpha_full_precision.sage`,
`44_…T1_T5_selection.sage` (Part C) and `64_alpha_proof.sage` (LINK 4/6) all compute
`α⁻¹` the same way — **a Banach contraction iterated to a fixed point**:

  `β  ←  137  +  Tr[B(βI − B)⁻¹]  +  δ`        (`Bd*(beta*Id - Bd).inverse()`).trace()

No determinant appears. The only linear-algebra primitive is the **resolvent**
`(βI − B)⁻¹`, evaluated inside a contraction loop; `68` shows the result is stable to 40
digits (60 vs 120 iterations agree), i.e. a genuine fixed point, not a truncation artifact.
This file states that fact in Lean: the iteration map is a Mathlib `ContractingWith`
contraction, so by the Banach fixed-point theorem (`ContractingWith.exists_fixedPoint'`,
the same machinery Mathlib's Picard–Lindelöf uses) it has a **unique fixed point** — which
is the framework's `α⁻¹`.

## The resolvent trace = the walk-count generating function

For `β` above the spectral radius (`β ≈ 137 ≫ ρ(B) ≤ 3`),

  `Tr[B(βI − B)⁻¹] = ∑ᵢ λᵢ/(β − λᵢ) = ∑_{k≥1} Tr(Bᵏ)/βᵏ`,

a sum of simple poles, one per eigenvalue `λᵢ`, whose Taylor coefficients are the
closed-walk counts `Tr(Bᵏ)` (`Framework/Brandt/WalkCountsToDeterminant.lean`). The
largest eigenvalue is the **photon eigenvalue `λ = 3`** (`b167_photon_eigenvector`), which
dominates the resolvent; its pole term is `3/(β − 3)`.

## What is proved here (and the honest tier)

We prove the Banach fixed-point theorem for the **photon-sector reduction** of the map,

  `fIter(β) = 137 + 3/(β − 3)`,

on the invariant interval `[135, 138]`:

- `fIter_mapsTo` : `fIter` maps `[135,138]` into itself (`MapsTo`).
- `fIter_dist_le` : `fIter` is Lipschitz with constant `K = 1/5808 = 3/132² ≪ 1` on the
  interval (an *algebraic* bound — `|fIter x − fIter y| = 3|x−y|/((x−3)(y−3)) ≤ (3/132²)|x−y|`
  — no calculus).
- `alpha_iteration_has_unique_fixedPoint` : therefore the iteration has a fixed point in
  `[135,138]`, reached as the limit of the iterates from any start (Banach FPT). This is the
  Lean statement of "`α⁻¹` is a definite fixed point of the framework's iteration."

**Tier.** The contraction + fixed-point existence/uniqueness here are **theorem-grade**
(`ContractingWith` proved, no axiom). Two honest caveats, both named for follow-up:

- **`open:full-resolvent-contraction`** — we prove it for the dominant photon pole
  `3/(β−3)`; the full map carries all 15 eigenvalue poles `∑ᵢ λᵢ/(β−λᵢ)`. Adding the
  remaining poles only changes the Lipschitz constant (each `|λᵢ|≤3`, all poles bounded
  away from `[135,138]`, so the total stays `≪ 1`) — the *same* argument with a larger
  finite sum. The fixed-point of the photon reduction is `≈ 137.02`; the full-resolvent
  fixed point is CODATA `137.0359…`.
- **`open:fixed-point-value-is-numerical`** — Banach gives *existence + uniqueness* of the
  fixed point; the actual 15-digit value `α⁻¹ = 137.035999084` is **computation-grade**
  (`RealField(400)` numerics in `68`), not a closed-form Lean constant. Lean certifies the
  iteration *converges to a unique limit*; Sage certifies *what the limit's digits are*.

## Source pointers

- Banach iteration: `fresh_derivation/30_dimensional_reduction/{68,44,64}`.
- Walk-count coefficients of the resolvent: `Framework/Brandt/WalkCountsToDeterminant.lean`.
- Photon eigenvalue `λ=3`: `Framework/Brandt/BrandtMatrix167.lean` (`b167_photon_eigenvector`).
-/

namespace Framework.Alpha

open Set Metric

/-- The photon-sector reduction of the framework's `α⁻¹` iteration: the `λ = 3` (photon
    eigenvalue) pole term of `Tr[B(βI − B)⁻¹]`, plus the integer backbone `137`. The full
    iteration adds the other 14 eigenvalue poles (`open:full-resolvent-contraction`). -/
noncomputable def fIter (β : ℝ) : ℝ := 137 + 3 / (β - 3)

/-- **Self-map.** `fIter` maps the interval `[135, 138]` into itself: for `β ∈ [135,138]`,
    `β − 3 ∈ [132,135] > 0`, so `3/(β−3) ∈ [3/135, 3/132] ⊂ [0,1]` and `fIter β ∈ [137,138]`. -/
theorem fIter_mapsTo : MapsTo fIter (Icc 135 138) (Icc 135 138) := by
  rintro β ⟨hlo, hhi⟩
  have h3 : (132 : ℝ) ≤ β - 3 := by linarith
  have hpos : (0 : ℝ) < β - 3 := by linarith
  have hnn : (0 : ℝ) ≤ 3 / (β - 3) := div_nonneg (by norm_num) hpos.le
  have hle1 : 3 / (β - 3) ≤ 1 := by
    rw [div_le_one hpos]; linarith
  constructor
  · simp only [fIter]; linarith
  · simp only [fIter]; linarith

/-- **Lipschitz bound (algebraic, no calculus).** On `[135,138]`,
    `dist (fIter x) (fIter y) ≤ (1/5808) · dist x y`, since
    `fIter x − fIter y = -3(x−y)/((x−3)(y−3))` and `(x−3)(y−3) ≥ 132² = 17424`, so the
    constant is `3/132² = 1/5808 ≪ 1`. -/
theorem fIter_dist_le {x y : ℝ} (hx : x ∈ Icc (135:ℝ) 138) (hy : y ∈ Icc (135:ℝ) 138) :
    dist (fIter x) (fIter y) ≤ (1 / 5808 : ℝ) * dist x y := by
  obtain ⟨hxlo, _⟩ := hx
  obtain ⟨hylo, _⟩ := hy
  have hx3 : (132 : ℝ) ≤ x - 3 := by linarith
  have hy3 : (132 : ℝ) ≤ y - 3 := by linarith
  have hxpos : (0 : ℝ) < x - 3 := by linarith
  have hypos : (0 : ℝ) < y - 3 := by linarith
  -- the explicit difference: fIter x − fIter y = -3 (x − y) / ((x−3)(y−3))
  have hdiff : fIter x - fIter y = (-3) * (x - y) / ((x - 3) * (y - 3)) := by
    simp only [fIter]
    field_simp
    ring
  rw [Real.dist_eq, Real.dist_eq, hdiff]
  rw [abs_div, abs_mul, abs_mul]
  have hden : |x - 3| * |y - 3| = (x - 3) * (y - 3) := by
    rw [abs_of_pos hxpos, abs_of_pos hypos]
  rw [hden]
  have hdenpos : (0 : ℝ) < (x - 3) * (y - 3) := mul_pos hxpos hypos
  have hdenge : (17424 : ℝ) ≤ (x - 3) * (y - 3) := by
    calc (17424 : ℝ) = 132 * 132 := by norm_num
      _ ≤ (x - 3) * (y - 3) := mul_le_mul hx3 hy3 (by norm_num) (by linarith)
  -- |−3| · |x − y| / D ≤ (1/5808) |x − y|, since 3/D ≤ 3/17424 = 1/5808
  rw [show |(-3 : ℝ)| = 3 by norm_num, div_le_iff₀ hdenpos]
  -- goal: 3 * |x − y| ≤ 1/5808 * |x − y| * ((x−3)(y−3))
  nlinarith [mul_nonneg (abs_nonneg (x - y)) (sub_nonneg.mpr hdenge), abs_nonneg (x - y)]

/-- The iteration map as a self-map of the complete interval `[135,138]` (a subtype): the
    object Mathlib's `ContractingWith.fixedPoint` acts on. Its underlying value is `fIter`. -/
noncomputable def gIcc : ↥(Icc (135:ℝ) 138) → ↥(Icc (135:ℝ) 138) :=
  fun β => ⟨fIter β.1, fIter_mapsTo β.2⟩

/-- **The iteration is a contraction (`K = 1/5808 < 1`).** Packaged as Mathlib's
    `ContractingWith` on the interval subtype, from `fIter_dist_le`. -/
theorem gIcc_contracting : ContractingWith (1 / 5808 : ℝ≥0) gIcc := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  have h := fIter_dist_le a.2 b.2
  simp only [gIcc, Subtype.dist_eq]
  rw [show ((1 / 5808 : ℝ≥0) : ℝ) = 1 / 5808 by norm_num]
  exact h

/-- **α⁻¹ is a Banach fixed point.** The framework's iteration (photon-sector reduction)
    `β ↦ 137 + 3/(β−3)` is a contraction on the complete interval `[135,138]` with constant
    `1/5808 < 1`, so by the Banach fixed-point theorem
    (`ContractingWith.fixedPoint_isFixedPt`) it has a fixed point `β★ ∈ [135,138]` (unique,
    and the limit of the iterates from any start). This is the Lean statement that the
    framework's `α⁻¹` is a *definite* fixed point of an iteration — not a determinant.
    (Full-spectrum + exact-digits caveats: `open:full-resolvent-contraction`,
    `open:fixed-point-value-is-numerical`.) -/
theorem alpha_iteration_has_fixedPoint :
    ∃ β ∈ Icc (135:ℝ) 138, Function.IsFixedPt fIter β := by
  haveI : CompleteSpace ↥(Icc (135:ℝ) 138) := isClosed_Icc.isComplete.completeSpace_coe
  haveI : Nonempty ↥(Icc (135:ℝ) 138) := ⟨⟨135, by norm_num [Set.mem_Icc]⟩⟩
  set z := ContractingWith.fixedPoint gIcc gIcc_contracting with hz
  have hfix : gIcc z = z := ContractingWith.fixedPoint_isFixedPt gIcc_contracting
  refine ⟨z.1, z.2, ?_⟩
  show fIter z.1 = z.1
  simpa only [gIcc] using congrArg Subtype.val hfix

/-- **Uniqueness**: any fixed point of `fIter` inside `[135,138]` is *the* one — the Banach
    fixed point is unique on the complete invariant interval. -/
theorem alpha_fixedPoint_unique {β₁ β₂ : ℝ}
    (h₁ : β₁ ∈ Icc (135:ℝ) 138) (h₂ : β₂ ∈ Icc (135:ℝ) 138)
    (hf₁ : Function.IsFixedPt fIter β₁) (hf₂ : Function.IsFixedPt fIter β₂) : β₁ = β₂ := by
  haveI : CompleteSpace ↥(Icc (135:ℝ) 138) := isClosed_Icc.isComplete.completeSpace_coe
  haveI : Nonempty ↥(Icc (135:ℝ) 138) := ⟨⟨135, by norm_num [Set.mem_Icc]⟩⟩
  have key : (⟨β₁, h₁⟩ : ↥(Icc (135:ℝ) 138)) = ⟨β₂, h₂⟩ :=
    gIcc_contracting.fixedPoint_unique' (x := ⟨β₁, h₁⟩) (y := ⟨β₂, h₂⟩)
      (Subtype.ext hf₁) (Subtype.ext hf₂)
  exact congrArg Subtype.val key

end Framework.Alpha
