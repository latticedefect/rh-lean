import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The mirror split — the reflection's pole-side mechanism

The pole term of the window form is built from the two reflection legs
`e^{-σw}` and `e^{-(1-σ)w}` (the functional equation `s ↔ 1−s`). ON the
critical line the legs coincide and the pole is one paid square
(`+2⟨m₀,g⟩²`, rank-one exact — receipt 92). OFF the line the legs split,
and a two-leg form `x ↦ 2⟨a,x⟩⟨b,x⟩` always admits a strictly negative
direction when the legs are independent (strict Cauchy–Schwarz).

Composed: **the pole admits a negative direction iff σ ≠ ½** — the
critical line is exactly the reflection's fixed axis, where the
antisymmetric sector is unborn.

## Physical reading (the disguise map)

The antisymmetric assembly `‖b‖•a − ‖a‖•b` is the matter-facing sector:
the same construction appears as the crystal's golden block (the Fricke
swap differences, receipt 140) and as the packing's −1 Fourier
eigenfunction (the antisymmetric contour-leg assembly; the cocycle's
minus in `ψ(−1/z) = −ψ(z)/z^q` is what makes `𝓕b = −b`). Receipt 75's
parity split (`+2M₀²` even / `−2M₀²` odd) is its measured shadow. In the
packing's own words: positivity crosses the reflection and picks up the
weight's sign.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/MirrorSplit.lean`,
ported 2026-07-03 (statements unchanged; docstrings renamed to the
reflection — no codenames). Audit: the Cauchy–Schwarz core is Mathlib's
`inner_lt_norm_mul_iff_real`; the theorems themselves are ours.
-/

namespace RiemannHypothesis.MirrorSplit

open Real

/-- **The split pole pays negatively off its axis**: if `a` and `b` are
    linearly independent vectors of a real inner-product space, the
    two-leg form `x ↦ 2⟨a,x⟩⟨b,x⟩` takes a strictly negative value
    (witness: the normalized antisymmetric assembly `‖b‖•a − ‖a‖•b`;
    strict Cauchy–Schwarz). -/
theorem mirror_split_negative {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b : V)
    (h : LinearIndependent ℝ ![a, b]) :
    ∃ x : V, 2 * (inner ℝ a x : ℝ) * (inner ℝ b x : ℝ) < 0 := by
  have ha : a ≠ 0 := by simpa using h.ne_zero 0
  have hb : b ≠ 0 := by simpa using h.ne_zero 1
  have hbne : ‖b‖ • a ≠ ‖a‖ • b := by
    intro heq
    have hzero : ‖b‖ • a + (-‖a‖) • b = 0 := by
      rw [neg_smul, heq, add_neg_cancel]
    obtain ⟨hs, _⟩ := LinearIndependent.pair_iff.mp h ‖b‖ (-‖a‖) hzero
    exact (norm_ne_zero_iff.mpr hb) hs
  have hcs : (inner ℝ a b : ℝ) < ‖a‖ * ‖b‖ := inner_lt_norm_mul_iff_real.mpr hbne
  refine ⟨‖b‖ • a - ‖a‖ • b, ?_⟩
  have hax : (inner ℝ a (‖b‖ • a - ‖a‖ • b) : ℝ)
      = ‖a‖ * (‖a‖ * ‖b‖ - (inner ℝ a b : ℝ)) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_mul_norm]
    ring
  have hbx : (inner ℝ b (‖b‖ • a - ‖a‖ • b) : ℝ)
      = ‖b‖ * ((inner ℝ a b : ℝ) - ‖a‖ * ‖b‖) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_mul_norm, real_inner_comm b a]
    ring
  rw [hax, hbx]
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have ht : 0 < ‖a‖ * ‖b‖ - (inner ℝ a b : ℝ) := by linarith
  nlinarith [mul_pos (mul_pos hapos hbpos) (mul_pos ht ht)]

/-- **The coincident pole is one paid square**: when the legs agree,
    the two-leg form is `2⟨a,x⟩² ≥ 0` everywhere — receipt 92's
    rank-one pole, the `+2M₀²` payment. -/
theorem mirror_split_collapse {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a : V) (x : V) :
    0 ≤ 2 * (inner ℝ a x : ℝ) * (inner ℝ a x : ℝ) := by
  nlinarith [mul_self_nonneg (inner ℝ a x : ℝ)]

/-- **The legs coincide exactly on the critical line**: the two
    reflection legs `w ↦ e^{-σw}` and `w ↦ e^{-(1-σ)w}` are equal as
    functions iff σ = ½. -/
theorem legs_coincide_iff_half (σ : ℝ) :
    (fun w : ℝ => Real.exp (-σ * w)) = (fun w => Real.exp (-(1 - σ) * w))
      ↔ σ = 1 / 2 := by
  constructor
  · intro hfun
    have h1 : Real.exp (-σ * 1) = Real.exp (-(1 - σ) * 1) := congrFun hfun 1
    rw [Real.exp_eq_exp] at h1
    linarith
  · intro hσ
    subst hσ
    funext w
    ring_nf

/-- **Off the line the legs are not even proportional**: for σ ≠ ½
    there is no scalar `c` with `e^{-σw} = c·e^{-(1-σ)w}` for all `w`
    (evaluate at w = 0 and w = 1) — the independence feeding
    `mirror_split_negative` at every off-line σ. -/
theorem legs_not_proportional_of_ne_half (σ : ℝ) (hσ : σ ≠ 1 / 2) :
    ¬ ∃ c : ℝ, ∀ w : ℝ,
      Real.exp (-σ * w) = c * Real.exp (-(1 - σ) * w) := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have h1 := hc 1
  rw [← h0, one_mul, mul_one, mul_one] at h1
  rw [Real.exp_eq_exp] at h1
  apply hσ
  linarith

end RiemannHypothesis.MirrorSplit
