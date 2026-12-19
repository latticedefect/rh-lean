import Vendor.Nov01.GraphCasimir
import Vendor.Whole.Dec18.TurokCmHartnollMp.SpinHalf

/-!
# Selberg's bound, the half and Hilbert–Pólya, on Hartnoll–Yang's Wheeler–DeWitt waves

On hyperbolic `D`-space the Laplacian has eigenvalue `λ = s(D − 1 − s)` on `y^s` (`lap`). Hartnoll–Yang (`D = 2`,
arXiv:2502.02661 eq. 5) and De Clerck–Hartnoll–Yang (`D = 3`, arXiv:2507.08788 eq. 27) quantise the BKL billiard as
`−Δψ = λψ` with time dependence `e^{−τs}`. The bottom of the spectrum is `spinAxis(D)²`. Their ladder of division algebras
`ℝ, ℂ, ℍ, 𝕆` on `ℍ₂, ℍ₃, ℍ₅, ℍ₉` has spin axes `½, 1, 2, 4` (`ladder_axes`).

**The eigenvalue is a hole.** `λ` is the hole of mass `spinAxis D` with `a² = λ`: its horizons are `s` and
`(D − 1) − s` (`lap_horizons`). `λ` is real iff `s` is on the spin axis or real (`lap_real_iff`). For real `λ`
(`selberg_iff`, `exceptional_iff`, `lap_hole_iff`):
* `λ > spinAxis(D)²` (Selberg's bound) iff `s = spinAxis D + it` with `t ≠ 0`, the over-extremal hole;
* `λ < spinAxis(D)²` iff `s` is real and off the axis, an exceptional eigenvalue, a sub-extremal hole.

**Time.** The two sheets `e^{−τs}` and `e^{−τ((D−1)−s)}` are time reverses of each other (`e^{−τ((D−1)−s)}` is the
conjugate of `e^{−τs}`) iff `Re s = spinAxis D` (`sheet_time_iff`). Then both decay as `e^{−τ·spinAxis D}`
(`sheet_decay`): `e^{−τ/2}` for Hartnoll–Yang, `e^{−τ}` for De Clerck–Hartnoll–Yang.

**Hilbert–Pólya.** A symmetric operator's eigenvalues are real (Mathlib). If `λ(s)` is one, and the operator is above
`spinAxis(D)²` (Selberg's bound for it), then `s` is on the spin axis and the sheet swap is time reversal
(`hilbertPolya_half`).

**The places.** Hartnoll–Yang's local factor `1 − e^{iθ}p^{−s}` (eq. 16) and their local `Γ_p` (eq. 118): for real `θ`
and `Re s = ½`, conjugation turns the `+` chirality at `s` into the `−` chirality at `1 − s` (`chirality_swap`). So
`‖Γ_p(s)‖ = 1`: each place is a pure phase on the half line (`gammaP_phase`).

**ζ.** `casimir = lap 2` (`casimir_eq_lap`). By `RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter_vendored`, RH is exactly
Selberg's bound `λ ≥ ¼`, `λ` real, at every nontrivial zero (`rh_iff_selberg_zeros`). With RH (proved outside, a
hypothesis here), every nontrivial zero is a hole of mass ½ that is extremal or over-extremal, and at it the sheet swap
is time reversal (`zeros_time_reversal`).
-/

set_option autoImplicit false

namespace RH.SelbergHalf

open Complex
open RH.FoldOrbits (spinAxis)

/-! ## 1. The Laplacian eigenvalue on `ℍ^D` is a hole of mass `spinAxis D` -/

/-- `λ(s) = s(D − 1 − s)`, the Laplacian eigenvalue of `y^s` on hyperbolic `D`-space. -/
def lap (D : ℝ) (s : ℂ) : ℂ := s * (((D - 1 : ℝ) : ℂ) - s)

/-- The ladder `ℍ₂, ℍ₃, ℍ₅, ℍ₉` (division algebras `ℝ, ℂ, ℍ, 𝕆`) has spin axes `½, 1, 2, 4`. -/
theorem ladder_axes : spinAxis 2 = 1 / 2 ∧ spinAxis 3 = 1 ∧ spinAxis 5 = 2 ∧ spinAxis 9 = 4 := by
  unfold spinAxis
  norm_num

/-- **The horizons of `λ` are `s` and `(D − 1) − s`**: `r² − 2·spinAxis D·r + λ = (r − s)(r − ((D − 1) − s))`. -/
theorem lap_horizons (D : ℝ) (s r : ℂ) :
    r ^ 2 - 2 * (spinAxis D : ℂ) * r + lap D s = (r - s) * (r - (((D - 1 : ℝ) : ℂ) - s)) := by
  unfold lap spinAxis
  push_cast
  ring

theorem lap_re (D : ℝ) (s : ℂ) : (lap D s).re = spinAxis D ^ 2 - (s.re - spinAxis D) ^ 2 + s.im ^ 2 := by
  unfold lap spinAxis
  simp only [mul_re, sub_re, ofReal_re, sub_im, ofReal_im]
  ring

theorem lap_im (D : ℝ) (s : ℂ) : (lap D s).im = s.im * (2 * spinAxis D - 2 * s.re) := by
  unfold lap spinAxis
  simp only [mul_im, sub_re, ofReal_re, sub_im, ofReal_im]
  ring

/-- **`λ` is real iff `s` is on the spin axis or real.** -/
theorem lap_real_iff (D : ℝ) (s : ℂ) : (lap D s).im = 0 ↔ s.re = spinAxis D ∨ s.im = 0 := by
  rw [lap_im, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by rw [h]; ring)
    · exact Or.inl h

/-- **Selberg's bound is over-extremality**: for real `λ`, `λ > spinAxis(D)²` iff `s = spinAxis D + it` with `t ≠ 0`. -/
theorem selberg_iff {D : ℝ} {s : ℂ} (h : (lap D s).im = 0) :
    spinAxis D ^ 2 < (lap D s).re ↔ s.re = spinAxis D ∧ s.im ≠ 0 := by
  rw [lap_re]
  rcases (lap_real_iff D s).1 h with hr | hi
  · rw [hr, sub_self]
    constructor
    · intro hlt
      refine ⟨rfl, fun h0 => ?_⟩
      rw [h0] at hlt
      linarith
    · rintro ⟨-, h0⟩
      have : 0 < s.im ^ 2 := by positivity
      linarith
  · rw [hi]
    constructor
    · intro hlt
      nlinarith [sq_nonneg (s.re - spinAxis D)]
    · rintro ⟨-, h0⟩
      exact absurd rfl h0

/-- **An exceptional eigenvalue is a real `s` off the axis**: for real `λ`, `λ < spinAxis(D)²` iff `Im s = 0` and
`Re s ≠ spinAxis D`. -/
theorem exceptional_iff {D : ℝ} {s : ℂ} (h : (lap D s).im = 0) :
    (lap D s).re < spinAxis D ^ 2 ↔ s.im = 0 ∧ s.re ≠ spinAxis D := by
  rw [lap_re]
  rcases (lap_real_iff D s).1 h with hr | hi
  · rw [hr, sub_self]
    constructor
    · intro hlt
      nlinarith [sq_nonneg s.im]
    · rintro ⟨-, h1⟩
      exact absurd rfl h1
  · rw [hi]
    constructor
    · intro hlt
      refine ⟨rfl, fun h1 => ?_⟩
      rw [h1] at hlt
      linarith
    · rintro ⟨-, h1⟩
      have : 0 < (s.re - spinAxis D) ^ 2 := by
        have : s.re - spinAxis D ≠ 0 := sub_ne_zero.2 h1
        positivity
      linarith

/-- **In Kerr form**: for `λ ≥ 0`, the hole of mass `spinAxis D` and spin `√λ` has no real horizon iff
`spinAxis(D)² < λ`. -/
theorem lap_hole_iff (D : ℝ) {lam : ℝ} (hl : 0 ≤ lam) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta (spinAxis D) (√lam) r ≠ 0) ↔ spinAxis D ^ 2 < lam := by
  have e : ∀ r : ℝ, RH.HeckeHoles.kerrDelta (spinAxis D) (√lam) r = r ^ 2 - (2 * spinAxis D) * r + lam := by
    intro r
    unfold RH.HeckeHoles.kerrDelta
    rw [Real.sq_sqrt hl]
  simp only [e]
  rw [RH.HeckeHoles.quad_no_root_iff]
  constructor <;> intro h <;> nlinarith

/-! ## 2. The two sheets are time reverses exactly on the spin axis -/

/-- **The swapped sheet is the time-reversed sheet iff `Re s = spinAxis D`**: for `τ ≠ 0`,
`e^{−τ((D−1)−s)} = conj e^{−τs}` iff `Re s = spinAxis D`. -/
theorem sheet_time_iff {τ : ℝ} (hτ : τ ≠ 0) (D : ℝ) (s : ℂ) :
    exp (-(τ : ℂ) * (((D - 1 : ℝ) : ℂ) - s)) = (starRingEnd ℂ) (exp (-(τ : ℂ) * s)) ↔ s.re = spinAxis D := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [Complex.norm_conj, Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at hn
    simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, sub_re, sub_im, neg_zero, zero_mul, sub_zero] at hn
    have : τ * ((D - 1) - 2 * s.re) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hτ
    · unfold spinAxis
      linarith
  · intro h
    rw [← Complex.exp_conj, (RH.SpinHalf.reflect_eq_conj_iff D s).2 h]
    congr 1
    simp [map_mul, map_neg, Complex.conj_ofReal]

/-- **On the axis both sheets decay as `e^{−τ·spinAxis D}`**: `‖e^{−τs}‖ = e^{−τ·spinAxis D}`. -/
theorem sheet_decay (τ D : ℝ) {s : ℂ} (h : s.re = spinAxis D) :
    ‖exp (-(τ : ℂ) * s)‖ = Real.exp (-τ * spinAxis D) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, h]
  ring

/-! ## 3. Hilbert–Pólya: a symmetric operator above `spinAxis(D)²` puts `s` on the axis -/

/-- **Hilbert–Pólya with Selberg's bound.** If `λ(s)` is an eigenvalue of a symmetric operator `T` with
`⟪Tv, v⟫ > spinAxis(D)²‖v‖²` for `v ≠ 0`, then `s` is on the spin axis, off the real line, and the sheet swap
`(D − 1) − s` is the time reversal `s̄`. -/
theorem hilbertPolya_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) {D : ℝ}
    (hS : ∀ v : E, v ≠ 0 → spinAxis D ^ 2 * ‖v‖ ^ 2 < RCLike.re (inner ℂ (T v) v)) {s : ℂ}
    (hμ : Module.End.HasEigenvalue T (lap D s)) :
    s.re = spinAxis D ∧ s.im ≠ 0 ∧ ((D - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s := by
  have hreal : (lap D s).im = 0 := by
    have := hT.conj_eigenvalue_eq_self hμ
    exact Complex.conj_eq_iff_im.1 this
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : T v = lap D s • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  have hb := hS v hv0
  rw [hTv, inner_smul_left, inner_self_eq_norm_sq_to_K] at hb
  have hre : RCLike.re ((starRingEnd ℂ) (lap D s) * ((‖v‖ : ℂ) ^ 2)) = (lap D s).re * ‖v‖ ^ 2 := by
    have e : ((‖v‖ : ℂ) ^ 2) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hn : 0 < ‖v‖ ^ 2 := by
    have := norm_pos_iff.2 hv0
    positivity
  have hb' : spinAxis D ^ 2 * ‖v‖ ^ 2 < (lap D s).re * ‖v‖ ^ 2 := lt_of_lt_of_eq hb hre
  have hlt : spinAxis D ^ 2 < (lap D s).re := lt_of_mul_lt_mul_right hb' hn.le
  obtain ⟨h1, h2⟩ := (selberg_iff hreal).1 hlt
  exact ⟨h1, h2, (RH.SpinHalf.reflect_eq_conj_iff D s).2 h1⟩

/-! ## 4. The places: each local factor is a pure phase on the half line -/

/-- **Conjugation turns the `+` chirality at `s` into the `−` chirality at `1 − s` on the half line**: for real `θ`,
`p > 0` and `Re s = ½`, `conj (1 − e^{iθ}p^{−s}) = 1 − e^{−iθ}p^{s−1}` (Hartnoll–Yang eq. 16, 118). -/
theorem chirality_swap {θ p : ℝ} (hp : 0 < p) {s : ℂ} (h : s.re = 1 / 2) :
    (starRingEnd ℂ) (1 - exp (θ * I) * (p : ℂ) ^ (-s)) = 1 - exp (-(θ * I)) * (p : ℂ) ^ (s - 1) := by
  have harg : (p : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hp.le]
    exact Real.pi_ne_zero.symm
  have hconj : (starRingEnd ℂ) ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (s - 1) := by
    have hrefl : ((2 - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s :=
      (RH.SpinHalf.reflect_eq_conj_iff 2 s).2 (by rw [h, (RH.SpinHalf.spinAxis_half 2).2.2])
    have e1 : (starRingEnd ℂ) ((p : ℂ) ^ (-s)) = (p : ℂ) ^ ((starRingEnd ℂ) (-s)) := by
      rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
    rw [e1, map_neg, ← hrefl]
    congr 1
    push_cast
    ring
  rw [map_sub, map_one, map_mul, ← Complex.exp_conj, hconj]
  congr 3
  simp [Complex.conj_ofReal]

/-- **Each place is a pure phase on the half line**: `‖Γ_p(s)‖ = 1`, `Γ_p(s) = (1 − e^{−iθ}p^{s−1})/(1 − e^{iθ}p^{−s})`,
for real `θ`, `Re s = ½` and a non-vanishing denominator. -/
theorem gammaP_phase {θ p : ℝ} (hp : 0 < p) {s : ℂ} (h : s.re = 1 / 2)
    (hd : 1 - exp (θ * I) * (p : ℂ) ^ (-s) ≠ 0) :
    ‖(1 - exp (-(θ * I)) * (p : ℂ) ^ (s - 1)) / (1 - exp (θ * I) * (p : ℂ) ^ (-s))‖ = 1 := by
  rw [← chirality_swap hp h, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hd)]

/-! ## 5. ζ: RH is Selberg's bound at the zeros -/

/-- The record's Casimir is `lap 2`. -/
theorem casimir_eq_lap (s : ℂ) : RH.Thesis.GraphCasimir.casimir s = lap 2 s := by
  unfold RH.Thesis.GraphCasimir.casimir lap
  push_cast
  ring

/-- **RH is Selberg's bound at the zeros**: RH iff every nontrivial zero has `λ = s(1 − s)` real and `≥ spinAxis(2)² = ¼`
(through `RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter_vendored`). -/
theorem rh_iff_selberg_zeros :
    RH.Thesis.RiemannHypothesis ↔
      ∀ s : ℂ, RH.Thesis.IsNontrivialZero s → (lap 2 s).im = 0 ∧ spinAxis 2 ^ 2 ≤ (lap 2 s).re := by
  rw [RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter_vendored, (RH.SpinHalf.spinAxis_half 2).2.2]
  simp only [casimir_eq_lap]
  norm_num

/-- **With RH, every nontrivial zero is a hole of mass ½ at or past extremal, and its sheet swap is time reversal**:
`λ = ¼ + γ²` and `1 − ρ = ρ̄`. -/
theorem zeros_time_reversal (hRH : RH.Thesis.RiemannHypothesis) {ρ : ℂ} (hρ : RH.Thesis.IsNontrivialZero ρ) :
    (lap 2 ρ).im = 0 ∧ (lap 2 ρ).re = 1 / 4 + ρ.im ^ 2 ∧ ((2 - 1 : ℝ) : ℂ) - ρ = (starRingEnd ℂ) ρ := by
  have h := hRH ρ hρ
  have hax : ρ.re = spinAxis 2 := by rw [h, (RH.SpinHalf.spinAxis_half 2).2.2]
  refine ⟨(lap_real_iff 2 ρ).2 (Or.inl hax), ?_, (RH.SpinHalf.reflect_eq_conj_iff 2 ρ).2 hax⟩
  rw [lap_re, hax, sub_self, (RH.SpinHalf.spinAxis_half 2).2.2]
  ring

/-! ## 6. The seam -/

/-- **Selberg, the half and Hilbert–Pólya.**
- `λ = s(D − 1 − s)` is the hole of mass `spinAxis D` with horizons `s`, `(D − 1) − s`.
- For real `λ`, Selberg's bound `λ > spinAxis(D)²` is over-extremality, `s` on the axis off the real line.
- The sheets `e^{−τ((D−1)−s)}`, `e^{−τs}` are time reverses iff `Re s = spinAxis D`.
- A symmetric operator above `spinAxis(D)²` has every eigenvalue's `s` on the axis, swap = time reversal.
- Each local factor is a pure phase on the half line.
- RH iff Selberg's bound at every zero of `ζ`. -/
theorem selberg_half :
    (∀ (D : ℝ) (s r : ℂ), r ^ 2 - 2 * (spinAxis D : ℂ) * r + lap D s = (r - s) * (r - (((D - 1 : ℝ) : ℂ) - s))) ∧
      (∀ {D : ℝ} {s : ℂ}, (lap D s).im = 0 → (spinAxis D ^ 2 < (lap D s).re ↔ s.re = spinAxis D ∧ s.im ≠ 0)) ∧
      (∀ {τ : ℝ}, τ ≠ 0 → ∀ (D : ℝ) (s : ℂ),
        (exp (-(τ : ℂ) * (((D - 1 : ℝ) : ℂ) - s)) = (starRingEnd ℂ) (exp (-(τ : ℂ) * s)) ↔ s.re = spinAxis D)) ∧
      (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E}, T.IsSymmetric → ∀ {D : ℝ},
        (∀ v : E, v ≠ 0 → spinAxis D ^ 2 * ‖v‖ ^ 2 < RCLike.re (inner ℂ (T v) v)) → ∀ {s : ℂ},
          Module.End.HasEigenvalue T (lap D s) →
            s.re = spinAxis D ∧ s.im ≠ 0 ∧ ((D - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s) ∧
      (∀ {θ p : ℝ}, 0 < p → ∀ {s : ℂ}, s.re = 1 / 2 → 1 - exp (θ * I) * (p : ℂ) ^ (-s) ≠ 0 →
        ‖(1 - exp (-(θ * I)) * (p : ℂ) ^ (s - 1)) / (1 - exp (θ * I) * (p : ℂ) ^ (-s))‖ = 1) ∧
      (RH.Thesis.RiemannHypothesis ↔
        ∀ s : ℂ, RH.Thesis.IsNontrivialZero s → (lap 2 s).im = 0 ∧ spinAxis 2 ^ 2 ≤ (lap 2 s).re) :=
  ⟨lap_horizons, fun h => selberg_iff h, fun hτ D s => sheet_time_iff hτ D s,
    fun hT _ hS _ hμ => hilbertPolya_half hT hS hμ, fun hp _ h hd => gammaP_phase hp h hd, rh_iff_selberg_zeros⟩

end RH.SelbergHalf
