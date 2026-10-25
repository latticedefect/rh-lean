/-
# AnnihilatorLine — the on-line band bound (polynomial-dressed)

Piece C2 of the ANNIHILATOR KNIFE (ledger 2026-07-11; continues Piece B,
`Annihilator.lean`). On the critical line `ρ = ½ + iγ`, `(ρ − ½)² = −γ²`
is REAL, so the annihilator's dressing polynomial
`Prs(ρ) = Π((ρ−½)² − r)((ρ−½)² − r̄)` collapses termwise to a norm-square
`‖(ρ−½)² − r‖²` — real and nonnegative — and the base window's own
on-line transform is already real (`mellinWindow_critical`: the value is
the cosine transform, a real cast). Two reals multiply to a real, so the
DRESSED transform stays real on the line; its square (`zeroTransform_sq`)
then has nonnegative real part. Consequence for the knife: on-line zeros
contribute nonnegatively to the dressed r-sum — they cannot fight the
`r < −t` sign the knife needs off the line, only help it.
-/
import RiemannHypothesis.Annihilator
import RiemannHypothesis.KnifeConstruction

namespace RiemannHypothesis.AnnihilatorLine

open RiemannHypothesis.Annihilator
open RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis

/-! ## Algebraic scaffolding: reality is closed under list-product and mul -/

/-- Two complex numbers with vanishing imaginary part multiply to a
number with vanishing imaginary part. -/
private theorem mul_im_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]

/-- The product of a list of complex numbers, each with vanishing
imaginary part, has vanishing imaginary part. -/
private theorem list_prod_im_zero : ∀ {l : List ℂ},
    (∀ z ∈ l, z.im = 0) → l.prod.im = 0
  | [], _ => by simp
  | z :: l, h => by
      rw [List.prod_cons]
      exact mul_im_zero (h z List.mem_cons_self)
        (list_prod_im_zero (fun w hw => h w (List.mem_cons_of_mem z hw)))

/-! ## The polynomial factor is real on the line -/

/-- On the critical line `ρ = ½ + iγ`, `(ρ − ½)² = (γI)² = −γ²` is a
fixed point of conjugation (real), so each quartic annihilator factor
`(s − r)(s − r̄) = (s − r)·conj(s − r) = ‖s − r‖²` is real
(`Complex.mul_conj`). -/
private theorem quartic_factor_im_zero (r : ℂ) (γ : ℝ) :
    (((1 / 2 + (γ : ℂ) * Complex.I - 1 / 2) ^ 2 - r) *
        ((1 / 2 + (γ : ℂ) * Complex.I - 1 / 2) ^ 2
          - (starRingEnd ℂ) r)).im = 0 := by
  have hx : (1 / 2 + (γ : ℂ) * Complex.I - 1 / 2) = (γ : ℂ) * Complex.I := by
    ring
  rw [hx]
  have hconjx : (starRingEnd ℂ) (((γ : ℂ) * Complex.I) ^ 2)
      = ((γ : ℂ) * Complex.I) ^ 2 := by
    rw [map_pow, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hstep : (((γ : ℂ) * Complex.I) ^ 2 - r) *
        (((γ : ℂ) * Complex.I) ^ 2 - (starRingEnd ℂ) r)
      = (((γ : ℂ) * Complex.I) ^ 2 - r) *
          (starRingEnd ℂ) (((γ : ℂ) * Complex.I) ^ 2 - r) := by
    rw [map_sub, hconjx]
  rw [hstep, Complex.mul_conj]
  exact Complex.ofReal_im _

/-! ## The dressed transform stays real on the line -/

/-- **On-line harmlessness**: the annihilator-dressed transform stays
REAL on the critical line — `Prs` real there (each quartic factor
collapses to a norm-square, `quartic_factor_im_zero`) times the base
window's on-line reality (`mellinWindow_critical`: the value is the
cosine transform, a real cast). -/
theorem dressed_online_real {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (γ : ℝ) :
    (mellinWindow (annihilatorOp rs g) (1 / 2 + (γ : ℂ) * Complex.I)).im
      = 0 := by
  rw [mellinWindow_annihilatorOp hg rs]
  refine mul_im_zero ?_ ?_
  · refine list_prod_im_zero ?_
    intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact quartic_factor_im_zero r γ
  · rw [mellinWindow_critical x g hg γ]
    exact Complex.ofReal_im _

/-! ## Consequence: the on-line dressed term is nonnegative -/

/-- **Dressed on-line band bound**: the on-line term contributes
NONNEGATIVELY — `zeroTransform_sq` writes it as the square of a
real-on-line quantity (`dressed_online_real`), whose real part is
`(Re z)² ≥ 0`. On-line zeros can only help the knife's `r < −t` sign,
never fight it. -/
theorem dressed_online_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (γ : ℝ) :
    0 ≤ (zeroTransform (annihilatorOp rs g)
      (1 / 2 + (γ : ℂ) * Complex.I)).re := by
  rw [zeroTransform_sq x (annihilatorOp rs g) (isWindow_annihilatorOp hg rs)]
  have him := dressed_online_real hg rs γ
  set z := mellinWindow (annihilatorOp rs g) (1 / 2 + (γ : ℂ) * Complex.I)
  have hre : (z ^ 2).re = z.re ^ 2 := by
    rw [sq, Complex.mul_re, him]; ring
  rw [hre]
  exact sq_nonneg _

/-! ## The quantitative on-line band bound: polynomial × Gaussian -/

/-- **Dressed on-line band bound (polynomial × Gaussian, quantitative)**:
for the detuned resonant window family (`KnifeConstruction.detunedWindow`),
the annihilator-dressed transform at any point — in particular on the
critical line, `ρ = ½ + iγ` — is bounded by the dressing polynomial's norm
times the base family's Gaussian-plus-cutoff envelope
(`mellinWindow_detunedWindow_norm_le`, itself `mellinWindow_cosGaussWin_norm_le`
+ `mellinWindow_detunedWindow_cutoff_bound` by the triangle inequality): the
annihilator adds ONLY the polynomial prefactor, no new analytic content, via
`mellinWindow_annihilatorOp` and multiplicativity of the norm. -/
theorem dressed_online_band_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a)
    (rs : List ℂ) (ρ : ℂ) :
    ‖mellinWindow (annihilatorOp rs (detunedWindow a μ x hx)) ρ‖
      ≤ ‖(rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
            * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod‖ *
        (Real.sqrt (Real.pi / a) *
            (Real.exp (((ρ.re - 1 / 2) ^ 2 - (ρ.im + μ) ^ 2) / (4 * a))
              + Real.exp (((ρ.re - 1 / 2) ^ 2 - (ρ.im - μ) ^ 2) / (4 * a)))
          + ∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn < |w|},
              Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1 / 2) * w)) := by
  rw [mellinWindow_annihilatorOp (detunedWindow_isWindow a μ x hx) rs, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mellinWindow_detunedWindow_norm_le a μ x hx ha ρ) (norm_nonneg _)

end RiemannHypothesis.AnnihilatorLine
