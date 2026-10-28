import OAI.Bridge.LeeYangPrimes

/-!
# The QED Wilson time kernel is the Hecke pencil at 2, and its metric is Ramanujan (2026-10-22)

Thesis source: `thesis_final/10_sm_lagrangian/review_checks_2026-10-04/D4_TEMPORAL_TRANSFER_AND_IHARA.md` (Tom's
construction, 2026-10-05) and Ch11's Hecke/Grassmann identity (`11_qm_brandt_arithmetic/chapter.md`, the path integral as
the Grassmann determinant of the doubled Satake spectrum). Summing the 24 root hops of the r = 3 D4 Wilson kernel at zero
spatial momentum gives the two time components `K₊(z) = μ + 3 − z − 2z⁻¹`, `K₋(z) = μ + 3 − 2z − z⁻¹`. Each is the
Hecke pencil `p_λ(z) = 1 − λz + 2z²`, `λ = 3 + μ`. Here it is put on the Bridge's site polynomial:

* `kernel_minus`, `kernel_plus` (**proved**): `K₋(z) = −z⁻¹ p_λ(z)`, `K₊(z) = −z p_λ(z⁻¹)`.
* `pencil_eq_heckePoly` (**proved**): at `z = 2^{−s}` the pencil is `PhotonRenorm.heckePoly λ 2 s`, the site polynomial of
  `LeeYangPrimes` at the prime 2.
* `pencil_massless` (**proved**): at `μ = 0` it is the photon factor, `heckePoly 3 2 = photonPoly 2 = (1 − 2^{−s})(1 − 2·2^{−s})`
  (the Eisenstein / Ward factor, poles of `ζ(s)ζ(s − 1)` at `s = 0, 1`). At `μ = −3` it is the CM factor
  `heckePoly 0 2` inside the photon target's `E`.
* `transfer_metric`, `det_metric` (**proved**): the companion transfer `T_λ` preserves `M_λ` up to the Hecke norm,
  `T_λᵀ M_λ T_λ = 2 M_λ`, with `det M_λ = (8 − λ²)/4`.
* `ramanujan_of_metric` (**proved**): if `det M_λ ≥ 0` (the metric is positive semidefinite, `M₀₀ = 1`), then `λ² ≤ 8 = 4·2`
  and the site is zero-free on `Re s > ½` (`heckePoly_ne_zero`). The QED metric's positivity **is** Ramanujan at 2.
* `photon_metric_indefinite` (**proved**): at the photon, `λ = 3`, `det M₃ = −1/4 < 0`. The massless kernel is the one
  indefinite (Lorentzian) direction: the photon sits outside the Ramanujan range, as `a_2 = 1 + 2` for the Eisenstein series.

What it does and does not reach: this is a per-prime statement. It is the base case of the Lee–Yang induction
(`LeeYangPrimes.site`, `prod_sites`) in QED form, and like it, it does not by itself give the strip.
-/

namespace OAI

noncomputable section
open Complex

namespace Bridge.WilsonPencil
open Bridge.PhotonRenorm

/-- The Hecke pencil `p_λ(z) = 1 − λz + 2z²`. -/
def pencil (l z : ℂ) : ℂ := 1 - l * z + 2 * z ^ 2

/-- `K₋(z) = −z⁻¹ p_λ(z)`, `λ = 3 + μ`. -/
theorem kernel_minus (μ z : ℂ) (hz : z ≠ 0) : μ + 3 - 2 * z - z⁻¹ = -z⁻¹ * pencil (3 + μ) z := by
  unfold pencil; field_simp; ring

/-- `K₊(z) = −z p_λ(z⁻¹)`. -/
theorem kernel_plus (μ z : ℂ) (hz : z ≠ 0) : μ + 3 - z - 2 * z⁻¹ = -z * pencil (3 + μ) z⁻¹ := by
  unfold pencil; field_simp; ring

/-- At `z = 2^{−s}` the pencil is the Bridge's site polynomial at 2. -/
theorem pencil_eq_heckePoly (l : ℝ) (s : ℂ) : pencil l ((2 : ℂ) ^ (-s)) = heckePoly l 2 s := by
  unfold pencil heckePoly; push_cast; ring

/-- At zero mass the pencil is the photon factor at 2. -/
theorem pencil_massless (s : ℂ) :
    pencil 3 ((2 : ℂ) ^ (-s)) = (1 - (2 : ℂ) ^ (-s)) * (1 - 2 * (2 : ℂ) ^ (-s)) := by
  unfold pencil; ring

theorem pencil_massless_photonPoly (s : ℂ) : pencil 3 ((2 : ℂ) ^ (-s)) = photonPoly 2 s := by
  rw [pencil_massless, photonPoly_eq]
  push_cast
  ring

/-- The companion transfer `T_λ`. -/
def T (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![l, -2; 1, 0]

/-- Its invariant metric `M_λ`. -/
def M (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -l / 2; -l / 2, 2]

/-- **`T_λᵀ M_λ T_λ = 2 M_λ`.** -/
theorem transfer_metric (l : ℝ) : (T l).transpose * M l * T l = (2 : ℝ) • M l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem det_metric (l : ℝ) : (M l).det = (8 - l ^ 2) / 4 := by
  simp [M, Matrix.det_fin_two]; ring

/-- **The QED metric's positivity is Ramanujan at 2**, so the site is zero-free on `Re s > ½`. -/
theorem ramanujan_of_metric {l : ℝ} (h : 0 ≤ (M l).det) {s : ℂ} (hs : 1 / 2 < s.re) :
    heckePoly l 2 s ≠ 0 := by
  rw [det_metric] at h
  exact heckePoly_ne_zero (by norm_num) (by push_cast; linarith) hs

/-- **The photon is the indefinite direction:** `det M₃ = −1/4`. -/
theorem photon_metric_indefinite : (M 3).det = -1 / 4 ∧ (M 3).det < 0 := by
  rw [det_metric]; constructor <;> norm_num

end Bridge.WilsonPencil

end

end OAI

#print axioms OAI.Bridge.WilsonPencil.kernel_minus
#print axioms OAI.Bridge.WilsonPencil.transfer_metric
#print axioms OAI.Bridge.WilsonPencil.ramanujan_of_metric
#print axioms OAI.Bridge.WilsonPencil.pencil_massless_photonPoly
