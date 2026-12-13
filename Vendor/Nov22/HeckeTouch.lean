-- VENDORED from intake/raw/plans_2026-11-22/hecke_touch/HeckeTouch.lean@7bb6abe26 (whole file; commit 7bb6abe26, plans 2026-11-22/hecke touch: HeckeTouch): the module laid out at Gate A as Plans.Nov22.HeckeTouch, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov17.LatticeClasses
import Vendor.Whole.Nov16.TouchStep
import Definitions.Def_U64_LatticeClasses

/-!
# HeckeTouch — Hecke frequencies at the ergospheres' touch

On any family of half-step lattices (`YangMills.HalfStepFamily`: `q + 1` half-steps from every class, `ward`; counts
symmetric for the masses, `balance`), with the touch angle of the record's Kerr rung (`RH.TouchStep.touch`,
`touch (q + 1) = ½ log q`):

* `photon_eigen`, `photon_at_touch`, `photon_imaginary_angle`: the photon (the constant vector) has Hecke value
  `q + 1 = 2√q cosh(touch (q + 1)) = 2√q cos(i · touch (q + 1))`: its frequency is the imaginary angle of the touch.
* Under the family's Ramanujan bound (`HalfStepFamily.Ramanujan`, a hypothesis; at every prime level it is the record's
  `RH.FLTRamanujan.Levels.ramanujan_every_level` on its named FLT inputs):
  * `cusp_sq_le`, `cusp_abs_le`, `cusp_real_angle`: every mass-zero (photon-free) eigenvalue has `|λ| ≤ 2√q`, and is
    `2√q cos θ` at a real angle `θ`;
  * `cusp_gap_to_touch`: it stays below the touch by at least `2√q (cosh(touch) − 1) = (√q − 1)²`, a positive gap
    (`touch_gap_pos`);
  * `touch_only_photon`: an eigenvector whose value reaches the touch is not photon-free.
* `touch_pow`: `touch (q^k + 1) = k · touch (q + 1)`: the touch of the rung of `q^k` is `k` times the touch of `q`.
-/

set_option autoImplicit false

namespace RH.HeckeTouch

open YangMills RH.TouchStep

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- The touch angle of the rung `q + 1` is `½ log q`, positive for `q > 1`. -/
theorem touch_q (hq : 1 < F.q) : touch ((F.q : ℝ) + 1) = Real.log F.q / 2 := by
  have h1 : (1 : ℝ) < F.q := by exact_mod_cast hq
  rw [touch_eq (by linarith : (2 : ℝ) < (F.q : ℝ) + 1), add_sub_cancel_right]

theorem touch_q_pos (hq : 1 < F.q) : 0 < touch ((F.q : ℝ) + 1) := by
  rw [touch_q F hq]
  have : (1 : ℝ) < F.q := by exact_mod_cast hq
  have := Real.log_pos this
  linarith

/-- **The photon's Hecke value**: the constant vector has value `q + 1` (`ward`). -/
theorem photon_eigen_vendored (i : ι) : ∑ j, (F.count i j : ℝ) * 1 = (F.q : ℝ) + 1 := by
  simp only [mul_one]
  exact_mod_cast F.ward i

/-- **The photon sits at the touch**: `q + 1 = 2√q cosh(touch (q + 1))`. On the proof path it is the Hecke value at which
the ergosurfaces of the rung meet. -/
theorem photon_at_touch (hq : 1 < F.q) :
    (F.q : ℝ) + 1 = 2 * Real.sqrt F.q * Real.cosh (touch ((F.q : ℝ) + 1)) := by
  have h := touch_equation hq
  linarith

/-- **The photon's frequency is the imaginary touch angle**: `q + 1 = 2√q cos(i · touch (q + 1))`. -/
theorem photon_imaginary_angle (hq : 1 < F.q) :
    (((F.q : ℝ) + 1 : ℝ) : ℂ) = 2 * (Real.sqrt F.q : ℂ) * Complex.cos ((touch ((F.q : ℝ) + 1) : ℂ) * Complex.I) := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  exact_mod_cast photon_at_touch F hq

/-- **Ramanujan on a photon-free eigenvector**: `λ² ≤ 4q`. -/
theorem cusp_sq_le_vendored (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    lam ^ 2 ≤ 4 * F.q := by
  have h := hram v hperp
  simp only [hv, mul_pow] at h
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hne (funext h')
  have hpos : 0 < ∑ i, F.mass i * v i ^ 2 :=
    Finset.sum_pos' (fun b _ => mul_nonneg (F.mass_pos b).le (sq_nonneg _))
      ⟨a, Finset.mem_univ _, mul_pos (F.mass_pos a) (by positivity)⟩
  have e : ∑ i, F.mass i * (lam ^ 2 * v i ^ 2) = lam ^ 2 * ∑ i, F.mass i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- **A photon-free Hecke value is at most `2√q`.** -/
theorem cusp_abs_le_vendored (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    |lam| ≤ 2 * Real.sqrt F.q := by
  have h := Real.abs_le_sqrt (cusp_sq_le_vendored F hram v lam hv hperp hne)
  have e : Real.sqrt (4 * (F.q : ℝ)) = 2 * Real.sqrt F.q := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [e] at h

/-- **A photon-free Hecke frequency is a real angle**: `λ = 2√q cos θ` for a real `θ`. On the proof path it is the
cusp side of the touch: at real angles the ergosurfaces never meet. -/
theorem cusp_real_angle_vendored (hq : 0 < F.q) (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt F.q * Real.cos θ := by
  have h := cusp_abs_le_vendored F hram v lam hv hperp hne
  have hs : 0 < 2 * Real.sqrt F.q := by
    have : (0 : ℝ) < F.q := by exact_mod_cast hq
    positivity
  refine ⟨Real.arccos (lam / (2 * Real.sqrt F.q)), ?_⟩
  rw [Real.cos_arccos]
  · field_simp
  · rw [le_div_iff₀ hs]; linarith [neg_abs_le lam]
  · rw [div_le_iff₀ hs]; linarith [le_abs_self lam]

/-- **The gap to the touch is positive**: `2√q (cosh(touch (q + 1)) − 1) = (√q − 1)² > 0`. -/
theorem touch_gap_pos (hq : 1 < F.q) :
    2 * Real.sqrt F.q * (Real.cosh (touch ((F.q : ℝ) + 1)) - 1) = (Real.sqrt F.q - 1) ^ 2 ∧
      0 < (Real.sqrt F.q - 1) ^ 2 := by
  have h := photon_at_touch F hq
  have hs : Real.sqrt F.q ^ 2 = F.q := Real.sq_sqrt (Nat.cast_nonneg _)
  have h1 : (1 : ℝ) < Real.sqrt F.q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hq)
  refine ⟨by nlinarith, by nlinarith⟩

/-- **A photon-free Hecke value stays below the touch by the gap**:
`2√q (cosh(touch (q + 1)) − 1) ≤ 2√q cosh(touch (q + 1)) − |λ|`, and that gap is `(√q − 1)² > 0`. On the proof path it is
the distance between the cusp frequencies and the touch, the same as the Kerr hole's distance from extremality. -/
theorem cusp_gap_to_touch (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    2 * Real.sqrt F.q * (Real.cosh (touch ((F.q : ℝ) + 1)) - 1)
      ≤ 2 * Real.sqrt F.q * Real.cosh (touch ((F.q : ℝ) + 1)) - |lam| := by
  have h := cusp_abs_le_vendored F hram v lam hv hperp hne
  linarith

/-- **Only the photon reaches the touch**: under Ramanujan, an eigenvector whose value has `|λ| = 2√q cosh(touch)` has
nonzero weighted sum (it is not photon-free). -/
theorem touch_only_photon (hq : 1 < F.q) (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hne : v ≠ 0)
    (htouch : |lam| = 2 * Real.sqrt F.q * Real.cosh (touch ((F.q : ℝ) + 1))) : ∑ i, F.mass i * v i ≠ 0 := by
  intro hperp
  have h := cusp_abs_le_vendored F hram v lam hv hperp hne
  have hc : 1 < Real.cosh (touch ((F.q : ℝ) + 1)) := Real.one_lt_cosh.2 (touch_q_pos F hq).ne'
  have hs : 0 < Real.sqrt F.q := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < F.q))
  nlinarith

/-- **The touch of a power**: `touch (q^k + 1) = k · touch (q + 1)` for `q > 1`, `k ≥ 1`. -/
theorem touch_pow {q : ℕ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    touch (((q ^ k : ℕ) : ℝ) + 1) = k * touch ((q : ℝ) + 1) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hqk : (1 : ℝ) < ((q ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_lt_pow (by omega) hq
  rw [touch_eq (by linarith), touch_eq (by linarith)]
  simp only [add_sub_cancel_right]
  push_cast
  rw [Real.log_pow]
  ring

end RH.HeckeTouch

#print axioms RH.HeckeTouch.photon_eigen_vendored
#print axioms RH.HeckeTouch.photon_at_touch
#print axioms RH.HeckeTouch.photon_imaginary_angle
#print axioms RH.HeckeTouch.cusp_sq_le_vendored
#print axioms RH.HeckeTouch.cusp_abs_le_vendored
#print axioms RH.HeckeTouch.cusp_real_angle_vendored
#print axioms RH.HeckeTouch.touch_gap_pos
#print axioms RH.HeckeTouch.cusp_gap_to_touch
#print axioms RH.HeckeTouch.touch_only_photon
#print axioms RH.HeckeTouch.touch_pow
