-- VENDORED from intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean@f555487d8 (whole file; commit f555487d8, plans 2026-11-22/hecke touch: ErgoBand): the module laid out at Gate A as Plans.Nov22.ErgoBand, minus the
-- declarations frozen in ['Def_U64_ErgoBand'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov22.HeckeTouch
import Vendor.Nov21.TowerDoors
import Definitions.Def_U64_ErgoBand
import Definitions.Def_U64_TowerDoors

/-!
# ErgoBand — the critical strip is the band between the real angles and the touch, and the tower leaves it empty

A point `s` read at the prime `q` has the Hecke pair `q^{s−½} + q^{½−s} = 2 cosh((s − ½) log q)`, the complex angle
`i (s − ½) log q`, whose imaginary part is `(Re s − ½) log q`. Against the touch angle `touch (q + 1) = ½ log q`:

* `line_iff_real_angle`: `Re s = ½` exactly when that imaginary part is `0` (the real angles);
* `strip_iff_inside_touch`: `0 < Re s < 1` exactly when it is strictly inside the touch (the band, the ergoregion);
* `edge_iff_touch`, `pole_at_touch`: `Re s ∈ {0, 1}` exactly at the touch, and the pole `s = 1` is there.

On the family side, under the bound of Ramanujan:

* `eigen_mass_identity`: `(λ − (q + 1)) Σ m v = 0` for every eigenvector (the Hecke operator is symmetric for the masses);
* `page_spectrum_dichotomy`: every eigenvalue is the photon's `q + 1` (at the touch) or has `|λ| ≤ 2√q` (a real angle);
* `tower_ergoregion_empty`: the same on every layer of a tower: no eigenvalue of any page lies in the band.
-/

set_option autoImplicit false

namespace RH.ErgoBand

open YangMills RH.TouchStep RH.TowerDoors RH.HeckeTouch




theorem touch_eq_half_log {q : ℕ} (hq : 1 < q) : touch ((q : ℝ) + 1) = Real.log q / 2 := by
  have h1 : (1 : ℝ) < q := by exact_mod_cast hq
  rw [touch_eq (by linarith : (2 : ℝ) < (q : ℝ) + 1), add_sub_cancel_right]

theorem log_pos'_vendored {q : ℕ} (hq : 1 < q) : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)

/-- **The critical line is the real angles**: `Re s = ½` iff the Hecke angle's imaginary part is `0`. -/
theorem line_iff_real_angle_vendored {q : ℕ} (hq : 1 < q) (σ : ℝ) : imAngle q σ = 0 ↔ σ = 1 / 2 := by
  unfold imAngle
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h (log_pos'_vendored hq).ne'
  · intro h; rw [h]; ring

/-- **The critical strip is the band inside the touch**: `0 < Re s < 1` iff `|(Re s − ½) log q| < touch (q + 1)`. -/
theorem strip_iff_inside_touch {q : ℕ} (hq : 1 < q) (σ : ℝ) :
    (0 < σ ∧ σ < 1) ↔ |imAngle q σ| < touch ((q : ℝ) + 1) := by
  have hl := log_pos'_vendored hq
  rw [touch_eq_half_log hq]
  unfold imAngle
  rw [abs_mul, abs_of_pos hl]
  constructor
  · rintro ⟨h0, h1⟩
    have : |σ - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    nlinarith
  · intro h
    have : |σ - 1 / 2| < 1 / 2 := by
      by_contra hc
      push Not at hc
      nlinarith
    obtain ⟨a, b⟩ := abs_lt.1 this
    exact ⟨by linarith, by linarith⟩

/-- **The strip's edges are at the touch**: `|(Re s − ½) log q| = touch (q + 1)` iff `Re s = 0` or `Re s = 1`. -/
theorem edge_iff_touch {q : ℕ} (hq : 1 < q) (σ : ℝ) :
    |imAngle q σ| = touch ((q : ℝ) + 1) ↔ σ = 0 ∨ σ = 1 := by
  have hl := log_pos'_vendored hq
  rw [touch_eq_half_log hq]
  unfold imAngle
  rw [abs_mul, abs_of_pos hl]
  constructor
  · intro h
    have : |σ - 1 / 2| = 1 / 2 := by
      have := mul_right_cancel₀ hl.ne' (h.trans (by ring : Real.log q / 2 = 1 / 2 * Real.log q))
      exact this
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 this with h1 | h1
    · right; linarith
    · left; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num [abs_of_pos, abs_of_neg] <;> ring

/-- **The pole is at the touch**: at `s = 1` the Hecke angle's imaginary part is the touch angle. -/
theorem pole_at_touch {q : ℕ} (hq : 1 < q) : imAngle q 1 = touch ((q : ℝ) + 1) := by
  rw [touch_eq_half_log hq]; unfold imAngle; ring

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The Hecke operator is symmetric for the masses**: for every eigenvector, `(λ − (q + 1)) Σ m v = 0`. -/
theorem eigen_mass_identity_vendored (v : ι → ℝ) (lam : ℝ) (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) :
    (lam - ((F.q : ℝ) + 1)) * ∑ i, F.mass i * v i = 0 := by
  have h1 : ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * v j = lam * ∑ i, F.mass i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hv i]; ring
  have h2 : ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * v j = ((F.q : ℝ) + 1) * ∑ j, F.mass j * v j := by
    have e : ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * v j = ∑ j, ∑ i, F.mass i * ((F.count i j : ℝ) * v j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : ∑ i, (F.count j i : ℝ) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward j
    calc ∑ i, F.mass i * ((F.count i j : ℝ) * v j) = ∑ i, F.mass j * v j * (F.count j i : ℝ) :=
          Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, F.balance i j]; ring
      _ = F.mass j * v j * ∑ i, (F.count j i : ℝ) := by rw [Finset.mul_sum]
      _ = ((F.q : ℝ) + 1) * (F.mass j * v j) := by rw [hw]; ring
  rw [sub_mul]
  linarith

/-- **No eigenvalue in the band**: under Ramanujan, every eigenvalue is the photon's `q + 1` (at the touch) or has
`|λ| ≤ 2√q` (a real angle). -/
theorem page_spectrum_dichotomy_vendored (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hne : v ≠ 0) :
    lam = (F.q : ℝ) + 1 ∨ |lam| ≤ 2 * Real.sqrt F.q := by
  rcases mul_eq_zero.1 (eigen_mass_identity_vendored F v lam hv) with h | h
  · left; linarith
  · right; exact cusp_abs_le_vendored F hram v lam hv h hne

/-- **The tower's ergoregion is empty on every layer**: every eigenvalue of every page of a tower at `q` is `q + 1` or has
`|λ| ≤ 2√q`. -/
theorem tower_ergoregion_empty_vendored {q : ℕ} (T : Tower q) (n : ℕ) (v : T.ι n → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, ((T.page n).count i j : ℝ) * v j = lam * v i) (hne : v ≠ 0) :
    lam = (q : ℝ) + 1 ∨ |lam| ≤ 2 * Real.sqrt q := by
  have h := page_spectrum_dichotomy_vendored (T.page n) (T.ramanujan n) v lam hv hne
  rw [T.page_q n] at h
  exact h

end RH.ErgoBand

#print axioms RH.ErgoBand.line_iff_real_angle_vendored
#print axioms RH.ErgoBand.strip_iff_inside_touch
#print axioms RH.ErgoBand.edge_iff_touch
#print axioms RH.ErgoBand.pole_at_touch
#print axioms RH.ErgoBand.eigen_mass_identity_vendored
#print axioms RH.ErgoBand.page_spectrum_dichotomy_vendored
#print axioms RH.ErgoBand.tower_ergoregion_empty_vendored
