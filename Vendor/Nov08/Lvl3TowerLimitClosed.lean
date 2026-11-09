-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/TowerLimitClosed.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module TowerLimitClosed): the module laid out at Gate A as Plans.Nov08.Lvl3TowerLimitClosed, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3WeilForm

-- PORT (2026-11-08): the declarations of RiemannHypothesis.TowerLimitClosed that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/TowerLimitClosed.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RiemannHypothesis.TowerLimitClosed
open Filter Topology
/-- **The comb does not grow.** Raising the truncation level from `x` to
`y ≥ x` adds no prime teeth to a level-`x` window's comb: every new tooth
`n` has `log n > log x`, and the window's own support kills its
autocorrelation there (`autocorr_eq_zero_of_window`). -/
theorem primeComb_eq_of_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ}
    (hg : IsWindow x g) : primeComb y g = primeComb x g := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hxy)) ?_).symm
  intro n hn hn'
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hlt : ⌊x⌋₊ < n := by
    by_contra hcon
    exact hn' (Finset.mem_Icc.mpr ⟨hn1, Nat.not_lt.mp hcon⟩)
  have hxn : x < (n : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  have hlogx : Real.log x < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hxn
  have habs : Real.log x < |Real.log (n : ℝ)| := lt_of_lt_of_le hlogx (le_abs_self _)
  rw [autocorr_eq_zero_of_window x hx g hg _ habs, mul_zero]
/-- **Level independence of the truncated Weil form.** On a fixed level-`x`
window the form is the same at every level `y ≥ x` — the truncation `n ≤ x`
is exact, forced by the window, not by the level. -/
theorem weilForm_eq_of_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ}
    (hg : IsWindow x g) : weilForm y g = weilForm x g := by
  simp only [weilForm, primeComb_eq_of_le hx hxy hg]
end RiemannHypothesis.TowerLimitClosed
