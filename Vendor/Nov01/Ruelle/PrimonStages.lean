-- VENDORED from intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean@3fa75e06 (whole file; commit 3fa75e06, rh_of_primon_stages): the module laid out at Gate A as Plans.Nov01.Ruelle.PrimonStages, minus the
-- declarations frozen in [], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData', 'RHClose.PrimonFerromagnet': 'RH.Ruelle.PrimonFerromagnet'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit35. Do not edit; regenerate.
import Vendor.Nov01.Ruelle.PrimonFerromagnet
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Theorems.Thm_RH_Ruelle_NSpinFull_ruelle_core

/-!
# PrimonStages — the primon ferromagnet in both coordinates, and the sealed s-plane Hurwitz door with COUPLED stages

New glue (this folder, 2026-11-01).  Stands on `RHClose.PrimonFerromagnet` (thesis, ported in this folder: `primeFugacity`,
`primonZ`, `primonZ_ne_zero_of_half_lt_re_vendored`, `primonZ_zero_re_vendored`), `RH.ConnectRuelle.wZ` / `wFug` (this folder), and the sealed
`RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`.

* `primeFugacity_eq_wFug_vendored`: with `ω_i = log p_i`, `σ = 1`, and `t = i (s - 1/2)`, the prime fugacity `p_i^{1/2 - s}` IS the
  t-plane fugacity `e^{i σ ω_i t}`.  So `primonZ` (s-plane, zeros on `Re s = 1/2`) and `wZ` (t-plane, zeros real) are the same
  function in two coordinates, up to the nowhere-zero phase.
* `rh_of_primon_stages_vendored`: the sealed s-plane Hurwitz door fed by COUPLED stages `primonZ (n k) (J k) (β k) (p k)` (zero-free on
  `Re s > 1/2` by `ruelle_core`, for any real symmetric `J ≥ 0`).  The existing sealed `riemannHypothesis_of_leeYang_stages`
  is the uncoupled case `J = 0`.  The only hypothesis left is the convergence `hconv` to an `L` with `hL`, `hL2`, `hLζ`.
-/

open Complex Filter Topology RH.ConnectRuelle RH.Ruelle.PrimonFerromagnet RH.Ruelle.NSpinFull

namespace RH.ConnectRuelle

noncomputable section

theorem primeFugacity_eq_wFug_vendored {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (s : ℂ) :
    primeFugacity p s = wFug 1 (fun i => Real.log (p i)) (I * (s - 1 / 2)) := by
  funext i
  unfold primeFugacity wFug
  have hpc : ((p i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp i).ne'
  rw [Complex.cpow_def_of_ne_zero hpc, ← Complex.ofReal_log (hp i).le]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem primonZ_differentiable_vendored (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    Differentiable ℂ (fun s => primonZ n J β p s) := by
  have hc : ∀ i, Differentiable ℂ (fun s : ℂ => ((p i : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s)) := fun i =>
    Differentiable.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (hp i).ne'))
  unfold primonZ isingZ primeFugacity
  refine Differentiable.fun_sum fun S _ => ?_
  exact (Differentiable.fun_finsetProd fun i _ => hc i).mul_const _

/-- **The sealed s-plane Hurwitz door with coupled Lee-Yang stages.** -/
theorem rh_of_primon_stages_vendored (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (p : ∀ k, Fin (n k) → ℝ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hp : ∀ k i, 1 < p k i)
    (hconv : TendstoLocallyUniformlyOn (fun k s => primonZ (n k) (J k) (β k) (p k) s) L atTop
      {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis :=
  RH.Hurwitz.riemannHypothesis_of_zeroFree_limit L hL hL2 hLζ _
    (fun k => (primonZ_differentiable_vendored (n k) (J k) (β k) (p k) (fun i => zero_lt_one.trans (hp k i))).differentiableOn)
    (fun k s hs => primonZ_ne_zero_of_half_lt_re_vendored (n k) (J k) (β k) (hβ k) (hJnn k) (hJsymm k) (p k) (hp k) s hs)
    hconv

end

end RH.ConnectRuelle
