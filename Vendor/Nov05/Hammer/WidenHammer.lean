-- VENDORED from intake/raw/plans_2026-11-05/hammer/WidenHammer.lean@c7492c41 (whole file; commit c7492c41, the dilation family: widen_core as a dilation step): the module laid out at Gate A as Plans.Nov05.Hammer.WidenHammer, minus the
-- declarations frozen in ['Def_RH_Widen_WidenHammer'], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Thesis_Fib_poleMoment_dilate
import Theorems.Thm_RH_Thesis_Fib_primeComb_dilate
import Theorems.Thm_RH_Thesis_Golden_archEnergy_dilate
import Theorems.Thm_RH_ArchEnclosure_archKernel_mono
import Definitions.Def_RH_Widen_WidenHammer

-- Intake (not built), 2026-11-05: scratch file work_hammer/WidenHammer.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Hammer.WidenHammer; `#print axioms` lines dropped.

namespace RH.Hammer.WidenHammer

open RH.Thesis RH.Thesis.Fib RH.Thesis.Golden

/-- The Weil form of a stretched window, exactly, from the sealed dilation lemmas. -/
theorem weilForm_dilate_vendored (y : ℝ) (h : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    weilForm y (fun w => h (w / lam)) =
      2 * (lam * moment lam h) ^ 2
      + (1 / Real.pi) * (lam * ∫ u in Set.Ioi (0:ℝ), cosTransform h u ^ 2 * archKernel (u / lam))
      - 2 * (lam * combAt lam y h) := by
  have e2 := archEnergy_dilate h hl
  unfold archEnergy at e2
  unfold weilForm
  rw [poleMoment_dilate h hl, primeComb_dilate h hl y, e2]

/-- `widen_core` through dilation by `λ = log(n+1)/log n`: a level-`(n+1)` photon-free window `g` is `h(·/λ)` with
`h = g(λ·)` a level-`n` window, and `weilForm n g` is `λ` times the stretched form of `h`. -/
theorem weilForm_step_eq_vendored (n : ℕ) (hn : 2 ≤ n) (g : ℝ → ℝ) (hg : IsWindow ((n : ℝ) + 1) g) (hM : poleMoment g = 0) :
    let lam := Real.log ((n : ℝ) + 1) / Real.log n
    weilForm (n : ℝ) g =
      lam * ((1 / Real.pi) * (∫ u in Set.Ioi (0:ℝ), cosTransform (fun w => g (lam * w)) u ^ 2 * archKernel (u / lam))
             - 2 * combAt lam ((n : ℝ) + 1) (fun w => g (lam * w))) := by
  intro lam
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlam : 0 < lam := div_pos (Real.log_pos (by linarith)) hlogn
  set h : ℝ → ℝ := fun w => g (lam * w) with hh
  have hg' : g = fun w => h (w / lam) := by
    funext w; simp only [hh]; congr 1; field_simp
  have hM' : lam * moment lam h = 0 := by
    have := poleMoment_dilate h hlam; rw [← hg'] at this; rw [← this, hM]
  rw [← RH.Stitch.TransferStep.weilForm_succ_eq hn hg]
  conv_lhs => rw [hg']
  rw [weilForm_dilate_vendored _ h hlam, hM']
  ring

/-- **The obstruction, kernel side:** the stretched window sees the archimedean kernel at `u/λ`, which is *smaller*
(`archKernel_mono`), so dilation lowers the archimedean energy of every window. -/
theorem arch_drop_vendored (lam u : ℝ) (hl : 1 ≤ lam) (hu : 0 ≤ u) : archKernel (u / lam) ≤ archKernel u :=
  RH.ArchEnclosure.archKernel_mono (div_nonneg hu (by linarith)) (div_le_self hu hl)




/-- The residual is exactly the hole: no loss, no gain. -/
theorem widen_iff_dilation_vendored (n : ℕ) (hn : 2 ≤ n) :
    (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔ DilationStep n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlam : 0 < Real.log ((n : ℝ) + 1) / Real.log n :=
    div_pos (Real.log_pos (by linarith)) (Real.log_pos hn1)
  constructor
  · intro H g hg hM
    have e := weilForm_step_eq_vendored n hn g hg hM
    have := H g hg hM
    simp only at e ⊢
    rw [e] at this
    exact (mul_nonneg_iff_of_pos_left hlam).mp this
  · intro H g hg hM
    rw [weilForm_step_eq_vendored n hn g hg hM]
    exact mul_nonneg hlam.le (H g hg hM)

end RH.Hammer.WidenHammer
