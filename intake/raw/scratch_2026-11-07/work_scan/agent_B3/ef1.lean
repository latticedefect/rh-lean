import Scan.plans_2026_11_05.line_count.EFBridge
import Theorems
open Lean Meta Elab
set_option pp.privateNames true
#print RH.EFBridge.wt
#check @RH.EFBridge.weilForm_eq_onLine_add_offLine
#check @RH.EFBridge.riemannHypothesis_iff_offLine_zero
#check @RH.Thesis.Xi.xiDivisor
#check @RH.Thesis.Xi.XiZeros
open RH.Thesis RH.Thesis.Xi RH.EFBridge
-- Wire's hypothesis from EFBridge
theorem wire_from_ef
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = ∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
        cosTransform g u.val.im ^ 2) : _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_offLine_zero (fun x hx g hg hM => ?_)
  have := weilForm_eq_onLine_add_offLine hx hg
  rw [hW x hx g hg hM] at this
  linarith
