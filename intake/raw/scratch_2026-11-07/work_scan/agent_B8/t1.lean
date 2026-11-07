import Scan.plans_2026_11_01.doors.door3.Door3
import Theorems.Thm_RH_Thesis_Polya_rh_of_realRooted_near_zero
open RH.Thesis
-- Door3.realRooted_near_zero is exactly the hypothesis of the sealed Polya door:
example : _root_.RiemannHypothesis := RH.Thesis.Polya.rh_of_realRooted_near_zero RH.Door3.realRooted_near_zero
example (h : ∀ ε > 0, ∃ t, 0 ≤ t ∧ t < ε ∧ RH.Thesis.Polya.RealRooted t) : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ t < ε ∧ RH.Door3.RealRooted t := h
#print axioms RH.Door3.rh_of_leeYangFamilyConverges
#print axioms RH.Door3.rh_of_gram_banach_approx
