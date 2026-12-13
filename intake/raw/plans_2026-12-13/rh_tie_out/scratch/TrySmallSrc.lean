import TieOutTactic
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Connections_allLevels_iff_rh

/-- `RiemannHypothesis` gives this side of the equivalence `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis` to the root's statement. -/
theorem RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis (h : RiemannHypothesis) :
    ∀ (n : ℕ),
      2 ≤ n →
        RH.Thesis.Transfer.PFLevel (↑n : ℝ) →
          ∀ (g : ℝ → ℝ),
            RH.Thesis.IsWindow ((↑n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n : ℝ) g := by
  tie_out RH.ConnectLeeYang.widen_core_iff_riemannHypothesis using h

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Connections.allLevels_iff_rh`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Connections.allLevels_iff_rh` to the root's statement. -/
theorem RH.TieOut.Connections.allLevels_iff_rh (h : RiemannHypothesis) :
    ∀ (n : ℕ), 2 ≤ n → RH.Thesis.Transfer.PFLevel (↑n : ℝ) := by
  tie_out RH.Connections.allLevels_iff_rh using h

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Connections.thesisRH_iff_rh`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Connections.thesisRH_iff_rh` to the root's statement. -/
theorem RH.TieOut.Connections.thesisRH_iff_rh (h : RiemannHypothesis) :
    RH.Thesis.RiemannHypothesis := by
  tie_out RH.Connections.thesisRH_iff_rh using h

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hub.leaf_iff_mathlibRH`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Hub.leaf_iff_mathlibRH` to the root's statement. -/
theorem RH.TieOut.Hub.leaf_iff_mathlibRH (h : RiemannHypothesis) :
    RH.Hub.Leaf := by
  tie_out RH.Hub.leaf_iff_mathlibRH using h

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hub.leaf_iff_photonFree`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`. On the proof path it ties `RH.Hub.leaf_iff_photonFree` to the root's statement. -/
theorem RH.TieOut.Hub.leaf_iff_photonFree (h : RiemannHypothesis) :
    RH.Thesis.PhotonFree.PhotonFreePositivity := by
  tie_out RH.Hub.leaf_iff_photonFree using RH.TieOut.Hub.leaf_iff_mathlibRH h

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hub.leaf_iff_selfAdjoint`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`. On the proof path it ties `RH.Hub.leaf_iff_selfAdjoint` to the root's statement. -/
theorem RH.TieOut.Hub.leaf_iff_selfAdjoint (h : RiemannHypothesis) :
    RH.Hub.SelfAdjointFace := by
  tie_out RH.Hub.leaf_iff_selfAdjoint using RH.TieOut.Hub.leaf_iff_mathlibRH h

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hub.leaf_iff_stability`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`. On the proof path it ties `RH.Hub.leaf_iff_stability` to the root's statement. -/
theorem RH.TieOut.Hub.leaf_iff_stability (h : RiemannHypothesis) :
    RH.Thesis.StabilityHypothesis := by
  tie_out RH.Hub.leaf_iff_stability using RH.TieOut.Hub.leaf_iff_mathlibRH h

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Stitch.TransferStep.widen_core_iff`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`. On the proof path it ties `RH.Stitch.TransferStep.widen_core_iff` to the root's statement. -/
theorem RH.TieOut.Stitch.TransferStep.widen_core_iff (h : RiemannHypothesis) :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (g : ℝ → ℝ),
          RH.Thesis.IsWindow ((↑n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n : ℝ) g := by
  tie_out RH.Stitch.TransferStep.widen_core_iff using RH.TieOut.Hub.leaf_iff_photonFree h

/-- `RiemannHypothesis` gives the hypothesis `a` of the door `RH.Hub.mathlibRH_imp_thesisRH`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
theorem RH.TieOut.Door.Hub.mathlibRH_imp_thesisRH.in0 (h : RiemannHypothesis) :
    RiemannHypothesis := by
  tie_out using h

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.Paths.FirstFailure.rh_of_allLevels`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
theorem RH.TieOut.Door.Paths.FirstFailure.rh_of_allLevels.in0 (h : RiemannHypothesis) :
    ∀ (n : ℕ), 2 ≤ n → RH.Thesis.Transfer.PFLevel (↑n : ℝ) := by
  tie_out using RH.TieOut.Connections.allLevels_iff_rh h

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
theorem RH.TieOut.Door.Thesis.PhotonFree.zeta_ne_zero_of_photonFree.in0 (h : RiemannHypothesis) :
    RH.Thesis.PhotonFree.PhotonFreePositivity := by
  tie_out using RH.TieOut.Hub.leaf_iff_photonFree h

/-- `RiemannHypothesis` gives the hypothesis `hbase` of the door `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
theorem RH.TieOut.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in0 (h : RiemannHypothesis) :
    ∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x := by
  tie_out using RH.TieOut.Hub.leaf_iff_photonFree h

/-- `RiemannHypothesis` gives the hypothesis `hstep` of the door `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
theorem RH.TieOut.Door.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer.in1 (h : RiemannHypothesis) :
    (∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
      ∀ (x : ℝ),
        2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y := by
  tie_out using RH.TieOut.Hub.leaf_iff_photonFree h

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.Window.leaf_of_thesisRH`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
theorem RH.TieOut.Door.Window.leaf_of_thesisRH.in0 (h : RiemannHypothesis) :
    RH.Thesis.RiemannHypothesis := by
  tie_out using RH.TieOut.Connections.thesisRH_iff_rh h

/-- `RiemannHypothesis` gives the hypothesis `hzf` of the door `RH.riemann_hypothesis_of_zeta_ne_zero`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
theorem RH.TieOut.Door.riemann_hypothesis_of_zeta_ne_zero.in0 (h : RiemannHypothesis) :
    ∀ (s : ℂ), 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  tie_out using RH.TieOut.Hub.leaf_iff_mathlibRH h

#print axioms RH.TieOut.Hub.leaf_iff_photonFree
#print axioms RH.TieOut.Door.riemann_hypothesis_of_zeta_ne_zero.in0
