import RiemannHypothesis.StabilityBand
import RiemannHypothesis.FiniteCertificate
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_ArchEnclosure_tail_enclosure

/-! Import check (intake scratch): the port and the sealed DAG modules load together, and the two `archKernel`s agree. -/

theorem RH.LevelThree.KernelBlock.archKernel_port_eq (τ : ℝ) :
    RiemannHypothesis.archKernel τ = RH.Thesis.archKernel τ := rfl
