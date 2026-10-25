import RiemannHypothesis.Zeros
import RiemannHypothesis.WeilForm
import RiemannHypothesis.Xi
import RiemannHypothesis.XiConj
import RiemannHypothesis.RealZeros
import RiemannHypothesis.Assembly
import RiemannHypothesis.Domination
import RiemannHypothesis.AnnihilatorAssembly
import RiemannHypothesis.CriterionClosed
import RiemannHypothesis.TowerLimit
import RiemannHypothesis.FourLegs
import RiemannHypothesis.Closed
import RiemannHypothesis.TheSwing

/-!
# RHClose.Core — the frame

Imported, not restated. What this brings into scope (all pure trio unless marked):

* `RiemannHypothesis.IsNontrivialZero`, `RiemannHypothesis.RiemannHypothesis` (Zeros.lean) —
  the statement, against Mathlib's `riemannZeta`.
* `weilForm x g`, `IsWindow x g`, `StabilityHypothesis` (WeilForm.lean).
* `Xi.xi`, `Xi.xi_zero_iff` (Xi.lean); conjugate pairs and the Klein-four orbit
  (XiConj.lean, RealZeros.lean).
* `Assembly.explicit_formula_windows_weighted` — `weilForm x g = Σ'_ρ m_ρ · Re(zeroTransform g ρ)`.
* `DominationHypothesis`, `weil_criterion_of_domination` (Domination.lean);
  `AnnihilatorAssembly.domination_annihilator : DominationHypothesis` — the knife;
  `weil_criterion_windows_proved` (CriterionClosed.lean).
* `TowerLimitIdentity`, `stability_of_tower_limit` (TowerLimit.lean); `FourLegs`,
  `riemann_hypothesis_of_four_legs` (FourLegs.lean).
* `Closed.riemann_hypothesis_closed_ours` — trio + the one axiom `tower_limit_identity_2026`.
* `TheSwing.stability_iff_rh`, `towerLimit_iff_rh`, `fourLegs_iff_rh`, `the_price`,
  `exists_stability_region_unconditional` (TheSwing.lean).
-/
