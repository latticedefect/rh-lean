import Theorems.Thm_RH_RungRoute_rungMap_of_zeroFree
import Theorems.Thm_RH_RungRoute_rungMap_four
import Theorems.Thm_RH_RungRoute_zeroFree_of_rungMap
import Theorems.Thm_RH_RungRoute_riemannHypothesis_of_rungMaps
import Theorems.Thm_zero_re_bounds
import Theorems.Thm_rungs_iff_zeroFree
open RH.Thesis RH.Thesis.Xi RH.RungRoute

example : ∀ D : ℝ, 2 < D → D ≤ 4 → RungMap D := by
  intro D h2 h4
  apply rungMap_of_zeroFree
  intro u
  sorry
