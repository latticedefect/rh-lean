-- rh-lean's own. Imports the intake `QiChain` (.lake/intake_build/) and this folder's `ChiZeroFamily`
-- (.lake/intake_build_wck/, built by `build.sh`); it does not import the thesis modules of `WeilCriterionK.lean`, whose
-- `RiemannHypothesis.WeilForm` clashes with the vendored module of the same name that `QiChain` carries.
import QiChain
import ChiZeroFamily

/-!
# `WeilCriterionK` is the statement proved in `WeilCriterionK.lean`

`weilCriterionK_iff` unfolds `RH.QiChain.WeilCriterionK` to the proposition that `RH.WCK.weilCriterionK_of_chiZeroFamily`
and `RH.WCK.weilCriterionK_of_explicitFormulaChi` conclude, by `Iff.rfl`.
-/

set_option autoImplicit false

namespace RH.WCK

open RH.Thesis RH.Plans.DedekindGaussian

/-- `WeilCriterionK` is, by definition, the proposition: every off-line zero `ρ` of `ξ` gives a window `G` at a level
`x > 1` with `poleMoment G = 0` and `weilFormK x G < 0`. Proof path: the conclusion of `weilCriterionK_of_explicitFormulaChi`
is the hypothesis `WeilCriterionK` of the `ℚ(i)` doors. -/
theorem weilCriterionK_iff :
    RH.QiChain.WeilCriterionK ↔
      ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
        ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, RH.Thesis.IsWindow x G ∧ RH.Thesis.poleMoment G = 0 ∧
          weilFormK x G < 0 :=
  Iff.rfl

end RH.WCK

#print axioms RH.WCK.weilCriterionK_iff
