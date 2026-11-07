import Scan.plans_2026_11_03.attack_thermal.ArchSplit
import Definitions.Def_RH_Thesis_WeilForm
open Complex
example : AttackThermal.archKernel = RH.Thesis.archKernel := rfl
example (τ : ℝ) : RH.Thesis.archKernel τ
      = (Complex.digamma (1 / 2 + (τ : ℂ) * I)).re - Real.log (2 * Real.pi)
        - (Real.pi / 2) / Real.cosh (Real.pi * τ) := AttackThermal.archKernel_split τ
