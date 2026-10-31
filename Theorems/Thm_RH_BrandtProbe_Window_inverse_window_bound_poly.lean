-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Window.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtProbe.Window.inverse_window_bound_poly as RH.BrandtProbe.Window.inverse_window_bound_poly (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtProbe_Window_inverse_window_bound_poly
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.BrandtProbe.Window

open ArithmeticFunction

/-- **O3.2, polynomial form.** There is an exponent `K` (namely `k + 2 + t` with `t : ℕ`, `C / m < 2 ^ t`) and a
constant with `‖a' n‖ ≤ C' n ^ K`. -/
@[blueprint "thm:brandtprobe-window-inverse-window-bound-poly"]
theorem inverse_window_bound_poly {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {C k : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ ≤ C * (n : ℝ) ^ k) {m : ℝ} (hm : 0 < m) (h1 : m ≤ ‖a 1‖) :
    ∃ (K C' : ℝ), 0 ≤ C' ∧ ∀ n, ‖a' n‖ ≤ C' * (n : ℝ) ^ K := by p2m_exact_reverting @P2MW.S_RH_BrandtProbe_Window_inverse_window_bound_poly.solution

end RH.BrandtProbe.Window
