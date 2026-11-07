import Scan.plans_2026_11_03.fill.FillM8
import Scan.plans_2026_11_01.hodge.Hodge
import Theorems.Thm_RH_Thesis_Ramanujan167_ihara_root_on_circle
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
open RH.Thesis.Ramanujan167
-- a: sealed ihara is the l=2 case of EsTower's
example (lam : ℝ) (hlam : lam ^ 2 ≤ 8) (u : ℂ) (hu : 2 * u ^ 2 - lam * u + 1 = 0) :
    Complex.normSq u = 1 / 2 := by
  have := RH.EsTower.ihara_root_on_circle 2 (by norm_num) lam (by push_cast; linarith) u (by exact_mod_cast hu)
  rw [Complex.normSq_eq_norm_sq]; simpa using this
-- converse direction: EsTower general NOT derivable at l = 2 only; just record
-- b: c167 vs brandt167
open RH.Plans.FillM8 in
example : ∀ i j, c167.B i j = brandt167 i j := by decide +kernel
open RH.Plans.FillM8 in
example : ∀ i, c167.mass i = mass167 i := by decide +kernel
open RH.Plans.FillM8 in
example : c167.fr = frob167 := by decide +kernel
