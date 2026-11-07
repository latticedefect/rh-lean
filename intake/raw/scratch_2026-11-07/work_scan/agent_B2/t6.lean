import Mathlib
open Polynomial Complex
example (Q : ℂ[X]) (c : ℂ) : (Q.comp (X + C c)).natDegree = Q.natDegree := by simp [natDegree_comp]
example (Q : ℂ[X]) (c : ℂ) : (Q.comp (X + C c)).leadingCoeff = Q.leadingCoeff := by
  rw [leadingCoeff_comp (by simp)]; simp
example (Q : ℂ[X]) (z : ℂ) : Q.eval z = Q.leadingCoeff * (Q.roots.map (fun r => z - r)).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := Q))
  conv_lhs => rw [← h]
  simp [eval_multiset_prod, Multiset.map_map, Function.comp_def]
example {x y: ℝ} (hx : 0 < x) : True := trivial
example (z r : ℂ) (a : ℝ) (sgn : ℝ) : ‖z + (sgn * a : ℝ) * I - r‖ ^ 2 = (z.re - r.re) ^ 2 + (z.im + sgn * a - r.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
