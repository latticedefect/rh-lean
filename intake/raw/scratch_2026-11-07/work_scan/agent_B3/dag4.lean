import Theorems
import Vendor
import Definitions
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
theorem c1 (w : ℂ) : xi w = starRingEnd ℂ (xi (1 - starRingEnd ℂ w)) := by
  rw [RH.Thesis.Reflection.xi_one_sub, xi_conj, Complex.conj_conj]
theorem c2 (z : ℂ) : AnalyticAt ℂ xi z := xi_differentiable.analyticAt z
theorem c3 : MeromorphicOn xi Set.univ := fun z _ => (c2 z).meromorphicAt
theorem c4 (u : XiZeros) : 0 < u.val.re ∧ u.val.re < 1 := by
  obtain ⟨-, h0, h1⟩ := (xi_zero_iff u.val).mp u.2; exact ⟨h0, h1⟩
theorem c5 (s : ℂ) : deriv xi (1 - s) = -deriv xi s := by
  have h : (fun z => xi (1 - z)) = xi := funext RH.Thesis.Reflection.xi_one_sub
  have hd : HasDerivAt (fun z => xi (1 - z)) (deriv xi (1 - s) * (-1)) s := by
    have := (xi_differentiable (1 - s)).hasDerivAt
    exact this.comp s ((hasDerivAt_id s).const_sub 1)
  rw [h] at hd
  have := hd.deriv
  linear_combination this
#print axioms c5
