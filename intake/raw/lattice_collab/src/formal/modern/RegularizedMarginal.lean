import Mathlib

/-! Exact one-coordinate marginal entering the proposed softened four-plane
phase energy. The Dirichlet law/sphere gradient identification and high-height
state comparison are not asserted by this module. -/
namespace DesertRegularization
noncomputable section

def marginalIntegrand (epsilon u : ℝ) : ℝ :=
  3*u*(1-u)^2/(u+epsilon)^2

def marginalPrimitive (epsilon u : ℝ) : ℝ :=
  (3/2)*u^2-(6*epsilon+6)*u +
  3*(epsilon+1)*(3*epsilon+1)*Real.log (u+epsilon) +
  3*epsilon*(epsilon+1)^2/(u+epsilon)

theorem marginalPrimitive_hasDerivAt (epsilon u : ℝ) (hne : u+epsilon≠0) :
    HasDerivAt (marginalPrimitive epsilon) (marginalIntegrand epsilon u) u := by
  have hbase := (hasDerivAt_id u).add_const epsilon
  have hlog := hbase.log hne
  have hdiv := (hasDerivAt_const u (3*epsilon*(epsilon+1)^2)).div hbase hne
  have h := ((((hasDerivAt_id u).pow 2).const_mul (3/2)).sub
    ((hasDerivAt_id u).const_mul (6*epsilon+6))).add
      (hlog.const_mul (3*(epsilon+1)*(3*epsilon+1)))
  have hfull := h.add hdiv
  convert hfull using 1
  dsimp [marginalIntegrand]
  field_simp
  ring

theorem marginal_integral_exact (epsilon : ℝ) (he : 0<epsilon) :
    (∫ u : ℝ in (0:ℝ)..1, marginalIntegrand epsilon u) =
      3*(epsilon+1)*(3*epsilon+1)*Real.log ((1+epsilon)/epsilon)-9*epsilon-15/2 := by
  have hn : ∀ u ∈ Set.uIcc (0:ℝ) 1, u+epsilon≠0 := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact ne_of_gt (by linarith [hu.1])
  have hc : ContinuousOn (marginalIntegrand epsilon) (Set.uIcc (0:ℝ) 1) := by
    unfold marginalIntegrand
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      exact pow_ne_zero 2 (hn u hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => marginalPrimitive_hasDerivAt epsilon u (hn u hu)) hc.intervalIntegrable]
  have he0 : epsilon≠0 := ne_of_gt he
  have he1 : 1+epsilon≠0 := ne_of_gt (by linarith)
  rw [Real.log_div he1 he0]
  unfold marginalPrimitive
  norm_num
  field_simp
  ring

#print axioms marginalPrimitive_hasDerivAt
#print axioms marginal_integral_exact
end
end DesertRegularization
