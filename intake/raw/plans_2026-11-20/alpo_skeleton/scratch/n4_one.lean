import Skeleton
open RH.AlpoSkeleton

/-- Quick test: N4 at the trivial character alone, with the proved windowed Landau step, gives RH. -/
theorem rh_of_windowBound_one
    (h : ∀ θ : ℝ, 1 / 2 < θ → HasWindows {x | (Level.cyc PChar.one).Gm x ≤ x ^ θ} (3 / 2)) :
    RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs
  have key : DirichletCharacter.LFunction PChar.one.χ s ≠ 0 := by
    rcases le_or_gt 1 s.re with h1 | h1
    · exact PChar.one.ne_zero_of_one_le_re h1
    have hm1 : min (s.re - 1 / 2) (1 / 2) ≤ s.re - 1 / 2 := min_le_left _ _
    have hm2 : min (s.re - 1 / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hm0 : 0 < min (s.re - 1 / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    exact formB_strip_cyc PChar.one (1 / 2 + min (s.re - 1 / 2) (1 / 2) / 2) (by linarith) (by linarith)
      (h _ (by linarith)) PChar.one (Level.mem_cyc PChar.one) s (by linarith) h1
  simpa [PChar.one, DirichletCharacter.LFunction_modOne_eq] using key

#print axioms rh_of_windowBound_one
