-- MOVED from intake/raw/plans_2026-11-18/hamming_hodge/scratch/NoFiniteHome.lean@3844aae6e (whole file, raw; scratch-only result).
import Vendor.Whole.Nov08.WindowTowerRefuted
import Definitions.Def_RH_HodgeRealisation

/-! Quick test (2026-11-18, Tom: "this new decoding hamming code is sort of maybe a hodge solution", "yeah but now we
know what it is.. exactly"). The extended Hamming code `[8, 4, 4]` gives `E₈` (Construction A; new-physics
`ym_gap/YMGap/E8Names.lean`, `hamming_half`), the lattice `U ⊕ E₈(−1)` of the sealed `RH.E8Hodge`. Can that exact
finite lattice be the home `N x` of a `RH.HodgeRealisation.HodgeRealisation`? The sealed argument of
`RH.Connections.WindowTower.not_windowRealisation_tower`, applied to a Hodge realisation: no home at level 2 is
finite-dimensional. -/

open RH.Thesis RH.Connections.WindowTower

namespace RH.HammingHodge

theorem not_finiteDimensional_home (R : RH.HodgeRealisation.HodgeRealisation) :
    ¬ FiniteDimensional ℝ (R.N 2) := by
  intro hfin
  let N := Module.finrank ℝ (R.N 2) + 2
  let S : (Fin N → ℝ) →ₗ[ℝ] (ℝ → ℝ) := ∑ k : Fin N, (LinearMap.proj k).smulRight (fam N k)
  let pm : (Fin N → ℝ) →ₗ[ℝ] ℝ := ∑ k : Fin N, (LinearMap.proj k).smulRight (poleMoment (fam N k))
  let Φ : (Fin N → ℝ) →ₗ[ℝ] R.N 2 × ℝ := ((R.U 2).comp S).prod pm
  have hrank : Module.finrank ℝ (R.N 2 × ℝ) < Module.finrank ℝ (Fin N → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hrank)
  have hS : S c = fun w => ∑ k, c k * fam N k w := by
    funext w; simp [S, Finset.sum_apply]
  have hpm : pm c = ∑ k, c k * poleMoment (fam N k) := by simp [pm]
  have hΦ : Φ c = 0 := LinearMap.mem_ker.mp hc
  have hv : R.U 2 (S c) = 0 := by
    have := congrArg Prod.fst hΦ; simpa [Φ] using this
  have hp : pm c = 0 := by
    have := congrArg Prod.snd hΦ; simpa [Φ] using this
  have hg : IsWindow 2 (fun w => ∑ k, c k * fam N k w) := window_combo N c
  have hM : poleMoment (fun w => ∑ k, c k * fam N k w) = 0 := by
    rw [poleMoment_combo, ← hpm, hp]
  have hne : ∃ w, (fun w => ∑ k, c k * fam N k w) w ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hc0 (funext h)
    exact ⟨ctr N j, by rw [combo_ctr]; exact hj⟩
  have hpos := weilForm_pos_le_two (by norm_num) le_rfl hg hM hne
  have heq := R.weil_eq 2 (by norm_num) _ hg hM
  rw [← hS, hv] at heq
  simp at heq
  rw [hS] at heq
  linarith

/-- In particular the home at level 2 is not the space of the rank-10 lattice `U ⊕ E₈(−1)`. -/
theorem not_hamming_home (R : RH.HodgeRealisation.HodgeRealisation)
    (e : R.N 2 ≃ₗ[ℝ] ((Fin 2 ⊕ Fin 8) → ℝ)) : False :=
  not_finiteDimensional_home R (LinearEquiv.finiteDimensional e.symm)

end RH.HammingHodge

#print axioms RH.HammingHodge.not_finiteDimensional_home
#print axioms RH.HammingHodge.not_hamming_home
