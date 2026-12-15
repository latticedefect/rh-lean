-- MOVED from intake/raw/plans_2026-11-21/icosian_tower/TowerDilation.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.Whole.Nov19.SecondDiffDoor
import Vendor.Whole.Nov21.IcosianTower.IcosianTower

/-!
# TowerDilation: the icosian Iwasawa tower joined to the dilation doors

Tom, 2026-11-21: "also we seem to have forgotten about the dilation and the ricci flow", "Join tower to dilation".

Layer `n` of the cyclotomic `ℤ₅`-tower over `ℚ(√5)` (`RH.IcosianTower`) has the inert prime above 2 of norm
`layerNorm n = 2^{2·5ⁿ}`: the dilation `layerDilation n = log 2^{2·5ⁿ} = 2·5ⁿ log 2`.

* **The zero side.** `heckePair_layer`: for every `ρ`, `ζ`'s Hecke pair at the layer's norm, `N^ρ + N^{1−ρ}`, is the tower rung
  `dk (2^ρ + 2^{1−ρ}) 2 (2·5ⁿ)` of its pair at 2: the same recursion `RH.IcosianTower.towerRung` runs on the levels' eigenvalues.
* **The tower decides.** `riemannHypothesis_of_tower_pairsWithin`, `rh_iff_tower_pairsWithin`: Mathlib's `RiemannHypothesis`
  holds exactly when every zero of `ξ` is within the Ramanujan bound at every layer, `|N^ρ + N^{1−ρ}|² ≤ 4N`. One layer does not
  decide (`RH.BoundGivesHeat.exists_offLine_pairWithin` at any `q > 1`); the layers together do, since the layer `n` clears the zeros
  with `|Re ρ − ½| ≥ 1/(2·5ⁿ log 2)` (`RH.BoundGivesHeat.not_pairWithin_of_band`). `RH.BoundGivesHeat.rh_iff_pairsWithin` asks it at every
  prime; here only the tower's norms.
* **The window side.** `rh_iff_secondDiff_layer`: at each layer's dilation the second-difference door
  `RH.SecondDiffDoor.rh_iff_secondDiff`,
  `RiemannHypothesis ↔ SecondDiffBounded (2·5ⁿ log 2)`.
* **The levels' side.** `level_within_layer`: an eigenvalue at 2 with the levels' bound `λ² ≤ 8` has its tower rung within
  `4N` at every layer (`RH.IcosianTower.tower_of_level_bound`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TowerDilation

open RH.BoundGivesHeat

/-- The norm `2^{2·5ⁿ}` of the inert prime above 2 in layer `n`. -/
def layerNorm (n : ℕ) : ℕ := 2 ^ (2 * 5 ^ n)

/-- The layer's dilation `log 2^{2·5ⁿ}`. -/
def layerDilation (n : ℕ) : ℝ := Real.log (layerNorm n)

theorem one_lt_layerNorm (n : ℕ) : 1 < layerNorm n :=
  Nat.one_lt_pow (by positivity) (by norm_num)

theorem layerDilation_eq (n : ℕ) : layerDilation n = (2 * 5 ^ n : ℕ) * Real.log 2 := by
  unfold layerDilation layerNorm
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  ring

theorem layerDilation_pos (n : ℕ) : 0 < layerDilation n :=
  Real.log_pos (by exact_mod_cast one_lt_layerNorm n)

/-- **The zero's pair at the layer is the tower rung of its pair at 2.** -/
theorem heckePair_layer (ρ : ℂ) (n : ℕ) :
    heckePair (layerNorm n) ρ = RH.IcosianTower.dk (heckePair 2 ρ) (2 : ℂ) (2 * 5 ^ n) := by
  have key : ∀ z : ℂ, ((layerNorm n : ℕ) : ℂ) ^ z = (((2 : ℕ) : ℂ) ^ z) ^ (2 * 5 ^ n) := by
    intro z
    rw [cpow_nat_eq_exp (by unfold layerNorm; positivity), cpow_nat_eq_exp (by norm_num), ← Complex.exp_nat_mul]
    congr 1
    unfold layerNorm
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hab : ((2 : ℕ) : ℂ) ^ ρ * ((2 : ℕ) : ℂ) ^ (1 - ρ) = 2 := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    simp
  unfold heckePair
  rw [← hab, ← RH.IcosianTower.pw_eq_dk, key ρ, key (1 - ρ)]
  rfl

/-- **The tower decides: every zero within the bound at every layer gives RH.** -/
theorem riemannHypothesis_of_tower_pairsWithin
    (h : ∀ u : RH.Thesis.Xi.XiZeros, ∀ n : ℕ, PairWithin (layerNorm n) u.val) : _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs hz
  have hs1 : s.re < 1 := by
    by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).2 ⟨hz, by linarith, hs1⟩
  set δ := s.re - 1 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ * Real.log 2))
  have h5 : (n : ℝ) ≤ (2 * 5 ^ n : ℕ) := by
    have : n < 5 ^ n := Nat.lt_pow_self (by norm_num)
    exact_mod_cast (show n ≤ 2 * 5 ^ n by omega)
  have hband : 1 ≤ |s.re - 1 / 2| * Real.log (layerNorm n) := by
    rw [← hδ, abs_of_pos hδ0]
    have e : Real.log (layerNorm n) = (2 * 5 ^ n : ℕ) * Real.log 2 := layerDilation_eq n
    rw [e]
    have h1 : 1 / (δ * Real.log 2) < (2 * 5 ^ n : ℕ) := lt_of_lt_of_le hn h5
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  exact not_pairWithin_of_band (one_lt_layerNorm n) hband (h ⟨s, hxi⟩ n)

/-- **RH holds exactly when every zero of `ξ` is within the Ramanujan bound at every layer of the tower.** -/
theorem rh_iff_tower_pairsWithin :
    _root_.RiemannHypothesis ↔ ∀ u : RH.Thesis.Xi.XiZeros, ∀ n : ℕ, PairWithin (layerNorm n) u.val := by
  refine ⟨fun hRH u n => ?_, riemannHypothesis_of_tower_pairsWithin⟩
  obtain ⟨hz, h0, h1⟩ := (RH.Thesis.Xi.xi_zero_iff u.val).1 u.property
  have hre : u.val.re = 1 / 2 := by
    refine hRH u.val hz ?_ ?_
    · rintro ⟨k, hk⟩
      have := congrArg Complex.re hk
      simp at this
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    · rintro h'
      rw [h'] at h1; norm_num at h1
  exact pairWithin_onLine (by have := one_lt_layerNorm n; omega) hre

/-- **The window side at the layer's dilation**: the second-difference door at the step `2·5ⁿ log 2`. -/
theorem rh_iff_secondDiff_layer (n : ℕ) :
    _root_.RiemannHypothesis ↔ RH.SecondDiffDoor.SecondDiffBounded (layerDilation n) :=
  RH.SecondDiffDoor.rh_iff_secondDiff (layerDilation_pos n)

/-- **The levels' side.** An eigenvalue at 2 with `λ² ≤ 8` has its tower rung within `4N` at every layer. -/
theorem level_within_layer (lam : ℝ) (h : lam ^ 2 ≤ 8) (n : ℕ) :
    RH.IcosianTower.towerRung lam n ^ 2 ≤ 4 * (layerNorm n : ℝ) := by
  have := RH.IcosianTower.tower_of_level_bound lam h n
  unfold layerNorm; push_cast; exact this

end RH.TowerDilation

end

#print axioms RH.TowerDilation.heckePair_layer
#print axioms RH.TowerDilation.riemannHypothesis_of_tower_pairsWithin
#print axioms RH.TowerDilation.rh_iff_tower_pairsWithin
#print axioms RH.TowerDilation.rh_iff_secondDiff_layer
#print axioms RH.TowerDilation.level_within_layer
