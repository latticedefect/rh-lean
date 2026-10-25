import OAI.Bridge.CMTower
import OAI.Bridge.CMWindow

/-!
# RH from the finite levels of the twisted CM tower (2026-10-20)

Glue between `CMWindow` (one level, in spectral form) and `CMTower` (the tower and OpenAI's chain).

* `towerOfLevels`: levels whose CM windows `N_k → ∞`, all with the same constant `c` (`= h·w = 6`), form a
  `CMTower.Tower`. The polynomial bound is `κ = 3/2`, from positivity plus Deligne (`norm_coeff_le`).
* `towerSignal_eq_levelSignal`: the tower's signal at level `k` is that level's own signal.
* `riemannHypothesis_of_levels`: **RH from the finite levels.** For every primitive `η` of OpenAI's
  family, give levels with windows `N_k → ∞`. If, for each `ω > 0`, one constant `B` and one threshold
  `X` give `WindowBound` at every level, then Mathlib's `RiemannHypothesis` holds.

Each `WindowBound` concerns one finite object, the Brandt module at `p_k`, and only on its window
`X ≤ x ≤ N_k ≈ p_k/|D|`. That bound, uniform in `k`, is the open input.
-/

namespace OAI

noncomputable section
open Filter Topology

namespace Bridge.CMLevels
open SevenEighths SevenEighths.HeckeFamily Bridge.CMWindow Bridge.CMTower

variable {η : Character}

/-- **Levels with growing windows form a tower.** -/
def towerOfLevels (levels : ℕ → LevelOf η) (c₀ : ℂ) (hc₀ : c₀ ≠ 0) (hc : ∀ k, (levels k).c = c₀)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop) : Tower η where
  S k n := (levels k).coeff n
  c := c₀
  c_ne := hc₀
  window n := by
    filter_upwards [hN.eventually_gt_atTop n] with k hk
    rw [(levels k).cm_window n hk, hc k]
    rfl
  C := 6
  κ := 3 / 2
  bound k n := (levels k).norm_coeff_le n

theorem towerSignal_eq_levelSignal (levels : ℕ → LevelOf η) (c₀ : ℂ) (hc₀ : c₀ ≠ 0)
    (hc : ∀ k, (levels k).c = c₀) (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (k : ℕ) (σ₀ c x : ℝ) :
    towerSignal (towerOfLevels levels c₀ hc₀ hc hN) k σ₀ c x = levelSignal (levels k) σ₀ c x := by
  unfold towerSignal towerAmplitude levelSignal
  rw [hc k]
  rfl

/-- **RH from the finite levels of the twisted CM tower.** -/
theorem riemannHypothesis_of_levels (c : ℝ)
    (levels : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → ℕ → LevelOf η)
    (hc : ∀ η hp k, (levels η hp k).c = 6)
    (hN : ∀ η hp, Tendsto (fun k => (levels η hp k).N) atTop atTop)
    (hwin : ∀ η hp, ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧
      ∀ k, WindowBound (levels η hp k) 3 c ω B X) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_window_bounds c 3 (by norm_num)
    (fun η hp => towerOfLevels (levels η hp) 6 (by norm_num) (hc η hp) (hN η hp))
    (fun η hp => by show (3 / 2 : ℝ) + 1 < 3; norm_num) ?_
  intro η hp ω hω
  obtain ⟨B, X, hX, hb⟩ := hwin η hp ω hω
  refine ⟨B, X, hX, fun x hx => ?_⟩
  filter_upwards [(hN η hp).eventually_ge_atTop ⌈x⌉₊] with k hk
  rw [towerSignal_eq_levelSignal]
  exact hb k x hx ((Nat.le_ceil x).trans (by exact_mod_cast hk))

end Bridge.CMLevels

end

end OAI

#print axioms OAI.Bridge.CMLevels.towerSignal_eq_levelSignal
#print axioms OAI.Bridge.CMLevels.riemannHypothesis_of_levels
