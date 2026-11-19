-- VENDORED from intake/raw/plans_2026-11-17/door_repairs/GalerkinRepair.lean@1493f853f (whole file, sealed as it is; source sha256 a73959238dcb2fe1f95314260126e057f4a85d8ed5ef45d02da4fda64b76742a): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
`RH.Flips` (repair) — the Galerkin door of the widening step, with its nondegeneracy asked of the nonempty truncations
only. The frozen `RH.Flips.widenCore_of_dilation_galerkin` asks `NondegAlong` of every truncation, the empty one
included, and no family meets it there (`not_nondegAlong_zero`). Its proof uses that hypothesis only to get positivity of
each truncation, which the empty truncation has trivially, so the same proof gives `WidenCore n` from the nonempty ones.
-/
import Vendor.Nov01.Flips
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core

namespace RH.Flips

open Matrix RH.Thesis RH.ConnectWeil

/-- No family of windows meets `NondegAlong` on the empty truncation at any `b ≥ 2`: the pole vector there is the only
vector of `Fin 0 → ℝ`, which is zero, and `NondegAlong` asks it to be nonzero. On the Galerkin route into the widening
step (the door `riemannHypothesis_of_dilation_galerkin`): it is why that door asks nondegeneracy only of the nonempty
truncations. -/
theorem not_nondegAlong_zero (ψ : ℕ → ℝ → ℝ) (b : ℝ) (hb : 2 ≤ b) :
    ¬ NondegAlong (fun i : Fin 0 => ψ i) b := by
  intro h
  exact (h 2 ⟨le_rfl, hb⟩).1 (Subsingleton.elim _ _)

/-- For `n ≥ 1` and windows `ψ k` of level 2: if every nonempty truncation `ψ 0, …, ψ (N − 1)` has a continuous,
nondegenerate dilation path to level `n + 1`, and the dilated windows are dense in the Galerkin sense (the Weil form
of every pole-free window of level `n + 1` is a limit of the forms of pole-free combinations of them), then
`WidenCore n`. On the Galerkin route into the widening step (the door `riemannHypothesis_of_dilation_galerkin`):
positivity is carried from level 2 to level `n + 1` along the dilation path, with no truncation degenerating on the
way. -/
theorem widenCore_of_dilation_galerkin_pos {n : ℕ} (hn : 1 ≤ n) (ψ : ℕ → ℝ → ℝ) (hψ : ∀ k, IsWindow 2 (ψ k))
    (hcont : ∀ N : ℕ, 0 < N → DilationContinuous (fun i : Fin N => ψ i) ((n : ℝ) + 1))
    (hnd : ∀ N : ℕ, 0 < N → NondegAlong (fun i : Fin N => ψ i) ((n : ℝ) + 1))
    (hdense : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ i)) (v k)) = 0) ∧
        Filter.Tendsto
          (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ i)) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    WidenCore n := by
  have hb : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hφ : ∀ k, IsWindow ((n : ℝ) + 1) (dilate (σ ((n : ℝ) + 1)) (ψ k)) := fun k =>
    isWindow_dilate_vendored (σ_pos_vendored hb) (hψ k) (log_eq_σ_mul_vendored _)
  refine widenCore_of_galerkin_all (fun k => dilate (σ ((n : ℝ) + 1)) (ψ k)) hφ (fun N => ?_) hdense
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro w _
    simp [dotProduct]
  have hpd := pdOn_of_dilation_vendored (fun i : Fin N => hψ i) (hcont N hN) (hnd N hN) _ ⟨hb2, le_rfl⟩
  exact (pfMat_succ_iff hn (fun i : Fin N => hφ i)).1 (psdOn_of_pdOn_vendored _ _ hpd)

/-- **The Galerkin door of the widening step.** If at every `n ≥ 2` the windows `ψ n k` of level 2 have, on every
nonempty truncation, a continuous, nondegenerate dilation path to level `n + 1`, and their dilates are dense in the
Galerkin sense, then Mathlib's `RiemannHypothesis` holds, through the widening-step door
`RH.Stitch.riemannHypothesis_of_widen_core`. Its open input is the continuity, the nondegeneracy and the density at
every level. -/
theorem riemannHypothesis_of_dilation_galerkin (ψ : ℕ → ℕ → ℝ → ℝ) (hψ : ∀ n k, IsWindow 2 (ψ n k))
    (hcont : ∀ n : ℕ, 2 ≤ n → ∀ N : ℕ, 0 < N → DilationContinuous (fun i : Fin N => ψ n i) ((n : ℝ) + 1))
    (hnd : ∀ n : ℕ, 2 ≤ n → ∀ N : ℕ, 0 < N → NondegAlong (fun i : Fin N => ψ n i) ((n : ℝ) + 1))
    (hdense : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ n i)) (v k)) = 0) ∧
        Filter.Tendsto
          (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ n i)) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ =>
    widenCore_of_dilation_galerkin_pos (by omega) (ψ n) (hψ n) (hcont n hn) (hnd n hn) (hdense n hn)

end RH.Flips

#print axioms RH.Flips.not_nondegAlong_zero
#print axioms RH.Flips.widenCore_of_dilation_galerkin_pos
#print axioms RH.Flips.riemannHypothesis_of_dilation_galerkin
