import OAI.Bridge.BrandtProbe

/-!
# Work package O4: the level's duality per row (statements fixed; proofs to fill)

`CMStrip.ThetaAux.mellin_theta_split` is the split Mellin integral: with the Fricke identity and `n^{3/2}` coefficient
bounds, `mellin (theta S q) s = completed S D q s`, where `completed` is the sum of two integrals over `[1, ∞)`, the
`S`-side and the `D`-side. Here it is applied row by row to a `RowFamily` with a `DualRow`. The coefficient bound for
a row comes from `BrandtTower.pairing_bound` (`d(n) ≤ n`), given a bound on the row's mass.

Items (LIVE_PROOF §7.10, O4.1–O4.2):
* `row_coeff_bound`: `‖⟪P_r, T n P_r⟫‖ ≤ 6 n^{3/2}` for a nonprincipal row of cusp mass `≤ 6`.
* `row_mellin_eq_completed`: the row's theta has Mellin transform `completed S_r D_r q s`.
-/

namespace OAI

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace Bridge.BrandtProbe
open Bridge.BrandtTower Bridge.CMStrip

variable {p : ℕ} {B : BrandtTower p} {η : SevenEighths.HeckeFamily.Character}

/-- The row's coefficient sequence. -/
def RowFamily.coeff (F : RowFamily B η) (r : F.R) (n : ℕ) : ℂ := B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)

/-- **O4.1** The coefficient bound of a nonprincipal row with cusp mass `≤ 6`, for `n ≥ 1` coprime to `p`. -/
theorem row_coeff_bound (F : RowFamily B η) (hH : 0 < B.H) (r : F.R) (hr : (F.rowChar r).residue ≠ 1)
    (hmass : F.cuspMass r ≤ 6) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have h : ‖B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r :=
    row_pairing_bound_nonprincipal (F := F) hH n hn0 hn r hr
  have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hpow : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one]
  have hm : F.cuspMass r ≤ 6 := hmass
  have h1 : (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r ≤ (n : ℝ) * Real.sqrt n * 6 := by
    have h2 : (n.divisors.card : ℝ) * Real.sqrt n ≤ (n : ℝ) * Real.sqrt n := mul_le_mul_of_nonneg_right hd hsq
    have h3 : 0 ≤ (n.divisors.card : ℝ) * Real.sqrt n := by positivity
    exact mul_le_mul h2 hm (F.cuspMass_nonneg r) (by positivity)
  calc ‖F.coeff r n‖ ≤ _ := h
    _ ≤ (n : ℝ) * Real.sqrt n * 6 := h1
    _ = 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hpow]; ring

/-- **O4.2** The row's theta has Mellin transform `completed S_r D_r q s` (the split Mellin integral), given the
`n^{3/2}` bounds on the row and on its dual. -/
theorem row_mellin_eq_completed (F : RowFamily B η) (Dl : DualRow F) (r : F.R)
    (hS : ∀ n : ℕ, ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖Dl.D r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) (s : ℂ) :
    MellinConvergent (theta (F.coeff r) Dl.q) s ∧
      mellin (theta (F.coeff r) Dl.q) s = completed (F.coeff r) (Dl.D r) Dl.q s :=
  ThetaAux.mellin_theta_split Dl.q_pos hS hD (fun y hy => Dl.fricke r y hy) s

end Bridge.BrandtProbe

end

end OAI

#print axioms OAI.Bridge.BrandtProbe.row_coeff_bound
#print axioms OAI.Bridge.BrandtProbe.row_mellin_eq_completed

