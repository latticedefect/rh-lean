import Theorems.Thm_RH_Ruelle_NSpinFull_ruelle_core
import Vendor.Nov01.Ruelle.LeeYangFamily
import Vendor.Whole.Dec13.ExchangeCoupling.ExchangeCoupling

/-!
# Lee–Yang zeros for every Hecke operator

A genus's gluing at a prime is a matrix of neighbour counts `B i j ≥ 0` with reciprocity against the mass weights,
`m i · B i j = m j · B j i` (Eichler's reciprocity for Brandt matrices; `RH.ExchangeCoupling.detailed_balance` at rank 16).
So the exchange fluxes `J i j = m i · B i j` (`flux`) are symmetric and nonnegative: the Ising model coupled by them is a
ferromagnet (`flux_symm`, `flux_nonneg`), and the Lee–Yang circle theorem holds for it at every inverse temperature
`β > 0`:

* `leeYang_inside`, `leeYang_outside`: its partition function `isingZ` has no zero when every fugacity has norm `< 1`, nor
  when every one has norm `> 1` (the record's `RH.Ruelle.NSpinFull.ruelle_core` and
  `RH.ConnectRuelle.isingZ_ne_zero_of_norm_gt_one_vendored`);
* `leeYang_circle`: with one fugacity `z` at every class, every zero has `|z| = 1`.

This holds for every Hecke operator of every genus that satisfies reciprocity, at every prime: the hypothesis is the
reciprocity, nothing about the level. The record had it at level 167 (`Vendor/Nov01/Ruelle/Brandt167.lean`). Instances
here: the rank-16 genus (`E₈ ⊕ E₈`, `D₁₆⁺`) for any reciprocal Kneser counts (`rank16_leeYang_circle`), and at `p = 2` with
its counts `18225`, `12870` and vacuum `32895` (`rank16_leeYang_two`), whose fluxes are the exchange couplings of
`RH.ExchangeCoupling`.

Source: new-physics `thesis_final` Chapter 15 §15.10.3, line 1157 (Eichler's Brandt matrices have nonnegative entries, so the
Ising model they couple is ferromagnetic and Lee–Yang applies at every `β` and every `q`).
-/

set_option autoImplicit false

namespace RH.HeckeLeeYang

open RH.Ruelle.NSpinFull

/-- The exchange fluxes of a gluing: `J i j = m i · B i j`. -/
def flux {n : ℕ} (m : Fin n → ℝ) (B : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ := fun i j => m i * B i j

/-- Reciprocity makes the fluxes symmetric. -/
theorem flux_symm {n : ℕ} {m : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hrec : ∀ i j, m i * B i j = m j * B j i) :
    ∀ i j, flux m B i j = flux m B j i := hrec

theorem flux_nonneg {n : ℕ} {m : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ flux m B i j := fun i j => mul_nonneg (hm i) (hB i j)

variable {n : ℕ} {m : Fin n → ℝ} {B : Fin n → Fin n → ℝ}

/-- **No zero inside the polydisc.** -/
theorem leeYang_inside (hm : ∀ i, 0 ≤ m i) (hB : ∀ i j, 0 ≤ B i j) (hrec : ∀ i j, m i * B i j = m j * B j i)
    {β : ℝ} (hβ : 0 < β) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ < 1) : isingZ n (flux m B) β z ≠ 0 :=
  ruelle_core n (flux m B) β hβ (flux_nonneg hm hB) (flux_symm hrec) z hz

/-- **No zero outside the polydisc.** -/
theorem leeYang_outside (hm : ∀ i, 0 ≤ m i) (hB : ∀ i j, 0 ≤ B i j) (hrec : ∀ i j, m i * B i j = m j * B j i)
    {β : ℝ} (hβ : 0 < β) (z : Fin n → ℂ) (hz : ∀ i, 1 < ‖z i‖) : isingZ n (flux m B) β z ≠ 0 :=
  RH.ConnectRuelle.isingZ_ne_zero_of_norm_gt_one_vendored n (flux m B) β hβ (flux_nonneg hm hB) (flux_symm hrec) z hz

/-- **The Lee–Yang circle for every Hecke operator**: with one fugacity at every class, every zero is on `|z| = 1`. -/
theorem leeYang_circle (hm : ∀ i, 0 ≤ m i) (hB : ∀ i j, 0 ≤ B i j) (hrec : ∀ i j, m i * B i j = m j * B j i)
    {β : ℝ} (hβ : 0 < β) {z : ℂ} (h0 : isingZ n (flux m B) β (fun _ => z) = 0) : ‖z‖ = 1 := by
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact absurd h0 (leeYang_inside hm hB hrec hβ _ fun _ => h)
  · exact h
  · exact absurd h0 (leeYang_outside hm hB hrec hβ _ fun _ => h)

/-! ## The rank-16 genus -/

open RH.ExchangeCoupling

/-- The mass weights of the two classes `E₈ ⊕ E₈`, `D₁₆⁺`: `1/|Aut|`. -/
noncomputable def m16 : Fin 2 → ℝ := ![1 / autE, 1 / autD]

/-- The gluing at a prime: vacuum `N`, `b` neighbours of `E₈ ⊕ E₈` in `D₁₆⁺`, `c` of `D₁₆⁺` in `E₈ ⊕ E₈`. -/
def B16 (N b c : ℝ) : Fin 2 → Fin 2 → ℝ := ![![N - b, b], ![c, N - c]]

theorem autE_pos : 0 < autE := by unfold autE; positivity

theorem autD_pos : 0 < autD := by unfold autD; positivity

theorem m16_nonneg : ∀ i, 0 ≤ m16 i := by
  intro i; fin_cases i
  · simp [m16, autE_pos.le]
  · simp [m16, autD_pos.le]

theorem B16_nonneg {N b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbN : b ≤ N) (hcN : c ≤ N) : ∀ i j, 0 ≤ B16 N b c i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [B16] <;> linarith

theorem B16_rec {N b c : ℝ} (hrec : b * (1 / autE) = c * (1 / autD)) :
    ∀ i j, m16 i * B16 N b c i j = m16 j * B16 N b c j i := by
  intro i j
  rw [one_div, one_div] at hrec
  fin_cases i <;> fin_cases j <;> simp [m16, B16] <;> linarith

/-- **The rank-16 genus at any prime**: for reciprocal Kneser counts, every zero of its Ising model is on the circle. -/
theorem rank16_leeYang_circle {N b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbN : b ≤ N) (hcN : c ≤ N)
    (hrec : b * (1 / autE) = c * (1 / autD)) {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (h0 : isingZ 2 (flux m16 (B16 N b c)) β (fun _ => z) = 0) : ‖z‖ = 1 :=
  leeYang_circle m16_nonneg (B16_nonneg hb hc hbN hcN) (B16_rec hrec) hβ h0

/-- At `p = 2`: counts `18225`, `12870`, vacuum `32895`; the fluxes are the exchange couplings. -/
theorem rank16_leeYang_two {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (h0 : isingZ 2 (flux m16 (B16 32895 18225 12870)) β (fun _ => z) = 0) : ‖z‖ = 1 :=
  rank16_leeYang_circle (by norm_num) (by norm_num) (by norm_num) (by norm_num) rank16_reciprocity hβ h0

end RH.HeckeLeeYang
