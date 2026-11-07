import Theorems
import Vendor.Nov01.Polya
import Plans.Nov01.Ruelle.Proof
import Plans.Nov01.Ruelle.Full
import Plans.Nov01.Ruelle.AsanoLemma
import Plans.Nov01.Ruelle.NSpinFull
import Plans.Nov01.Ruelle.BrandtData
import Plans.Nov01.Ruelle.Brandt167
import Plans.Nov01.Ruelle.LeeYangFamily
import Plans.Nov01.Ruelle.PrimonFerromagnet
import Plans.Nov01.Ruelle.Ising167
import Plans.Nov01.Ruelle.PrimonStages
import Scan.plans_2026_11_01.bostconnes.BCLeeYang
import Scan.plans_2026_11_01.connect_leeyang.Composites

open ClassicalRH.LeeYang ClassicalRH.LeeYang.NSpinFull

-- 1
example : ∀ {g h w : ℂ}, g ≠ 0 → ‖w‖ < 1 → ‖h‖ ≤ ‖g‖ → g + w * h ≠ 0 := fun {g h w} => @RH.WeilParity.nonvanishing_of_ratio_bound g h w
example : ∀ {g h z : ℂ}, g ≠ 0 → ‖z‖ < 1 → ‖h‖ ≤ ‖g‖ → g + z * h ≠ 0 := @Proof.lee_yang_induction
example : ∀ {g h z : ℂ}, g ≠ 0 → ‖z‖ < 1 → ‖h‖ ≤ ‖g‖ → g + z * h ≠ 0 := @RH.WeilParity.nonvanishing_of_ratio_bound
example : ∀ {g h z : ℂ}, g ≠ 0 → ‖z‖ < 1 → ‖h‖ ≤ ‖g‖ → g + z * h ≠ 0 := @Proof.asano_contraction
example : ∀ {g h z : ℂ}, g ≠ 0 → ‖z‖ < 1 → ‖h‖ ≤ ‖g‖ → g + z * h ≠ 0 := @Proof.nonvanishing_of_ratio_bound
-- 2
example : ∀ {a b : ℂ}, ‖a‖ < ‖b‖ → b + a ≠ 0 := @RH.WeilParity.ne_zero_of_norm_lt
example : @Proof.ne_zero_of_norm_lt = @RH.WeilParity.ne_zero_of_norm_lt := rfl
-- 3
example : @Proof.blaschke_identity = @RH.WeilParity.blaschke_identity := rfl
example : @Proof.blaschke_norm_le = @RH.WeilParity.blaschke_norm_le := rfl
-- 4
example : ∀ (n : ℕ), 0 ≤ ArithmeticFunction.vonMangoldt n := @Proof.eichler_is_ferromagnetic
example : ∀ (n : ℕ), 0 ≤ ArithmeticFunction.vonMangoldt n := fun n => ArithmeticFunction.vonMangoldt_nonneg
-- 5
example : ∀ (lam : ℝ), lam ^ 2 ≤ 8 → ∀ (u : ℂ), 2 * u ^ 2 - ↑lam * u + 1 = 0 → Complex.normSq u = 1 / 2 := @RH.ConnectRuelle.ihara_rh_of_leeYang_site
example : ∀ (lam : ℝ), lam ^ 2 ≤ 8 → ∀ (u : ℂ), 2 * u ^ 2 - ↑lam * u + 1 = 0 → Complex.normSq u = 1 / 2 := @RH.Thesis.Ramanujan167.ihara_root_on_circle
example := @RH.ConnectRuelle.brandt167_ihara_rh_via_site
example : @RH.ConnectRuelle.brandt167_ihara_rh_via_site = @RH.Thesis.Ramanujan167.brandt167_ihara_rh := rfl
-- 6 sealed site from lee_yang_two_spins
example (c : ℝ) (hc : c ^ 2 ≤ 4) {w : ℂ} (hw : ‖w‖ < 1) : 1 - (c : ℂ) * w + w ^ 2 ≠ 0 := by
  have hc2 : |c / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (c + 2), sq_nonneg (c - 2)]
  have h := @Proof.lee_yang_two_spins (((-c/2 : ℝ)) : ℂ) w w (by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg]; exact hc2) hw hw
  intro h0; apply h
  simp only [Proof.conj, Complex.conj_ofReal]
  push_cast
  linear_combination h0
-- 7 LeeYang predicate
example (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β) (h0 : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) :
    RH.LeeYangPrimes.LeeYang (isingZ n J β) := fun z hz => ruelle_core n J β hβ h0 hs z hz
-- 8
example : ∀ (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ), 0 < β → (∀ i j, 0 ≤ J i j) → (∀ i j, J i j ≤ 1) → (∀ i j, J i j = J j i) →
    ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ < 1) → isingZ n J β z ≠ 0 :=
  fun n J β hβ h0 _ hs z hz => ruelle_core n J β hβ h0 hs z hz
example : ∀ (J : Fin 15 → Fin 15 → ℝ) (β : ℝ), 0 < β → (∀ i j, 0 ≤ J i j) → (∀ i j, J i j ≤ 1) → (∀ i j, J i j = J j i) →
    ∀ z : Fin 15 → ℂ, (∀ k, ‖z k‖ < 1) → isingZ 15 J β z ≠ 0 :=
  fun J β hβ h0 _ hs z hz => ruelle_core 15 J β hβ h0 hs z hz
-- 9 s-plane door as instance of sealed Hurwitz
#check @RH.Hurwitz.riemannHypothesis_of_zeroFree_limit
-- 10 realzero door vs vendored polya
example (t : ℂ) : RH.ConnectLeeYang.xiLine t = RH.Thesis.Polya.xiLine t := by
  unfold RH.ConnectLeeYang.xiLine; rw [RH.Thesis.Polya.xiLine_eq_xi_vendored, mul_comm]
-- 11 composites
example : ∀ (a : ℕ → ℝ), (∀ p, Nat.Prime p → a p ^ 2 ≤ 4 * p) → ∀ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s | 1/2 < s.re} → L 2 ≠ 0 → (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0) → TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L Filter.atTop {s | 1/2 < s.re} → RH.Hub.Leaf :=
  fun a ha L hL hL2 hLζ hc => RH.Hub.leaf_iff_mathlibRH.2 (RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages a ha L hL hL2 hLζ hc)
#print axioms RH.ConnectLeeYang.widenCore_of_leeYang_stages
