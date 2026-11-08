import TwistedLocalizationBound

/-!
# V288 endpoint mass: uncompiled source draft

This module uses the frozen V287 block and public scalar-charge suppliers.
The two endpoints match INTENDED_STATEMENT.md. No build or proof-validation
claim accompanies this source-preparation artifact.
-/

open Finset

namespace DesertTargetAudit.V288

open DesertTargetAudit.V287

noncomputable def edgeSet (x w : ℝ) : Finset (ℕ × ℕ) :=
  (DesertTargetAudit.V287.blk x w ×ˢ DesertTargetAudit.V287.blk x w).filter
    (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2)

noncomputable def pairWeight (m n : ℕ) : ℝ :=
  (Real.sqrt n - Real.sqrt m) / ((m : ℝ) * n)

noncomputable def endpointMass (g : ℕ → ℝ) (x w : ℝ) : ℝ :=
  ∑ q ∈ edgeSet x w, (g q.1 + g q.2) * pairWeight q.1 q.2

noncomputable def twistedLoad (g θ : ℕ → ℝ) (x w : ℝ) : ℝ :=
  ∑ q ∈ edgeSet x w, |θ q.1 * g q.1 - θ q.2 * g q.2| *
    pairWeight q.1 q.2

noncomputable def localizationR (x w : ℝ) : ℝ :=
  (Real.sqrt w - 1) / Real.sqrt x *
    ((w - 1) * Real.log (w * x) * (1 + Real.log (w * x)) +
      w * Real.log (w * x))

/-- On a noncoprime edge each endpoint retains its entire Mangoldt charge. -/
theorem charge_eq_vonMangoldt_of_gcd {a b : ℕ} (hg : 1 < Nat.gcd a b) :
    charge a b = ArithmeticFunction.vonMangoldt a := by
  by_cases ha : IsPrimePow a
  · rw [charge, if_pos (minFac_dvd_of_gcd ha hg)]
  · simp only [charge, vonMangoldt_eq_zero ha, ite_self]

/-- The endpoint term has the same scalar-charge upper bound as V287. -/
theorem endpoint_term_le {x w : ℝ} (hx : 0 < x) {q : ℕ × ℕ}
    (hq : q ∈ edgeSet x w) :
    ((ArithmeticFunction.vonMangoldt q.1 : ℝ) + ArithmeticFunction.vonMangoldt q.2) *
        pairWeight q.1 q.2 ≤
      (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
        (charge q.1 q.2 + charge q.2 q.1) := by
  rw [edgeSet, Finset.mem_filter, Finset.mem_product] at hq
  obtain ⟨⟨h1, h2⟩, hlt, hg⟩ := hq
  have hg' : 1 < Nat.gcd q.2 q.1 := by rwa [Nat.gcd_comm]
  have hweight := (weight_le hx h1 h2 hlt).2
  calc _ = (charge q.1 q.2 + charge q.2 q.1) * pairWeight q.1 q.2 := by
        rw [charge_eq_vonMangoldt_of_gcd hg, charge_eq_vonMangoldt_of_gcd hg']
    _ ≤ (charge q.1 q.2 + charge q.2 q.1) *
          ((Real.sqrt w - 1) * Real.sqrt x / (x * x)) :=
        mul_le_mul_of_nonneg_left hweight
          (add_nonneg (charge_nonneg _ _) (charge_nonneg _ _))
    _ = _ := mul_comm _ _

/-- Actual Mangoldt endpoint mass, for every real admissible block and width. -/
theorem endpointMass_vonMangoldt_le (x w : ℝ) (hx : 2 ≤ x) (hw : 1 < w) :
    endpointMass ArithmeticFunction.vonMangoldt x w ≤ localizationR x w := by
  have hx0 : 0 < x := by linarith
  have hwx : 2 < w * x := by nlinarith
  have hL0 : 0 ≤ Real.log (w * x) := Real.log_nonneg (by linarith)
  have hsw : 1 ≤ Real.sqrt w := by
    have h := Real.sqrt_le_sqrt hw.le
    rwa [Real.sqrt_one] at h
  have hc0 : 0 ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) :=
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg x)) (mul_self_nonneg x)
  -- Assemble V287's public scalar-sum estimates at the exact ceiling endpoint.
  have hceil : 2 < ⌈w * x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hwx)
  have hM : 0 < ⌈w * x⌉₊ - 1 := by omega
  have hMI : ∀ a ∈ blk x w, a ≤ ⌈w * x⌉₊ - 1 := by
    intro a ha
    rw [blk, Finset.mem_Ico] at ha
    omega
  have hI : ∀ a ∈ blk x w, 0 < a := by
    intro a ha
    have h := ((mem_blk x w a).1 ha).1
    have : (0 : ℝ) < a := by linarith
    exact_mod_cast this
  have hlogM : Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) ≤ Real.log (w * x) := by
    have h1 : (⌈w * x⌉₊ - 1) + 1 = ⌈w * x⌉₊ := by omega
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ w * x by linarith)
    rw [← h1] at h2
    push_cast at h2
    have h3 : (0 : ℝ) < ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hM
    exact Real.log_le_log h3 (by linarith)
  have hlogM0 : 0 ≤ Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hM)
  have h4b : ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a / a.minFac ≤
      Real.log (w * x) * (1 + Real.log (w * x)) :=
    (sum_div_minFac_le (blk x w) hM hMI hI).trans
      (mul_le_mul hlogM (by linarith) (by linarith) hL0)
  have h4a := sum_vonMangoldt_le (by linarith : (1 : ℝ) ≤ x) hw.le
  have hw1x : 0 ≤ (w - 1) * x := mul_nonneg (by linarith) hx0.le
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  unfold endpointMass localizationR
  calc _ ≤ ∑ q ∈ edgeSet x w,
          (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
            (charge q.1 q.2 + charge q.2 q.1) :=
        Finset.sum_le_sum fun q hq => endpoint_term_le hx0 hq
    _ = (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ q ∈ edgeSet x w, (charge q.1 q.2 + charge q.2 q.1) := by
        rw [Finset.mul_sum]
    _ ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ q ∈ blk x w ×ˢ blk x w, charge q.1 q.2 :=
        mul_le_mul_of_nonneg_left (pair_sum_le _ charge charge_nonneg) hc0
    _ = (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a *
            (((blk x w).filter (fun b => a.minFac ∣ b)).card : ℝ) := by
        rw [product_sum_eq]
    _ ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a *
            ((w - 1) * x / a.minFac + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hc0
        exact mul_le_mul_of_nonneg_left (card_dvd_le hx0.le hw.le (Nat.minFac_pos a))
          ArithmeticFunction.vonMangoldt_nonneg
    _ = (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ((w - 1) * x * ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a / a.minFac +
            ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a) := by
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ((w - 1) * x * (Real.log (w * x) * (1 + Real.log (w * x))) +
            w * x * Real.log (w * x)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h4b hw1x) h4a) hc0
    _ = (Real.sqrt w - 1) / Real.sqrt x *
          ((w - 1) * (Real.log (w * x) * (1 + Real.log (w * x))) + w * Real.log (w * x)) :=
        final_algebra x (Real.sqrt x) _ _ _ w (Real.sqrt_pos.2 hx0) hsx
    _ = _ := by ring

/-- Endpoint mass dominates every bounded twist for arbitrary nonnegative data. -/
theorem twistedLoad_le_endpointMass (g θ : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hθ : ∀ n, |θ n| ≤ 1)
    (x w : ℝ) (hx : 2 ≤ x) (_hw : 1 < w) :
    twistedLoad g θ x w ≤ endpointMass g x w := by
  have hx0 : 0 < x := by linarith
  unfold twistedLoad endpointMass
  refine Finset.sum_le_sum fun q hq => ?_
  rw [edgeSet, Finset.mem_filter, Finset.mem_product] at hq
  obtain ⟨⟨h1, h2⟩, hlt, _⟩ := hq
  have hweight : 0 ≤ pairWeight q.1 q.2 := (weight_le hx0 h1 h2 hlt).1
  have hleft : |θ q.1 * g q.1| ≤ g q.1 := by
    rw [abs_mul, abs_of_nonneg (hg q.1)]
    exact mul_le_of_le_one_left (hg q.1) (hθ q.1)
  have hright : |θ q.2 * g q.2| ≤ g q.2 := by
    rw [abs_mul, abs_of_nonneg (hg q.2)]
    exact mul_le_of_le_one_left (hg q.2) (hθ q.2)
  have htriangle : |θ q.1 * g q.1 - θ q.2 * g q.2| ≤
      |θ q.1 * g q.1| + |θ q.2 * g q.2| := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_abs_self (θ q.1 * g q.1), neg_abs_le (θ q.2 * g q.2)]
    · linarith [neg_abs_le (θ q.1 * g q.1), le_abs_self (θ q.2 * g q.2)]
  exact mul_le_mul_of_nonneg_right (htriangle.trans (add_le_add hleft hright)) hweight

end DesertTargetAudit.V288
