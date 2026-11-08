import Mathlib

/-!
Deterministic transfer, with the analytic amplitude estimate an explicit
hypothesis. This file does NOT assert that the octavian amplitude estimate
has been formalized. It proves the finite weighted estimate, its vanishing
polylog envelope, and the equivalence of eventual upper bounds.
-/
namespace DesertTransfer
open Filter
open scoped Topology BigOperators

theorem normalized_amplitude_error (A L e : ℝ)
    (hL : 2 ≤ L) (hA : |A-L| ≤ e) : |A/L-1| ≤ e/2 := by
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have he : 0 ≤ e := le_trans (abs_nonneg _) hA
  have hi : A/L-1 = (A-L)/L := by field_simp
  rw [hi, abs_div, abs_of_pos hLp]
  exact (div_le_div_of_nonneg_right hA hLp.le).trans
    (div_le_div_of_nonneg_left he (by norm_num) hL)

theorem one_weight_error (w A L c e : ℝ)
    (hw : 0 ≤ w) (hL : 2 ≤ L) (hA : |A-L| ≤ e) (hc : |c| ≤ 1) :
    |w*(A/L)*c-w*c| ≤ w*e/2 := by
  have he : 0 ≤ e := le_trans (abs_nonneg _) hA
  have hn := normalized_amplitude_error A L e hL hA
  have hi : w*(A/L)*c-w*c = w*(A/L-1)*c := by ring
  rw [hi, abs_mul, abs_mul, abs_of_nonneg hw]
  calc
    w * |A/L-1| * |c| ≤ (w*(e/2))*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn hw) hc (abs_nonneg _)
        (mul_nonneg hw (div_nonneg he (by norm_num)))
    _ = w*e/2 := by ring

theorem finite_weighted_transfer {ι : Type*} (S : Finset ι)
    (w A L c e : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hL : ∀ i ∈ S, 2 ≤ L i)
    (hA : ∀ i ∈ S, |A i-L i| ≤ e i)
    (hc : ∀ i ∈ S, |c i| ≤ 1) :
    |(∑ i ∈ S, w i*(A i/L i)*c i)-(∑ i ∈ S, w i*c i)|
      ≤ (∑ i ∈ S, w i*e i)/2 := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ S, (w i*(A i/L i)*c i-w i*c i)|
      ≤ ∑ i ∈ S, |w i*(A i/L i)*c i-w i*c i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, w i*e i/2 := Finset.sum_le_sum fun i hi =>
      one_weight_error _ _ _ _ _ (hw i hi) (hL i hi) (hA i hi) (hc i hi)
    _ = (∑ i ∈ S, w i*e i)/2 := by rw [Finset.sum_div]

theorem finite_cosine_transfer {ι : Type*} (S : Finset ι)
    (w A L θ e : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hL : ∀ i ∈ S, 2 ≤ L i)
    (hA : ∀ i ∈ S, |A i-L i| ≤ e i) :
    |(∑ i ∈ S, w i*(A i/L i)*Real.cos (θ i))-
      (∑ i ∈ S, w i*Real.cos (θ i))| ≤ (∑ i ∈ S, w i*e i)/2 := by
  exact finite_weighted_transfer S w A L (fun i => Real.cos (θ i)) e
    hw hL hA (fun i _ => Real.abs_cos_le_one _)

noncomputable def gateWeight (X : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (n : ℝ)^(-(1 : ℝ)/2) *
    (1-Real.log (n : ℝ)/Real.log X)

theorem gateWeight_nonneg (X : ℝ) (n : ℕ)
    (hX : 1 < X) (hn : 1 ≤ n) (hnX : (n : ℝ) ≤ X) :
    0 ≤ gateWeight X n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlog : Real.log (n : ℝ) ≤ Real.log X := Real.log_le_log hnpos hnX
  have htaper : 0 ≤ 1-Real.log (n : ℝ)/Real.log X := by
    have hdiv := (div_le_one (Real.log_pos hX)).2 hlog
    linarith
  unfold gateWeight
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg hnpos.le _)) htaper

theorem conditional_gate_transfer (X t : ℝ) (A L e : ℕ → ℝ)
    (hX : 2 ≤ X)
    (hL : ∀ n ∈ Finset.Icc 2 ⌊X⌋₊, 2 ≤ L n)
    (hA : ∀ n ∈ Finset.Icc 2 ⌊X⌋₊, |A n-L n| ≤ e n) :
    |(∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        gateWeight X n*(A n/L n)*Real.cos (t*Real.log n))-
      (∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        gateWeight X n*Real.cos (t*Real.log n))|
      ≤ (∑ n ∈ Finset.Icc 2 ⌊X⌋₊, gateWeight X n*e n)/2 := by
  apply finite_cosine_transfer
  · intro n hn
    obtain ⟨hmin,hmax⟩ := Finset.mem_Icc.mp hn
    apply gateWeight_nonneg X n (by linarith) (by omega)
    exact (show (n : ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hmax).trans
      (Nat.floor_le (by linarith))
  · exact hL
  · exact hA

theorem polylog_envelope_tends_zero (C b s : ℝ) (hs : 0 < s) :
    Tendsto (fun t : ℝ => C*((Real.log t)^b / t^s)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop b hs).tendsto_div_nhds_zero
  simpa using (tendsto_const_nhds.mul h :
    Tendsto (fun t : ℝ => C*((Real.log t)^b / t^s)) atTop (𝓝 (C*0)))

def EventualUpper (F : ℝ → ℝ → ℝ) (admissible : ℝ → ℝ → Prop)
    (bound : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in atTop, ∀ X, admissible t X → F t X ≤ bound t+C

theorem eventual_upper_transfer (H G : ℝ → ℝ → ℝ)
    (admissible : ℝ → ℝ → Prop) (bound E : ℝ → ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (hclose : ∀ᶠ t in atTop, ∀ X, admissible t X → |H t X-G t X| ≤ E t)
    (hH : EventualUpper H admissible bound) :
    EventualUpper G admissible bound := by
  obtain ⟨C,hC⟩ := hH
  refine ⟨C+1, ?_⟩
  have hsmall : ∀ᶠ t in atTop, E t < 1 := hE.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hclose,hC,hsmall] with t ht hCt hEt
  intro X hX
  have h := ht X hX
  have hab := (abs_le.mp h).1
  have hh := hCt X hX
  linarith

theorem eventual_upper_iff (H G : ℝ → ℝ → ℝ)
    (admissible : ℝ → ℝ → Prop) (bound E : ℝ → ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (hclose : ∀ᶠ t in atTop, ∀ X, admissible t X → |H t X-G t X| ≤ E t) :
    EventualUpper H admissible bound ↔ EventualUpper G admissible bound := by
  constructor
  · exact eventual_upper_transfer H G admissible bound E hE hclose
  · apply eventual_upper_transfer G H admissible bound E hE
    filter_upwards [hclose] with t ht
    intro X hX
    simpa only [abs_sub_comm] using ht X hX

end DesertTransfer

#print axioms DesertTransfer.normalized_amplitude_error
#print axioms DesertTransfer.one_weight_error
#print axioms DesertTransfer.finite_weighted_transfer
#print axioms DesertTransfer.finite_cosine_transfer
#print axioms DesertTransfer.gateWeight_nonneg
#print axioms DesertTransfer.conditional_gate_transfer
#print axioms DesertTransfer.polylog_envelope_tends_zero
#print axioms DesertTransfer.eventual_upper_transfer
#print axioms DesertTransfer.eventual_upper_iff
