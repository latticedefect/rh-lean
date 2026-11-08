import Mathlib

/- V114 bundle. See PROOF_STATUS.md for explicit theorem scope. -/


/- Source: DeterministicTransfer.lean -/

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


/- Source: source/SourceJacobi.lean -/

/-! Exact polynomial/rational certificate only.
The analytic spherical projection theorem and original-table shell sums
are NOT asserted or formalized in this file. -/
namespace V114Source

def jacobi16 (u : ℚ) : ℚ :=
  (1 : ℚ) * u^0 +
  (-304 : ℚ) * u^1 +
  (22800 : ℚ) * u^2 +
  (-744800 : ℚ) * u^3 +
  (13313300 : ℚ) * u^4 +
  (-146978832 : ℚ) * u^5 +
  (1077844768 : ℚ) * u^6 +
  (-5499208000 : ℚ) * u^7 +
  (20106479250 : ℚ) * u^8 +
  (-53617278000 : ℚ) * u^9 +
  (105089864880 : ℚ) * u^10 +
  (-151120962720 : ℚ) * u^11 +
  (157417669500 : ℚ) * u^12 +
  (-115501722000 : ℚ) * u^13 +
  (56572272000 : ℚ) * u^14 +
  (-16594533120 : ℚ) * u^15 +
  (2203961430 : ℚ) * u^16

def jacobi16Derivative (u : ℚ) : ℚ :=
  (-304 : ℚ) * u^0 +
  (45600 : ℚ) * u^1 +
  (-2234400 : ℚ) * u^2 +
  (53253200 : ℚ) * u^3 +
  (-734894160 : ℚ) * u^4 +
  (6467068608 : ℚ) * u^5 +
  (-38494456000 : ℚ) * u^6 +
  (160851834000 : ℚ) * u^7 +
  (-482555502000 : ℚ) * u^8 +
  (1050898648800 : ℚ) * u^9 +
  (-1662330589920 : ℚ) * u^10 +
  (1889012034000 : ℚ) * u^11 +
  (-1501522386000 : ℚ) * u^12 +
  (792011808000 : ℚ) * u^13 +
  (-248917996800 : ℚ) * u^14 +
  (35263382880 : ℚ) * u^15

def jacobi16SecondDerivative (u : ℚ) : ℚ :=
  (45600 : ℚ) * u^0 +
  (-4468800 : ℚ) * u^1 +
  (159759600 : ℚ) * u^2 +
  (-2939576640 : ℚ) * u^3 +
  (32335343040 : ℚ) * u^4 +
  (-230966736000 : ℚ) * u^5 +
  (1125962838000 : ℚ) * u^6 +
  (-3860444016000 : ℚ) * u^7 +
  (9458087839200 : ℚ) * u^8 +
  (-16623305899200 : ℚ) * u^9 +
  (20779132374000 : ℚ) * u^10 +
  (-18018268632000 : ℚ) * u^11 +
  (10296153504000 : ℚ) * u^12 +
  (-3484851955200 : ℚ) * u^13 +
  (528950743200 : ℚ) * u^14

def jacobi16Square (u : ℚ) : ℚ :=
  (1 : ℚ) * u^0 +
  (-608 : ℚ) * u^1 +
  (138016 : ℚ) * u^2 +
  (-15352000 : ℚ) * u^3 +
  (999305000 : ℚ) * u^4 +
  (-42351324064 : ℚ) * u^5 +
  (1253332339392 : ℚ) * u^6 +
  (-27200054454144 : ℚ) * u^7 +
  (448717077880500 : ℚ) * u^8 +
  (-5782199993284000 : ℚ) * u^9 +
  (59443403731066784 : ℚ) * u^10 +
  (-495725698136074432 : ℚ) * u^11 +
  (3398403453361136584 : ℚ) * u^12 +
  (-19356213547448540000 : ℚ) * u^13 +
  (92376369509410960000 : ℚ) * u^14 +
  (-371877227504572642560 : ℚ) * u^15 +
  (1269306061779687904080 : ℚ) * u^16 +
  (-3687135881093382447360 : ℚ) * u^17 +
  (9137705475918948720000 : ℚ) * u^18 +
  (-19343691863203905120000 : ℚ) * u^19 +
  (34976724267079661146080 : ℚ) * u^20 +
  (-53946468868688663879040 : ℚ) * u^21 +
  (70771527545642704634880 : ℚ) * u^22 +
  (-78612398070899971200000 : ℚ) * u^23 +
  (73448265561266738025000 : ℚ) * u^24 +
  (-57186711528791302411200 : ℚ) * u^25 +
  (36630389877811005729600 : ℚ) * u^26 +
  (-18959064673485391459200 : ℚ) * u^27 +
  (7727701205491024050000 : ℚ) * u^28 +
  (-2386703563528462200000 : ℚ) * u^29 +
  (524744740461714854400 : ℚ) * u^30 +
  (-73147421890675123200 : ℚ) * u^31 +
  (4857445984927644900 : ℚ) * u^32

theorem jacobi16_ode (u : ℚ) :
    u * (1-u) * jacobi16SecondDerivative u +
      (1-4*u) * jacobi16Derivative u + 304 * jacobi16 u = 0 := by
  unfold jacobi16SecondDerivative jacobi16Derivative jacobi16
  ring

theorem jacobi16_square_identity (u : ℚ) :
    jacobi16 u ^ 2 = jacobi16Square u := by
  unfold jacobi16 jacobi16Square
  ring

def weightedMomentData (k : ℕ) : ℚ := 3 * (
  (1 : ℚ) * (1 / ((k : ℚ) + 1) - 2 / ((k : ℚ) + 2) + 1 / ((k : ℚ) + 3)) +
  (-304 : ℚ) * (1 / ((k : ℚ) + 2) - 2 / ((k : ℚ) + 3) + 1 / ((k : ℚ) + 4)) +
  (22800 : ℚ) * (1 / ((k : ℚ) + 3) - 2 / ((k : ℚ) + 4) + 1 / ((k : ℚ) + 5)) +
  (-744800 : ℚ) * (1 / ((k : ℚ) + 4) - 2 / ((k : ℚ) + 5) + 1 / ((k : ℚ) + 6)) +
  (13313300 : ℚ) * (1 / ((k : ℚ) + 5) - 2 / ((k : ℚ) + 6) + 1 / ((k : ℚ) + 7)) +
  (-146978832 : ℚ) * (1 / ((k : ℚ) + 6) - 2 / ((k : ℚ) + 7) + 1 / ((k : ℚ) + 8)) +
  (1077844768 : ℚ) * (1 / ((k : ℚ) + 7) - 2 / ((k : ℚ) + 8) + 1 / ((k : ℚ) + 9)) +
  (-5499208000 : ℚ) * (1 / ((k : ℚ) + 8) - 2 / ((k : ℚ) + 9) + 1 / ((k : ℚ) + 10)) +
  (20106479250 : ℚ) * (1 / ((k : ℚ) + 9) - 2 / ((k : ℚ) + 10) + 1 / ((k : ℚ) + 11)) +
  (-53617278000 : ℚ) * (1 / ((k : ℚ) + 10) - 2 / ((k : ℚ) + 11) + 1 / ((k : ℚ) + 12)) +
  (105089864880 : ℚ) * (1 / ((k : ℚ) + 11) - 2 / ((k : ℚ) + 12) + 1 / ((k : ℚ) + 13)) +
  (-151120962720 : ℚ) * (1 / ((k : ℚ) + 12) - 2 / ((k : ℚ) + 13) + 1 / ((k : ℚ) + 14)) +
  (157417669500 : ℚ) * (1 / ((k : ℚ) + 13) - 2 / ((k : ℚ) + 14) + 1 / ((k : ℚ) + 15)) +
  (-115501722000 : ℚ) * (1 / ((k : ℚ) + 14) - 2 / ((k : ℚ) + 15) + 1 / ((k : ℚ) + 16)) +
  (56572272000 : ℚ) * (1 / ((k : ℚ) + 15) - 2 / ((k : ℚ) + 16) + 1 / ((k : ℚ) + 17)) +
  (-16594533120 : ℚ) * (1 / ((k : ℚ) + 16) - 2 / ((k : ℚ) + 17) + 1 / ((k : ℚ) + 18)) +
  (2203961430 : ℚ) * (1 / ((k : ℚ) + 17) - 2 / ((k : ℚ) + 18) + 1 / ((k : ℚ) + 19)))

def weightedLogData : ℚ := -3 * (
  (1 : ℚ) * (1 / (1 : ℚ)^2 - 2 / (2 : ℚ)^2 + 1 / (3 : ℚ)^2) +
  (-304 : ℚ) * (1 / (2 : ℚ)^2 - 2 / (3 : ℚ)^2 + 1 / (4 : ℚ)^2) +
  (22800 : ℚ) * (1 / (3 : ℚ)^2 - 2 / (4 : ℚ)^2 + 1 / (5 : ℚ)^2) +
  (-744800 : ℚ) * (1 / (4 : ℚ)^2 - 2 / (5 : ℚ)^2 + 1 / (6 : ℚ)^2) +
  (13313300 : ℚ) * (1 / (5 : ℚ)^2 - 2 / (6 : ℚ)^2 + 1 / (7 : ℚ)^2) +
  (-146978832 : ℚ) * (1 / (6 : ℚ)^2 - 2 / (7 : ℚ)^2 + 1 / (8 : ℚ)^2) +
  (1077844768 : ℚ) * (1 / (7 : ℚ)^2 - 2 / (8 : ℚ)^2 + 1 / (9 : ℚ)^2) +
  (-5499208000 : ℚ) * (1 / (8 : ℚ)^2 - 2 / (9 : ℚ)^2 + 1 / (10 : ℚ)^2) +
  (20106479250 : ℚ) * (1 / (9 : ℚ)^2 - 2 / (10 : ℚ)^2 + 1 / (11 : ℚ)^2) +
  (-53617278000 : ℚ) * (1 / (10 : ℚ)^2 - 2 / (11 : ℚ)^2 + 1 / (12 : ℚ)^2) +
  (105089864880 : ℚ) * (1 / (11 : ℚ)^2 - 2 / (12 : ℚ)^2 + 1 / (13 : ℚ)^2) +
  (-151120962720 : ℚ) * (1 / (12 : ℚ)^2 - 2 / (13 : ℚ)^2 + 1 / (14 : ℚ)^2) +
  (157417669500 : ℚ) * (1 / (13 : ℚ)^2 - 2 / (14 : ℚ)^2 + 1 / (15 : ℚ)^2) +
  (-115501722000 : ℚ) * (1 / (14 : ℚ)^2 - 2 / (15 : ℚ)^2 + 1 / (16 : ℚ)^2) +
  (56572272000 : ℚ) * (1 / (15 : ℚ)^2 - 2 / (16 : ℚ)^2 + 1 / (17 : ℚ)^2) +
  (-16594533120 : ℚ) * (1 / (16 : ℚ)^2 - 2 / (17 : ℚ)^2 + 1 / (18 : ℚ)^2) +
  (2203961430 : ℚ) * (1 / (17 : ℚ)^2 - 2 / (18 : ℚ)^2 + 1 / (19 : ℚ)^2))

def weightedSquareData : ℚ := 3 * (
  (1 : ℚ) * (1 / (1 : ℚ) - 2 / (2 : ℚ) + 1 / (3 : ℚ)) +
  (-608 : ℚ) * (1 / (2 : ℚ) - 2 / (3 : ℚ) + 1 / (4 : ℚ)) +
  (138016 : ℚ) * (1 / (3 : ℚ) - 2 / (4 : ℚ) + 1 / (5 : ℚ)) +
  (-15352000 : ℚ) * (1 / (4 : ℚ) - 2 / (5 : ℚ) + 1 / (6 : ℚ)) +
  (999305000 : ℚ) * (1 / (5 : ℚ) - 2 / (6 : ℚ) + 1 / (7 : ℚ)) +
  (-42351324064 : ℚ) * (1 / (6 : ℚ) - 2 / (7 : ℚ) + 1 / (8 : ℚ)) +
  (1253332339392 : ℚ) * (1 / (7 : ℚ) - 2 / (8 : ℚ) + 1 / (9 : ℚ)) +
  (-27200054454144 : ℚ) * (1 / (8 : ℚ) - 2 / (9 : ℚ) + 1 / (10 : ℚ)) +
  (448717077880500 : ℚ) * (1 / (9 : ℚ) - 2 / (10 : ℚ) + 1 / (11 : ℚ)) +
  (-5782199993284000 : ℚ) * (1 / (10 : ℚ) - 2 / (11 : ℚ) + 1 / (12 : ℚ)) +
  (59443403731066784 : ℚ) * (1 / (11 : ℚ) - 2 / (12 : ℚ) + 1 / (13 : ℚ)) +
  (-495725698136074432 : ℚ) * (1 / (12 : ℚ) - 2 / (13 : ℚ) + 1 / (14 : ℚ)) +
  (3398403453361136584 : ℚ) * (1 / (13 : ℚ) - 2 / (14 : ℚ) + 1 / (15 : ℚ)) +
  (-19356213547448540000 : ℚ) * (1 / (14 : ℚ) - 2 / (15 : ℚ) + 1 / (16 : ℚ)) +
  (92376369509410960000 : ℚ) * (1 / (15 : ℚ) - 2 / (16 : ℚ) + 1 / (17 : ℚ)) +
  (-371877227504572642560 : ℚ) * (1 / (16 : ℚ) - 2 / (17 : ℚ) + 1 / (18 : ℚ)) +
  (1269306061779687904080 : ℚ) * (1 / (17 : ℚ) - 2 / (18 : ℚ) + 1 / (19 : ℚ)) +
  (-3687135881093382447360 : ℚ) * (1 / (18 : ℚ) - 2 / (19 : ℚ) + 1 / (20 : ℚ)) +
  (9137705475918948720000 : ℚ) * (1 / (19 : ℚ) - 2 / (20 : ℚ) + 1 / (21 : ℚ)) +
  (-19343691863203905120000 : ℚ) * (1 / (20 : ℚ) - 2 / (21 : ℚ) + 1 / (22 : ℚ)) +
  (34976724267079661146080 : ℚ) * (1 / (21 : ℚ) - 2 / (22 : ℚ) + 1 / (23 : ℚ)) +
  (-53946468868688663879040 : ℚ) * (1 / (22 : ℚ) - 2 / (23 : ℚ) + 1 / (24 : ℚ)) +
  (70771527545642704634880 : ℚ) * (1 / (23 : ℚ) - 2 / (24 : ℚ) + 1 / (25 : ℚ)) +
  (-78612398070899971200000 : ℚ) * (1 / (24 : ℚ) - 2 / (25 : ℚ) + 1 / (26 : ℚ)) +
  (73448265561266738025000 : ℚ) * (1 / (25 : ℚ) - 2 / (26 : ℚ) + 1 / (27 : ℚ)) +
  (-57186711528791302411200 : ℚ) * (1 / (26 : ℚ) - 2 / (27 : ℚ) + 1 / (28 : ℚ)) +
  (36630389877811005729600 : ℚ) * (1 / (27 : ℚ) - 2 / (28 : ℚ) + 1 / (29 : ℚ)) +
  (-18959064673485391459200 : ℚ) * (1 / (28 : ℚ) - 2 / (29 : ℚ) + 1 / (30 : ℚ)) +
  (7727701205491024050000 : ℚ) * (1 / (29 : ℚ) - 2 / (30 : ℚ) + 1 / (31 : ℚ)) +
  (-2386703563528462200000 : ℚ) * (1 / (30 : ℚ) - 2 / (31 : ℚ) + 1 / (32 : ℚ)) +
  (524744740461714854400 : ℚ) * (1 / (31 : ℚ) - 2 / (32 : ℚ) + 1 / (33 : ℚ)) +
  (-73147421890675123200 : ℚ) * (1 / (32 : ℚ) - 2 / (33 : ℚ) + 1 / (34 : ℚ)) +
  (4857445984927644900 : ℚ) * (1 / (33 : ℚ) - 2 / (34 : ℚ) + 1 / (35 : ℚ)))

theorem jacobi16_small_moment_data (k : ℕ) (hk : k < 16) :
    weightedMomentData k = 0 := by
  interval_cases k <;> norm_num [weightedMomentData]

theorem jacobi16_log_moment_data : weightedLogData = -(3 : ℚ)/304 := by
  norm_num [weightedLogData]

theorem jacobi16_norm_data : weightedSquareData = (3 : ℚ)/35 := by
  norm_num [weightedSquareData]

theorem projection_coefficient_data :
    (-(1 : ℚ)/8) * weightedLogData / weightedSquareData = 35/2432 := by
  rw [jacobi16_log_moment_data, jacobi16_norm_data]
  norm_num

-- These certify arithmetic of supplied checksums, not their shell provenance.
theorem checksum_one_nonzero :
    (52829 - 29816 : ZMod 65537) = 23013 ∧
      (23013 : ZMod 65537) ≠ 0 := by decide

theorem checksum_two_nonzero :
    (81316 - 618630 : ZMod 1000033) = 462719 ∧
      (462719 : ZMod 1000033) ≠ 0 := by decide

theorem nonzero_from_integer_residue (a b : ℤ)
    (h : (a-b) % 65537 = 23013) : a ≠ b := by
  intro hab
  subst b
  norm_num at h

end V114Source

#print axioms V114Source.jacobi16_ode
#print axioms V114Source.jacobi16_square_identity
#print axioms V114Source.jacobi16_small_moment_data
#print axioms V114Source.jacobi16_log_moment_data
#print axioms V114Source.jacobi16_norm_data
#print axioms V114Source.projection_coefficient_data
#print axioms V114Source.checksum_one_nonzero
#print axioms V114Source.checksum_two_nonzero
#print axioms V114Source.nonzero_from_integer_residue


/- Source: returns/NontracialWitness.lean -/

/- Exact arithmetic witness only. The limiting state theorem is a separate paper proof.
   starZ below is copied byte-for-byte from the original source; starQ is its rational lift. -/
namespace DesertNontracialWitness

def starZ (u v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]

def starQ (u v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]


def octNorm (y : Fin 8 → ℚ) : ℚ :=
  y 0^2+2*y 1^2+3*y 2^2+6*y 3^2+y 4^2+2*y 5^2+3*y 6^2+6*y 7^2

def cm2 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 1+6*y 2*y 3+2*y 4*y 5+6*y 6*y 7

def cm3 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 2+4*y 1*y 3+2*y 4*y 6+4*y 5*y 7

def cm6 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 3+2*y 1*y 2+2*y 4*y 7+2*y 5*y 6

def fieldNorm (y : Fin 8 → ℚ) : ℚ :=
  (octNorm y^2+2*cm2 y^2-3*cm3 y^2-6*cm6 y^2)^2
    -8*(octNorm y*cm2 y-3*cm3 y*cm6 y)^2

def unitI : Fin 8 → ℚ := ![0,0,0,0,1,0,0,0]
def liftTwo : Fin 8 → ℚ := ![1,0,0,0,1,0,0,0]
def liftX : Fin 8 → ℚ := ![0,1,0,0,1,0,0,0]
def liftXbar : Fin 8 → ℚ := ![0,-1,0,0,-1,0,0,0]
def scaledV : Fin 8 → ℚ := ![0,2,0,0,-1,0,0,0]
def witnessY : Fin 8 → ℚ := ![1,1,1,0,0,0,0,0]
def witnessW : Fin 8 → ℚ := ![-4,2,0,-2,-1,-1,1,0]

theorem i_octNorm (y : Fin 8 → ℚ) : octNorm (starQ unitI y)=octNorm y := by
  simp only [octNorm, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem i_cm2 (y : Fin 8 → ℚ) : cm2 (starQ unitI y)=cm2 y := by
  simp only [cm2, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem i_cm3 (y : Fin 8 → ℚ) : cm3 (starQ unitI y)= -cm3 y := by
  simp only [cm3, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem i_cm6 (y : Fin 8 → ℚ) : cm6 (starQ unitI y)= -cm6 y := by
  simp only [cm6, starQ, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The chosen subgroup element preserves the complete field-norm polynomial. -/
theorem i_preserves_fieldNorm (y : Fin 8 → ℚ) :
    fieldNorm (starQ unitI y)=fieldNorm y := by
  unfold fieldNorm
  rw [i_octNorm, i_cm2, i_cm3, i_cm6]
  ring

/-- Unnormalized conjugation identity; division by3 gives R L_i R^{-1}. -/
theorem conjugation_scaled (y : Fin 8 → ℚ) :
    starQ liftX (starQ unitI (starQ liftXbar y)) = starQ scaledV y := by
  funext k
  fin_cases k <;>
    simp only [starQ, liftX, liftXbar, unitI, scaledV,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem scaled_conjugate_octNorm (y : Fin 8 → ℚ) :
    octNorm (starQ scaledV y)=9*octNorm y := by
  simp only [octNorm, starQ, scaledV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem inverse_scaled (y : Fin 8 → ℚ) :
    starQ liftXbar (starQ liftX y) = fun k => 3*y k := by
  funext k
  fin_cases k <;>
    simp only [starQ, liftX, liftXbar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem prime_two_square (y : Fin 8 → ℚ) :
    starQ liftTwo (starQ liftTwo y) = fun k => 2 * (starQ unitI y) k := by
  funext k
  fin_cases k <;>
    simp only [starQ, liftTwo, unitI, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem prime_two_norm : octNorm liftTwo=2 := by
  simp only [octNorm, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem lift_norm : octNorm liftX=3 := by
  simp only [octNorm, liftX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem scaled_witness_image : starQ scaledV witnessY=witnessW := by
  funext k
  fin_cases k <;>
    simp only [starQ, scaledV, witnessY, witnessW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> norm_num

theorem witness_norm : fieldNorm witnessY=64 := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, witnessY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem witness_image_norm : fieldNorm witnessW=1345600 := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, witnessW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem normalized_witness_image_norm :
    fieldNorm (fun k => witnessW k/3)=1345600/6561 := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, witnessW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- An unconditional rational-polynomial counterexample to conjugation invariance. -/
theorem conjugated_map_not_fieldNorm_preserving :
    fieldNorm (fun k => (starQ scaledV witnessY) k/3) ≠ fieldNorm witnessY := by
  rw [scaled_witness_image, normalized_witness_image_norm, witness_norm]
  norm_num

end DesertNontracialWitness

#print axioms DesertNontracialWitness.i_octNorm
#print axioms DesertNontracialWitness.i_cm2
#print axioms DesertNontracialWitness.i_cm3
#print axioms DesertNontracialWitness.i_cm6
#print axioms DesertNontracialWitness.i_preserves_fieldNorm
#print axioms DesertNontracialWitness.conjugation_scaled
#print axioms DesertNontracialWitness.scaled_conjugate_octNorm
#print axioms DesertNontracialWitness.inverse_scaled
#print axioms DesertNontracialWitness.prime_two_square
#print axioms DesertNontracialWitness.prime_two_norm
#print axioms DesertNontracialWitness.lift_norm
#print axioms DesertNontracialWitness.scaled_witness_image
#print axioms DesertNontracialWitness.witness_norm
#print axioms DesertNontracialWitness.witness_image_norm
#print axioms DesertNontracialWitness.normalized_witness_image_norm
#print axioms DesertNontracialWitness.conjugated_map_not_fieldNorm_preserving


/- Source: collisions/CollisionWitness.lean -/

/- Exact arithmetic witness only. The limiting state theorem is a separate paper proof.
   starZ below is copied byte-for-byte from the original source; starQ is its rational lift. -/
namespace DesertCollisionWitness

def starZ (u v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]

def starQ (u v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]


def octNorm (y : Fin 8 → ℚ) : ℚ :=
  y 0^2+2*y 1^2+3*y 2^2+6*y 3^2+y 4^2+2*y 5^2+3*y 6^2+6*y 7^2

def cm2 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 1+6*y 2*y 3+2*y 4*y 5+6*y 6*y 7

def cm3 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 2+4*y 1*y 3+2*y 4*y 6+4*y 5*y 7

def cm6 (y : Fin 8 → ℚ) : ℚ :=
  2*y 0*y 3+2*y 1*y 2+2*y 4*y 7+2*y 5*y 6

def fieldNorm (y : Fin 8 → ℚ) : ℚ :=
  (octNorm y^2+2*cm2 y^2-3*cm3 y^2-6*cm6 y^2)^2
    -8*(octNorm y*cm2 y-3*cm3 y*cm6 y)^2

def liftOne : Fin 8 → ℚ := ![0,0,1/3,0,0,0,0,-1/3]
def liftTwo : Fin 8 → ℚ := ![0,0,2/3,0,0,0,0,1/3]

theorem collision_octNorm (y : Fin 8 → ℚ) : octNorm (starQ liftTwo y) = 2*octNorm (starQ liftOne y) := by
  simp only [octNorm, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem collision_cm2 (y : Fin 8 → ℚ) : cm2 (starQ liftTwo y) = 2*cm2 (starQ liftOne y) := by
  simp only [cm2, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem collision_cm3 (y : Fin 8 → ℚ) : cm3 (starQ liftTwo y) = -2*cm3 (starQ liftOne y) := by
  simp only [cm3, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem collision_cm6 (y : Fin 8 → ℚ) : cm6 (starQ liftTwo y) = -2*cm6 (starQ liftOne y) := by
  simp only [cm6, starQ, liftOne, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Universal equality of the normalized field-norm clocks, before taking roots. -/
theorem cross_shell_collision (y : Fin 8 → ℚ) :
    fieldNorm (starQ liftTwo y) = 16*fieldNorm (starQ liftOne y) := by
  unfold fieldNorm
  rw [collision_octNorm, collision_cm2, collision_cm3, collision_cm6]
  ring

theorem liftOne_norm : octNorm liftOne=1 := by
  simp only [octNorm, liftOne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem liftTwo_norm : octNorm liftTwo=2 := by
  simp only [octNorm, liftTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

def testInput : Fin 8 → ℚ := ![1,0,1,0,0,0,0,0]

theorem collision_is_not_identity :
    fieldNorm (starQ liftOne testInput) ≠ fieldNorm testInput := by
  simp only [fieldNorm, octNorm, cm2, cm3, cm6, starQ, liftOne, testInput,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end DesertCollisionWitness

#print axioms DesertCollisionWitness.collision_octNorm
#print axioms DesertCollisionWitness.collision_cm2
#print axioms DesertCollisionWitness.collision_cm3
#print axioms DesertCollisionWitness.collision_cm6
#print axioms DesertCollisionWitness.cross_shell_collision
#print axioms DesertCollisionWitness.liftOne_norm
#print axioms DesertCollisionWitness.liftTwo_norm
#print axioms DesertCollisionWitness.collision_is_not_identity
