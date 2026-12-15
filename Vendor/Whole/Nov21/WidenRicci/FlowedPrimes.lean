-- MOVED from intake/raw/plans_2026-11-21/widen_ricci/FlowedPrimes.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov21.WidenRicci.WidenRicci
import Theorems.Thm_RH_Thesis_BanachWiden_riemannHypothesis_of_ricciScaling_approx
import Theorems.Thm_RH_Thesis_BanachWiden_contraction_of_ricciScaling

/-!
# FlowedPrimes: the Ricci-scaling door on the flow from the flowed primes to the rigid ones

Tom, 2026-11-21: "Yes, build it" (the flowed-primes family for the Ricci-scaling door).

The record's door `RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx` asks for a family `Q n k g`, nonnegative
at every `k` given photon-free positivity at level `n` (`hpos`), whose distance to the level-`n` form `W_n(g)` contracts along
Ricci time (`hscale`: `Q n (k+1) g − W_n(g) = e^{−Δ_k}(Q n k g − W_n(g))`, `Δ_k ≥ δ > 0`).

* **Any family.** `widen_of_ricciScaling`: the door's two hypotheses give the widening step at every level `n ≥ 2` with
  photon-free positivity at `n`. The distance contracts to `0` (`RH.Thesis.BanachWiden.contraction_of_ricciScaling`), so
  `W_n(g)` is the limit of nonnegative numbers.
* **The flowed primes.** `flowedStart φ n g` is the level-`n` form of the compressed window `h = g(λ_n ·)` with its photon leg
  removed along a level-`n` window `φ`: every part flowed together, the primes at `log m` in the compressed frame.
  `flowedStart_nonneg`: it is nonnegative under photon-free positivity at level `n`.
* **The flow.** `flowFamily Q0 n k g = W_n(g) + e^{−k t_n}(Q0 n g − W_n(g))` runs along Ricci time `t_n = ricciTime λ_n` from
  the start `Q0` to the level-`n` form with the primes rigid. `flowFamily_scale`: it meets `hscale` with `Δ_k = t_n`.
  `flowFamily_pos_iff`: from a nonnegative start it stays nonnegative at every `k` exactly when `W_n(g) ≥ 0`.
* **The door.** `riemannHypothesis_of_flowedPrimes`: the Ricci-scaling door applied to the flow from the flowed primes; its
  one input is `hpos`. `flowedPrimes_input_iff`: that input is the widening step at every level, OPEN, no weaker and no
  stronger than the live path's `widen_core_ge_three` with `widen_core_two`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WidenRicci

open RH.Thesis MeasureTheory Filter Topology

/-- The widening step at level `n`. -/
def WidenAt (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g

theorem le_of_lower_geom {W C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ∀ k : ℕ, -(r ^ k * C) ≤ W) : 0 ≤ W := by
  have ht : Tendsto (fun k : ℕ => -(r ^ k * C)) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C
    simpa using this.neg
  exact le_of_tendsto' ht h

/-- **Any family meeting the Ricci-scaling door's hypotheses forces the widening step.** -/
theorem widen_of_ricciScaling (Q : ℕ → ℕ → (ℝ → ℝ) → ℝ)
    (hpos : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → ∀ k, 0 ≤ Q n k g)
    (hscale : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ Δ : ℕ → ℝ, (∀ k, δ ≤ Δ k) ∧
        ∀ k, Q n (k + 1) g - weilForm (n : ℝ) g = Real.exp (-Δ k) * (Q n k g - weilForm (n : ℝ) g)) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → WidenAt n := by
  intro n hn hPF g hg hM
  obtain ⟨δ, hδ, Δ, hΔ, hrec⟩ := hscale n hn g hg hM
  set d : ℕ → ℝ := fun k => Q n k g - weilForm (n : ℝ) g with hd
  have hc := RH.Thesis.BanachWiden.contraction_of_ricciScaling d Δ hΔ (fun k => hrec k)
  have hb : ∀ k : ℕ, |d k| ≤ Real.exp (-δ) ^ k * |d 0| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |d (k + 1)| ≤ Real.exp (-δ) * |d k| := hc k
        _ ≤ Real.exp (-δ) * (Real.exp (-δ) ^ k * |d 0|) := by gcongr
        _ = Real.exp (-δ) ^ (k + 1) * |d 0| := by ring
  refine le_of_lower_geom (r := Real.exp (-δ)) (C := |d 0|) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith)) (fun k => ?_)
  have h1 := hpos n hn hPF g hg hM k
  have h2 : Q n k g - weilForm (n : ℝ) g ≤ |d k| := le_abs_self _
  linarith [hb k]

/-- **The flow along Ricci time** from a start `Q0` to the level-`n` form. -/
def flowFamily (Q0 : ℕ → (ℝ → ℝ) → ℝ) (n k : ℕ) (g : ℝ → ℝ) : ℝ :=
  weilForm (n : ℝ) g + Real.exp (-((k : ℝ) * ricciTime (stepDilation n))) * (Q0 n g - weilForm (n : ℝ) g)

theorem exp_flow (t : ℝ) (k : ℕ) : Real.exp (-((k : ℝ) * t)) = Real.exp (-t) ^ k := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- **The flow meets the door's contraction** with `Δ_k = t_n`. -/
theorem flowFamily_scale (Q0 : ℕ → (ℝ → ℝ) → ℝ) (n : ℕ) (hn : 2 ≤ n) (g : ℝ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Δ : ℕ → ℝ, (∀ k, δ ≤ Δ k) ∧
      ∀ k, flowFamily Q0 n (k + 1) g - weilForm (n : ℝ) g =
        Real.exp (-Δ k) * (flowFamily Q0 n k g - weilForm (n : ℝ) g) := by
  refine ⟨ricciTime (stepDilation n), ricciTime_step_pos hn, fun _ => ricciTime (stepDilation n), fun _ => le_rfl,
    fun k => ?_⟩
  unfold flowFamily
  rw [exp_flow, exp_flow]
  ring

/-- **From a nonnegative start the flow stays nonnegative exactly when the level-`n` form is.** -/
theorem flowFamily_pos_iff (Q0 : ℕ → (ℝ → ℝ) → ℝ) {n : ℕ} (hn : 2 ≤ n) (g : ℝ → ℝ) (h0 : 0 ≤ Q0 n g) :
    (∀ k, 0 ≤ flowFamily Q0 n k g) ↔ 0 ≤ weilForm (n : ℝ) g := by
  have ht := ricciTime_step_pos hn
  set r := Real.exp (-ricciTime (stepDilation n)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  constructor
  · intro h
    refine le_of_lower_geom hr0 hr1 (C := |Q0 n g - weilForm (n : ℝ) g|) (fun k => ?_)
    have := h k
    unfold flowFamily at this
    rw [exp_flow, ← hr] at this
    have hk : 0 ≤ r ^ k := pow_nonneg hr0 k
    have : r ^ k * (Q0 n g - weilForm (n : ℝ) g) ≤ r ^ k * |Q0 n g - weilForm (n : ℝ) g| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hk
    linarith
  · intro hW k
    unfold flowFamily
    rw [exp_flow, ← hr]
    have hk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
    have hk1 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
    nlinarith

theorem integrable_pole {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun w => g w * Real.exp (-w / 2)) := by
  refine Continuous.integrable_of_hasCompactSupport
    (hg.smooth.continuous.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))) ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) (fun w hw => ?_)
  have : Real.log x / 2 < |w| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rw [lt_abs]
    rcases hw with h | h
    · right; linarith
    · left; exact h
  rw [hg.support w this, zero_mul]

/-- **The flowed-primes start**: the level-`n` form of the compressed window with its photon leg removed along `φ`. -/
def flowedStart (φ : ℕ → ℝ → ℝ) (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  weilForm (n : ℝ) (fun w => g (stepDilation n * w) -
    poleMoment (fun w => g (stepDilation n * w)) / poleMoment (φ n) * φ n w)

/-- **The flowed-primes start is nonnegative** under photon-free positivity at level `n`. -/
theorem flowedStart_nonneg {φ : ℕ → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hφ : IsWindow (n : ℝ) (φ n))
    (hφM : poleMoment (φ n) ≠ 0) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) : 0 ≤ flowedStart φ n g := by
  have hh := isWindow_compress hn hg
  set h : ℝ → ℝ := fun w => g (stepDilation n * w) with hhdef
  set c : ℝ := poleMoment h / poleMoment (φ n) with hc
  apply hPF
  · refine ⟨hh.smooth.sub (contDiff_const.mul hφ.smooth), fun w => ?_, fun w hw => ?_⟩
    · show h (-w) - c * φ n (-w) = h w - c * φ n w
      rw [hh.even, hφ.even]
    · show h w - c * φ n w = 0
      rw [hh.support w hw, hφ.support w hw]; ring
  · unfold poleMoment
    have e : (fun w => (h w - c * φ n w) * Real.exp (-w / 2)) =
        fun w => h w * Real.exp (-w / 2) - c * (φ n w * Real.exp (-w / 2)) := by
      funext w; ring
    show ∫ w, (h w - c * φ n w) * Real.exp (-w / 2) = 0
    rw [e, integral_sub (integrable_pole hh) ((integrable_pole hφ).const_mul c), integral_const_mul]
    show poleMoment h - c * poleMoment (φ n) = 0
    rw [hc, div_mul_cancel₀ _ hφM, sub_self]

/-- **The Ricci-scaling door on the flow from the flowed primes.** -/
theorem riemannHypothesis_of_flowedPrimes (φ : ℕ → ℝ → ℝ)
    (hpos : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        ∀ k, 0 ≤ flowFamily (flowedStart φ) n k g) :
    _root_.RiemannHypothesis :=
  RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx (flowFamily (flowedStart φ)) hpos
    (fun n hn g _ _ => flowFamily_scale _ n hn g)

/-- **The door's input is the widening step.** Given level-`n` windows `φ n` with nonzero photon leg, the input of
`riemannHypothesis_of_flowedPrimes` holds exactly when the widening step holds at every level `n ≥ 2` with photon-free
positivity at `n`. -/
theorem flowedPrimes_input_iff (φ : ℕ → ℝ → ℝ) (hφ : ∀ n : ℕ, 2 ≤ n → IsWindow (n : ℝ) (φ n))
    (hφM : ∀ n : ℕ, poleMoment (φ n) ≠ 0) :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        ∀ k, 0 ≤ flowFamily (flowedStart φ) n k g) ↔
      ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → WidenAt n := by
  constructor
  · intro h n hn hPF g hg hM
    exact (flowFamily_pos_iff _ hn g (flowedStart_nonneg hn (hφ n hn) (hφM n) hPF hg)).1 (h n hn hPF g hg hM)
  · intro h n hn hPF g hg hM
    exact (flowFamily_pos_iff _ hn g (flowedStart_nonneg hn (hφ n hn) (hφM n) hPF hg)).2 (h n hn hPF g hg hM)

end RH.WidenRicci

end

#print axioms RH.WidenRicci.widen_of_ricciScaling
#print axioms RH.WidenRicci.flowFamily_scale
#print axioms RH.WidenRicci.flowFamily_pos_iff
#print axioms RH.WidenRicci.flowedStart_nonneg
#print axioms RH.WidenRicci.riemannHypothesis_of_flowedPrimes
#print axioms RH.WidenRicci.flowedPrimes_input_iff
