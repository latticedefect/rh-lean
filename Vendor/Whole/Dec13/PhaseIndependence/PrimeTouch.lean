import Mathlib
import Vendor.Dec13.PhaseIndependence
import Vendor.Whole.Nov21.PrimeDimensions.PrimeDimensions
import Vendor.Whole.Nov16.TouchStep
import Theorems.Thm_RH_PhaseIndependence_algebraicIndependent_mul_const
import Theorems.Thm_RH_PhaseIndependence_algebraicIndependent_real_of_complex
import Theorems.Thm_RH_PhaseIndependence_negI_ne_zero
import Theorems.Thm_RH_PhaseIndependence_rat_of_qbar

/-!
# PrimeTouch: the touch angles of the prime rungs and `π`

The record's touch angle of the Kerr rung `D` (`RH.TouchStep.touch`, `½ log(r₊/r₋)` for mass `D/4` and spin `√(D − 1)/2`):

* `touch_prime`: `touch (p + 1) = ½ log p` for every prime `p` (unconditional, from `RH.TouchStep.touch_eq`);
* `prime_touches_of_piPrimeLogs` (door from `OAIPiPrimeLogs`): `π` and the touch angles `touch (p + 1)` of all primes are
  algebraically independent over `ℚ̄`; `prime_touches_real_of_piPrimeLogs`: over `ℚ`, as real numbers.
* `log_primes_linearIndependent`, `pi_I_log_primes_linearIndependent` (unconditional, from
  `RH.PrimeDimensions.log_primes_independent`): the prime logarithms are `ℚ`-linearly independent, and so are they with `iπ`.
* `piPrimeLogs_of_logIndependence`: OpenAI's prime statement `OAIPiPrimeLogs` follows from their logarithm statement
  `OAILogIndependence` and that linear independence; `prime_touches_of_logIndependence`: so the prime-touch door needs only
  `OAILogIndependence`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PhaseIndependence

open scoped Real
open Complex RH.TouchStep

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- **The touch of a prime rung**: `touch (p + 1) = ½ log p` for every prime `p`. On the phase route: the prime touches are the
prime logarithms scaled by `½`, so OpenAI's statement on `π` and the prime logarithms is a statement on the touches. -/
theorem touch_prime (p : Nat.Primes) : touch ((p.val : ℝ) + 1) = Real.log p.val / 2 := by
  have h1 : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
  rw [touch_eq (by linarith), add_sub_cancel_right]

/-- **Prime touches** (door from `OAIPiPrimeLogs`): `π` and the touch angles `touch (p + 1)`, `p` prime, are algebraically
independent over the algebraic numbers. On the phase route: no polynomial with algebraic coefficients relates the ergosphere
touches of the prime Kerr holes and the half-turn. -/
theorem prime_touches_of_piPrimeLogs (h : OAIPiPrimeLogs) :
    AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
      Option.elim i (π : ℂ) (fun p => ((touch ((p.val : ℝ) + 1) : ℝ) : ℂ))) := by
  have hc : ∀ i : Option Nat.Primes, Option.elim i (1 : ℚ̄) (fun _ => (2 : ℚ̄)⁻¹) ≠ 0 := by
    rintro (_ | p)
    · exact one_ne_zero
    · exact inv_ne_zero two_ne_zero
  have := algebraicIndependent_mul_const h _ hc
  convert this using 1
  funext i
  rcases i with _ | p
  · simp
  · simp only [Option.elim_some, touch_prime, map_inv₀, map_ofNat]
    push_cast
    ring

/-- **Prime touches over `ℚ`** (door from `OAIPiPrimeLogs`): the real numbers `π` and `touch (p + 1)`, `p` prime, are
algebraically independent over `ℚ`. -/
theorem prime_touches_real_of_piPrimeLogs (h : OAIPiPrimeLogs) :
    AlgebraicIndependent ℚ (fun i : Option Nat.Primes =>
      Option.elim i π (fun p => touch ((p.val : ℝ) + 1))) := by
  refine algebraicIndependent_real_of_complex (rat_of_qbar ?_)
  convert prime_touches_of_piPrimeLogs h using 1
  funext i
  rcases i with _ | p <;> rfl

/-- **The prime logarithms are linearly independent over `ℚ`** (from `RH.PrimeDimensions.log_primes_independent`, which is the
same over `ℤ`). On the phase route: the linear input that OpenAI's logarithm statement turns into algebraic independence. -/
theorem log_primes_linearIndependent :
    LinearIndependent ℚ (fun p : Nat.Primes => Real.log (p.val : ℝ)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s g hg p hp
  classical
  let e : Nat.Primes ↪ ℕ := ⟨fun q => q.val, Nat.Primes.coe_nat_injective⟩
  let c : ℕ → ℤ := fun n => if h : n.Prime then g ⟨n, h⟩ else 0
  have hS : ∀ n ∈ s.map e, n.Prime := by
    intro n hn
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hn
    exact q.2
  have hsum : ∑ n ∈ s.map e, (c n : ℝ) * Real.log n = 0 := by
    rw [Finset.sum_map, ← hg]
    refine Finset.sum_congr rfl fun q _ => ?_
    show ((c q.val : ℤ) : ℝ) * Real.log ((q.val : ℕ) : ℝ) = g q • Real.log ((q.val : ℕ) : ℝ)
    rw [zsmul_eq_mul]
    simp only [c, dif_pos q.2]
    rfl
  have := RH.PrimeDimensions.log_primes_independent (s.map e) hS c hsum p.val
    (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
  simp only [c, dif_pos p.2] at this
  exact this

/-- The `ℚ`-linear map `r ↦ r` from `ℝ` to `ℂ`. -/
def ofRealQ : ℝ →ₗ[ℚ] ℂ :=
  { toFun := fun r => (r : ℂ)
    map_add' := fun a b => by push_cast; ring
    map_smul' := fun q r => by simp only [RingHom.id_apply, Rat.smul_def]; push_cast; ring }

/-- `iπ` and the prime logarithms are linearly independent over `ℚ` (the logarithms are real and independent, `iπ` is not
real). -/
theorem pi_I_log_primes_linearIndependent :
    LinearIndependent ℚ (fun o : Option Nat.Primes =>
      Option.elim o ((π : ℂ) * I) (fun p => ((Real.log (p.val : ℝ) : ℝ) : ℂ))) := by
  rw [linearIndependent_option]
  constructor
  · have hker : LinearMap.ker ofRealQ = ⊥ := LinearMap.ker_eq_bot.mpr fun a b hab => by
      exact Complex.ofReal_injective hab
    exact log_primes_linearIndependent.map' ofRealQ hker
  · intro hmem
    let imQ : ℂ →ₗ[ℚ] ℝ := Complex.imLm.restrictScalars ℚ
    have hle : Submodule.span ℚ (Set.range ((fun o : Option Nat.Primes =>
        Option.elim o ((π : ℂ) * I) (fun p => ((Real.log (p.val : ℝ) : ℝ) : ℂ))) ∘ some)) ≤
        LinearMap.ker imQ := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      show (((Real.log (p.val : ℝ)) : ℝ) : ℂ).im = 0
      exact Complex.ofReal_im _
    have := hle hmem
    simp [imQ, Real.pi_ne_zero] at this

/-- **OpenAI's prime statement from their logarithm statement**: `OAILogIndependence` gives `OAIPiPrimeLogs`, applied to the
logarithms `iπ` (of `−1`) and `log p` (of `p`), whose `ℚ`-linear independence is `pi_I_log_primes_linearIndependent`. On the
phase route: the prime-touch door rests on the one logarithm statement. -/
theorem piPrimeLogs_of_logIndependence (h : OAILogIndependence.{0}) : OAIPiPrimeLogs := by
  have hexp : ∀ o : Option Nat.Primes,
      cexp (Option.elim o ((π : ℂ) * I) (fun p => ((Real.log (p.val : ℝ) : ℝ) : ℂ))) ∈ ℚ̄ := by
    rintro (_ | p)
    · rw [mem_algebraicClosure_iff]
      simpa [Complex.exp_pi_mul_I] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)
    · rw [mem_algebraicClosure_iff]
      have hp : (0 : ℝ) < p.val := by exact_mod_cast p.2.pos
      simp only [Option.elim_some]
      rw [← Complex.ofReal_exp, Real.exp_log hp]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (p.val : ℚ)
  have hA := h (Option Nat.Primes) _ hexp pi_I_log_primes_linearIndependent
  have hB := algebraicIndependent_mul_const hA (fun o => Option.elim o negI (fun _ => 1))
    (by rintro (_ | p); exacts [negI_ne_zero, one_ne_zero])
  unfold OAIPiPrimeLogs
  convert hB using 1
  funext o
  rcases o with _ | p
  · simp only [Option.elim_none]
    rw [show algebraMap ℚ̄ ℂ negI = -I from rfl]
    ring_nf
    rw [I_sq]
    ring
  · simp

/-- **Prime touches from the logarithm statement**: under `OAILogIndependence`, `π` and the touch angles `touch (p + 1)`, `p`
prime, are algebraically independent over `ℚ̄`. -/
theorem prime_touches_of_logIndependence (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
      Option.elim i (π : ℂ) (fun p => ((touch ((p.val : ℝ) + 1) : ℝ) : ℂ))) :=
  prime_touches_of_piPrimeLogs (piPrimeLogs_of_logIndependence h)

end RH.PhaseIndependence
