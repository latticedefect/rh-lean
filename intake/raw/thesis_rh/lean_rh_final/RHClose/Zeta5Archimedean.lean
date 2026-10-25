import RiemannHypothesis.LevyEnergy
import RHClose.Zeta5Input
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The actual archimedean kernel through its fifth inverse-power moment

The quartic expansion has a nonnegative remainder bounded by a seventh
moment times τ^6. These identities and bounds do not use irrationality.
The paired quarter moments then connect to the same real ζ(5) input as
the photon series. No global Weil/Pólya inequality is assumed here.
-/

set_option maxHeartbeats 800000

namespace RHClose.Zeta5Archimedean

open RiemannHypothesis RiemannHypothesis.LevyEnergy RHClose.Zeta5Input

noncomputable def shiftedMoment (p : ℕ) (a : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + a)^p

theorem summable_shiftedMoment {p : ℕ} (hp : 1 < p) {a : ℝ} (ha : 1/4 ≤ a) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + a)^p) := by
  have hb := (Real.summable_one_div_nat_pow (p := p)).mpr hp
  have hb' := (summable_nat_add_iff 1).mpr hb
  have hb'' : Summable (fun n : ℕ => (4 : ℝ)^p * (1 / ((n : ℝ)+1)^p)) := by
    convert hb'.mul_left ((4 : ℝ)^p) using 1; simp
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hb''
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hna : 0 < (n : ℝ)+a := by linarith
  have hpow : ((n : ℝ)+1)^p ≤ (4*((n : ℝ)+a))^p := by
    gcongr
    linarith
  rw [mul_pow] at hpow
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using hpow

noncomputable def remainderTerm (n : ℕ) (τ : ℝ) : ℝ :=
  τ^6 / (16 * ((n : ℝ)+1/4)^5 * (4*((n : ℝ)+1/4)^2+τ^2))

theorem termK_quartic_expansion (n : ℕ) (τ : ℝ) :
    termK n τ = (τ^2/4) * (1/((n : ℝ)+1/4)^3)
      - (τ^4/16) * (1/((n : ℝ)+1/4)^5) + remainderTerm n τ := by
  have ha : (0 : ℝ) < (n : ℝ)+1/4 := by positivity
  have hd : (0 : ℝ) < 4*((n : ℝ)+1/4)^2+τ^2 := by positivity
  have hd' : (0 : ℝ) < ((n : ℝ)+1/4)^2+(τ/2)^2 := by positivity
  unfold termK remainderTerm
  field_simp
  ring

theorem remainderTerm_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ remainderTerm n τ := by
  unfold remainderTerm
  positivity

theorem remainderTerm_le (n : ℕ) (τ : ℝ) :
    remainderTerm n τ ≤ (τ^6/64) * (1/((n : ℝ)+1/4)^7) := by
  have ha : (0 : ℝ) < (n : ℝ)+1/4 := by positivity
  have hd : (64 : ℝ)*((n : ℝ)+1/4)^7 ≤
      16*((n : ℝ)+1/4)^5*(4*((n : ℝ)+1/4)^2+τ^2) := by
    nlinarith [mul_nonneg (pow_nonneg ha.le 5) (sq_nonneg τ)]
  unfold remainderTerm
  calc τ^6/(16*((n : ℝ)+1/4)^5*(4*((n : ℝ)+1/4)^2+τ^2))
      ≤ τ^6/(64*((n : ℝ)+1/4)^7) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = _ := by field_simp

theorem summable_remainderTerm (τ : ℝ) : Summable (fun n => remainderTerm n τ) :=
  Summable.of_nonneg_of_le (fun n => remainderTerm_nonneg n τ)
    (fun n => remainderTerm_le n τ)
    ((summable_shiftedMoment (p := 7) (by norm_num) (by norm_num : (1/4 : ℝ) ≤ 1/4)).mul_left _)

theorem archKernel_quartic_expansion (τ : ℝ) :
    archKernel τ = archKernel 0 + (τ^2/4)*shiftedMoment 3 (1/4)
      - (τ^4/16)*shiftedMoment 5 (1/4) + ∑' n, remainderTerm n τ := by
  have h3 := (summable_shiftedMoment (p := 3) (by norm_num) (by norm_num : (1/4 : ℝ) ≤ 1/4)).mul_left (τ^2/4)
  have h5 := (summable_shiftedMoment (p := 5) (by norm_num) (by norm_num : (1/4 : ℝ) ≤ 1/4)).mul_left (τ^4/16)
  rw [archKernel_series]
  simp_rw [termK_quartic_expansion]
  rw [(h3.sub h5).tsum_add (summable_remainderTerm τ), h3.tsum_sub h5,
    tsum_mul_left, tsum_mul_left]
  unfold shiftedMoment
  ring

theorem archKernel_quartic_lower (τ : ℝ) :
    archKernel 0 + (τ^2/4)*shiftedMoment 3 (1/4)
      - (τ^4/16)*shiftedMoment 5 (1/4) ≤ archKernel τ := by
  rw [archKernel_quartic_expansion τ]
  exact le_add_of_nonneg_right (tsum_nonneg (fun n => remainderTerm_nonneg n τ))

theorem archKernel_quartic_upper (τ : ℝ) :
    archKernel τ ≤ archKernel 0 + (τ^2/4)*shiftedMoment 3 (1/4)
      - (τ^4/16)*shiftedMoment 5 (1/4) + (τ^6/64)*shiftedMoment 7 (1/4) := by
  rw [archKernel_quartic_expansion τ]
  have h := Summable.tsum_le_tsum (fun n => remainderTerm_le n τ)
    (summable_remainderTerm τ)
    ((summable_shiftedMoment (p := 7) (by norm_num) (by norm_num : (1/4 : ℝ) ≤ 1/4)).mul_left (τ^6/64))
  have hb : (∑' n, remainderTerm n τ) ≤ (τ^6/64)*shiftedMoment 7 (1/4) := by
    simpa only [tsum_mul_left, shiftedMoment] using h
  exact add_le_add (le_refl _) hb

private theorem fifth_even_sum :
    (∑' n : ℕ, 1 / ((2*n : ℕ) : ℝ)^5) = (1/32 : ℝ)*realZetaFive := by
  have ht (n : ℕ) : (1 : ℝ)/((2*n : ℕ) : ℝ)^5 = (1/32 : ℝ)*(1/(n : ℝ)^5) := by
    push_cast
    simp [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [tsum_congr ht, tsum_mul_left]
  rfl

private theorem fifth_odd_sum :
    (∑' n : ℕ, 1 / ((2*n+1 : ℕ) : ℝ)^5) = (31/32 : ℝ)*realZetaFive := by
  have hs : Summable (fun n : ℕ => (1 : ℝ)/(n : ℝ)^5) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have he := hs.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro a b h; dsimp at h; omega)
  have ho := hs.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro a b h; dsimp at h; omega)
  have h := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ)/(n : ℝ)^5) he ho
  rw [fifth_even_sum] at h
  change (1/32 : ℝ)*realZetaFive + _ = realZetaFive at h
  linarith

/-- The two quarter-shifted fifth moments extract ζ(5) exactly. -/
theorem paired_fifthMoment_eq :
    shiftedMoment 5 (1/4) + shiftedMoment 5 (3/4) = 992*realZetaFive := by
  let f : ℕ → ℝ := fun n => 1 / ((2*n+1 : ℕ) : ℝ)^5
  have hs : Summable (fun n : ℕ => (1 : ℝ)/(n : ℝ)^5) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hf : Summable f := hs.comp_injective
    (show Function.Injective (fun n : ℕ => 2*n+1) by intro a b h; dsimp at h; omega)
  have he := hf.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro a b h; dsimp at h; omega)
  have ho := hf.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro a b h; dsimp at h; omega)
  have h := tsum_even_add_odd (f := f) he ho
  have ha (n : ℕ) : (1 : ℝ)/((n : ℝ)+1/4)^5 = 1024*f (2*n) := by
    dsimp [f]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp
    ring
  have hb (n : ℕ) : (1 : ℝ)/((n : ℝ)+3/4)^5 = 1024*f (2*n+1) := by
    dsimp [f]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp
    ring
  unfold shiftedMoment
  rw [tsum_congr ha, tsum_congr hb, tsum_mul_left, tsum_mul_left, ← mul_add, h]
  change (1024 : ℝ)*(∑' n : ℕ, 1 / ((2*n+1 : ℕ) : ℝ)^5) = _
  rw [fifth_odd_sum]
  ring

/-- This irrationality consequence uses exactly the temporary external input. -/
theorem paired_fifthMoment_irrational :
    Irrational (shiftedMoment 5 (1/4) + shiftedMoment 5 (3/4)) := by
  rw [paired_fifthMoment_eq]
  exact irrational_realZetaFive.natCast_mul (by norm_num : (992 : ℕ) ≠ 0)

end RHClose.Zeta5Archimedean

#print axioms RHClose.Zeta5Archimedean.archKernel_quartic_expansion
#print axioms RHClose.Zeta5Archimedean.archKernel_quartic_lower
#print axioms RHClose.Zeta5Archimedean.archKernel_quartic_upper
#print axioms RHClose.Zeta5Archimedean.paired_fifthMoment_eq
#print axioms RHClose.Zeta5Archimedean.paired_fifthMoment_irrational
