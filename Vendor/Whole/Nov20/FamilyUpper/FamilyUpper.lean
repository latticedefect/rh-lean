-- MOVED from intake/raw/plans_2026-11-20/family_upper/FamilyUpper.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.RealZeros.UpperLandau
import Vendor.Whole.Nov20.FamilyDoor.FamilyDoor

/-!
# FamilyUpper — the family door from above, with no real-zero hypothesis

`RH.FamilyDoor` asks, beside the one-sided bound, that no `L(χᵢ)` vanishes on the real segment `(1/2, 1)`.
`RH.UpperLandau.ne_zero_of_upper` shows that a bound from above needs nonvanishing only at real points `t ≥ 1`. Here the
two are composed: the general coefficient door, the family door, the one-character door and the input of the sealed
`AlpoClose` doors, each from the bound from above alone.
-/

set_option autoImplicit false

namespace RH.FamilyUpper

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided RH.GzDoor RH.FamilyDoor
open scoped ArithmeticFunction

/-- **Door from above for an entire `Z` and a real bounded coefficient sequence.** Let `|c n| ≤ M`, let `Z` be entire with
`Z(t) ≠ 0` at real `t ≥ 1`, `L(Λc, s) = −Z′/Z(s) + a/(s − 1)` on `Re s > 2` and `−Z′(1) + (A − a) Z(1) = 0`. If for every
`ε > 0`, `Σ_{n≤x} Λ(n)c(n)(x/n − 1) − a x log x + A x ≤ C x^{1/2+ε}` for all large `x`, then `Z` has no zero on
`Re s > 1/2`. On the proof path it is the Riesz-type door with the bound from above, through `ne_zero_of_upper`. -/
theorem ne_zero_of_coeff_upper {c : ℕ → ℝ} (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z)
    (hZ1 : ∀ t : ℝ, 1 ≤ t → Z (t : ℂ) ≠ 0)
    {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a A : ℝ)
    (hL : ∀ s : ℂ, 2 < s.re → Z s ≠ 0 ∧ LSeries (gC c) s = -deriv Z s / Z s + a / (s - 1))
    (h1 : -deriv Z 1 + ((A : ℂ) - a) * Z 1 = 0)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      SC c x - a * x * Real.log x + A * x ≤ C * x ^ (1 / 2 + ε))
    (s : ℂ) (hs : 1 / 2 < s.re) : Z s ≠ 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hF1 : FZ Z a A 1 = 0 := by unfold FZ; rw [mul_one]; exact h1
  set ε : ℝ := (s.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C, X0, hC⟩ := hbound ε hε
  set B : ℝ := M + |a| + |A| with hBdef
  have hB0 : 0 ≤ B := by positivity
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := B * X1 ^ (3 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hone : ∀ x : ℝ, 1 < x → rC c a A x ≤ max C K * x ^ ε := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
    rcases le_or_gt X0 x with hX | hX
    · have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc rC c a A x = (SC c x - a * x * Real.log x + A * x) * x ^ (-(1 / 2 : ℝ)) := by
            rw [SC_eq_GintC hc a A hx.le]; unfold rC; ring
        _ ≤ (C * x ^ (1 / 2 + ε)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (hC x hX) hp.le
        _ = C * x ^ ε := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc rC c a A x ≤ |rC c a A x| := le_abs_self _
        _ ≤ B * x ^ (3 / 2 : ℝ) := abs_rC_le hc a A hx.le
        _ ≤ K := by rw [hK]; gcongr
        _ ≤ K * x ^ ε := le_mul_of_one_le_right hK0 hxε
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hcont : ContinuousOn (rC c a A) (Ioi 1) := (continuous_GintC hc a A).continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn (rC c a A) (Ioi 1) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hinit : IntegrableOn (tailFun (rC c a A) ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound' (a := -2) (K := B) ?_ (by norm_num) ?_
    · exact ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
        ((continuous_GintC hc a A).measurable.mul (measurable_id.pow_const _)))).aestronglyMeasurable
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith
      simp only [tailFun]
      rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      have hr := abs_rC_le hc a A ht.le
      have hp : 0 < t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
      calc t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * |rC c a A t|
          ≤ t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * (B * t ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hr hp.le
        _ = B * t ^ (-2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
  have hRel : ∀ z : ℂ, (z - 1) * RZ Z a A z = -deriv Z z + ((A : ℂ) * z - a) * Z z := by
    intro z
    have h := sub_smul_dslope (FZ Z a A) 1 z
    rw [smul_eq_mul, hF1, sub_zero] at h
    exact h
  have hE : Differentiable ℂ (fun z : ℂ => (A : ℂ) * z - a) :=
    ((differentiable_const _).mul differentiable_id).sub (differentiable_const _)
  exact RH.UpperLandau.ne_zero_of_upper Z (fun z : ℂ => (A : ℂ) * z - a) (RZ Z a A) hZ hE (differentiable_RZ hZ a A) hZ1
    hRel (rC c a A) hloc 3 hinit (fun z hz => rel_rC hc Z a A hL hF1 (by
      have : ((3 : ℝ)) < z.re := hz
      linarith)) ε (max C K) hε hone s (by rw [hεdef]; linarith)

section Family

open DirichletCharacter

variable {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
  {χ : (i : ι) → DirichletCharacter ℂ (N i)} (a0 : ℕ) (a : ι → ℕ)

/-- The family's function has no zero at real points `t ≥ 1`. On the proof path it is the only real-axis input the door
from above needs, and it is Mathlib's nonvanishing on `Re s ≥ 1`. -/
theorem Zfam_real_ne_zero_of_one_le (hχ : ∀ i, χ i ≠ 1) (t : ℝ) (ht : 1 ≤ t) : Zfam χ a0 a (t : ℂ) ≠ 0 := by
  have hre : 1 ≤ ((t : ℝ) : ℂ).re := by simpa using ht
  have hL : ∀ i, LFunction (χ i) (t : ℂ) ≠ 0 := fun i => LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i)) hre
  exact Zfam_ne_zero a0 a (zetaReg_ne_zero_of_one_le_re hre) hL fun i => LFunction_inv_real_ne_zero _ (hχ i) (hL i)

/-- If for every `ε > 0`, `Gm(x) ≤ C x^{1/2+ε}` for all large `x`, then `zetaReg^{a₀} · Πᵢ (L(χᵢ) L(χᵢ⁻¹))^{aᵢ}` has no
zero on `Re s > 1/2`. On the proof path it is the family door from above, with no hypothesis on real zeros. -/
theorem Zfam_ne_zero_of_Gm_upper (hχ : ∀ i, χ i ≠ 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gm χ a0 a x ≤ C * x ^ (1 / 2 + ε))
    (s : ℂ) (hs : 1 / 2 < s.re) : Zfam χ a0 a s ≠ 0 :=
  ne_zero_of_coeff_upper (Zfam χ a0 a) (differentiable_Zfam a0 a hχ) (Zfam_real_ne_zero_of_one_le a0 a hχ)
    (abs_cfam_le χ a0 a) (a0 : ℝ) (Afam χ a0 a) (fun _ hs => Zfam_rel a0 a hχ hs) (Zfam_one a0 a hχ)
    (fun ε hε => by
      obtain ⟨C, X0, h⟩ := hbound ε hε
      exact ⟨C, X0, fun x hx => by rw [← Gm_eq]; exact h x hx⟩) s hs

/-- **Door: a bound from above on the family sum `Gm` gives RH and zero-free `L(χᵢ)`.** Let `χᵢ` be nontrivial Dirichlet
characters, `a₀ ≥ 1` and `aᵢ` natural weights. If for every `ε > 0`, `Gm(x) ≤ C x^{1/2+ε}` for all large `x`, then RH holds
and every `L(χᵢ)` with `aᵢ ≠ 0` has no zero on `Re s > 1/2`. On the proof path it is the character-family engine with
exactly the outside tree's hypothesis: the bound from above and nothing on real zeros. -/
theorem riemannHypothesis_of_Gm_upper (hχ : ∀ i, χ i ≠ 1) (ha0 : 1 ≤ a0)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gm χ a0 a x ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis ∧ ∀ i, a i ≠ 0 → ∀ s : ℂ, 1 / 2 < s.re → LFunction (χ i) s ≠ 0 := by
  have hZ := Zfam_ne_zero_of_Gm_upper a0 a hχ hbound
  refine ⟨RH.riemann_hypothesis_of_zeta_ne_zero fun s hs => ?_, fun i hi s hs => ?_⟩
  · rcases le_or_gt 1 s.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1
    have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
    intro hzero
    apply hZ s hs
    unfold Zfam
    rw [zetaReg_of_ne hs1, hzero, mul_zero, zero_pow (by omega), zero_mul]
  · intro h0
    apply hZ s hs
    unfold Zfam
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_mul, zero_pow hi]), mul_zero]

end Family

open DirichletCharacter in
/-- **The one-character door from above.** For a nontrivial Dirichlet character `ψ`, if for every `ε > 0`,
`Gz(x) + 2 Re gChi(ψ, x) ≤ C x^{1/2+ε}` for all large `x`, then RH holds and `L(ψ)` has no zero on `Re s > 1/2`. On the
proof path it is the family door from above for one character. -/
theorem riemannHypothesis_of_one_char_upper {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gz x + 2 * (gChi ψ x).re ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis ∧ ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction ψ s ≠ 0 := by
  have hGm : ∀ x, Gm (N := fun _ : Unit => n) (fun _ => ψ) 1 (fun _ => 1) x = Gz x + 2 * (gChi ψ x).re :=
    fun x => by simp [Gm]
  obtain ⟨hRH, hL⟩ := riemannHypothesis_of_Gm_upper (N := fun _ : Unit => n) (χ := fun _ => ψ) 1 (fun _ => 1)
    (fun _ => hψ) le_rfl (fun ε hε => by simpa only [hGm] using hbound ε hε)
  exact ⟨hRH, fun s hs => hL () one_ne_zero s hs⟩

section EveryCharacter

open DirichletCharacter

/-- **`EveryCharacter` from the bounds from above.** If for every modulus `N` and every nontrivial
`χ : DirichletCharacter ℂ N`, `Gz(x) + 2 Re gChi(χ, x) ≤ C x^{1/2+ε}` for all large `x` and every `ε > 0`, then every
Dirichlet `L`-function is zero-free on `Re s > 1/2` except the pole of a trivial character at `s = 1`. On the proof path it
supplies the input of the sealed `AlpoClose` doors from one hypothesis, the bound from above. -/
theorem everyCharacter_of_char_upper
    (hbound : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gz x + 2 * (gChi χ x).re ≤ C * x ^ (1 / 2 + ε)) :
    RH.AlpoClose.EveryCharacter := by
  have door : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      RiemannHypothesis ∧ ∀ s : ℂ, 1 / 2 < s.re → LFunction χ s ≠ 0 :=
    fun N _ χ hχ => riemannHypothesis_of_one_char_upper χ hχ (hbound N χ hχ)
  obtain ⟨χ3, hχ3⟩ := exists_ne_one_mod_three
  have hRH := (door 3 χ3 hχ3).1
  intro N _ χ s hs hχs
  by_cases hχ : χ = 1
  · subst hχ
    have hs1 : s ≠ 1 := hχs.resolve_left (not_not.2 rfl)
    change LFunctionTrivChar N s ≠ 0
    rw [LFunctionTrivChar_eq_mul_riemannZeta hs1]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p hp => ?_) (riemannZeta_ne_zero_of_rh hRH hs hs1)
    exact one_sub_prime_cpow_ne_zero_of_re_pos (by linarith) (Nat.prime_of_mem_primeFactors hp)
  · exact (door N χ hχ).2 s hs

/-- **The live path's open statement from the bounds from above.** Under the hypothesis of `everyCharacter_of_char_upper`,
for every `n ≥ 3` with `PFLevel n`, every window `g` of level `n + 1` with `poleMoment g = 0` has `0 ≤ weilForm n g`. On
the proof path it is `widen_core_ge_three` reached through the family door from above and the sealed `AlpoClose` door. -/
theorem widen_core_ge_three_of_char_upper
    (hbound : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gz x + 2 * (gChi χ x).re ≤ C * x ^ (1 / 2 + ε))
    (n : ℕ) (hn : 3 ≤ n) (hpf : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.AlpoClose.widen_core_ge_three_of_everyCharacter (everyCharacter_of_char_upper hbound) n hn hpf

end EveryCharacter

end RH.FamilyUpper
