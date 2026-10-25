/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Finite logarithmic gas

For a finite set of particles, this file records the elementary directional
derivative and gradient-flow dissipation identities for the logarithmic energy.
All hypotheses exclude collisions only at the point where the derivative is
evaluated; no infinite-system or Riemann-hypothesis assertion is involved.
-/

namespace RHClose.FiniteLogGas

open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The logarithmic repulsion force at particle `i`. -/
def force (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, if j = i then 0 else 2 / (x i - x j)

/-- The ordered-pair logarithmic energy (diagonal terms are zero). -/
def energy (x : I → ℝ) : ℝ :=
  -(∑ i, ∑ j, if j = i then 0 else Real.log (x i - x j))

omit [Fintype I] in
private theorem log_term_hasDerivAt (x : I → ℝ → ℝ) (v : I → ℝ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (x i) (v i) t)
    (hnocoll : ∀ i j, i ≠ j → x i t ≠ x j t) (i j : I) :
    HasDerivAt (fun s => if j = i then 0 else Real.log (x i s - x j s))
      (if j = i then 0 else (v i - v j) / (x i t - x j t)) t := by
  by_cases hji : j = i
  · subst j
    simpa only [if_pos rfl, sub_self, div_zero] using
      (hasDerivAt_const t (0 : ℝ))
  · simp only [hji, ↓reduceIte]
    apply ((hderiv i).sub (hderiv j)).log
    simpa only [Pi.sub_apply] using
      sub_ne_zero.mpr (hnocoll i j (fun hij => hji hij.symm))

/-- The ordered-pair derivative before symmetrizing the two particle indices. -/
theorem hasDerivAt_energy_ordered (x : I → ℝ → ℝ) (v : I → ℝ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (x i) (v i) t)
    (hnocoll : ∀ i j, i ≠ j → x i t ≠ x j t) :
    HasDerivAt (fun s => -(∑ i, ∑ j,
        if j = i then 0 else Real.log (x i s - x j s)))
      (-(∑ i, ∑ j, if j = i then 0 else
        (v i - v j) / (x i t - x j t))) t := by
  have hinner (i : I) :
      HasDerivAt (fun s => ∑ j,
          if j = i then 0 else Real.log (x i s - x j s))
        (∑ j, if j = i then 0 else
          (v i - v j) / (x i t - x j t)) t := by
    convert (HasDerivAt.sum (u := Finset.univ)
        (fun j hj => log_term_hasDerivAt x v t hderiv hnocoll i j)) using 1
    · ext s
      simp [Finset.sum_apply]
  have houter := HasDerivAt.sum (u := Finset.univ) (fun i hi => hinner i)
  convert houter.neg using 1
  ext s
  simp [Finset.sum_apply]

private theorem ordered_quotient_eq_force (x : I → ℝ → ℝ) (v : I → ℝ) (t : ℝ)
    (hnocoll : ∀ i j, i ≠ j → x i t ≠ x j t) :
    (∑ i, ∑ j, if j = i then 0 else
      (v i - v j) / (x i t - x j t)) =
      ∑ i, force (fun i => x i t) i * v i := by
  have hpoint (i j : I) :
      (if j = i then 0 else (v i - v j) / (x i t - x j t)) =
        (if j = i then 0 else v i / (x i t - x j t)) +
          (if i = j then 0 else v j / (x j t - x i t)) := by
    by_cases hji : j = i
    · simp [hji]
    · have hij : i ≠ j := fun h => hji h.symm
      have hgap : x i t - x j t ≠ 0 :=
        sub_ne_zero.mpr (hnocoll i j hij)
      have hgap' : x j t - x i t ≠ 0 :=
        sub_ne_zero.mpr (hnocoll j i hij.symm)
      simp only [hji, hij, ↓reduceIte]
      field_simp [hgap, hgap']
      ring
  have hsplit :
      (∑ i, ∑ j, if j = i then 0 else
        (v i - v j) / (x i t - x j t)) =
        (∑ i, ∑ j, if j = i then 0 else v i / (x i t - x j t)) +
          (∑ i, ∑ j, if i = j then 0 else v j / (x j t - x i t)) := by
    calc
      (∑ i, ∑ j, if j = i then 0 else
          (v i - v j) / (x i t - x j t)) =
          ∑ i, ((∑ j, if j = i then 0 else v i / (x i t - x j t)) +
            (∑ j, if i = j then 0 else v j / (x j t - x i t))) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j hj
              exact hpoint i j
      _ = (∑ i, ∑ j, if j = i then 0 else v i / (x i t - x j t)) +
          (∑ i, ∑ j, if i = j then 0 else v j / (x j t - x i t)) := by
            simp only [Finset.sum_add_distrib]
  have hswap :
      (∑ i, ∑ j, if i = j then 0 else v j / (x j t - x i t)) =
        ∑ i, ∑ j, if j = i then 0 else v i / (x i t - x j t) := by
    rw [Finset.sum_comm]
  have hforce :
      (∑ i, force (fun i => x i t) i * v i) =
        ∑ i, ∑ j, if j = i then 0 else 2 * (v i / (x i t - x j t)) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold force
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]
      ring
  rw [hsplit, hswap, hforce]
  calc
    (∑ i, ∑ j, if j = i then 0 else v i / (x i t - x j t)) +
        (∑ i, ∑ j, if j = i then 0 else v i / (x i t - x j t)) =
        ∑ i, ((∑ j, if j = i then 0 else v i / (x i t - x j t)) +
          (∑ j, if j = i then 0 else v i / (x i t - x j t))) := by
            simp only [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, if j = i then 0 else 2 * (v i / (x i t - x j t)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        ring

/-- Directional derivative of the finite logarithmic energy. -/
theorem hasDerivAt_energy (x : I → ℝ → ℝ) (v : I → ℝ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (x i) (v i) t)
    (hnocoll : ∀ i j, i ≠ j → x i t ≠ x j t) :
    HasDerivAt (fun s => energy (fun i => x i s))
      (-(∑ i, force (fun i => x i t) i * v i)) t := by
  change HasDerivAt (fun s => -(∑ i, ∑ j,
      if j = i then 0 else Real.log (x i s - x j s))) _ t
  convert hasDerivAt_energy_ordered x v t hderiv hnocoll using 1
  exact congrArg Neg.neg (ordered_quotient_eq_force x v t hnocoll).symm

/-- Along the force field, the energy derivative is the negative squared force. -/
theorem hasDerivAt_energy_force (x : I → ℝ → ℝ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (x i) (force (fun k => x k t) i) t)
    (hnocoll : ∀ i j, i ≠ j → x i t ≠ x j t) :
    HasDerivAt (fun s => energy (fun i => x i s))
      (-(∑ i, (force (fun k => x k t) i) ^ 2)) t := by
  simpa only [sq] using hasDerivAt_energy x
    (fun i => force (fun k => x k t) i) t hderiv hnocoll

theorem deriv_energy_force (x : I → ℝ → ℝ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (x i) (force (fun k => x k t) i) t)
    (hnocoll : ∀ i j, i ≠ j → x i t ≠ x j t) :
    deriv (fun s => energy (fun i => x i s)) t =
      -(∑ i, (force (fun k => x k t) i) ^ 2) :=
  (hasDerivAt_energy_force x t hderiv hnocoll).deriv

theorem deriv_energy_force_nonpos (x : I → ℝ → ℝ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (x i) (force (fun k => x k t) i) t)
    (hnocoll : ∀ i j, i ≠ j → x i t ≠ x j t) :
    deriv (fun s => energy (fun i => x i s)) t ≤ 0 := by
  rw [deriv_energy_force x t hderiv hnocoll]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i hi => sq_nonneg _)

end

end RHClose.FiniteLogGas
