import SpherePacking.CohnElkies.EqualityCaseVanishing

/-!
# `SharpnessKill` — the dimension-generic equality-case machinery

Wraps `SpherePacking.CohnElkies.EqualityCaseVanishing`: tightness in the LP
bound kills every nonzero dual term and forces `f` to vanish at every
distinct center pair — the (P)-sharpness template, dimension-generic; window
twin = zero-margin criticality (the balance sheet).

Import audit (per-theorem):
* `tight_forces_dual_terms_vanish` re-exports the package's `public theorem
  tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero` verbatim
  (line ~222 of the package file) — accessible, wrapped by direct term
  application, zero new proof content.
* `tight_forces_center_vanishing` re-exports the package's `public theorem
  tight_forces_of_sub_re_eq_zero` verbatim (line ~648) — accessible, wrapped
  by direct term application, zero new proof content.
* `term_kill` : **correction**. The package's `term_eq_zero_of_tsum_eq_zero_of_nonpos`
  (line 26) is a bare `lemma`, NOT marked `public`, in a `module`-headed file.
  Lean's module system makes it invisible outside its defining file — confirmed
  empirically (`#check` on the qualified name fails with "unknown constant"
  regardless of `import` vs `public import`). It cannot be re-exported. The
  statement is a completely generic order/topology fact about `ℝ`-valued
  `tsum`s (no sphere-packing content whatsoever), so `term_kill` below proves
  the identical statement directly from the general Mathlib lemma
  `hasSum_zero_iff_of_nonneg` (applied to `-g` on the `unconditional`
  summation filter, which is definitionally what plain `HasSum`/`tsum` use).
  This is an import of Mathlib's general fact, not a re-derivation of any
  SpherePacking-specific mathematics; the two substantive theorems above
  that actually use this utility internally (b, c) are wrapped verbatim.
-/

namespace ClassicalRH.Confluence.SharpnessKill

noncomputable section

open scoped FourierTransform SchwartzMap BigOperators

/-- **The equality-case kill in five lines**: a summable, everywhere-nonpositive
real family whose `tsum` vanishes must vanish termwise. Correction: the
package's own `term_eq_zero_of_tsum_eq_zero_of_nonpos` is module-private and
inaccessible (see file docstring); this is the identical statement, proved
directly from Mathlib's `hasSum_zero_iff_of_nonneg`. -/
theorem term_kill {α : Type*} {g : α → ℝ} (hg_summable : Summable g)
    (hg_nonpos : ∀ a, g a ≤ 0) (a0 : α) (htsum : (∑' a, g a) = 0) : g a0 = 0 := by
  have hsum : HasSum (fun a => -g a) 0 (SummationFilter.unconditional α) := by
    have h1 := hg_summable.neg.hasSum
    have h2 : (∑' a, -g a) = 0 := by rw [tsum_neg, htsum, neg_zero]
    rwa [h2] at h1
  have hzero : (fun a => -g a) = 0 :=
    (hasSum_zero_iff_of_nonneg (L := SummationFilter.unconditional α)
      (f := fun a => -g a) (by intro i; simpa using hg_nonpos i)).mp hsum
  simpa using congrFun hzero a0

variable {d : ℕ} {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
variable {P : PeriodicSpherePacking d} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- **Tightness forces every nonzero dual (Fourier-side) term to vanish**
(package `tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero`):
under the Cohn-Elkies tightness hypothesis, the nonnegative dual-lattice
summand `((𝓕 f) m).re * ‖expSum m‖²` is zero for every `m ≠ 0`. -/
theorem tight_forces_dual_terms_vanish
    (hRealFourier : ∀ x : EuclideanSpace ℝ (Fin d), (↑((𝓕 f x).re) : ℂ) = (𝓕 f x))
    (hCohnElkies₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
    (hCohnElkies₂ : ∀ x : EuclideanSpace ℝ (Fin d), (𝓕 f x).re ≥ 0)
    (hP : P.separation = 1)
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (hD_isBounded : Bornology.IsBounded D) (hd : 0 < d)
    (hTight :
      (P.numReps' hd hD_isBounded : ℝ) * (f 0).re =
        (P.numReps' hd hD_isBounded : ℝ) ^ 2 * (𝓕 f 0).re /
          ZLattice.covolume P.lattice MeasureTheory.volume) :
    ∀ m : SchwartzMap.dualLattice (d := d) P.lattice, m ≠ 0 →
      ((𝓕 f) (m : EuclideanSpace ℝ (Fin d))).re * (norm (SpherePacking.CohnElkies.expSum P D m) ^ 2)
        = 0 :=
  SpherePacking.CohnElkies.tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero
    hRealFourier hCohnElkies₁ hCohnElkies₂ hP hD_unique_covers hD_isBounded hd hTight

/-- **The equality case forces `f` to vanish at every distinct center pair**
(package `tight_forces_of_sub_re_eq_zero`): under Cohn-Elkies tightness, for
any two distinct centers `x ≠ y`, `(f (x - y)).re = 0` — the sharpness
template that kills the LP-bound slack pointwise. -/
theorem tight_forces_center_vanishing
    (hRealFourier : ∀ x : EuclideanSpace ℝ (Fin d), (↑((𝓕 f x).re) : ℂ) = (𝓕 f x))
    (hCohnElkies₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
    (hCohnElkies₂ : ∀ x : EuclideanSpace ℝ (Fin d), (𝓕 f x).re ≥ 0)
    (hP : P.separation = 1) [Nonempty P.centers]
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (hD_isBounded : Bornology.IsBounded D) (hd : 0 < d)
    (hTight :
      (P.numReps' hd hD_isBounded : ℝ) * (f 0).re =
        (P.numReps' hd hD_isBounded : ℝ) ^ 2 * (𝓕 f 0).re /
          ZLattice.covolume P.lattice MeasureTheory.volume) :
    ∀ x y : P.centers,
      x ≠ y →
        (f ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))).re = 0 :=
  SpherePacking.CohnElkies.tight_forces_of_sub_re_eq_zero
    hRealFourier hCohnElkies₁ hCohnElkies₂ hP hD_unique_covers hD_isBounded hd hTight

end

end ClassicalRH.Confluence.SharpnessKill
