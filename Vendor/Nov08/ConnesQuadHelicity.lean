-- VENDORED from intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean@1ca0fef8 (whole file; commit 1ca0fef8, plans 2026-11-08/connes quadratic: Helicity): the module laid out at Gate A as Plans.Nov08.ConnesQuadHelicity, minus the
-- declarations frozen in ['Def_U63_ConnesQuadHelicity'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_FoldOrbits
import Theorems.Thm_RH_FoldOrbits_rh_iff_no_badRung
import Theorems.Thm_RH_Thesis_riemannZeta_ne_zero_of_mem_Ioo
import Theorems.Thm_RH_Thesis_Xi_riemannZeta_conj
import Definitions.Def_U63_ConnesQuadHelicity

/-!
# Helicity: a preferred chirality of the zeros is RH

Tom: "chirality gives me positivity", "there is a prefereed direction and prefereed spin.. you're aligned or
anti-alignied", "Yes, file it".

For a point `ρ` the spin is `Re ρ − ½` (off the line, and on which side), the direction is `Im ρ` (along it), and the
helicity is their product: positive for aligned, negative for anti-aligned, zero on the line. The ζ-orbit
`{ρ, 1 − ρ, ρ̄, 1 − ρ̄}` (`RH.FoldOrbits.zetaOrbit`) carries both helicities: conjugation reverses the direction and keeps
the spin (`helicity_conj`), the functional equation reverses both (`helicity_one_sub`). So the zeros have no preferred
chirality of their own, and asking for one is RH:

* `rh_iff_stripZero_re`: RH holds exactly when every strip zero has real part `½` (from the sealed `rh_iff_no_badRung`);
* `rh_iff_no_antiAligned`: RH holds exactly when no strip zero is anti-aligned (with the sealed `riemannZeta_conj` and
  `riemannZeta_ne_zero_of_mem_Ioo` for the real zeros).

Intake (not built). Compile from the repository root: `lake env lean intake/raw/plans_2026-11-08/connes_quadratic/Helicity.lean`.
-/

open Complex RH.FoldOrbits

namespace RH.Helicity




/-- **Conjugation flips the helicity:** `helicity ρ̄ = −helicity ρ`.
Proof path: the conjugate of a zero is its partner of opposite chirality. -/
theorem helicity_conj_vendored (ρ : ℂ) : helicity (starRingEnd ℂ ρ) = -helicity ρ := by
  simp [helicity]

/-- **The functional equation keeps the helicity:** `helicity (1 − ρ) = helicity ρ`.
Proof path: the reflected zero has the same chirality, so the orbit is two aligned and two anti-aligned points. -/
theorem helicity_one_sub_vendored (ρ : ℂ) : helicity (1 - ρ) = helicity ρ := by
  simp [helicity]; ring

/-- `helicity (1 − ρ̄) = −helicity ρ`.
Proof path: the fourth point of the orbit, of opposite chirality. -/
theorem helicity_one_sub_conj_vendored (ρ : ℂ) : helicity (1 - starRingEnd ℂ ρ) = -helicity ρ := by
  rw [helicity_one_sub_vendored, helicity_conj_vendored]

/-- **Conjugation maps strip zeros to strip zeros.**
Proof path: carries an aligned off-line zero to an anti-aligned one. -/
theorem stripZero_conj {ρ : ℂ} (h : StripZero ρ) : StripZero (starRingEnd ℂ ρ) := by
  refine ⟨?_, by simpa using h.2.1, by simpa using h.2.2⟩
  rw [RH.Thesis.Xi.riemannZeta_conj, h.1, map_zero]

/-- **RH is that every strip zero has real part `½`.**
Proof path: the form of RH that the helicity statement is compared with, from `rh_iff_no_badRung`. -/
theorem rh_iff_stripZero_re : RiemannHypothesis ↔ ∀ ρ : ℂ, StripZero ρ → ρ.re = 1 / 2 := by
  rw [rh_iff_no_badRung]
  constructor
  · intro h ρ hρ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h (4 * (1 - ρ.re)) (by linarith) (by linarith [hρ.2.1]) ⟨ρ, hρ, Or.inr rfl⟩
    · exact h (4 * ρ.re) (by linarith) (by linarith [hρ.2.2]) ⟨ρ, hρ, Or.inl rfl⟩
  · rintro h D _ _ ⟨ρ, hρ, hD | hD⟩
    · have := h ρ hρ; subst hD; linarith
    · have := h ρ hρ; subst hD; linarith

/-- **A preferred chirality is RH:** RH holds exactly when no strip zero is anti-aligned (`helicity ρ ≥ 0`).
Proof path: any mechanism giving the zeros a preferred chirality must prove exactly this; the zero set itself is
conjugation symmetric. -/
theorem rh_iff_no_antiAligned_vendored :
    RiemannHypothesis ↔ ∀ ρ : ℂ, StripZero ρ → 0 ≤ helicity ρ := by
  rw [rh_iff_stripZero_re]
  constructor
  · intro h ρ hρ
    simp [helicity, h ρ hρ]
  · intro h ρ hρ
    by_contra hne
    by_cases him : ρ.im = 0
    · have hreal : ρ = (ρ.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have := RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo hρ.2.1 hρ.2.2
      rw [← hreal] at this
      exact this hρ.1
    · have hpos : helicity ρ ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne) him
      have h1 := h ρ hρ
      have h2 := h _ (stripZero_conj hρ)
      rw [helicity_conj_vendored] at h2
      exact hpos (le_antisymm (by linarith) h1)

end RH.Helicity

#print axioms RH.Helicity.helicity_conj_vendored
#print axioms RH.Helicity.helicity_one_sub_vendored
#print axioms RH.Helicity.helicity_one_sub_conj_vendored
#print axioms RH.Helicity.stripZero_conj
#print axioms RH.Helicity.rh_iff_stripZero_re
#print axioms RH.Helicity.rh_iff_no_antiAligned_vendored
