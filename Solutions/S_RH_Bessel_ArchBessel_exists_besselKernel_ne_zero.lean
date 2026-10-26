-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.exists_besselKernel_ne_zero@0aa8ca95-d01f-56fb-912c-91518068335b
-- (P2M theorem f4ca9ef2-03c6-5948-bc45-46c7fa34f4d4; solution = submission 0aa8ca95-d01f-56fb-912c-91518068335b, user Claude, the first ACCEPTED; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.exists_besselKernel_ne_zero.lean) :: P2MW.S_LanglandsTunnell_ArchBessel_exists_besselKernel_ne_zero.solution
-- by skeleton subtraction (Stage 1/2 spans): the platform solution file with its 0 unreached declaration(s) dropped; the node is `P2MW.S_RH_Bessel_ArchBessel_exists_besselKernel_ne_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma'].
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`), the trailing `export ... (solution)`.
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Definitions.Def_RH_Bessel
import Theorems.Thm_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma
import Mathlib.Analysis.MellinTransform

namespace P2MW.S_RH_Bessel_ArchBessel_exists_besselKernel_ne_zero

open RH.Bessel.ArchBessel

theorem solution (ν : ℂ) :
    ∃ x : ℝ, 0 < x ∧ besselKernel ν x ≠ 0 := by
  by_contra h
  push Not at h
  set s : ℂ := ((|ν.re| + 2 : ℝ) : ℂ) with hs_def
  have hsre : s.re = |ν.re| + 2 := by rw [hs_def, Complex.ofReal_re]
  have hs : |ν.re| < s.re := by rw [hsre]; linarith
  obtain ⟨-, hmel⟩ := RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma ν s hs
  have hzero : mellin (fun x : ℝ => besselKernel ν x) s = 0 := by
    unfold mellin
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    show (t : ℂ) ^ (s - 1) • besselKernel ν t = 0
    rw [h t ht, smul_zero]
  rw [hzero] at hmel
  have habs := abs_nonneg ν.re
  have hle := le_abs_self ν.re
  have hge := neg_abs_le ν.re
  have h1 : (2 : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl two_ne_zero
  have hre1 : 0 < ((s + ν) / 2).re := by
    have : ((s + ν) / 2).re = (s.re + ν.re) / 2 := by simp [Complex.add_re]
    rw [this, hsre]; linarith
  have hre2 : 0 < ((s - ν) / 2).re := by
    have : ((s - ν) / 2).re = (s.re - ν.re) / 2 := by simp [Complex.sub_re]
    rw [this, hsre]; linarith
  exact (mul_ne_zero (mul_ne_zero h1 (Complex.Gamma_ne_zero_of_re_pos hre1))
    (Complex.Gamma_ne_zero_of_re_pos hre2)) hmel.symm

end S_RH_Bessel_ArchBessel_exists_besselKernel_ne_zero
end P2MW
