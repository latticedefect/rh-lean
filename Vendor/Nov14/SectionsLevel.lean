-- VENDORED from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel): the module laid out at Gate A as Plans.Nov14.SectionsLevel, minus the
-- declarations frozen in ['Def_U63_SectionsLevel'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib
import Vendor.Nov14.SectionsGrassmann
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Theorems.Thm_RH_Hammer_WeilCohnElkies_pfLevel_of_magicP
import Theorems.Thm_RH_Hammer_WeilCohnElkies_riemannHypothesis_of_magicP
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_U63_SectionsLevel

-- rh-lean's own. The Grassmann determinant at every level: the sealed Euler-completed level kernel `Ex x` (each prime
-- `p ≤ x` as its whole local factor) is the archimedean kernel minus twice the real part, on the critical line, of the
-- logarithmic derivative of `∏_{p ≤ x}(1 − p^{−s})`, the Mellin multiplier of the Grassmann determinant over the primes
-- `≤ x` (`RH.Sections.hasMellin_grass`); the sealed certificate doors restated with it.
set_option autoImplicit false
noncomputable section

namespace RH.Sections

open RH.Thesis RH.Hammer.WeilCohnElkies







lemma prime_of_mem_primesLe_vendored {x : ℝ} {p : ℕ} (hp : p ∈ primesLe x) : p.Prime := (Finset.mem_filter.mp hp).2

/-- `hasMellin_grass` in this notation: on Mellin transforms the Grassmann determinant over `S` is multiplication by
`eulerDet S`. Proof path: names the function whose logarithmic derivative is the level's prime kernel. -/
theorem hasMellin_grass_eulerDet_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {f : ℝ → ℝ} {s m : ℂ}
    (hf : HasMellin (fun u => ((f u : ℝ) : ℂ)) s m) :
    HasMellin (fun u => ((grass S f u : ℝ) : ℂ)) s (eulerDet S s * m) :=
  hasMellin_grass_vendored S hS hf

/-- `p^{−s}` for a prime `p`, in polar form: real part `p^{−σ} cos(t log p)`, imaginary part `−p^{−σ} sin(t log p)`. -/
lemma natCast_cpow_neg_re_im_vendored {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (((p : ℕ) : ℂ) ^ (-s)).re = Real.exp (-(s.re * Real.log p)) * Real.cos (s.im * Real.log p) ∧
    (((p : ℕ) : ℂ) ^ (-s)).im = -(Real.exp (-(s.re * Real.log p)) * Real.sin (s.im * Real.log p)) := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log, Complex.exp_re, Complex.exp_im]
  have hre : ((Real.log p : ℂ) * -s).re = -(s.re * Real.log p) := by
    rw [Complex.re_ofReal_mul, Complex.neg_re]; ring
  have him : ((Real.log p : ℂ) * -s).im = -(s.im * Real.log p) := by
    rw [Complex.im_ofReal_mul, Complex.neg_im]; ring
  rw [hre, him, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, by ring⟩

lemma norm_natCast_cpow_neg_lt_one_vendored {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  simpa using Real.rpow_lt_one_of_one_lt_of_neg h1 (by simpa using hs : (-s).re < 0)

lemma one_sub_cpow_ne_zero_vendored {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ((p : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have h2 := norm_natCast_cpow_neg_lt_one_vendored hp hs
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- The logarithmic derivative of the Grassmann determinant's multiplier: for a set `S` of primes and `Re s > 0`,
`(eulerDet S)'/(eulerDet S) (s) = Σ_{p ∈ S} log p · p^{−s}/(1 − p^{−s})`.
Proof path: the level's prime kernel is this logarithmic derivative on the critical line. -/
theorem logDeriv_eulerDet_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (eulerDet S) s
      = ∑ p ∈ S, (Real.log p : ℂ) * (((p : ℕ) : ℂ) ^ (-s) / (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
  have hderiv : ∀ p ∈ S, HasDerivAt (fun z : ℂ => 1 - ((p : ℕ) : ℂ) ^ (-z))
      (((p : ℕ) : ℂ) ^ (-s) * (Real.log p : ℂ)) s := by
    intro p hp
    have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    have h1 : HasDerivAt (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-z)) (((p : ℕ) : ℂ) ^ (-s) * Complex.log p * (-1)) s :=
      (hasDerivAt_neg s).const_cpow (Or.inl hp0)
    have h2 : HasDerivAt (fun z : ℂ => 1 - ((p : ℕ) : ℂ) ^ (-z))
        (0 - ((p : ℕ) : ℂ) ^ (-s) * Complex.log p * (-1)) s := (hasDerivAt_const s (1 : ℂ)).sub h1
    have e : (0 - ((p : ℕ) : ℂ) ^ (-s) * Complex.log p * (-1)) = ((p : ℕ) : ℂ) ^ (-s) * (Real.log p : ℂ) := by
      rw [Complex.natCast_log]; ring
    rw [e] at h2
    exact h2
  have hprod := logDeriv_prod (s := S) (f := fun (p : ℕ) (z : ℂ) => 1 - ((p : ℕ) : ℂ) ^ (-z)) (x := s)
    (fun p hp => one_sub_cpow_ne_zero_vendored (hS p hp) hs) (fun p hp => (hderiv p hp).differentiableAt)
  have hfun : eulerDet S = fun z => ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-z)) := rfl
  rw [hfun, hprod]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [logDeriv_apply, (hderiv p hp).deriv]
  ring

/-- One prime's local factor of the kernel is minus twice the real part of its term of the logarithmic
derivative: `log p · (1 − P_{p^{−1/2}}(τ log p)) = −2 Re( log p · p^{−s}/(1 − p^{−s}) )` at `s = 1/2 + iτ`. -/
lemma local_factor_eq_vendored {p : ℕ} (hp : p.Prime) (τ : ℝ) :
    Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p))
      = -2 * ((Real.log p : ℂ) * (((p : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + τ * Complex.I))
          / (1 - ((p : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + τ * Complex.I))))).re := by
  set s : ℂ := (1 / 2 : ℂ) + τ * Complex.I with hsdef
  have hsre : s.re = 1 / 2 := by simp [hsdef]
  have hsim : s.im = τ := by simp [hsdef]
  obtain ⟨hre, him⟩ := natCast_cpow_neg_re_im_vendored hp s
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : Real.exp (-(s.re * Real.log p)) = 1 / Real.sqrt p := by
    rw [hsre, show -(1 / 2 * Real.log p) = -(Real.log p / 2) by ring, Real.exp_neg, Real.exp_half,
      Real.exp_log hppos, one_div]
  rw [hr, hsim] at hre him
  set z : ℂ := ((p : ℕ) : ℂ) ^ (-s) with hz
  set r : ℝ := 1 / Real.sqrt p with hrdef
  set θ : ℝ := τ * Real.log p with hθ
  have hr0 : 0 < r := by rw [hrdef]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hppos)
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one (Real.sqrt_pos.mpr hppos)]
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt p := Real.sqrt_lt_sqrt (by norm_num) h1
  have hden : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
    nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ, sq_nonneg (1 - r)]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hnorm : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him]
    linear_combination (r ^ 2) * hsc
  have hnum : (r * Real.cos θ) * (1 - r * Real.cos θ) + (-(r * Real.sin θ)) * (0 - -(r * Real.sin θ))
      = r * Real.cos θ - r ^ 2 := by linear_combination (-(r ^ 2)) * hsc
  have hquot : (z / (1 - z)).re = (r * Real.cos θ - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    rw [Complex.div_re, hnorm, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him,
      ← add_div, hnum]
  rw [Complex.re_ofReal_mul, hquot]
  unfold poissonK
  have hD := hden.ne'
  have h1 : 1 - (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)
      = -2 * ((r * Real.cos θ - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
    rw [one_sub_div hD, ← mul_div_assoc]
    ring
  rw [h1]
  ring

/-- **The level kernel is the Grassmann determinant's logarithmic derivative on the critical line.** For every
`x` and `τ`: `Ex x τ = archKernel τ − 2 Re (eulerDet'/eulerDet)(1/2 + iτ)` with the determinant over the primes `≤ x`.
Proof path: at every level the prime side of the certificate kernel is one object, the determinant of that level. -/
theorem Ex_eq_archKernel_sub_logDeriv_vendored (x τ : ℝ) :
    Ex x τ = archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re := by
  have hs : 0 < ((1 / 2 : ℂ) + τ * Complex.I).re := by simp
  rw [logDeriv_eulerDet_vendored (primesLe x) (fun p hp => prime_of_mem_primesLe_vendored hp) hs, Complex.re_sum, Finset.mul_sum]
  unfold Ex
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [local_factor_eq_vendored (prime_of_mem_primesLe_vendored hp) τ]
  ring

/-- **A level from a completion of the determinant's kernel.** For `x > 1`: frequencies `s_j > log x` with weights `d_j`
and a multiple `c` of the photon kernel such that
`archKernel τ − 2 Re (eulerDet'/eulerDet)(1/2 + iτ) + Σ_j d_j cos(τ s_j) + c · photonK (log x) τ ≥ 0` for every `τ > 0`
give photon-free positivity at level `x`.
Proof path: the certificate door `pfLevel_of_magicP`, read as a statement about the Grassmann determinant. -/
theorem pfLevel_of_grass_completion_vendored {x : ℝ} (hx : 1 < x) {M : ℕ} (d s : Fin M → ℝ) (hs : ∀ j, Real.log x < s j)
    (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re
      + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    RH.Thesis.Transfer.PFLevel x :=
  pfLevel_of_magicP hx
    { M := M, d := d, s := s, farS := hs, c := c
      lift := fun τ hτ => by rw [Ex_eq_archKernel_sub_logDeriv_vendored]; exact h τ hτ }

/-- **Every level from the determinant.** If at every level `x > 2` the kernel
`archKernel τ − 2 Re (eulerDet'/eulerDet)(1/2 + iτ)` of the Grassmann determinant over the primes `≤ x` becomes
nonnegative after adding frequencies beyond `log x` and a multiple of the photon kernel, the Riemann hypothesis holds.
Proof path: the door `riemannHypothesis_of_magicP`; its one input at each level is a completion of the
determinant's kernel. -/
theorem riemannHypothesis_of_grass_completions_vendored
    (H : ∀ x : ℝ, 2 < x → ∃ (M : ℕ) (d s : Fin M → ℝ) (c : ℝ), (∀ j, Real.log x < s j) ∧
      ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re
        + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_magicP fun x hx => by
    obtain ⟨M, d, s, c, hs, h⟩ := H x hx
    exact ⟨{ M := M, d := d, s := s, farS := hs, c := c
             lift := fun τ hτ => by rw [Ex_eq_archKernel_sub_logDeriv_vendored]; exact h τ hτ }⟩

end RH.Sections

#print axioms RH.Sections.logDeriv_eulerDet_vendored
#print axioms RH.Sections.Ex_eq_archKernel_sub_logDeriv_vendored
#print axioms RH.Sections.pfLevel_of_grass_completion_vendored
#print axioms RH.Sections.riemannHypothesis_of_grass_completions_vendored
