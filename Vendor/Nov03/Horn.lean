-- VENDORED from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)): the module laid out at Gate A as Plans.Nov03.Horn, minus the
-- declarations frozen in ['Def_RH_Triangle_Horn'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Definitions.Def_RH_Triangle_Horn

/-!
# The horn route (2026-11-03): (2,3,n) spectral triples dissolving into PSL2(Z)

Tom: "this will work in lean ... trust me"; "seems like a good overlap with connes spectral triple".
Door: each compact orbifold X_n = Delta(2,3,n) gives a spectral triple (C(X_n), L2(X_n), D_n = sqrt(Delta_n)) with compact
resolvent and D_n^2 = Delta_n >= 0 (`SpectralTriple`); its Connes trace pairing is `h |-> Tr h(D_n)`.  As n -> infinity the cone
point of order n becomes the cusp of PSL2(Z) and the spectrum dissolves into the continuous spectrum.  `HornLimit` is the named
analytic input; the file proves what it gives (and does not give).  Conventions, dictionary, status: `NOTES.md` in this folder.

Part S is a verbatim copy of `triangle_geometric/Scattering.lean` (lines 8-244; intake files are not modules): `cont_density_split`.
Parts 1-8 are new.  Named Props (never proved here): `TraceFormula`, `GeomLimit`, `GeomIntegrable`, `HornLimit`, `ContIsScattering`,
`AdmOK`, `ZetaPartIsPrimeSum`, `HornPositivity`, `HornBridge`.  Hub imports: sealed `RH.Hub.leaf_iff_photonFree`, `leaf_iff_mathlibRH`.
-/

namespace RH.Horn.Scattering

open Complex
open scoped ComplexConjugate Real







lemma Lam_eq_mul {s : ℂ} (hs : 0 < s.re) : Lam s = Gammaℝ s * riemannZeta s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [Lam, riemannZeta_def_of_ne_zero h0]
  field_simp

lemma Lam_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : Lam s ≠ 0 := by
  have hs' : 0 < s.re := by linarith
  rw [Lam_eq_mul hs']
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs') (riemannZeta_ne_zero_of_one_le_re hs)

lemma differentiableAt_Lam {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : DifferentiableAt ℂ Lam s :=
  differentiableAt_completedZeta h0 h1

lemma Lam_one_sub (s : ℂ) : Lam (1 - s) = Lam s := completedRiemannZeta_one_sub s


lemma logDeriv_Lam_one_sub {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    logDeriv Lam (1 - s) = - logDeriv Lam s := by
  have hf : DifferentiableAt ℂ Lam (1 - s) :=
    differentiableAt_Lam (sub_ne_zero.mpr (Ne.symm h1)) (by intro h; apply h0; linear_combination -h)
  have hc := logDeriv_comp (f := Lam) (g := fun s : ℂ => 1 - s) (x := s) hf (by fun_prop)
  have hfun : (Lam ∘ fun s : ℂ => 1 - s) = Lam := funext fun t => Lam_one_sub t
  rw [hfun] at hc
  rw [hc]
  simp

lemma Lam_conj {s : ℂ} (hs : 0 < s.re) : Lam (conj s) = conj (Lam s) := by
  have hs' : 0 < (conj s).re := by simpa using hs
  rw [Lam_eq_mul hs, Lam_eq_mul hs', map_mul, riemannZeta_conj]
  congr 1
  simp only [Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  have e1 : (-conj s / 2) = conj (-s / 2) := by simp [map_div₀, map_ofNat]
  have e2 : conj s / 2 = conj (s / 2) := by simp [map_div₀, map_ofNat]
  rw [e1, e2]
  congr 1
  rw [Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_pos.ne])]
  simp

lemma logDeriv_Lam_conj {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    logDeriv Lam (conj s) = conj (logDeriv Lam s) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hd : HasDerivAt Lam (deriv Lam s) s := (differentiableAt_Lam h0 h1).hasDerivAt
  have hd2 : HasDerivAt (conj ∘ Lam ∘ conj) (conj (deriv Lam s)) (conj s) := hd.conj_conj
  have hev : Lam =ᶠ[nhds (conj s)] (conj ∘ Lam ∘ conj) := by
    have hopen : {z : ℂ | 0 < z.re} ∈ nhds (conj s) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hs)
    filter_upwards [hopen] with z hz
    have := Lam_conj (s := conj z) (by simpa using hz)
    rw [conj_conj] at this
    simpa [Function.comp] using this
  have hd3 : HasDerivAt Lam (conj (deriv Lam s)) (conj s) := hd2.congr_of_eventuallyEq hev
  rw [logDeriv_apply, logDeriv_apply, hd3.deriv, Lam_conj hs, map_div₀]


/-! ### Target 1 : `φ'/φ(1/2 + ir) = -2 [Λ'/Λ(1 - 2ir) + Λ'/Λ(1 + 2ir)]` -/

lemma re_one_add (r : ℝ) : (1 + 2 * (r : ℂ) * I).re = 1 := by simp
lemma re_one_sub (r : ℝ) : (1 - 2 * (r : ℂ) * I).re = 1 := by simp

lemma ne_zero_one_add {r : ℝ} (_hr : r ≠ 0) : (1 + 2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ne_one_one_add {r : ℝ} (hr : r ≠ 0) : (1 + 2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_zero_one_sub {r : ℝ} (_hr : r ≠ 0) : (1 - 2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ne_one_one_sub {r : ℝ} (hr : r ≠ 0) : (1 - 2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_zero_two_mul {r : ℝ} (hr : r ≠ 0) : (2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_one_two_mul {r : ℝ} (_hr : r ≠ 0) : (2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp at this

/-- `φ'/φ(1/2 + ir) = -2 [Λ'/Λ(1 - 2ir) + Λ'/Λ(1 + 2ir)]`, from `Λ(1 - s) = Λ(s)`. -/
theorem logDeriv_phi_half {r : ℝ} (hr : r ≠ 0) :
    logDeriv phi (1 / 2 + r * I) =
      -2 * (logDeriv Lam (1 - 2 * r * I) + logDeriv Lam (1 + 2 * r * I)) := by
  have e1 : 2 * (1 / 2 + (r : ℂ) * I) - 1 = 2 * r * I := by ring
  have e2 : 2 * (1 / 2 + (r : ℂ) * I) = 1 + 2 * r * I := by ring
  have hL1 : Lam (2 * r * I) ≠ 0 := by
    have : (2 * (r : ℂ) * I) = 1 - (1 - 2 * r * I) := by ring
    rw [this, Lam_one_sub]
    exact Lam_ne_zero (by simp)
  have hL2 : Lam (1 + 2 * r * I) ≠ 0 := Lam_ne_zero (by simp)
  have hd1 : DifferentiableAt ℂ Lam (2 * r * I) :=
    differentiableAt_Lam (ne_zero_two_mul hr) (ne_one_two_mul hr)
  have hd2 : DifferentiableAt ℂ Lam (1 + 2 * r * I) :=
    differentiableAt_Lam (ne_zero_one_add hr) (ne_one_one_add hr)
  have hphi : phi = fun s => (fun s => Lam (2 * s - 1)) s / (fun s => Lam (2 * s)) s := rfl
  rw [hphi, logDeriv_div (1 / 2 + (r : ℂ) * I)]
  · have c1 := logDeriv_comp (f := Lam) (g := fun s : ℂ => 2 * s - 1) (x := 1 / 2 + (r : ℂ) * I)
      (by rw [e1]; exact hd1) (by fun_prop)
    have c2 := logDeriv_comp (f := Lam) (g := fun s : ℂ => 2 * s) (x := 1 / 2 + (r : ℂ) * I)
      (by rw [e2]; exact hd2) (by fun_prop)
    have f1 : (fun s : ℂ => Lam (2 * s - 1)) = Lam ∘ fun s : ℂ => 2 * s - 1 := rfl
    have f2 : (fun s : ℂ => Lam (2 * s)) = Lam ∘ fun s : ℂ => 2 * s := rfl
    rw [f1, f2, c1, c2]
    have d1 : deriv (fun s : ℂ => 2 * s - 1) (1 / 2 + (r : ℂ) * I) = 2 := by simp
    have d2 : deriv (fun s : ℂ => 2 * s) (1 / 2 + (r : ℂ) * I) = 2 := by simp
    simp only [d1, d2]
    have h3 : logDeriv Lam (2 * r * I) = - logDeriv Lam (1 - 2 * r * I) := by
      have := logDeriv_Lam_one_sub (ne_zero_one_sub hr) (ne_one_one_sub hr)
      have e : (1 - (1 - 2 * (r : ℂ) * I)) = 2 * r * I := by ring
      rwa [e] at this
    rw [e1, e2, h3]; ring
  · show Lam (2 * (1 / 2 + (r : ℂ) * I) - 1) ≠ 0
    rw [e1]; exact hL1
  · show Lam (2 * (1 / 2 + (r : ℂ) * I)) ≠ 0
    rw [e2]; exact hL2
  · rw [show (fun s : ℂ => Lam (2 * s - 1)) = Lam ∘ fun s : ℂ => 2 * s - 1 from rfl]
    exact DifferentiableAt.comp _ (by rw [e1]; exact hd1) (by fun_prop)
  · rw [show (fun s : ℂ => Lam (2 * s)) = Lam ∘ fun s : ℂ => 2 * s from rfl]
    exact DifferentiableAt.comp _ (by rw [e2]; exact hd2) (by fun_prop)


/-- `φ'/φ(1/2 + ir)` is real, and equals `-4 Re Λ'/Λ(1 + 2ir)`. -/
theorem logDeriv_phi_half_eq_re {r : ℝ} (hr : r ≠ 0) :
    logDeriv phi (1 / 2 + r * I) = -4 * ((logDeriv Lam (1 + 2 * r * I)).re : ℂ) := by
  rw [logDeriv_phi_half hr]
  have hc : (1 - 2 * (r : ℂ) * I) = conj (1 + 2 * (r : ℂ) * I) := by simp [map_ofNat]; ring
  rw [hc, logDeriv_Lam_conj (by simp) (ne_one_one_add hr)]
  have : conj (logDeriv Lam (1 + 2 * (r : ℂ) * I)) + logDeriv Lam (1 + 2 * (r : ℂ) * I)
      = 2 * ((logDeriv Lam (1 + 2 * (r : ℂ) * I)).re : ℂ) := by
    apply Complex.ext <;> (simp; try ring)
  rw [this]; ring

theorem re_logDeriv_phi_half {r : ℝ} (hr : r ≠ 0) :
    (logDeriv phi (1 / 2 + r * I)).re = -4 * (logDeriv Lam (1 + 2 * r * I)).re := by
  rw [logDeriv_phi_half_eq_re hr]; simp

/-! ### Target 2 : `Λ'/Λ(s) = -½ log π + ½ ψ(s/2) + ζ'/ζ(s)` -/

lemma logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(1 / 2) * (Real.log π : ℂ) + (1 / 2) * Complex.digamma (s / 2) := by
  have hfun : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := rfl
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs2
  have hGne : Complex.Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero hs2
  have hP : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2)) ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact h1.const_cpow (Or.inl hpi)
  have hPne : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hpi]
  rw [hfun, logDeriv_mul s hPne hGne hP.differentiableAt]
  · rw [logDeriv_apply, hP.deriv]
    have hc := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := s) hG (by fun_prop)
    have hc' : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = Complex.digamma (s / 2) * (1 / 2) := by
      have := hc; simpa [Function.comp_def, Complex.digamma_def] using this
    rw [hc']
    have : Complex.log (π : ℂ) = (Real.log π : ℂ) := by
      rw [← Complex.ofReal_log Real.pi_pos.le]
    rw [this]
    field_simp
  · exact hG.comp s (by fun_prop)


lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs2
  have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
    simpa using ((hasDerivAt_id s).neg).div_const 2
  have hP := h1.const_cpow (c := (π : ℂ)) (Or.inl hpi)
  exact hP.differentiableAt.mul (hG.comp s (by fun_prop))

/-- `Λ'/Λ(s) = Γℝ'/Γℝ(s) + ζ'/ζ(s)` for `Re s ≥ 1`, `s ≠ 1`. -/
theorem logDeriv_Lam_eq {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv Lam s = logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hev : Lam =ᶠ[nhds s] fun z => Gammaℝ z * riemannZeta z := by
    have hopen : {z : ℂ | 0 < z.re} ∈ nhds s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
    filter_upwards [hopen] with z hz
    exact Lam_eq_mul hz
  have hG := differentiableAt_Gammaℝ hs0
  have hZ := differentiableAt_riemannZeta h1
  have hGne := Gammaℝ_ne_zero_of_re_pos hs0
  have hZne := riemannZeta_ne_zero_of_one_le_re hs
  rw [← logDeriv_mul s hGne hZne hG hZ]
  rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- **Target 2.** For `Re s ≥ 1`, `s ≠ 1`:
`Λ'/Λ(s) = -½ log π + ½ ψ(s/2) + ζ'/ζ(s)`. -/
theorem logDeriv_Lam_digamma {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv Lam s = -(1 / 2) * (Real.log π : ℂ) + (1 / 2) * Complex.digamma (s / 2)
      + logDeriv riemannZeta s := by
  rw [logDeriv_Lam_eq hs h1, logDeriv_Gammaℝ (by linarith)]


/-! ### Target 3 : the Γ-part and the ζ-part of the continuous-spectrum density -/

/-- `Re φ'/φ(1/2 + ir) = 2 log π - 2 Re ψ(1/2 + ir) - 4 Re ζ'/ζ(1 + 2ir)`. -/
theorem re_logDeriv_phi_half_split {r : ℝ} (hr : r ≠ 0) :
    (logDeriv phi (1 / 2 + r * I)).re =
      2 * Real.log π - 2 * (Complex.digamma (1 / 2 + r * I)).re
        - 4 * (logDeriv riemannZeta (1 + 2 * r * I)).re := by
  rw [re_logDeriv_phi_half hr,
    logDeriv_Lam_digamma (by simp) (ne_one_one_add hr)]
  have e : (1 + 2 * (r : ℂ) * I) / 2 = 1 / 2 + r * I := by ring
  rw [e]
  simp
  ring

/-- **Target 3.** The continuous-spectrum density of `PSL₂(ℤ)` splits into a Γ-part and a ζ-part:
`-(1/4π) Re φ'/φ(1/2 + ir) = (1/2π)[Re ψ(1/2 + ir) - log π] + (1/π) Re ζ'/ζ(1 + 2ir)`. -/
theorem cont_density_split {r : ℝ} (hr : r ≠ 0) :
    -(1 / (4 * π)) * (logDeriv phi (1 / 2 + r * I)).re =
      (1 / (2 * π)) * ((Complex.digamma (1 / 2 + r * I)).re - Real.log π)
        + (1 / π) * (logDeriv riemannZeta (1 + 2 * r * I)).re := by
  rw [re_logDeriv_phi_half_split hr]
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

end RH.Horn.Scattering

namespace RH.Horn

open Filter Topology MeasureTheory Set
open scoped Real

/-! ## Part 1 : the spectral triple of a compact orbifold, and the test functions

Connes' language.  The spectral triple of a compact hyperbolic orbifold `X` is `(C(X), L²(X), D = √Δ)`; what survives of it here
is the spectrum of `Δ`: eigenvalues `λ_j ≥ 0` (positivity `D² = Δ ≥ 0`) with `λ_j → ∞` (compact resolvent).  Selberg's
parametrisation is `λ_j = ¼ + r_j²`, so `r_j² = λ_j − ¼ ≥ −¼`: `r_j` is real or lies on `i·[−½, ½]` (`selberg_param`).
Test functions are even functions of `r`, written through `s = r²`: `h_H(r) = H(r²)`; the spectral side is then the real sum
`Σ_j H(r_j²)` and no complex continuation is needed.  The Connes trace pairing of the triple is `T.trace H = Σ_j H(r_j²)`. -/




namespace SpectralTriple

variable (T : SpectralTriple)




lemma dEig_sq_vendored (j : ℕ) : T.dEig j ^ 2 = T.lam j := Real.sq_sqrt (T.lam_nonneg j)

lemma dEig_nonneg_vendored (j : ℕ) : 0 ≤ T.dEig j := Real.sqrt_nonneg _




lemma spar_ge_vendored (j : ℕ) : -(1 / 4 : ℝ) ≤ T.spar j := by
  unfold spar; linarith [T.lam_nonneg j]

/-- **Selberg's constraint**: `r_j` is real, or purely imaginary with `|Im r_j| ≤ ½`. -/
theorem selberg_param_vendored (j : ℕ) :
    ∃ r : ℂ, r ^ 2 = ((T.spar j : ℝ) : ℂ) ∧ (r.im = 0 ∨ (r.re = 0 ∧ |r.im| ≤ 1 / 2)) := by
  by_cases h : 0 ≤ T.spar j
  · refine ⟨((Real.sqrt (T.spar j) : ℝ) : ℂ), ?_, Or.inl (by simp)⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · have h := not_le.mp h
    have h0 : 0 ≤ -T.spar j := by linarith
    refine ⟨((Real.sqrt (-T.spar j) : ℝ) : ℂ) * Complex.I, ?_, Or.inr ⟨by simp, ?_⟩⟩
    · rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt h0, Complex.I_sq]
      push_cast; ring
    · have hle : Real.sqrt (-T.spar j) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have := T.spar_ge_vendored j
        nlinarith
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
      rw [abs_of_nonneg (by simp)]
      simpa using hle




end SpectralTriple







/-- **Positivity of the Laplacian gives positivity of the trace pairing** on every test function positive on `s ≥ −¼`. -/
theorem SpectralTriple.trace_nonneg_vendored (T : SpectralTriple) {H : ℝ → ℝ} (hH : PosOnSpec H) : 0 ≤ T.trace H :=
  tsum_nonneg fun j => hH _ (T.spar_ge_vendored j)










lemma pd_nonneg_vendored (g : ℝ → ℝ) (s : ℝ) : 0 ≤ pd g s := sq_nonneg _

lemma cosS_sq_vendored (r w : ℝ) : cosS (r ^ 2) w = Real.cos (r * w) := by
  unfold cosS
  rw [if_pos (sq_nonneg r), Real.sqrt_sq_eq_abs]
  rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, neg_mul, Real.cos_neg]

/-- On the real axis `h_{pd g}(r) = (∫ g(w) cos(rw) dw)²`: the Weil form's `cosTransform g τ ^ 2`. -/
lemma hOf_pd_vendored (g : ℝ → ℝ) (r : ℝ) : hOf (pd g) r = (∫ w, g w * Real.cos (r * w)) ^ 2 := by
  simp only [hOf, pd, cosTr, cosS_sq_vendored]

/-- Positive-definite test functions are positive on all of `s ∈ ℝ`; the trace pairing of any triple with real
eigenvalues is then a sum of squares (this uses only reality of the spectrum, not `λ_j ≥ 0`). -/
theorem SpectralTriple.trace_pd_nonneg_vendored (T : SpectralTriple) (g : ℝ → ℝ) : 0 ≤ T.trace (pd g) :=
  T.trace_nonneg_vendored fun s _ => pd_nonneg_vendored g s




/-! ## Part 2 : the trace data of an orbifold, the trace formula, and the exact ladder identity

`TraceData` is the Selberg trace formula's bookkeeping for one orbifold: `K` the smooth geometric kernel (identity/Weyl term
plus the elliptic corners; `nhKernel` of `TriangleFamily`), the spectral functionals `disc`, `cont`, and the geometric
functionals `hyp` (closed geodesics) and `par` (parabolic).  Nothing here is claimed to hold: `Trace` (the trace formula),
`IsCompact`, `IsSpectrum` are Props. -/



















/-- **Exact ladder identity** (two trace formulas subtracted): for compact `X_n`,
`μ_n(h) = Σ_j h(r_j^∞) + Cont_∞(h) + (Hyp_n(h) − Hyp_∞(h))`. -/
theorem muN_eq_vendored {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hc : ∀ n, (Dn n).IsCompact) (htn : ∀ n, (Dn n).Trace adm) (htc : Dc.Trace adm)
    (hI : GeomIntegrable adm Dn Dc) {h : ℝ → ℝ} (hadm : adm h) (n : ℕ) :
    muN Dn Dc n h = Dc.disc h + Dc.cont h + ((Dn n).hyp h - Dc.hyp h) := by
  have e1 := htn n h hadm
  have e2 := htc h hadm
  rw [(hc n).1 h, (hc n).2 h] at e1
  obtain ⟨i2, i1⟩ := hI h hadm
  have hsplit : (∫ r, h r * ((Dn n).K r - Dc.K r))
      = (∫ r, h r * (Dn n).K r) - ∫ r, h r * Dc.K r := by
    simp_rw [mul_sub]
    exact integral_sub (i1 n) i2
  unfold muN
  rw [hsplit]
  linarith







/-- **What `HornLimit` is, in geometric terms** (given the trace formulas): exactly the convergence of the hyperbolic terms,
i.e. of the closed-geodesic length spectra of `X_n` to that of `PSL₂(ℤ)` in the weak sense. -/
theorem hornLimit_iff_hypConverges_vendored {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hc : ∀ n, (Dn n).IsCompact) (htn : ∀ n, (Dn n).Trace adm) (htc : Dc.Trace adm)
    (hI : GeomIntegrable adm Dn Dc) :
    HornLimit adm Dn Dc ↔ HypConverges adm Dn Dc := by
  constructor
  · intro H h hadm
    have := (H h hadm).sub_const (Dc.disc h + Dc.cont h)
    rw [sub_self] at this
    refine this.congr fun n => ?_
    rw [muN_eq_vendored hc htn htc hI hadm n]; ring
  · intro H h hadm
    have := (H h hadm).const_add (Dc.disc h + Dc.cont h)
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [muN_eq_vendored hc htn htc hI hadm n]

/-! ## Part 3 : the geometric limit, and the regularised spectral limit

The Weyl/elliptic difference `K_n − K_∞` contains the order-`n` corner, whose elliptic term grows like `log n / 2π`.  The
verified input (`TriangleFamily.nh_geometric_limit`, for `K_n = nhKernel p q n`, `K_∞ = nhKernel p q ⊤`, any `(p,q)`) is
`∫ h (K_n − K_∞) − g₀(h) log n → ∫ h · ellDensity`.  It is taken here as the Prop `GeomLimit` (statement identical to the
proved theorem; this intake file does not copy the 1400 lines of its proof). -/










/-- **The regularised limit of the trace pairings.**  The eigenvalue counts of the triples `X_n` pile up like `g₀(h) log n`;
after removing the pile-up they converge to the limit's discrete + continuous measure, minus the cusp's parabolic term, plus
the corner density: `Σ_j h(r_j^{(n)}) − g₀(h) log n → Σ_j h(r_j^∞) + Cont_∞(h) − Par_∞(h) + ∫ h · ellDensity`. -/
theorem reg_limit_vendored {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hH : HornLimit adm Dn Dc) (hG : GeomLimit adm Dn Dc) {h : ℝ → ℝ} (hadm : adm h) :
    Tendsto (fun n : ℕ => (Dn n).disc h - Real.log n * g0 h) atTop
      (𝓝 (Dc.disc h + Dc.cont h - Dc.par h + ∫ r, h r * ellDensity r)) := by
  have h1 := ((hH h hadm).add (hG h hadm)).sub_const (Dc.par h)
  have e : Dc.disc h + Dc.cont h + (∫ r, h r * ellDensity r) - Dc.par h
      = Dc.disc h + Dc.cont h - Dc.par h + ∫ r, h r * ellDensity r := by ring
  rw [e] at h1
  refine h1.congr fun n => ?_
  unfold muN
  ring




/-! ## Part 4 : the continuous measure of `PSL₂(ℤ)` and `cont_density_split`

`ContIsScattering`: `Cont_∞(h) = ∫ h(r) · (−(1/4π) Re φ'/φ(½+ir)) dr`, `φ(s) = Λ(2s−1)/Λ(2s)`.  By `Scattering.cont_density_split`
the density is `(1/2π)(Re ψ(½+ir) − log π) + (1/π) Re ζ'/ζ(1+2ir)`: a Γ-part and a ζ-part, **on the line `Re = 1` of `ζ`**.
The Γ-part cancels `ellDensity` up to a constant (`gamma_cancel`). -/
















/-- **The scattering term splits (integrated `cont_density_split`).** -/
theorem cont_scattering_integrated (h : ℝ → ℝ) :
    (∫ r, h r * (-(1 / (4 * π)) * (logDeriv Scattering.phi (1 / 2 + (r : ℂ) * Complex.I)).re))
      = ∫ r, h r * (contDensityGamma r + contDensityZeta r) := by
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with r hr
  have hr0 : r ≠ 0 := hr
  have hsplit := Scattering.cont_density_split hr0
  simp only [contDensityGamma, contDensityZeta, reDigammaHalf]
  rw [hsplit]

/-- **The Γ-part of the continuous density cancels the corner density up to a constant**:
`∫ h·ellDensity + ∫ h (Γ-part + ζ-part) = −g₀(h) log(2π²) + ζ-part(h)`. -/
theorem gamma_cancel_vendored (h : ℝ → ℝ) (hi : Integrable h)
    (hψ : Integrable (fun r => h r * reDigammaHalf r)) (hz : Integrable (fun r => h r * contDensityZeta r)) :
    (∫ r, h r * ellDensity r) + (∫ r, h r * (contDensityGamma r + contDensityZeta r))
      = -(g0 h) * Real.log (2 * π ^ 2) + zetaPart h := by
  have e2 : (fun r => h r * ellDensity r)
      = fun r => (-(1 / (2 * π))) * (h r * reDigammaHalf r) - (Real.log (2 * π) / (2 * π)) * h r := by
    funext r; simp only [ellDensity]; ring
  have hL : (∫ r, h r * ellDensity r)
      = -(1 / (2 * π)) * (∫ r, h r * reDigammaHalf r) - (Real.log (2 * π) / (2 * π)) * ∫ r, h r := by
    rw [e2, integral_sub (hψ.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  have e3 : (fun r => h r * (contDensityGamma r + contDensityZeta r))
      = fun r => ((1 / (2 * π)) * (h r * reDigammaHalf r) - (Real.log π / (2 * π)) * h r)
          + h r * contDensityZeta r := by
    funext r; simp only [contDensityGamma]; ring
  have hC : (∫ r, h r * (contDensityGamma r + contDensityZeta r))
      = (1 / (2 * π)) * (∫ r, h r * reDigammaHalf r) - (Real.log π / (2 * π)) * (∫ r, h r) + zetaPart h := by
    have hA : Integrable (fun r => (1 / (2 * π)) * (h r * reDigammaHalf r) - (Real.log π / (2 * π)) * h r) :=
      (hψ.const_mul _).sub (hi.const_mul _)
    rw [e3, integral_add hA hz,
      integral_sub (hψ.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  rw [hL, hC]
  unfold g0
  have hlog : Real.log (2 * π ^ 2) = Real.log 2 + 2 * Real.log π := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hlog2 : Real.log (2 * π) = Real.log 2 + Real.log π := Real.log_mul (by norm_num) Real.pi_pos.ne'
  rw [hlog, hlog2]
  generalize (∫ r, h r) = A
  generalize (∫ r, h r * reDigammaHalf r) = B
  have : (2 * π) ≠ 0 := by positivity
  field_simp
  ring

/-- **The limit pairing in `ζ` terms.**  With `Cont_∞` the scattering term:
`limitPairing = Σ_j h(r_j^∞) − g₀(h) log(2π²) − Par_∞(h) + ζ-part(h)`. -/
theorem limitPairing_eq_zeta_vendored {adm : (ℝ → ℝ) → Prop} {Dc : TraceData}
    (hCont : ContIsScattering adm Dc) (hOK : AdmOK adm) {h : ℝ → ℝ} (hadm : adm h) :
    limitPairing Dc h = Dc.disc h - g0 h * Real.log (2 * π ^ 2) - Dc.par h + zetaPart h := by
  obtain ⟨hi, hψ, hz⟩ := hOK h hadm
  have hg := gamma_cancel_vendored h hi hψ hz
  have hc : Dc.cont h = ∫ r, h r * (contDensityGamma r + contDensityZeta r) := by
    rw [hCont h hadm, cont_scattering_integrated]
  unfold limitPairing
  rw [hc]
  linarith

/-- **The regularised eigenvalue pile-up, in `ζ` terms.**  Under `HornLimit` and `GeomLimit`:
`Σ_j h(r_j^{(n)}) − g₀(h) log n → Σ_j h(r_j^∞) − g₀(h) log(2π²) − Par_∞(h) + ζ-part(h)`. -/
theorem horn_regularised_zeta_vendored {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hH : HornLimit adm Dn Dc) (hG : GeomLimit adm Dn Dc)
    (hCont : ContIsScattering adm Dc) (hOK : AdmOK adm) {h : ℝ → ℝ} (hadm : adm h) :
    Tendsto (fun n : ℕ => (Dn n).disc h - Real.log n * g0 h) atTop
      (𝓝 (Dc.disc h - g0 h * Real.log (2 * π ^ 2) - Dc.par h + zetaPart h)) := by
  have := reg_limit_vendored hH hG hadm
  rw [show Dc.disc h + Dc.cont h - Dc.par h + ∫ r, h r * ellDensity r = limitPairing Dc h from rfl,
    limitPairing_eq_zeta_vendored hCont hOK hadm] at this
  exact this

/-! ## Part 5 : positivity — what the positivity of each triple gives in the limit

Each triple is positive: `0 ≤ Tr H(D_n²−¼)` for `H ≥ 0` on `s ≥ −¼` (`SpectralTriple.trace_nonneg`; for the positive-definite
`pd g` even without `λ_j ≥ 0`).  The limit pairing is `lim (Tr_n − g₀ log n)`, a limit of positive numbers *minus a diverging
positive term*.  `pileup_lower_bound` is exactly what survives; `pileup_vacuous` says that it is no constraint at all on the
limit as soon as `g₀(h) > 0`, i.e. for every non-zero positive test function (`g0_pos`). -/




/-- Positive-definite test functions are positive tests as soon as they are admissible. -/
lemma posTest_pd_vendored {adm : (ℝ → ℝ) → Prop} {g : ℝ → ℝ} (hg : adm (hOf (pd g))) : PosTest adm (pd g) :=
  ⟨hg, fun s _ => pd_nonneg_vendored g s⟩

/-- Positivity of the `n`-th triple, transported to the discrete-spectrum functional of the trace data. -/
theorem disc_nonneg_vendored {adm : (ℝ → ℝ) → Prop} {D : TraceData} {T : SpectralTriple}
    (hS : D.IsSpectrum adm T) {H : ℝ → ℝ} (hH : PosTest adm H) : 0 ≤ D.disc (hOf H) := by
  rw [hS H hH.1]
  exact T.trace_nonneg_vendored hH.2

/-- **What survives of positivity in the limit.**  If every `X_n` is a positive spectral triple and `HornLimit`, `GeomLimit` hold,
then for a positive test function `H` with limit pairing `P = limitPairing Dc (hOf H)`:
for every `ε > 0`, eventually `−g₀(h) log n < P + ε` (a lower bound for `P` that tends to `−∞` for `g₀ > 0`). -/
theorem pileup_lower_bound_vendored {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    {Tn : ℕ → SpectralTriple} (hS : ∀ n, (Dn n).IsSpectrum adm (Tn n))
    (hH : HornLimit adm Dn Dc) (hG : GeomLimit adm Dn Dc) {H : ℝ → ℝ} (hP : PosTest adm H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -(Real.log n * g0 (hOf H)) < limitPairing Dc (hOf H) + ε := by
  have hlim := reg_limit_vendored hH hG hP.1
  have hev := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (limitPairing Dc (hOf H)) hε))
  filter_upwards [hev] with n hn
  have h0 := disc_nonneg_vendored (hS n) hP
  show -(Real.log n * g0 (hOf H)) < limitPairing Dc (hOf H) + ε
  linarith

/-- **The pile-up swallows the constraint.**  If `g₀(h) > 0` then for *every* real number `c` (whatever the limit pairing is),
eventually `−g₀(h) log n < c`: the inequalities of `pileup_lower_bound` are satisfied by every value of the limit. -/
theorem pileup_vacuous_vendored {h : ℝ → ℝ} (hg : 0 < g0 h) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, -(Real.log n * g0 h) < c := by
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := h1.atTop_mul_const hg
  filter_upwards [tendsto_atTop.1 h2 (-c + 1)] with n hn
  linarith

/-- A non-zero continuous non-negative integrable test function has `g₀ > 0`: no positive test function escapes the pile-up. -/
theorem g0_pos_vendored {h : ℝ → ℝ} (hcont : Continuous h) (hnn : ∀ r, 0 ≤ h r) (hi : Integrable h)
    {r0 : ℝ} (hr0 : 0 < h r0) : 0 < g0 h := by
  unfold g0
  have : 0 < ∫ r, h r := by
    rw [integral_pos_iff_support_of_nonneg (fun r => hnn r) hi]
    exact hcont.isOpen_support.measure_pos volume ⟨r0, hr0.ne'⟩
  positivity




/-- **What `HornPositivity` says about `ζ`** (through `cont_density_split`): for every positive test function,
`g₀(h) log(2π²) + Par_∞(h) ≤ Σ_j h(r_j^∞) + ζ-part(h)`, `ζ-part(h) = (1/π) ∫ h(r) Re ζ'/ζ(1+2ir) dr`:
a one-sided inequality for a form on the line `Re = 1` of `ζ`. -/
theorem hornPositivity_iff_zeta_form_vendored {adm : (ℝ → ℝ) → Prop} {Dc : TraceData}
    (hCont : ContIsScattering adm Dc) (hOK : AdmOK adm) :
    HornPositivity adm Dc ↔ ∀ H, PosTest adm H →
      g0 (hOf H) * Real.log (2 * π ^ 2) + Dc.par (hOf H) ≤ Dc.disc (hOf H) + zetaPart (hOf H) := by
  constructor
  · intro hp H hH
    have := hp H hH
    rw [limitPairing_eq_zeta_vendored hCont hOK hH.1] at this
    linarith
  · intro hq H hH
    have := hq H hH
    rw [limitPairing_eq_zeta_vendored hCont hOK hH.1]
    linarith

/-! ## Part 6 : which form is it?  The limit pairing against Weil's form

Connes' trace formula is Weil's explicit formula; in the repo `weilForm x g = archPart g − ⟨g, 𝓟_x g⟩` on windows
(`Companion.weilForm_eq_arch_sub_lefschetz`) and `ConnesRZ.weilDistribution (g ⋆ g*) = weilForm x g`
(`FillM3M7.weilDistribution_conv_window`).  Its Lefschetz operator is `𝓟_x = Σ_{n ≤ x} (Λ(n)/n) heckeW n`, i.e. the prime comb
`Σ Λ(n) n^{−1/2} A_g(log n)` over **all** `n`, with the archimedean kernel `k(τ) = Re ψ(¼ + iτ/2) − log π` on the **critical
line**.  The limit pairing of the horn is a trace pairing of the same shape, but (a) on the line `Re = 1` (the kernel
`Re ψ(½ + ir)` is Weil's kernel at the complex point `τ = 2r − i/2`, `digamma_line_shift`), and (b) with the prime comb
restricted to **perfect squares** (`prime_sum_squares`): the Lefschetz trace of the *even* Frobenius powers, i.e. of `ζ(2s)`. -/













/-- **The limit pairing is `arch − Lefschetz`**, in the shape of Connes' trace formula: archimedean/discrete part minus a
prime sum, the prime sum running over `Λ(m)/m · g(2 log m)`. -/
theorem limitPairing_eq_arch_sub_lefschetz_vendored {adm : (ℝ → ℝ) → Prop} {Dc : TraceData}
    (hCont : ContIsScattering adm Dc) (hOK : AdmOK adm) (hprime : ZetaPartIsPrimeSum adm)
    {h : ℝ → ℝ} (hadm : adm h) :
    limitPairing Dc h = archOne Dc h - lefschetzOne h := by
  rw [limitPairing_eq_zeta_vendored hCont hOK hadm, hprime h hadm]
  unfold archOne lefschetzOne
  ring

/-- `Λ(n²) / √(n²) = Λ(n) / n`. -/
lemma vonMangoldt_sq_weight_vendored (n : ℕ) :
    (ArithmeticFunction.vonMangoldt (n ^ 2) : ℝ) / Real.sqrt ((n ^ 2 : ℕ) : ℝ)
      = (ArithmeticFunction.vonMangoldt n : ℝ) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    push_cast
    rw [Real.sqrt_sq (Nat.cast_nonneg n)]

/-- **The limit's prime sum is Weil's prime comb restricted to perfect squares**:
`Σ_n Λ(n)/n · G(2 log n) = Σ_{m = n²} Λ(m) m^{−1/2} G(log m)`. -/
theorem prime_sum_squares_vendored (G : ℝ → ℝ) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / n * G (2 * Real.log n)
      = ∑' m : ℕ, (Set.range fun n : ℕ => n ^ 2).indicator
          (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt (m : ℝ) * G (Real.log m)) m := by
  have hinj : Function.Injective (fun n : ℕ => n ^ 2) := fun a b hab =>
    Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) hab
  rw [← hinj.tsum_eq (Set.support_indicator_subset)]
  refine tsum_congr fun n => ?_
  rw [Set.indicator_of_mem (Set.mem_range_self n)]
  rw [vonMangoldt_sq_weight_vendored]
  congr 2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · push_cast
    rw [Real.log_pow]; push_cast; ring

/-- **Weil's kernel at a complex point**: with `τ = 2r − i/2`, `Re ψ(¼ + iτ/2) = Re ψ(½ + ir)`.  The continuous density of
`PSL₂(ℤ)` has Weil's archimedean kernel evaluated on the line `Im τ = −½` (`Re s = 1`), not on the critical line. -/
theorem digamma_line_shift_vendored (r : ℝ) :
    Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)
      = Complex.digamma ((1 / 4 : ℂ) + (((2 * r : ℝ) : ℂ) - Complex.I / 2) / 2 * Complex.I) := by
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring




theorem contDensityGamma_eq_arch_vendored (r : ℝ) :
    contDensityGamma r = (1 / (2 * π)) * archKernelC (((2 * r : ℝ) : ℂ) - Complex.I / 2) := by
  unfold contDensityGamma archKernelC reDigammaHalf
  rw [digamma_line_shift_vendored r]

/-! ## Part 7 : the hub, and the two gaps

`HornBridge` is the second gap: nothing in the repo turns the Re = 1 / squares form into photon-free Weil positivity (`PhotonFreePositivity`).
`PositivityDescends` is the first gap: `HornLimit` plus positive triples does not give `HornPositivity` (`pileup_vacuous`). -/







/-- **`rh_of_hornLimit`, conditional on the two named gaps**: through the sealed hub (`leaf_iff_photonFree`, `leaf_iff_mathlibRH`). -/
theorem rh_of_hornLimit_vendored {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hL : HornLimit adm Dn Dc) (hd : PositivityDescends adm Dn Dc) (hb : HornBridge adm Dc) :
    RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr (hb (hd hL)))

end RH.Horn
