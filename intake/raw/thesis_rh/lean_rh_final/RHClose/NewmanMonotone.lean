/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.DeBruijnNewman
import RHClose.RealRootedClosed
import RHClose.LaguerrePolya
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# RHClose.NewmanMonotone — the backward heat flow preserves real zeros (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search (shown, 2026-09-05).** `Hermite`, `Poulain`, `Laguerre`, `universal factor`,
`Hadamard` (factorisation), `Jensen`, `canonical product`, `Weierstrass` (factorisation) over Mathlib
v4.28, SpherePacking, ClassicalRH, RiemannHypothesis, PrimeNumberTheoremAnd. Found and stood on:
Mathlib `Polynomial.card_roots_le_derivative` (Rolle for real polynomials — not needed in the end,
the finite logarithmic-derivative argument below is used instead), `TendstoLocallyUniformlyOn.deriv`
(locally uniform limits of holomorphic functions pass to derivatives), `Polynomial.deriv`,
`Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C` + `IsAlgClosed.card_roots_eq_natDegree`
(every `P ∈ ℂ[X]` is `c·∏(X − r)` over its roots), `Real.add_one_le_exp`, the Trotter limit
`(1 + x/n)^n → e^x`, Mathlib's Jensen formula (`Analysis/Complex/JensenFormula.lean`, present but not
needed). ABSENT everywhere: Hadamard factorisation, the Laguerre–Pólya classification, Pólya's
universal factors, de Bruijn 1950, Newman 1976 — none is used. Ours: `RHClose/DeBruijnNewman.lean`
(`H`, `integrable_majorant`, `integrable_integrand`, `H_differentiable`, `H_heat_equation`,
`RealRootedTimes`, `NewmanMonotone`), `RHClose/RealRootedClosed.lean` (`H_ne_zero`,
`tendsto_H_locallyUniformly`, `rh_of_zero_mem`), `RHClose/LaguerrePolya.lean` (`RealRootedApprox`,
`rh_of_realRootedApprox`), `RiemannHypothesis/HurwitzZeros.lean` (`im_eq_zero_of_limit`),
`RiemannHypothesis/PolyaKernelSchwartz.lean` (`polya_decay_two_sided`).

## The theorem, and why it costs no Hadamard

Newman 1976 (Rodgers–Tao and Polymath 15 attribute the mechanism to Pólya): if `H_{t₀}` has only real
zeros then so does `H_t` for every `t ≥ t₀`. The flow is the backward heat equation, so

    H_t = e^{−(t−t₀)∂²} H_{t₀} = lim_n (1 − (t−t₀)∂²/n)^n H_{t₀},
    (1 − c∂²/n) = (1 − √(c/n)∂)(1 + √(c/n)∂),

and each first-order factor `f ↦ f + a f'` preserves real zeros (Hermite–Poulain). Classically the
last step is proved for the Laguerre–Pólya class through its Hadamard product. Here the class is
`LaguerrePolya.RealRootedApprox` — locally uniform limits of real-rooted polynomials, the form the
door `rh_of_realRootedApprox` already uses — and on that class the step is elementary: for a
polynomial with real roots `Im(P'(z)/P(z))` has the sign of `−Im z` (a finite sum `Σ 1/(z − r_j)`),
so `P + aP' = P·(1 + aP'/P)` cannot vanish off the axis; the operator `f ↦ f + a f'` is continuous
for locally uniform convergence of holomorphic functions (`TendstoLocallyUniformlyOn.deriv`), so it
acts on the closure. The Trotter approximants of the flow are trigonometric integrals
`∫ (1 + cu²/n)^m e^{t₀u²} Φ(u) cos(zu) du`, each obtained from the previous by one `f ↦ f − (c/n) f''`
(differentiation under the integral, as in `H_heat_equation`), and they converge to `H_{t₀+c}`
locally uniformly by dominated convergence (`(1 + x/n)^n ≤ e^x`). The class is closed under locally
uniform limits (a diagonal argument), so `H_{t₀+c}` is in it. Hurwitz then places its zeros on the axis.

## What this proves and what it does not

* `newmanMonotone_approx : t₀ ≤ t → RealRootedApprox (H t₀) → RealRootedApprox (H t)` — Newman's
  monotonicity on the approximation class, unconditional.
* `rh_of_realRootedApprox_H : t₀ ≤ 0 → RealRootedApprox (H t₀) → RH` — the door in flow coordinates.
* `newmanMonotone_of_approx_of_realRooted` — the classical `NewmanMonotone` (on `RealRootedTimes`)
  follows from ONE named hypothesis: every real-rooted `H t` is in the approximation class. That is
  the Hadamard direction (real-rooted entire function of order 1 ⟹ limit of its partial products),
  absent from every corpus and NOT proved here.
* Nothing here concerns de Bruijn's `t ≥ ½` or the value of `Λ`.
-/

namespace RHClose.NewmanMonotone

open Complex Filter Topology MeasureTheory Polynomial
open RiemannHypothesis.PolyaKernel RHClose.DeBruijnNewman RHClose.LaguerrePolya

noncomputable section

/-! ## §1 Hermite–Poulain for polynomials with real roots -/

/-- The polynomial `∏_{r ∈ s} (X − r)`, packaged so `rw`/`unfold` can see through it cleanly. -/
private def rootsProd (s : Multiset ℂ) : ℂ[X] := (s.map (fun r => (X : ℂ[X]) - C r)).prod

private theorem rootsProd_cons (r : ℂ) (t : Multiset ℂ) :
    rootsProd (r ::ₘ t) = (X - C r) * rootsProd t := by
  unfold rootsProd
  rw [Multiset.map_cons, Multiset.prod_cons]

private theorem rootsProd_zero : rootsProd (0 : Multiset ℂ) = 1 := by
  unfold rootsProd; simp

/-- **The Hermite–Poulain sign step, one root.** Peeling one real root `r` off the front of a
multiset `s` turns a weak sign bound on `s`'s product into a STRICT one on `(r ::ₘ s)`'s product:
the new factor `1/(z − r)` contributes `Im (1/(z-r)) · Im z = −(Im z)²/|z-r|² < 0` strictly, and the
old contribution stays `≤ 0`, so the sum is `< 0`. -/
private theorem logDeriv_rootsProd_cons_lt (z : ℂ) (hz : z.im ≠ 0) (r : ℂ) (hr : r.im = 0)
    (t : Multiset ℂ) (ht0 : (rootsProd t).eval z ≠ 0)
    (htle : ((derivative (rootsProd t)).eval z / (rootsProd t).eval z).im * z.im ≤ 0) :
    (rootsProd (r ::ₘ t)).eval z ≠ 0 ∧
    ((derivative (rootsProd (r ::ₘ t))).eval z / (rootsProd (r ::ₘ t)).eval z).im * z.im < 0 := by
  rw [rootsProd_cons]
  have hzr : z ≠ r := fun heq => hz (heq ▸ hr)
  have ha : z - r ≠ 0 := sub_ne_zero.mpr hzr
  have heval : ((X - C r) * rootsProd t).eval z = (z - r) * (rootsProd t).eval z := by
    rw [eval_mul, eval_sub, eval_X, eval_C]
  have heval_ne : ((X - C r) * rootsProd t).eval z ≠ 0 := by
    rw [heval]; exact mul_ne_zero ha ht0
  refine ⟨heval_ne, ?_⟩
  have hderiv : derivative ((X - C r) * rootsProd t)
      = rootsProd t + (X - C r) * derivative (rootsProd t) := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hratio : (derivative ((X - C r) * rootsProd t)).eval z / ((X - C r) * rootsProd t).eval z
      = 1 / (z - r) + (derivative (rootsProd t)).eval z / (rootsProd t).eval z := by
    rw [hderiv, heval, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    field_simp
  rw [hratio]
  have haim : (z - r).im = z.im := by rw [Complex.sub_im, hr, sub_zero]
  have h1 : (1 / (z - r)).im * z.im < 0 := by
    have hval : (1 / (z - r)).im = -z.im / Complex.normSq (z - r) := by
      rw [one_div, Complex.inv_im, haim]
    rw [hval, div_mul_eq_mul_div]
    have hnormpos : 0 < Complex.normSq (z - r) := Complex.normSq_pos.mpr ha
    apply div_neg_of_neg_of_pos _ hnormpos
    nlinarith [mul_self_pos.mpr hz]
  have hcombine : (1 / (z - r) + (derivative (rootsProd t)).eval z / (rootsProd t).eval z).im
        * z.im
      = (1 / (z - r)).im * z.im
        + ((derivative (rootsProd t)).eval z / (rootsProd t).eval z).im * z.im := by
    rw [Complex.add_im]; ring
  rw [hcombine]
  linarith

/-- **The weak sign bound holds for every multiset of real numbers**, including the empty one
(where the ratio is `0`, giving equality, not a strict bound — the true source of the false
counterexample in `im_logDeriv_mul_im_neg` below: the empty-multiset case is a nonzero constant
polynomial). Induction via `logDeriv_rootsProd_cons_lt`. -/
private theorem logDeriv_rootsProd_im_le (z : ℂ) (hz : z.im ≠ 0) :
    ∀ s : Multiset ℂ, (∀ r ∈ s, r.im = 0) →
      (rootsProd s).eval z ≠ 0 ∧
      ((derivative (rootsProd s)).eval z / (rootsProd s).eval z).im * z.im ≤ 0 := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; rw [rootsProd_zero]; simp
  | cons r t ih =>
    intro hs
    have hr : r.im = 0 := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ x ∈ t, x.im = 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    obtain ⟨ht0, htle⟩ := ih ht
    obtain ⟨hne, hlt⟩ := logDeriv_rootsProd_cons_lt z hz r hr t ht0 htle
    exact ⟨hne, le_of_lt hlt⟩

/-- **The corrected statement**: `im_logDeriv_mul_im_neg` needs `0 < P.natDegree` (equivalently
`P.roots ≠ 0`) — this is what is actually true, and what `im_eq_zero_of_add_deriv` uses below.
Route: `P = C P.leadingCoeff * rootsProd P.roots` (`C_leadingCoeff_mul_prod_multiset_X_sub_C`,
`IsAlgClosed.card_roots_eq_natDegree`), peel one root `r₀` off `P.roots` via
`Multiset.exists_mem_of_ne_zero`/`Multiset.cons_erase` for the strict bound
(`logDeriv_rootsProd_cons_lt`), and cancel the nonzero leading coefficient
(`mul_div_mul_left`). -/
private theorem log_deriv_mul_im_neg_of_pos_deg (P : ℂ[X]) (hP : P ≠ 0) (hdeg : 0 < P.natDegree)
    (hreal : ∀ z : ℂ, P.eval z = 0 → z.im = 0) (z : ℂ) (hz : z.im ≠ 0) :
    ((derivative P).eval z / P.eval z).im * z.im < 0 := by
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne0 : P.roots ≠ 0 := by
    intro hz0
    rw [hz0, Multiset.card_zero] at hcard
    omega
  obtain ⟨r₀, hr₀mem⟩ := Multiset.exists_mem_of_ne_zero hne0
  have hcons : r₀ ::ₘ P.roots.erase r₀ = P.roots := Multiset.cons_erase hr₀mem
  have hrootsreal : ∀ r ∈ P.roots, r.im = 0 := fun r hr => hreal r ((mem_roots hP).mp hr)
  have hr0im : r₀.im = 0 := hrootsreal r₀ hr₀mem
  have htim : ∀ x ∈ P.roots.erase r₀, x.im = 0 :=
    fun x hx => hrootsreal x (Multiset.mem_of_mem_erase hx)
  obtain ⟨ht0, htle⟩ := logDeriv_rootsProd_im_le z hz (P.roots.erase r₀) htim
  obtain ⟨_, hlt⟩ := logDeriv_rootsProd_cons_lt z hz r₀ hr0im (P.roots.erase r₀) ht0 htle
  rw [hcons] at hlt
  have hQeq : C P.leadingCoeff * rootsProd P.roots = P := by
    unfold rootsProd
    exact C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hcnz : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hPeval : P.eval z = P.leadingCoeff * (rootsProd P.roots).eval z := by
    conv_lhs => rw [← hQeq]
    rw [eval_mul, eval_C]
  have hPderiv : derivative P = C P.leadingCoeff * derivative (rootsProd P.roots) := by
    conv_lhs => rw [← hQeq]
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
  have hPderiv_eval :
      (derivative P).eval z = P.leadingCoeff * (derivative (rootsProd P.roots)).eval z := by
    rw [hPderiv, eval_mul, eval_C]
  have hratio_eq : (derivative P).eval z / P.eval z
      = (derivative (rootsProd P.roots)).eval z / (rootsProd P.roots).eval z := by
    rw [hPderiv_eval, hPeval,
      mul_div_mul_left ((derivative (rootsProd P.roots)).eval z) ((rootsProd P.roots).eval z) hcnz]
  rw [hratio_eq]
  exact hlt

/-- **The logarithmic derivative of a nonconstant real-rooted polynomial has a definite sign off the axis**:
`P = c·∏(X − r_j)` with real `r_j` gives `P'/P = Σ_j 1/(z − r_j)`, and `Im (1/(z − r)) = −Im z/|z − r|²`
for real `r`. Hence `Im (P'(z)/P(z)) · Im z < 0` whenever `Im z ≠ 0`. (Statement corrected 2026-09-05: the
skeleton omitted `0 < P.natDegree`; for a nonzero constant the left side is `0`, so the inequality is false —
found by the sorry-filler, who proved the corrected form as `log_deriv_mul_im_neg_of_pos_deg`.) -/
theorem im_logDeriv_mul_im_neg (P : ℂ[X]) (hP : P ≠ 0) (hdeg : 0 < P.natDegree)
    (hreal : ∀ z : ℂ, P.eval z = 0 → z.im = 0) (z : ℂ) (hz : z.im ≠ 0) :
    ((derivative P).eval z / P.eval z).im * z.im < 0 :=
  log_deriv_mul_im_neg_of_pos_deg P hP hdeg hreal z hz

/-- **Hermite–Poulain, one factor**: if `P` has only real zeros so does `P + a·P'` for real `a`. -/
-- SORRY-FILLER NOTE (not part of the docstring): proved directly from the corrected
-- `log_deriv_mul_im_neg_of_pos_deg` (not from the false `im_logDeriv_mul_im_neg` above): the
-- constant-`P` case (`P.natDegree = 0`) is handled by a direct contradiction from the hypothesis
-- (`derivative P = 0` forces `P.eval z = 0`), and only the nonconstant case needs the sign lemma.
theorem im_eq_zero_of_add_deriv (P : ℂ[X]) (a : ℝ) (hreal : ∀ z : ℂ, P.eval z = 0 → z.im = 0) :
    ∀ z : ℂ, (P + C (a : ℂ) * derivative P).eval z = 0 → z.im = 0 := by
  intro z hzeq
  by_contra him
  have hP : P ≠ 0 := by
    intro hP0
    have hI : (Complex.I).im = 0 := hreal Complex.I (by rw [hP0]; simp)
    simp at hI
  have hPz : P.eval z ≠ 0 := fun hPz0 => him (hreal z hPz0)
  rw [eval_add, eval_mul, eval_C] at hzeq
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdegpos
  · have hderiv0 : derivative P = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      simp
    rw [hderiv0, eval_zero, mul_zero, add_zero] at hzeq
    exact hPz hzeq
  · have hlt := log_deriv_mul_im_neg_of_pos_deg P hP hdegpos hreal z him
    have heq1 : (1 : ℂ) + (a : ℂ) * ((derivative P).eval z / P.eval z) = 0 := by
      field_simp [hPz]
      linear_combination hzeq
    have heq2 : a * ((derivative P).eval z / P.eval z).im = 0 := by
      have himeq := congrArg Complex.im heq1
      simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_im, Complex.zero_im] using himeq
    rcases eq_or_ne a 0 with ha0 | hane
    · rw [ha0] at hzeq
      simp at hzeq
      exact hPz hzeq
    · have hratio0 : ((derivative P).eval z / P.eval z).im = 0 :=
        (mul_eq_zero.mp heq2).resolve_left hane
      rw [hratio0] at hlt
      simp at hlt

/-! ## §2 The operator `f ↦ f + a·f'` on the approximation class -/

/-- The first-order operator `f ↦ f + a·f'`. -/
def shiftDeriv (a : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := fun z => f z + (a : ℂ) * deriv f z

/-- `Differentiable ℂ f → Differentiable ℂ (deriv f)`, via `DifferentiableOn.deriv` (the global
`Differentiable.deriv` is absent from this Mathlib snapshot): restrict to `Set.univ`, push the
derivative through `IsOpen`, unrestrict. -/
private theorem differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) :=
  differentiableOn_univ.mp ((hf.differentiableOn).deriv isOpen_univ)

/-- Entire in, entire out. -/
theorem shiftDeriv_differentiable (a : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (shiftDeriv a f) := by
  unfold shiftDeriv
  exact hf.add ((differentiable_const (a : ℂ)).mul (differentiable_deriv_of_differentiable hf))

/-- **The class is closed under `shiftDeriv`**: real-rooted `p_k → f` locally uniformly gives
real-rooted `p_k + a p_k' → f + a f'` locally uniformly (`TendstoLocallyUniformlyOn.deriv`,
`Polynomial.deriv`, `im_eq_zero_of_add_deriv`). -/
theorem realRootedApprox_shiftDeriv (a : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : RealRootedApprox f) : RealRootedApprox (shiftDeriv a f) := by
  obtain ⟨p, hreal, hconv⟩ := h
  refine ⟨fun k => p k + C (a : ℂ) * derivative (p k), ?_, ?_⟩
  · intro k z hz
    exact im_eq_zero_of_add_deriv (p k) a (hreal k) z hz
  · have hconv' : TendstoLocallyUniformlyOn (fun k z => (p k).eval z) f atTop Set.univ :=
      tendstoLocallyUniformlyOn_univ.mpr hconv
    have hDiffOn : ∀ᶠ k in atTop, DifferentiableOn ℂ (fun z => (p k).eval z) Set.univ :=
      Eventually.of_forall fun k => (eval_differentiable (p k)).differentiableOn
    have hderivOn : TendstoLocallyUniformlyOn
        (deriv ∘ fun k z => (p k).eval z) (deriv f) atTop Set.univ :=
      hconv'.deriv hDiffOn isOpen_univ
    have hderiv_eq : (deriv ∘ fun k z => (p k).eval z)
        = fun k z => (derivative (p k)).eval z := by
      funext k z
      exact (p k).deriv
    rw [hderiv_eq] at hderivOn
    have hderiv_glob :
        TendstoLocallyUniformly (fun k z => (derivative (p k)).eval z) (deriv f) atTop :=
      tendstoLocallyUniformlyOn_univ.mp hderivOn
    have hconst : UniformContinuous (fun w : ℂ => (a : ℂ) * w) :=
      uniformContinuous_mul_left' (a : ℂ)
    have hscaled : TendstoLocallyUniformly
        (fun k z => (a : ℂ) * (derivative (p k)).eval z) (fun z => (a : ℂ) * deriv f z) atTop :=
      hconst.comp_tendstoLocallyUniformly hderiv_glob
    have hsum : TendstoLocallyUniformly
        (fun k z => (p k).eval z + (a : ℂ) * (derivative (p k)).eval z)
        (fun z => f z + (a : ℂ) * deriv f z) atTop :=
      hconv.add hscaled
    have hfun_eq : (fun k z => (p k + C (a : ℂ) * derivative (p k)).eval z)
        = fun k z => (p k).eval z + (a : ℂ) * (derivative (p k)).eval z := by
      funext k z
      simp [eval_add, eval_mul, eval_C]
    rw [hfun_eq]
    show TendstoLocallyUniformly
      (fun k z => (p k).eval z + (a : ℂ) * (derivative (p k)).eval z) (shiftDeriv a f) atTop
    unfold shiftDeriv
    exact hsum

/-- The two first-order factors compose to the second-order operator: `(1 − b∂)(1 + b∂) f = f − b² f''`. -/
theorem shiftDeriv_neg_shiftDeriv (b : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    shiftDeriv (-b) (shiftDeriv b f) = fun z => f z - ((b : ℂ) ^ 2) * deriv (deriv f) z := by
  funext z
  have hdf : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  have hderiv_shift : deriv (shiftDeriv b f) z = deriv f z + (b : ℂ) * deriv (deriv f) z := by
    have h1 : DifferentiableAt ℂ f z := hf z
    have h2 : DifferentiableAt ℂ (fun w => (b : ℂ) * deriv f w) z :=
      (differentiableAt_const (b : ℂ)).mul (hdf z)
    show deriv (fun w => f w + (b : ℂ) * deriv f w) z = _
    rw [deriv_fun_add h1 h2, deriv_const_mul_field]
  show shiftDeriv b f z + ((-b : ℝ) : ℂ) * deriv (shiftDeriv b f) z
      = f z - ((b : ℂ) ^ 2) * deriv (deriv f) z
  rw [hderiv_shift]
  unfold shiftDeriv
  push_cast
  ring

/-- **The class is closed under `f ↦ f − c·f''` for `c ≥ 0`** (`b := √c`). -/
theorem realRootedApprox_sub_deriv2 {c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : RealRootedApprox f) :
    RealRootedApprox (fun z => f z - (c : ℂ) * deriv (deriv f) z) := by
  set b : ℝ := Real.sqrt c with hbdef
  have hb2 : b ^ 2 = c := Real.sq_sqrt hc
  have h1 : RealRootedApprox (shiftDeriv b f) := realRootedApprox_shiftDeriv b hf h
  have hfb : Differentiable ℂ (shiftDeriv b f) := shiftDeriv_differentiable b hf
  have h2 : RealRootedApprox (shiftDeriv (-b) (shiftDeriv b f)) :=
    realRootedApprox_shiftDeriv (-b) hfb h1
  rw [shiftDeriv_neg_shiftDeriv b hf] at h2
  have heq : (fun z => f z - (c : ℂ) * deriv (deriv f) z)
      = fun z => f z - ((b : ℂ) ^ 2) * deriv (deriv f) z := by
    funext z
    rw [← hb2]
    push_cast
    ring
  rw [heq]
  exact h2

/-! ## §3 The Trotter approximants of the flow -/

/-- **The Trotter approximant** `(1 − (c/n)∂²)^m H_{t₀}` as a trigonometric integral:
`Hstep t₀ c n m z = ∫_{u>0} (1 + c u²/n)^m e^{t₀ u²} Φ(u) cos(z u) du`. -/
def Hstep (t₀ c : ℝ) (n m : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ),
    ((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) * Complex.cos (z * u)

/-- At `m = 0` it is the flow itself. -/
theorem Hstep_zero (t₀ c : ℝ) (n : ℕ) : Hstep t₀ c n 0 = H t₀ := by
  funext z
  unfold Hstep H
  congr 1
  funext u
  simp

/-- **`cos` is at most exponential in the imaginary part**, re-derived (the copy in
`DeBruijnNewman.lean` is `private`, file-scoped). Same route: `cos w = cosh(wI)`, `2 cosh x = e^x +
e^{-x}`, `(wI).re = -Im w`. -/
private theorem norm_cos_le_local (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.cos w = Complex.cosh (w * Complex.I) := (Complex.cosh_mul_I w).symm
  have h2 := Complex.two_cosh (w * Complex.I)
  have heq : Complex.cosh (w * Complex.I)
      = (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [h1, heq]
  have htri : ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by
    rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- **`sin` is at most exponential in the imaginary part**, re-derived (the copy in
`DeBruijnNewman.lean` is `private`). Same route as `norm_cos_le_local` via `Complex.sinh_mul_I`. -/
private theorem norm_sin_le_local (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.sin w * Complex.I = Complex.sinh (w * Complex.I) :=
    (Complex.sinh_mul_I w).symm
  have hnorm1 : ‖Complex.sin w‖ = ‖Complex.sinh (w * Complex.I)‖ := by
    rw [← h1, norm_mul, Complex.norm_I, mul_one]
  rw [hnorm1]
  have h2 := Complex.two_sinh (w * Complex.I)
  have heq : Complex.sinh (w * Complex.I)
      = (Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [heq]
  have htri : ‖(Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by
    rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- `|1+x| ≤ e^{|x|}` for every real `x` (splits on the sign of `1+x`). -/
private theorem abs_one_add_le_exp_abs (x : ℝ) : |1 + x| ≤ Real.exp |x| := by
  by_cases h : 0 ≤ 1 + x
  · calc |1 + x| = 1 + x := abs_of_nonneg h
      _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      _ ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  · push_neg at h
    have hxneg : x < 0 := by linarith
    calc |1 + x| = -(1 + x) := abs_of_neg h
      _ ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      _ = Real.exp |x| := by rw [abs_of_neg hxneg]

/-- **The Trotter weight is dominated by a Gaussian**: `|1 + c u²/n|^m ≤ e^{m|c|u²/n}` for every
real `u` (no positivity of `u` needed). -/
private theorem Hstep_weight_abs_le (c : ℝ) (n m : ℕ) (u : ℝ) :
    |1 + c * u ^ 2 / n| ^ m ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) := by
  have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have habs_eq : |c * u ^ 2 / n| = |c| * u ^ 2 / n := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), hnabs]
  have hbase : |1 + c * u ^ 2 / n| ≤ Real.exp (|c| * u ^ 2 / n) := by
    have hb := abs_one_add_le_exp_abs (c * u ^ 2 / n)
    rwa [habs_eq] at hb
  calc |1 + c * u ^ 2 / n| ^ m ≤ (Real.exp (|c| * u ^ 2 / n)) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) hbase m
    _ = Real.exp ((m : ℝ) * (|c| * u ^ 2 / n)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((m : ℝ) * |c| * u ^ 2 / n) := by ring_nf

/-- **The `u`-weighted majorant, re-derived** (the copy in `DeBruijnNewman.lean` is `private`):
`u · e^{t u²}|Φ(u)|e^{a u}` is integrable on `Ioi 0`. Same route: one extra unit of decay margin
absorbs `u ≤ e^u`. -/
private theorem poly_le_exp_two_mul_local (t L : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, t * u ^ 2 + L * u ≤ Real.pi * Real.exp (2 * u) := by
  have h2 : (fun x : ℝ => x ^ 2) =o[Filter.atTop] fun x => Real.exp (2 * x) :=
    isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ) < 2)
  have hεpos : (0:ℝ) < Real.pi / (2 * (|t| + 2)) := by positivity
  have hev := Asymptotics.isLittleO_iff.mp h2 hεpos
  filter_upwards [hev, Filter.eventually_ge_atTop (max 3 |L|)] with u hu huL
  have hu3 : (3:ℝ) ≤ u := le_trans (le_max_left _ _) huL
  have huL' : |L| ≤ u := le_trans (le_max_right _ _) huL
  have hu2' : u ^ 2 ≤ (Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u) := by
    have habs : ‖(u:ℝ) ^ 2‖ ≤ (Real.pi / (2 * (|t| + 2))) * ‖Real.exp (2 * u)‖ := hu
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (Real.exp_pos (2 * u))] at habs
  have hpos : (0:ℝ) < 2 * (|t| + 2) := by positivity
  have key : (2 * (|t| + 2)) * u ^ 2 ≤ Real.pi * Real.exp (2 * u) := by
    have hmul := mul_le_mul_of_nonneg_left hu2' hpos.le
    have hRHS : (2 * (|t| + 2)) * ((Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u))
        = Real.pi * Real.exp (2 * u) := by
      field_simp
    rwa [hRHS] at hmul
  have hLu : L * u ≤ u ^ 2 := by nlinarith [le_abs_self L, huL', sq_nonneg u]
  have htu : t * u ^ 2 ≤ |t| * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg u)
  nlinarith [key, hLu, htu, sq_nonneg u, abs_nonneg t]

private theorem integrable_majorant_deriv_local (t a : ℝ) :
    IntegrableOn (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous
      (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))) := by
    have := polya_smooth.continuous
    fun_prop
  have hbig : (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_exp_two_mul_local t (13 / 2 + a), Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have hcomb : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (a * u)
        ≤ Real.exp (-2 * u - t * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hu]
    have hstep0 : Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) ≤ C * Real.exp (-2 * u) := by
      calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
          ≤ Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))))
              * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))
                  * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (t * u ^ 2) * (C * Real.exp (-2 * u - t * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-2 * u) := by
            rw [mul_left_comm, ← Real.exp_add,
              show t * u ^ 2 + (-2 * u - t * u ^ 2) = -2 * u by ring]
    have hub : u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
        ≤ u * (C * Real.exp (-2 * u)) := mul_le_mul_of_nonneg_left hstep0 hu0
    have hu_exp : u ≤ Real.exp u := by nlinarith [Real.add_one_le_exp u]
    have hfin : u * (C * Real.exp (-2 * u)) ≤ C * Real.exp (-u) := by
      have hstep1 : u * Real.exp (-2 * u) ≤ Real.exp u * Real.exp (-2 * u) :=
        mul_le_mul_of_nonneg_right hu_exp (Real.exp_pos _).le
      have heq : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq] at hstep1
      calc u * (C * Real.exp (-2 * u)) = C * (u * Real.exp (-2 * u)) := by ring
        _ ≤ C * Real.exp (-u) := mul_le_mul_of_nonneg_left hstep1 hCnn
    have hbound : u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]
      exact hub.trans hfin
    have hnn : (0:ℝ) ≤ u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

private theorem integrable_majorant_deriv2_local (t a : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous
      (fun u : ℝ => u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))) := by
    have := polya_smooth.continuous
    fun_prop
  have hbig : (fun u : ℝ => u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_exp_two_mul_local t (15 / 2 + a), Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have hcomb : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (a * u)
        ≤ Real.exp (-3 * u - t * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hu]
    have hstep0 : Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) ≤ C * Real.exp (-3 * u) := by
      calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
          ≤ Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))))
              * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))
                  * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (t * u ^ 2) * (C * Real.exp (-3 * u - t * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-3 * u) := by
            rw [mul_left_comm, ← Real.exp_add,
              show t * u ^ 2 + (-3 * u - t * u ^ 2) = -3 * u by ring]
    have hub : u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
        ≤ u ^ 2 * (C * Real.exp (-3 * u)) := mul_le_mul_of_nonneg_left hstep0 (sq_nonneg u)
    have hu_sq_exp : u ^ 2 ≤ Real.exp (2 * u) := by
      have h1 : (1 + u) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 : (1 + u) ^ 2 ≤ (Real.exp u) ^ 2 := by nlinarith [h1, hu0]
      have h3 : (Real.exp u) ^ 2 = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [h2, h3]
    have hfin : u ^ 2 * (C * Real.exp (-3 * u)) ≤ C * Real.exp (-u) := by
      have hstep1 : u ^ 2 * Real.exp (-3 * u) ≤ Real.exp (2 * u) * Real.exp (-3 * u) :=
        mul_le_mul_of_nonneg_right hu_sq_exp (Real.exp_pos _).le
      have heq : Real.exp (2 * u) * Real.exp (-3 * u) = Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq] at hstep1
      calc u ^ 2 * (C * Real.exp (-3 * u)) = C * (u ^ 2 * Real.exp (-3 * u)) := by ring
        _ ≤ C * Real.exp (-u) := mul_le_mul_of_nonneg_left hstep1 hCnn
    have hbound : u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
        ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]
      exact hub.trans hfin
    have hnn : (0:ℝ) ≤ u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

/-- **The shifted majorant, re-derived** (the copy in `RealRootedClosed.lean` is `private`):
`e^{t u²}|Φ(u)|e^{a u}` is integrable on `Ioi 0` for every `t, a`, via AM-GM (`a u ≤ u² + a²/4`)
reducing to the public `integrable_majorant (t+1)`. -/
private theorem integrable_shift_majorant_local (t a : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
      (Set.Ioi (0 : ℝ)) := by
  have hg : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (a ^ 2 / 4) * (Real.exp ((t + 1) * u ^ 2) * |Phi u|))
      (Set.Ioi (0 : ℝ)) := (integrable_majorant (t + 1)).const_mul (Real.exp (a ^ 2 / 4))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := polya_smooth.continuous
    fun_prop
  apply hg.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hkey : a * u ≤ u ^ 2 + a ^ 2 / 4 := by nlinarith [sq_nonneg (u - a / 2)]
  have hstep : Real.exp (a * u) ≤ Real.exp (a ^ 2 / 4) * Real.exp (u ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_comb : Real.exp (t * u ^ 2) * Real.exp (u ^ 2) = Real.exp ((t + 1) * u ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hnn : (0:ℝ) ≤ Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
      ≤ Real.exp (t * u ^ 2) * |Phi u| * (Real.exp (a ^ 2 / 4) * Real.exp (u ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = Real.exp (a ^ 2 / 4) * (Real.exp (t * u ^ 2) * Real.exp (u ^ 2) * |Phi u|) := by ring
    _ = Real.exp (a ^ 2 / 4) * (Real.exp ((t + 1) * u ^ 2) * |Phi u|) := by rw [hexp_comb]

/-- The approximant's integrand is integrable: `(1 + |c|u²/n)^m ≤ e^{m|c|u²/n}` folds the polynomial
into the Gaussian, and the doubly exponential decay of `Φ` (`polya_decay_two_sided`) beats every
Gaussian and every `e^{|Im z| u}`. -/
theorem Hstep_integrable (t₀ c : ℝ) (n m : ℕ) (z : ℂ) :
    IntegrableOn (fun u : ℝ =>
      (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := by
  have hmaj := integrable_shift_majorant_local (t₀ + (m : ℝ) * |c| / n) |z.im|
  have hcont : Continuous (fun u : ℝ =>
      (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) := by
    have := polya_smooth.continuous
    fun_prop
  apply hmaj.mono' hcont.aestronglyMeasurable.restrict
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖(((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)‖
      = |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rwa [him, abs_mul, abs_of_pos hu0] at hb
  have h3 : |1 + c * u ^ 2 / n| ^ m ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) :=
    Hstep_weight_abs_le c n m u
  rw [h1]
  have hfin : |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| * ‖Complex.cos (z * (u : ℂ))‖
      ≤ Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u) := by
    have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2)
        = Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| * ‖Complex.cos (z * (u : ℂ))‖
        ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2) * |Phi u|
            * Real.exp (|z.im| * u) := by
          gcongr
      _ = Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u) := by
          rw [hcomb]
  exact hfin

/-- **The `z`-derivative of `Hstep t₀ c n m` as an integral**, mirroring `DeBruijnNewman.lean`'s
`H_hasDerivAt` with the extra polynomial weight `(1 + c u²/n)^m` folded into the majorant via
`Hstep_weight_abs_le` (`T := t₀ + m|c|/n` plays the role of `t` there). -/
private theorem Hstep_hasDerivAt_local (t₀ c : ℝ) (n m : ℕ) (z₀ : ℂ) :
    Integrable
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) ∧
    HasDerivAt (Hstep t₀ c n m)
      (∫ u in Set.Ioi (0 : ℝ),
        (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) z₀ := by
  set T : ℝ := t₀ + (m : ℝ) * |c| / n with hTdef
  set A : ℝ := |z₀.im| + 1 with hAdef
  have hmaj := integrable_majorant_deriv_local T A
  have hFmeas : ∀ᶠ z : ℂ in nhds z₀,
      AEStronglyMeasurable
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with z
    have hcont : Continuous
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u)) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z₀ * u))
      (Set.Ioi (0 : ℝ)) := Hstep_integrable t₀ c n m z₀
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        ‖(((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)‖
          ≤ u * (Real.exp (T * u ^ 2) * |Phi u| * Real.exp (A * u)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu z hz
    have hu0 : 0 < u := hu
    have hballdist : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have hzim : |z.im| ≤ A := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        have hle := Complex.abs_im_le_norm (z - z₀)
        simpa [Complex.sub_im] using hle
      have h2 : |z.im - z₀.im| < 1 := lt_of_le_of_lt h1 hballdist
      calc |z.im| = |z₀.im + (z.im - z₀.im)| := by ring_nf
        _ ≤ |z₀.im| + |z.im - z₀.im| := abs_add_le _ _
        _ ≤ |z₀.im| + 1 := by linarith
        _ = A := hAdef.symm
    have hsin : ‖Complex.sin (z * (u : ℂ))‖ ≤ Real.exp (A * u) := by
      have hb := norm_sin_le_local (z * (u : ℂ))
      have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos hu0] at hb
      exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzim hu0.le))
    rw [norm_mul, norm_mul, norm_neg]
    have h1 : ‖(((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)‖
        = |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have h2 : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    rw [h1, h2]
    have hweight : |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) ≤ Real.exp (T * u ^ 2) := by
      have hw := Hstep_weight_abs_le c n m u
      have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2)
          = Real.exp (T * u ^ 2) := by
        rw [hTdef, ← Real.exp_add]; ring_nf
      calc |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2)
          ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2) :=
            mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
        _ = Real.exp (T * u ^ 2) := hcomb
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * |Phi u| * ‖Complex.sin (z * (u : ℂ))‖ * u
        ≤ Real.exp (T * u ^ 2) * |Phi u| * Real.exp (A * u) * u := by
          gcongr
      _ = u * (Real.exp (T * u ^ 2) * |Phi u| * Real.exp (A * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt
          (fun w : ℂ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos (w * u))
          ((((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)) z := by
    filter_upwards with u z _
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.cos ∘ (fun w : ℂ => w * (u : ℂ)))
        (-Complex.sin (z * (u : ℂ)) * (u : ℂ)) z :=
      (Complex.hasDerivAt_cos (z * (u : ℂ))).comp z h1
    have h3 := h2.const_mul ((((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u)) : ℂ)
    convert h3 using 1
    · funext y
      simp only [Function.comp_apply]
      push_cast
      ring
    · push_cast
      ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hFmeas hFint hF'meas hbound hmaj hdiff

/-- Each approximant is entire (differentiation under the integral, as `H_differentiable`). -/
theorem Hstep_differentiable (t₀ c : ℝ) (n m : ℕ) : Differentiable ℂ (Hstep t₀ c n m) := by
  exact fun z₀ => (Hstep_hasDerivAt_local t₀ c n m z₀).2.differentiableAt

/-- The second derivative brings down `−u²` (differentiation under the integral twice, as in
`H_heat_equation`). -/
theorem deriv_deriv_Hstep (t₀ c : ℝ) (n m : ℕ) (z : ℂ) :
    deriv (deriv (Hstep t₀ c n m)) z =
      - ∫ u in Set.Ioi (0 : ℝ),
        ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u) := by
  set T : ℝ := t₀ + (m : ℝ) * |c| / n with hTdef
  have hderivHt : deriv (Hstep t₀ c n m) = fun w : ℂ =>
      ∫ u in Set.Ioi (0 : ℝ),
        (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * (-Complex.sin (w * u)) * (u : ℂ) :=
    funext fun w => (Hstep_hasDerivAt_local t₀ c n m w).2.deriv
  rw [hderivHt]
  have hmaj := integrable_majorant_deriv2_local T (|z.im| + 1)
  have hFmeas : ∀ᶠ w : ℂ in nhds z,
      AEStronglyMeasurable
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * (-Complex.sin (w * u)) * (u : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with w
    have hcont : Continuous
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * (-Complex.sin (w * u)) * (u : ℂ)) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * (-Complex.sin (z * u)) * (u : ℂ))
      (Set.Ioi (0 : ℝ)) := (Hstep_hasDerivAt_local t₀ c n m z).1
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => -(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u)))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ => -(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u))) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball z 1,
        ‖-(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos (w * u))‖
          ≤ u ^ 2 * (Real.exp (T * u ^ 2) * |Phi u| * Real.exp ((|z.im| + 1) * u)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu w hw
    have hu0 : 0 < u := hu
    have hballdist : ‖w - z‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
    have hwim : |w.im| ≤ |z.im| + 1 := by
      have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
        have hle := Complex.abs_im_le_norm (w - z)
        simpa [Complex.sub_im] using hle
      have h2 : |w.im - z.im| < 1 := lt_of_le_of_lt h1 hballdist
      calc |w.im| = |z.im + (w.im - z.im)| := by ring_nf
        _ ≤ |z.im| + |w.im - z.im| := abs_add_le _ _
        _ ≤ |z.im| + 1 := by linarith
    have hcos_le : ‖Complex.cos (w * (u : ℂ))‖ ≤ Real.exp ((|z.im| + 1) * u) := by
      have hb := norm_cos_le_local (w * (u : ℂ))
      have him : (w * (u : ℂ)).im = w.im * u := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos hu0] at hb
      exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwim hu0.le))
    rw [norm_neg, norm_mul]
    have h1 : ‖((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)‖
        = |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * (u ^ 2 * |Phi u|) := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        show u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u
            = (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * (u ^ 2 * Phi u) by ring,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (sq_nonneg u),
        abs_pow]
    rw [h1]
    have hweight : |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) ≤ Real.exp (T * u ^ 2) := by
      have hw' := Hstep_weight_abs_le c n m u
      have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2)
          = Real.exp (T * u ^ 2) := by
        rw [hTdef, ← Real.exp_add]; ring_nf
      calc |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2)
          ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2) :=
            mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le
        _ = Real.exp (T * u ^ 2) := hcomb
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * (u ^ 2 * |Phi u|)
        * ‖Complex.cos (w * (u : ℂ))‖
        ≤ Real.exp (T * u ^ 2) * (u ^ 2 * |Phi u|) * Real.exp ((|z.im| + 1) * u) := by
          gcongr
      _ = u ^ 2 * (Real.exp (T * u ^ 2) * |Phi u| * Real.exp ((|z.im| + 1) * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball z 1,
        HasDerivAt
          (fun w' : ℂ => (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * (-Complex.sin (w' * u)) * (u : ℂ))
          (-(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
            * Complex.cos (w * u))) w := by
    filter_upwards with u w _
    have h1 : HasDerivAt (fun w' : ℂ => w' * (u : ℂ)) (u : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.sin ∘ (fun w' : ℂ => w' * (u : ℂ)))
        (Complex.cos (w * (u : ℂ)) * (u : ℂ)) w :=
      (Complex.hasDerivAt_sin (w * (u : ℂ))).comp w h1
    have h3 := h2.neg
    have h4 := h3.const_mul ((((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u)) : ℂ)
    have h5 := h4.mul_const (u : ℂ)
    convert h5 using 1
    · funext y
      simp only [Function.comp_apply, Pi.neg_apply]
      push_cast
      ring
    · push_cast
      ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z one_pos) hFmeas hFint hF'meas hbound hmaj hdiff
  rw [hderiv.deriv, MeasureTheory.integral_neg]

/-- **The second-derivative integrand is itself integrable** (needed to split `Hstep_succ`'s
integral, not just to know the value of `deriv (deriv (Hstep ...))`): same domination as
`Hstep_integrable`, with the extra `u²` weight absorbed by `integrable_majorant_deriv2_local`. -/
private theorem Hstep_deriv2_integrand_integrable (t₀ c : ℝ) (n m : ℕ) (z : ℂ) :
    IntegrableOn (fun u : ℝ =>
      ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := by
  have hmaj := integrable_majorant_deriv2_local (t₀ + (m : ℝ) * |c| / n) |z.im|
  have hcont : Continuous (fun u : ℝ =>
      ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u)) := by
    have := polya_smooth.continuous
    fun_prop
  apply hmaj.mono' hcont.aestronglyMeasurable.restrict
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)‖
      = |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * (u ^ 2 * |Phi u|) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      show u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u
          = (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * (u ^ 2 * Phi u) by ring,
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (sq_nonneg u), abs_pow]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rwa [him, abs_mul, abs_of_pos hu0] at hb
  have hweight : |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2)
      ≤ Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) := by
    have hw' := Hstep_weight_abs_le c n m u
    have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2)
        = Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2)
        ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (t₀ * u ^ 2) :=
          mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le
      _ = Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) := hcomb
  rw [h1]
  calc |1 + c * u ^ 2 / n| ^ m * Real.exp (t₀ * u ^ 2) * (u ^ 2 * |Phi u|)
      * ‖Complex.cos (z * (u : ℂ))‖
      ≤ Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) * (u ^ 2 * |Phi u|) * Real.exp (|z.im| * u) := by
        gcongr
    _ = u ^ 2 * (Real.exp ((t₀ + (m : ℝ) * |c| / n) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u)) := by
        ring

/-- **The Trotter step**: `Hstep (m+1) = Hstep m − (c/n)·(Hstep m)''` — because
`(1 + cu²/n)^{m+1} = (1 + cu²/n)^m + (c/n)·u²·(1 + cu²/n)^m` and the integral is linear. -/
theorem Hstep_succ (t₀ c : ℝ) (n m : ℕ) (hn : 0 < n) :
    Hstep t₀ c n (m + 1) =
      fun z => Hstep t₀ c n m z - ((c / n : ℝ) : ℂ) * deriv (deriv (Hstep t₀ c n m)) z := by
  funext z
  have hInt1 : IntegrableOn (fun u : ℝ =>
      (((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := Hstep_integrable t₀ c n m z
  have hInt2 : IntegrableOn (fun u : ℝ =>
      ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := Hstep_deriv2_integrand_integrable t₀ c n m z
  have hcongr : Set.EqOn
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ (m + 1) * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u))
      (fun u : ℝ =>
        ((((1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
          + ((c / n : ℝ) : ℂ)
            * (((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
              * Complex.cos (z * u)))
      (Set.Ioi (0 : ℝ)) := by
    intro u _
    have hpow : (1 + c * u ^ 2 / n) ^ (m + 1) * Real.exp (t₀ * u ^ 2) * Phi u
        = (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u
          + (c / n) * (u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u) := by
      rw [pow_succ]; ring
    show (((1 + c * u ^ 2 / n) ^ (m + 1) * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u) = _
    rw [hpow]
    push_cast
    ring
  have hHstep_eq : Hstep t₀ c n (m + 1) z
      = Hstep t₀ c n m z
        + ((c / n : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
            ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * Real.exp (t₀ * u ^ 2) * Phi u : ℝ) : ℂ)
              * Complex.cos (z * u) := by
    unfold Hstep
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_add hInt1 (hInt2.const_mul _), MeasureTheory.integral_const_mul]
  rw [hHstep_eq, deriv_deriv_Hstep]
  ring

/-- **Every approximant stays in the class** (induction on `m` through `Hstep_succ` and
`realRootedApprox_sub_deriv2`). -/
theorem realRootedApprox_Hstep (t₀ c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 0 < n)
    (h : RealRootedApprox (H t₀)) : ∀ m, RealRootedApprox (Hstep t₀ c n m) := by
  intro m
  induction m with
  | zero => rw [Hstep_zero]; exact h
  | succ m ih =>
    have hcn : 0 ≤ c / n := div_nonneg hc (Nat.cast_nonneg n)
    have hfdiff : Differentiable ℂ (Hstep t₀ c n m) := Hstep_differentiable t₀ c n m
    have hstep := realRootedApprox_sub_deriv2 (c := c / n) hcn hfdiff ih
    rwa [← Hstep_succ t₀ c n m hn] at hstep

/-- **`(1 + t/n)^n ≤ e^t` for `t ≥ 0`, every `n`** (including `n = 0`, trivially `1 ≤ e^t`):
`Real.add_one_le_exp (t/n)` raised to the `n`-th power, `exp(t/n)^n = exp(t)` via
`Real.exp_nat_mul`. -/
private theorem one_add_div_pow_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (1 + t / n) ^ n ≤ Real.exp t := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    simp
    exact ht
  · have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
    have h1 : (0 : ℝ) ≤ 1 + t / n := by
      have := div_nonneg ht (Nat.cast_nonneg n)
      linarith
    have h2 : 1 + t / n ≤ Real.exp (t / n) := by linarith [Real.add_one_le_exp (t / n)]
    calc (1 + t / n) ^ n ≤ (Real.exp (t / n)) ^ n := pow_le_pow_left₀ h1 h2 n
      _ = Real.exp t := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp

/-- **The Trotter term is trapped between `0` and the target Gaussian**: `(1+cu²/n)^n·e^{t₀u²}`
lies in `[0, e^{(t₀+c)u²}]`, so its distance to `e^{(t₀+c)u²}` is at most `e^{(t₀+c)u²}` itself. -/
private theorem Hstep_diag_diff_integral_dominated (t₀ c : ℝ) (hc : 0 ≤ c) (n : ℕ) (u : ℝ) :
    |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
      ≤ Real.exp ((t₀ + c) * u ^ 2) := by
  have hAle : (1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) ≤ Real.exp ((t₀ + c) * u ^ 2) := by
    have h1 : (1 + c * u ^ 2 / n) ^ n ≤ Real.exp (c * u ^ 2) :=
      one_add_div_pow_le_exp (by positivity) n
    have h2 : Real.exp (c * u ^ 2) * Real.exp (t₀ * u ^ 2) = Real.exp ((t₀ + c) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc (1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2)
        ≤ Real.exp (c * u ^ 2) * Real.exp (t₀ * u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((t₀ + c) * u ^ 2) := h2
  have hA0 : 0 ≤ (1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The diagonal difference integrand is integrable, dominated by `e^{(t₀+c)u²}|Φ(u)|e^{Ru}`
(`integrable_shift_majorant_local`). -/
private theorem Hstep_diag_diff_integrable (t₀ c : ℝ) (hc : 0 ≤ c) (n : ℕ) (R : ℝ) :
    IntegrableOn (fun u : ℝ =>
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
        * |Phi u| * Real.exp (R * u)) (Set.Ioi (0 : ℝ)) := by
  have hg := integrable_shift_majorant_local (t₀ + c) R
  have hmeas : AEStronglyMeasurable (fun u : ℝ =>
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
        * |Phi u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := polya_smooth.continuous
    fun_prop
  apply hg.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
  have hb := Hstep_diag_diff_integral_dominated t₀ c hc n u
  have hnn : (0 : ℝ) ≤ |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
      * |Phi u| * Real.exp (R * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  gcongr

/-- **The diagonal difference integral tends to `0`.** Dominated convergence: pointwise
`(1+cu²/n)^n·e^{t₀u²} → e^{(t₀+c)u²}` (`Real.tendsto_one_add_div_pow_exp`), dominated by
`e^{(t₀+c)u²}|Φ(u)|e^{Ru}`. -/
private theorem tendsto_Hstep_diag_diff_integral_zero (t₀ c : ℝ) (hc : 0 ≤ c) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ),
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
        * |Phi u| * Real.exp (R * u)) atTop (𝓝 0) := by
  have hbound_int : IntegrableOn (fun u : ℝ => Real.exp ((t₀ + c) * u ^ 2) * |Phi u| * Real.exp (R * u))
      (Set.Ioi (0 : ℝ)) := integrable_shift_majorant_local (t₀ + c) R
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (fun u : ℝ =>
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
        * |Phi u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with n
    have := polya_smooth.continuous
    fun_prop
  have hle : ∀ᶠ n : ℕ in atTop, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖|(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
          * |Phi u| * Real.exp (R * u)‖
        ≤ Real.exp ((t₀ + c) * u ^ 2) * |Phi u| * Real.exp (R * u) := by
    filter_upwards with n
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
    have hb := Hstep_diag_diff_integral_dominated t₀ c hc n u
    have hnn : (0 : ℝ) ≤
        |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
          * |Phi u| * Real.exp (R * u) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    gcongr
  have hlim : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ => |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2)
          - Real.exp ((t₀ + c) * u ^ 2)| * |Phi u| * Real.exp (R * u)) atTop (𝓝 0) := by
    filter_upwards with u
    have h1 : Tendsto (fun n : ℕ => (1 + c * u ^ 2 / n) ^ n) atTop (𝓝 (Real.exp (c * u ^ 2))) :=
      Real.tendsto_one_add_div_pow_exp (c * u ^ 2)
    have h2 : Tendsto (fun n : ℕ => (1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2)) atTop
        (𝓝 (Real.exp (c * u ^ 2) * Real.exp (t₀ * u ^ 2))) := h1.mul_const _
    have h3 : Real.exp (c * u ^ 2) * Real.exp (t₀ * u ^ 2) = Real.exp ((t₀ + c) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3] at h2
    have h4 : Tendsto (fun n : ℕ =>
        (1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2))
        atTop (𝓝 0) := by
      have := h2.sub (tendsto_const_nhds (x := Real.exp ((t₀ + c) * u ^ 2)))
      simpa using this
    have h5 : Tendsto (fun n : ℕ =>
        |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|)
        atTop (𝓝 0) := by
      have := h4.abs
      simpa using this
    have := h5.mul_const (|Phi u| * Real.exp (R * u))
    simpa [mul_assoc] using this
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => Real.exp ((t₀ + c) * u ^ 2) * |Phi u| * Real.exp (R * u)) hmeas hle hbound_int hlim
  rwa [MeasureTheory.integral_zero] at hDCT

/-- **`Hstep_{n,n} - H_{t₀+c}` as a single integral**, factoring the target's Gaussian
`e^{(t₀+c)u²} = e^{cu²}e^{t₀u²}` against the Trotter term. -/
private theorem Hstep_diag_sub_integral (t₀ c : ℝ) (n : ℕ) (z : ℂ) :
    Hstep t₀ c n n z - H (t₀ + c) z = ∫ u in Set.Ioi (0 : ℝ),
      ((((1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)) * Phi u : ℝ) : ℂ)
        * Complex.cos (z * u) := by
  unfold Hstep H
  rw [← MeasureTheory.integral_sub (Hstep_integrable t₀ c n n z) (integrable_integrand (t₀ + c) z)]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u _
  push_cast
  ring

/-- **The uniform distance bound**, `z`-independent, for `‖z‖ ≤ R`. -/
private theorem Hstep_diag_dist_le {t₀ c : ℝ} (hc : 0 ≤ c) {n : ℕ} {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Hstep t₀ c n n z - H (t₀ + c) z‖ ≤ ∫ u in Set.Ioi (0 : ℝ),
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
        * |Phi u| * Real.exp (R * u) := by
  rw [Hstep_diag_sub_integral]
  apply MeasureTheory.norm_integral_le_of_norm_le (Hstep_diag_diff_integrable t₀ c hc n R)
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖(((((1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2))
        * Phi u : ℝ)) : ℂ)‖
      = |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)| * |Phi u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (R * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hu0] at hb
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    have hzim : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
    exact mul_le_mul_of_nonneg_right hzim hu0.le
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Uniform convergence on a closed ball.** -/
private theorem tendsto_Hstep_uniformlyOn_closedBall (t₀ c : ℝ) (hc : 0 ≤ c) (R : ℝ) :
    TendstoUniformlyOn (fun n z => Hstep t₀ c n n z) (H (t₀ + c)) atTop (Metric.closedBall (0 : ℂ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hD := tendsto_Hstep_diag_diff_integral_zero t₀ c hc R
  have hev : ∀ᶠ n : ℕ in atTop, (∫ u in Set.Ioi (0 : ℝ),
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (t₀ * u ^ 2) - Real.exp ((t₀ + c) * u ^ 2)|
        * |Phi u| * Real.exp (R * u)) < ε :=
    hD.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with n hn z hz
  have hzR : ‖z‖ ≤ R := by
    have hmem := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm, sub_zero] at hmem
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt (Hstep_diag_dist_le hc hzR) hn

/-- **The Trotter limit**: `(1 − (c/n)∂²)^n H_{t₀} → H_{t₀+c}` locally uniformly. Dominated
convergence on each closed ball: `(1 + x/n)^n → e^x` pointwise (Mathlib's `tendsto_one_plus_div_pow_exp`
or equivalent), `0 ≤ (1 + x/n)^n ≤ e^x` (`Real.add_one_le_exp`), so the integrands are dominated by
`e^{(t₀+c)u²}|Φ(u)|e^{Ru}`, integrable by the two-sided decay. -/
theorem tendsto_Hstep_diag (t₀ c : ℝ) (hc : 0 ≤ c) :
    TendstoLocallyUniformly (fun n z => Hstep t₀ c n n z) (H (t₀ + c)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (tendsto_Hstep_uniformlyOn_closedBall t₀ c hc (max r 0)).mono
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))

/-! ## §4 The class is closed under locally uniform limits -/

/-- **Closure**: a locally uniform limit of functions in the class is in the class. Diagonal
argument: for each `n` pick a polynomial approximant of `g n` within `1/(n+1)` on the closed ball of
radius `n`; the diagonal sequence converges to `f` uniformly on every compact set. -/
theorem realRootedApprox_of_tendstoLocallyUniformly {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hg : ∀ n, RealRootedApprox (g n)) (h : TendstoLocallyUniformly g f atTop) :
    RealRootedApprox f := by
  choose p hreal hconv using hg
  have hUnif : ∀ n : ℕ, TendstoUniformlyOn (fun k z => (p n k).eval z) (g n) atTop
      (Metric.closedBall (0 : ℂ) (n + 1)) := fun n =>
    tendstoLocallyUniformly_iff_forall_isCompact.mp (hconv n) _ (isCompact_closedBall _ _)
  have hex : ∀ n : ℕ, ∃ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (n + 1),
      dist (g n z) ((p n k).eval z) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hUnif n) (1 / ((n : ℝ) + 1)) hpos)
    exact ⟨N, hN N le_rfl⟩
  choose kf hkf using hex
  refine ⟨fun n => p n (kf n), ?_, ?_⟩
  · intro n z hz
    exact hreal n (kf n) z hz
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hg_unif : TendstoUniformlyOn g f atTop (Metric.closedBall (0 : ℂ) M) :=
      tendstoLocallyUniformly_iff_forall_isCompact.mp h _ (isCompact_closedBall _ _)
    have hev1 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) M, dist (f z) (g n z) < ε / 2 :=
      Metric.tendstoUniformlyOn_iff.mp hg_unif (ε / 2) (half_pos hε)
    have hev2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (isOpen_Iio.mem_nhds (half_pos hε))
    have hev3 : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop M
    filter_upwards [hev1, hev2, hev3] with n h1 h2 h3 z hzK
    have hzM : z ∈ Metric.closedBall (0 : ℂ) M := hM hzK
    have hzn1 : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hzM
    have hkbound := hkf n z hzn1
    have hgbound := h1 z hzM
    calc dist (f z) ((p n (kf n)).eval z)
        ≤ dist (f z) (g n z) + dist (g n z) ((p n (kf n)).eval z) := dist_triangle _ _ _
      _ < ε := by linarith

/-! ## §5 Newman's monotonicity on the class, and the door -/

/-- **Newman's monotonicity, on the approximation class**: if `H_{t₀}` is a locally uniform limit of
real-rooted polynomials, so is `H_t` for every `t ≥ t₀`. Unconditional. -/
theorem newmanMonotone_approx {t₀ t : ℝ} (ht : t₀ ≤ t) (h : RealRootedApprox (H t₀)) :
    RealRootedApprox (H t) := by
  have hc : 0 ≤ t - t₀ := by linarith
  have heq : H t = H (t₀ + (t - t₀)) := by norm_num
  rw [heq]
  refine realRootedApprox_of_tendstoLocallyUniformly ?_ (tendsto_Hstep_diag t₀ (t - t₀) hc)
  intro n
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    rw [Hstep_zero]
    exact h
  · exact realRootedApprox_Hstep t₀ (t - t₀) hc n hnpos h n

/-- Membership in the class puts the time in `RealRootedTimes` (Hurwitz, `H_ne_zero`). -/
theorem mem_realRootedTimes_of_approx {t : ℝ} (h : RealRootedApprox (H t)) : t ∈ RealRootedTimes := by
  intro z hz
  obtain ⟨p, hreal, hconv⟩ := h
  exact RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit
    (fun k => eval_differentiable (p k)) (H_differentiable t)
    (Filter.Eventually.of_forall hreal) hconv (RHClose.RealRootedClosed.H_ne_zero t) hz

/-- **The door in flow coordinates**: if at some time `t₀ ≤ 0` the flow is a locally uniform limit of
real-rooted polynomials, the Riemann Hypothesis holds. -/
theorem rh_of_realRootedApprox_H {t₀ : ℝ} (ht : t₀ ≤ 0) (h : RealRootedApprox (H t₀)) :
    RiemannHypothesis.RiemannHypothesis := by
  exact RHClose.RealRootedClosed.rh_of_zero_mem (mem_realRootedTimes_of_approx (newmanMonotone_approx ht h))

/-- **What separates this from the classical statement.** `NewmanMonotone` as typed in
`DeBruijnNewman` (on `RealRootedTimes`) follows from one named hypothesis — that every real-rooted `H t`
is in the approximation class. That hypothesis is the Hadamard direction of the Laguerre–Pólya
classification (a real-rooted entire function of order `1` is the limit of its partial products); it is
absent from every corpus and is NOT proved here. -/
theorem newmanMonotone_of_approx_of_realRooted
    (hcl : ∀ t : ℝ, t ∈ RealRootedTimes → RealRootedApprox (H t)) : NewmanMonotone := by
  intro t₁ t₂ h12 h1
  exact mem_realRootedTimes_of_approx (newmanMonotone_approx h12 (hcl t₁ h1))

end

end RHClose.NewmanMonotone
