/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.XiStripApprox
import RHClose.FrobeniusTrace
import RiemannHypothesis.RealZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# RHClose.DeBruijnBudget — the inequality with its discs, the infinite-product budget, and the height-Gram shape (targets, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

Source: de Bruijn 1950 (`Refs/papers/debruijn1950.md`): §2 Theorems 3–5 (the discs `C_i`: centre `a_i`, radius²
`Δ_i² − λ²`), §6 Theorems 26–27 (the coupling budget), §7(c) ("reality of the roots … connected with multiplicative properties
of the integrand"). Ch11 receipts 103/104/108 (`proof.md` 05x): Hecke traces at primes ↔ a positive-definite height pairing.

**§1 The inequality with its discs (Theorems 3, 5).** For a real polynomial with roots `r`, `|Im r| ≤ Δ`, and `0 < λ < Δ`, the roots
of `P(z + iλ) + P(z − iλ)` lie in `|Im z| ≤ √(Δ² − λ²)` (each conjugate pair's disc has radius² `Δ_i² − λ² ≤ Δ² − λ²`; outside all
discs `|P(z+iλ)| > |P(z−iλ)|` for `Im z > 0` by `pair_norm_sq_diff`). On the class this gives, for `Xi_line` with the trivial strip:
**for every `a ∈ (0, ½)` the zeros of `ξ(s−a) + ξ(s+a)` lie in `|Re s − ½| ≤ √(¼ − a²)`** — unconditional.

**§2 The budget (Theorems 26, 27).** `C₂(u) = e^{−λ cosh² u}`. If `f` is a real polynomial with all roots on the negative axis and
`f'(1)/f(1) ≤ 2λ`, then `∫ C₂(u) f(cosh u) cos(zu) du` is real-rooted; for `c_ν > 0` with `Σ c_ν/(1 + c_ν) ≤ 2λ`, so is
`∫ C₂(u) ∏(1 + c_ν cosh u) cos(zu) du`. These are the Lee–Yang theorems for trigonometric integrals: each factor a one-spin partition
function, the budget a temperature. RH would be the statement that the theta kernel carries its own budget with `λ → 0`.
The two transform statements remain targets. The finite-product algebra and inheritance of the
infinite budget are proved below in `budgetPolynomial_admissible` (2026-09-06).

**§3 The height-Gram shape (receipts 103/104/108).** A Hecke-self-adjoint inner product on the Brandt module (the Petersson/height
form; Néron–Tate itself is not in Mathlib) gives the Gram `⟨T_m v, T_n v⟩`, positive semidefinite by construction. On the photon
`T_n 𝟙 = σ₁(n)𝟙`, so the Gram is rank one and the quadratic form is the SQUARE `(Σ g(m) σ₁(m))²·⟨𝟙,𝟙⟩`: the Rankin–Selberg
obstruction (H-225) as a theorem — squares of Dirichlet polynomials in the photon see the diagonal, never the zeros. The heights of
receipts 103/104 live on the cusp lines, where the Gram is `Σ_f w_f λ_f(m)λ_f(n)` with `w_f = L′(f,1)L(f⊗χ_D,1)/⟨f,f⟩ ≥ 0`.

Searched (2026-09-05): `Jensen disc`, `Hermite.*Biehler`, `Lee.Yang.*integral`, `coupling.*budget`, `Neron`, `Néron`, `heightPairing`,
`canonicalHeight` — none in Mathlib, SpherePacking, or the sibling trees beyond `RHClose/WaveDoor`, `ClassicalRH/LeeYang/*`.
-/

namespace RHClose.DeBruijnBudget

open Complex Filter Topology Polynomial MeasureTheory Matrix
open RiemannHypothesis.LeeYangBridge RHClose.WaveDoor RHClose.XiStripApprox RHClose.HeckeLOperator

noncomputable section

/-! ## §1 The inequality with its discs -/

/-- Multiset product version of the strict rearrangement inequality (copied as a private helper
from `RHClose.WaveDoor.multiset_prod_lt_of_pos_lt`, private there and so re-derived here): a
pointwise-nonnegative, pointwise-strictly-smaller family, compared against a pointwise-strictly-
positive family, gives a strict product inequality. -/
private theorem multiset_prod_lt_of_pos_lt {ι : Type*} [DecidableEq ι] (s : Multiset ι)
    (hs : s ≠ 0) (f g : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hg0 : ∀ i ∈ s, 0 < g i)
    (hlt : ∀ i ∈ s, f i < g i) : (s.map f).prod < (s.map g).prod := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  have hcons : a ::ₘ s.erase a = s := Multiset.cons_erase ha
  have hft : ∀ i ∈ s.erase a, 0 ≤ f i := fun i hi => hf0 i (Multiset.mem_of_mem_erase hi)
  have hltt : ∀ i ∈ s.erase a, f i ≤ g i := fun i hi => (hlt i (Multiset.mem_of_mem_erase hi)).le
  have hle : ((s.erase a).map f).prod ≤ ((s.erase a).map g).prod :=
    Multiset.prod_map_le_prod_map₀ f g hft hltt
  have hgpos : 0 < ((s.erase a).map g).prod := by
    rcases eq_or_ne (s.erase a) 0 with h0 | hne
    · rw [h0]; simp
    · exact Multiset.prod_pos (fun i hi => by
        obtain ⟨b, hbmem, rfl⟩ := Multiset.mem_map.mp hi
        exact hg0 b (Multiset.mem_of_mem_erase hbmem))
  have step1 : (s.map f).prod = f a * ((s.erase a).map f).prod := by
    conv_lhs => rw [← hcons]
    rw [Multiset.map_cons, Multiset.prod_cons]
  have step2 : (s.map g).prod = g a * ((s.erase a).map g).prod := by
    conv_lhs => rw [← hcons]
    rw [Multiset.map_cons, Multiset.prod_cons]
  rw [step1, step2]
  calc f a * ((s.erase a).map f).prod
      ≤ f a * ((s.erase a).map g).prod := mul_le_mul_of_nonneg_left hle (hf0 a ha)
    _ < g a * ((s.erase a).map g).prod := mul_lt_mul_of_pos_right (hlt a ha) hgpos

/-- If two complex numbers sum to zero they have equal `normSq` (copied as a private helper from
`RHClose.WaveDoor.normSq_eq_of_sum_eq_zero`, private there). -/
private theorem normSq_eq_of_sum_eq_zero {a b : ℂ} (h : a + b = 0) : normSq a = normSq b := by
  have : a = -b := by linear_combination h
  rw [this, Complex.normSq_neg]

/-- A real polynomial, evaluated via `aeval` in `ℂ`, is an entire function of the complex argument
(copied as a private helper from `RHClose.WaveDoor.aeval_poly_differentiable`, private there). -/
private theorem aeval_poly_differentiable (q : ℝ[X]) : Differentiable ℂ (fun z : ℂ => aeval z q) := by
  have heq : (fun z : ℂ => aeval z q) = fun z => (q.map (algebraMap ℝ ℂ)).eval z := by
    funext z
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  exact (q.map (algebraMap ℝ ℂ)).differentiable

/-- A fixed complex translation preserves locally uniform convergence (copied as a private helper
from `RHClose.WaveDoor.tendstoLocallyUniformly_translate`, private there). -/
private theorem tendstoLocallyUniformly_translate {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly g f atTop) (c : ℂ) :
    TendstoLocallyUniformly (fun k z => g k (z + c)) (fun z => f (z + c)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hKc : IsCompact ((fun z : ℂ => z + c) '' K) := hK.image (by fun_prop)
  have hUnif := tendstoLocallyUniformly_iff_forall_isCompact.mp hconv _ hKc
  rw [Metric.tendstoUniformlyOn_iff] at hUnif ⊢
  intro ε hε
  filter_upwards [hUnif ε hε] with k hk z hzK
  exact hk (z + c) (Set.mem_image_of_mem _ hzK)

/-- **The strip-form Hurwitz lemma.** The closed-strip analogue of
`RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit`: entire approximants whose zeros eventually
lie in the closed strip `|Im| ≤ ρ`, converging locally uniformly to a nonzero entire `g`, force
every zero of `g` into that same strip. Same Route-B argument (`isolatedZero_radius` +
`zero_in_closedBall_eventually`, both public in `RiemannHypothesis.HurwitzZeros` and so reused
directly, no copy needed), with the final quantitative step replaced by the triangle inequality
`|z₀.im| - |w.im| ≤ |z₀.im - w.im| ≤ dist z₀ w` in place of `im_eq_zero_of_limit`'s exact
`w.im = 0` substitution. -/
private theorem strip_im_le_of_limit {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (f n))
    (hg : Differentiable ℂ g) {ρ : ℝ}
    (hstrip : ∀ᶠ n in Filter.atTop, ∀ z : ℂ, f n z = 0 → |z.im| ≤ ρ)
    (hF : TendstoLocallyUniformly f g Filter.atTop) (hg0 : g ≠ 0) {z₀ : ℂ} (hz₀ : g z₀ = 0) :
    |z₀.im| ≤ ρ := by
  obtain ⟨r₀, hr₀, hnz⟩ := RiemannHypothesis.HurwitzZeros.isolatedZero_radius hg hg0 hz₀
  by_contra him
  push_neg at him
  set ε : ℝ := |z₀.im| - ρ with hεdef
  have hεpos : 0 < ε := by linarith
  set r : ℝ := min (ε / 2) (r₀ / 2) with hrdef
  have hrpos : 0 < r := lt_min (half_pos hεpos) (half_pos hr₀)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
  have hrltε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
  have hev := RiemannHypothesis.HurwitzZeros.zero_in_closedBall_eventually hf hg hF hrpos hrr₀ hz₀ hnz
  obtain ⟨n, ⟨w, hwmem, hwzero⟩, hwstrip⟩ := (hev.and hstrip).exists
  have hwim : |w.im| ≤ ρ := hwstrip w hwzero
  have hle0 : |z₀.im - w.im| ≤ dist z₀ w := by
    have h := Complex.abs_im_le_norm (z₀ - w)
    rwa [Complex.sub_im, ← dist_eq_norm] at h
  have hεle : ε ≤ dist z₀ w := by
    have h1 : |z₀.im| - |w.im| ≤ |z₀.im - w.im| := abs_sub_abs_le_abs_sub _ _
    linarith [h1, hle0, hwim]
  have hcontra : ε ≤ r := hεle.trans (by rw [dist_comm]; exact hwmem)
  linarith

/-- **de Bruijn's Theorem 5 (strip form).** A real polynomial with all roots in `|Im| ≤ Δ`, and `0 < lam ≤ Δ`: the roots of
`P(z + i·lam) + P(z − i·lam)` lie in `|Im z| ≤ √(Δ² − lam²)`. -/
theorem real_poly_waveAvg_strip (P : ℝ[X]) (hP : P ≠ 0) (Δ lam : ℝ) (hlam : 0 < lam) (hΔ : lam ≤ Δ)
    (hroots : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ) :
    ∀ z : ℂ, aeval (z + (lam : ℂ) * I) P + aeval (z - (lam : ℂ) * I) P = 0 →
      |z.im| ≤ Real.sqrt (Δ ^ 2 - lam ^ 2) := by
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ) with hQdef
  have haeval : ∀ w : ℂ, aeval w P = Q.eval w := fun w => by
    rw [hQdef, Polynomial.aeval_def, Polynomial.eval_map]
  have hQne : Q ≠ 0 := by
    rw [hQdef]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).mpr hP
  have hQreal : Q.map (starRingEnd ℂ) = Q := by
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp [Complex.conj_ofReal]
    rw [hQdef, Polynomial.map_map, hcomp]
  have hQrootsconj : Q.roots.map (starRingEnd ℂ) = Q.roots := by
    have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hmap := Polynomial.roots_map_of_injective_of_card_eq_natDegree
      (RingHom.injective (starRingEnd ℂ)) hcard
    rwa [hQreal] at hmap
  have hconjeval : ∀ w : ℂ, Q.eval ((starRingEnd ℂ) w) = (starRingEnd ℂ) (Q.eval w) := by
    intro w
    rw [← haeval, ← haeval]
    have hkey := Polynomial.aeval_algHom_apply Complex.conjAe w P
    rwa [Complex.conjAe_coe] at hkey
  have hΔ2lam2 : 0 ≤ Δ ^ 2 - lam ^ 2 := by nlinarith [hlam, hΔ]
  have hρsq : (Real.sqrt (Δ ^ 2 - lam ^ 2)) ^ 2 = Δ ^ 2 - lam ^ 2 := Real.sq_sqrt hΔ2lam2
  have hρnonneg : 0 ≤ Real.sqrt (Δ ^ 2 - lam ^ 2) := Real.sqrt_nonneg _
  by_cases hdeg0 : Q.natDegree = 0
  · have hQeval_const : ∀ w : ℂ, Q.eval w = Q.leadingCoeff := by
      intro w
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      simp [Polynomial.leadingCoeff, hdeg0]
    intro z hz
    exfalso
    rw [haeval, haeval, hQeval_const, hQeval_const] at hz
    have hcne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have h2 : (2 : ℂ) * Q.leadingCoeff = 0 := by linear_combination hz
    exact hcne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  · have hdegpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hdeg0
    have hne : Q.roots ≠ 0 := by
      intro h0
      have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
      rw [h0, Multiset.card_zero] at hcard
      omega
    have hQrootsim : ∀ r ∈ Q.roots, r.im ^ 2 ≤ Δ ^ 2 := by
      intro r hr
      have hreval : Q.eval r = 0 := (Polynomial.mem_roots hQne).mp hr
      have hPeval : aeval r P = 0 := by rw [haeval]; exact hreval
      have habsle : |r.im| ≤ Δ := hroots r hPeval
      nlinarith [sq_abs r.im, abs_nonneg r.im]
    have keyPos : ∀ z : ℂ, 0 < z.im → Δ ^ 2 - lam ^ 2 < z.im ^ 2 →
        normSq (Q.eval (z - (lam : ℂ) * I)) < normSq (Q.eval (z + (lam : ℂ) * I)) := by
      intro z hzim hzcond
      have hQeval_eq : ∀ w : ℂ, Q.eval w = Q.leadingCoeff * (Q.roots.map (fun r => w - r)).prod := by
        intro w
        conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
          (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
        rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
        congr 2
        exact Multiset.map_congr rfl (fun r _ => by simp)
      have hnormSq_eq : ∀ w : ℂ, normSq (Q.eval w)
          = normSq Q.leadingCoeff * (Q.roots.map (fun r => normSq (w - r))).prod := by
        intro w
        rw [hQeval_eq, Complex.normSq_mul]
        congr 1
        induction Q.roots using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp [Multiset.map_cons, Multiset.prod_cons, Complex.normSq_mul, ih]
      have hsqprod : ∀ w : ℂ, ((Q.roots.map (fun r => normSq (w - r))).prod) ^ 2
          = (Q.roots.map (fun r => normSq (w - r) * normSq (w - (starRingEnd ℂ) r))).prod := by
        intro w
        have hconjprod : (Q.roots.map (fun r => normSq (w - (starRingEnd ℂ) r))).prod
            = (Q.roots.map (fun r => normSq (w - r))).prod := by
          conv_rhs => rw [← hQrootsconj]
          rw [Multiset.map_map]
          rfl
        rw [Multiset.prod_map_mul, hconjprod, sq]
      have hbig_pos : ∀ r ∈ Q.roots,
          0 < normSq (z + (lam : ℂ) * I - r) * normSq (z + (lam : ℂ) * I - (starRingEnd ℂ) r) := by
        intro r hr
        have hrim : r.im ^ 2 ≤ Δ ^ 2 := hQrootsim r hr
        have hne1 : z + (lam : ℂ) * I - r ≠ 0 := by
          intro heq
          have him : (z + (lam : ℂ) * I).im = r.im := by rw [sub_eq_zero] at heq; rw [heq]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im] at him
          nlinarith [him, hzim, hrim, hzcond, mul_pos hzim hlam]
        have hne2 : z + (lam : ℂ) * I - (starRingEnd ℂ) r ≠ 0 := by
          intro heq
          have him : (z + (lam : ℂ) * I).im = ((starRingEnd ℂ) r).im := by
            rw [sub_eq_zero] at heq; rw [heq]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.conj_im] at him
          nlinarith [him, hzim, hrim, hzcond, mul_pos hzim hlam]
        exact mul_pos (normSq_pos.mpr hne1) (normSq_pos.mpr hne2)
      have hpt : ∀ r ∈ Q.roots,
          normSq (z - (lam : ℂ) * I - r) * normSq (z - (lam : ℂ) * I - (starRingEnd ℂ) r)
            < normSq (z + (lam : ℂ) * I - r) * normSq (z + (lam : ℂ) * I - (starRingEnd ℂ) r) := by
        intro r hr
        have heq := pair_norm_sq_diff z r lam
        have hrim : r.im ^ 2 ≤ Δ ^ 2 := hQrootsim r hr
        have hparen_pos : 0 < (z.re - r.re) ^ 2 + z.im ^ 2 + lam ^ 2 - r.im ^ 2 := by
          nlinarith [sq_nonneg (z.re - r.re), hrim, hzcond]
        have hcoeff_pos : 0 < 8 * z.im * lam * ((z.re - r.re) ^ 2 + z.im ^ 2 + lam ^ 2 - r.im ^ 2) := by
          have h8 : (0 : ℝ) < 8 := by norm_num
          exact mul_pos (mul_pos (mul_pos h8 hzim) hlam) hparen_pos
        linarith [heq, hcoeff_pos]
      have hnonneg : ∀ r ∈ Q.roots,
          0 ≤ normSq (z - (lam : ℂ) * I - r) * normSq (z - (lam : ℂ) * I - (starRingEnd ℂ) r) :=
        fun r _ => mul_nonneg (normSq_nonneg _) (normSq_nonneg _)
      have hprodlt := multiset_prod_lt_of_pos_lt Q.roots hne
        (fun r => normSq (z - (lam : ℂ) * I - r) * normSq (z - (lam : ℂ) * I - (starRingEnd ℂ) r))
        (fun r => normSq (z + (lam : ℂ) * I - r) * normSq (z + (lam : ℂ) * I - (starRingEnd ℂ) r))
        hnonneg hbig_pos hpt
      rw [← hsqprod, ← hsqprod] at hprodlt
      have hle1 : 0 ≤ (Q.roots.map (fun r => normSq (z - (lam : ℂ) * I - r))).prod :=
        Multiset.prod_map_nonneg (fun r _ => normSq_nonneg _)
      have hle2 : 0 ≤ (Q.roots.map (fun r => normSq (z + (lam : ℂ) * I - r))).prod :=
        Multiset.prod_map_nonneg (fun r _ => normSq_nonneg _)
      have hprodlt' : (Q.roots.map (fun r => normSq (z - (lam : ℂ) * I - r))).prod
          < (Q.roots.map (fun r => normSq (z + (lam : ℂ) * I - r))).prod := by
        nlinarith [sq_nonneg ((Q.roots.map (fun r => normSq (z - (lam : ℂ) * I - r))).prod
            - (Q.roots.map (fun r => normSq (z + (lam : ℂ) * I - r))).prod), hprodlt, hle1, hle2]
      have hlcpos : 0 < normSq Q.leadingCoeff :=
        normSq_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQne)
      rw [hnormSq_eq, hnormSq_eq]
      exact mul_lt_mul_of_pos_left hprodlt' hlcpos
    intro z hz
    by_contra hgt
    push_neg at hgt
    have hzsq : (Real.sqrt (Δ ^ 2 - lam ^ 2)) ^ 2 < z.im ^ 2 := by
      have hp : 0 < (|z.im| - Real.sqrt (Δ ^ 2 - lam ^ 2)) * (|z.im| + Real.sqrt (Δ ^ 2 - lam ^ 2)) :=
        mul_pos (by linarith [hgt]) (by linarith [hρnonneg, abs_nonneg z.im, hgt])
      nlinarith [hp, sq_abs z.im]
    have hzcond : Δ ^ 2 - lam ^ 2 < z.im ^ 2 := by rw [← hρsq]; exact hzsq
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · set z' := (starRingEnd ℂ) z with hz'def
      have hz'im : 0 < z'.im := by rw [hz'def, Complex.conj_im]; linarith
      have hz'cond : Δ ^ 2 - lam ^ 2 < z'.im ^ 2 := by
        rw [hz'def, Complex.conj_im]; nlinarith [hzcond]
      have hk := keyPos z' hz'im hz'cond
      have hconj1 : (starRingEnd ℂ) (z + (lam : ℂ) * I) = z' - (lam : ℂ) * I := by
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, ← hz'def]
        ring
      have hconj2 : (starRingEnd ℂ) (z - (lam : ℂ) * I) = z' + (lam : ℂ) * I := by
        rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, ← hz'def]
        ring
      have he1 : normSq (Q.eval (z' - (lam : ℂ) * I)) = normSq (Q.eval (z + (lam : ℂ) * I)) := by
        rw [← hconj1, hconjeval, Complex.normSq_conj]
      have he2 : normSq (Q.eval (z' + (lam : ℂ) * I)) = normSq (Q.eval (z - (lam : ℂ) * I)) := by
        rw [← hconj2, hconjeval, Complex.normSq_conj]
      rw [he1, he2] at hk
      have heqnormSq : normSq (Q.eval (z + (lam : ℂ) * I)) = normSq (Q.eval (z - (lam : ℂ) * I)) := by
        apply normSq_eq_of_sum_eq_zero
        rw [← haeval, ← haeval]; exact hz
      linarith
    · rw [hzero] at hgt
      simp only [abs_zero] at hgt
      linarith [hρnonneg]
    · have hk := keyPos z hpos hzcond
      have heqnormSq : normSq (Q.eval (z + (lam : ℂ) * I)) = normSq (Q.eval (z - (lam : ℂ) * I)) := by
        apply normSq_eq_of_sum_eq_zero
        rw [← haeval, ← haeval]; exact hz
      linarith

/-- **On the class.** `StripApprox Δ f`, `0 < lam ≤ Δ` ⟹ zeros of `waveAvg lam f` in `|Im| ≤ √(Δ² − lam²)` (Hurwitz for the
closed strip). -/
theorem waveAvg_strip_of_stripApprox {Δ lam : ℝ} (hlam : 0 < lam) (hΔ : lam ≤ Δ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : waveAvg lam f ≠ 0) (h : StripApprox Δ f) :
    ∀ z : ℂ, waveAvg lam f z = 0 → |z.im| ≤ Real.sqrt (Δ ^ 2 - lam ^ 2) := by
  obtain ⟨p, hroots, hconv⟩ := h
  have hpk_ne : ∀ k, p k ≠ 0 := by
    intro k hpk0
    have hzero : aeval (((Δ + 1 : ℝ) : ℂ) * I) (p k) = 0 := by rw [hpk0]; simp
    have hbound := hroots k _ hzero
    have him : (((Δ + 1 : ℝ) : ℂ) * I).im = Δ + 1 := by simp [Complex.mul_im]
    rw [him, abs_of_nonneg (by linarith [hlam.le, hΔ] : (0 : ℝ) ≤ Δ + 1)] at hbound
    linarith
  have hqstrip : ∀ k, ∀ z : ℂ, waveAvg lam (fun z => aeval z (p k)) z = 0 →
      |z.im| ≤ Real.sqrt (Δ ^ 2 - lam ^ 2) :=
    fun k => real_poly_waveAvg_strip (p k) (hpk_ne k) Δ lam hlam hΔ (hroots k)
  have hqdiff : ∀ k, Differentiable ℂ (waveAvg lam (fun z => aeval z (p k))) :=
    fun k => waveAvg_differentiable lam (aeval_poly_differentiable (p k))
  have hconv1 : TendstoLocallyUniformly (fun k z => aeval (z + (lam : ℂ) * I) (p k))
      (fun z => f (z + (lam : ℂ) * I)) atTop :=
    tendstoLocallyUniformly_translate hconv ((lam : ℂ) * I)
  have hconv2 : TendstoLocallyUniformly (fun k z => aeval (z - (lam : ℂ) * I) (p k))
      (fun z => f (z - (lam : ℂ) * I)) atTop := by
    have := tendstoLocallyUniformly_translate hconv (-(lam : ℂ) * I)
    simpa [sub_eq_add_neg] using this
  have hqconv : TendstoLocallyUniformly (fun k => waveAvg lam (fun z => aeval z (p k))) (waveAvg lam f) atTop := by
    have hsum := hconv1.add hconv2
    unfold waveAvg
    exact hsum
  intro z hz
  exact strip_im_le_of_limit hqdiff (waveAvg_differentiable lam hf)
    (Filter.Eventually.of_forall hqstrip) hqconv hf0 hz

/-- `Xi_line` is even: `Xi_line (-t) = Xi_line t`. In `s`-coordinates this is the functional
equation `ξ(1-s) = ξ(s)` at `s = ½+tI`, `1-s = ½-tI`. -/
private theorem Xi_line_even (t : ℂ) : Xi_line (-t) = Xi_line t := by
  show RiemannHypothesis.Xi.xi (1 / 2 + (-t) * I) = RiemannHypothesis.Xi.xi (1 / 2 + t * I)
  have heq : (1 : ℂ) / 2 + (-t) * I = 1 - (1 / 2 + t * I) := by ring
  rw [heq]
  unfold RiemannHypothesis.Xi.xi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- `waveAvg a Xi_line` is not the zero function for `0 < a ≤ ½` (its value at `z = 0` is `2·Re ξ(½ − a) > 0`; or: it is a
locally uniform limit of nonzero real polynomials converging to a nonzero function — use whichever closes). -/
theorem waveAvg_Xi_line_ne_zero (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) : waveAvg a Xi_line ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  unfold waveAvg at h0
  simp only [Pi.zero_apply, zero_add, zero_sub] at h0
  have heven : Xi_line (-((a : ℂ) * I)) = Xi_line ((a : ℂ) * I) := Xi_line_even ((a : ℂ) * I)
  rw [heven] at h0
  have h2 : (2 : ℂ) * Xi_line ((a : ℂ) * I) = 0 := by linear_combination h0
  have hval : Xi_line ((a : ℂ) * I) = RiemannHypothesis.Xi.xi ((1 / 2 - a : ℝ) : ℂ) := by
    unfold Xi_line
    congr 1
    have hI2 : I * I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (a : ℂ) * hI2
  have hne : Xi_line ((a : ℂ) * I) ≠ 0 := by
    rw [hval]
    intro hc
    have him := RiemannHypothesis.xiZero_im_ne_zero hc
    exact him (by simp)
  exact hne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **The quantitative wave door, unconditional:** for every `a ∈ (0, ½]`, the zeros of `ξ(s − a) + ξ(s + a)` satisfy
`|Re s − ½| ≤ √(¼ − a²)`. At `a = ½` this is `deBruijn_seven_four`. -/
theorem waveAvg_Xi_line_strip (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∀ z : ℂ, waveAvg a Xi_line z = 0 → |z.im| ≤ Real.sqrt (1 / 4 - a ^ 2) := by
  have hkey := waveAvg_strip_of_stripApprox ha ha' Xi_line_differentiable
    (waveAvg_Xi_line_ne_zero a ha ha') stripApprox_half_Xi_line
  have hsq : ((1 : ℝ) / 2) ^ 2 - a ^ 2 = 1 / 4 - a ^ 2 := by norm_num
  intro z hz
  rw [← hsq]
  exact hkey z hz

/-! ## §2 The coupling budget (de Bruijn Theorems 26, 27) -/

/-- The budget kernel transform: `∫_ℝ e^{−lam·cosh² u} · g(u) · cos(zu) du`. -/
def budgetTransform (lam : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, ((Real.exp (-lam * Real.cosh u ^ 2) * g u : ℝ) : ℂ) * Complex.cos (z * u)

/-- A finite product of the factors in de Bruijn's Theorem 27. -/
def budgetPolynomial (c : ℕ → ℝ) (s : Finset ℕ) : ℝ[X] :=
  ∏ ν ∈ s, (1 + C (c ν) * X)

@[simp] theorem budgetPolynomial_eval (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    (budgetPolynomial c s).eval x = ∏ ν ∈ s, (1 + c ν * x) := by
  simp [budgetPolynomial, eval_prod]

/-- The finite product is positive on the nonnegative real axis. -/
theorem budgetPolynomial_eval_pos (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) {x : ℝ} (hx : 0 ≤ x) :
    0 < (budgetPolynomial c s).eval x := by
  rw [budgetPolynomial_eval]
  exact Finset.prod_pos (fun ν hν => by nlinarith [mul_nonneg (hc ν hν).le hx])

/-- Every complex zero of the finite product is a negative real number. -/
theorem budgetPolynomial_roots (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) {z : ℂ} (hz : aeval z (budgetPolynomial c s) = 0) :
    z.im = 0 ∧ z.re < 0 := by
  classical
  have hprod : (∏ ν ∈ s, (1 + (c ν : ℂ) * z)) = 0 := by
    simpa [budgetPolynomial] using hz
  obtain ⟨ν, hν, hfactor⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hpos := hc ν hν
  have hre := congrArg Complex.re hfactor
  have him := congrArg Complex.im hfactor
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
  constructor
  · exact (mul_eq_zero.mp him).resolve_left hpos.ne'
  · nlinarith

/-- The budget is the logarithmic derivative of the actual product polynomial.
This uses Mathlib's `logDeriv_prod` and `Polynomial.deriv`, independently of either
unproved transform theorem below. -/
theorem budgetPolynomial_log_derivative (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) {x : ℝ} (hx : 0 ≤ x) :
    (derivative (budgetPolynomial c s)).eval x / (budgetPolynomial c s).eval x =
      ∑ ν ∈ s, c ν / (1 + c ν * x) := by
  have hne : ∀ ν ∈ s, (1 + c ν * x) ≠ 0 :=
    fun ν hν => ne_of_gt (by nlinarith [mul_nonneg (hc ν hν).le hx])
  calc
    (derivative (budgetPolynomial c s)).eval x / (budgetPolynomial c s).eval x =
        logDeriv (fun y => (budgetPolynomial c s).eval y) x := by
          rw [logDeriv_apply, Polynomial.deriv]
    _ = logDeriv (fun y => ∏ ν ∈ s, (1 + c ν * y)) x := by
          simp only [budgetPolynomial_eval]
    _ = ∑ ν ∈ s, logDeriv (fun y => 1 + c ν * y) x :=
          logDeriv_prod hne (fun ν _ => by fun_prop)
    _ = ∑ ν ∈ s, c ν / (1 + c ν * x) := by
          apply Finset.sum_congr rfl
          intro ν _
          have hd : HasDerivAt (fun y : ℝ => 1 + c ν * y) (c ν) x := by
            simpa using ((hasDerivAt_id x).const_mul (c ν)).const_add 1
          rw [logDeriv_apply, hd.deriv]

/-- Every finite truncation satisfies all polynomial hypotheses of Theorem 26
when the summable positive sequence satisfies the infinite budget in Theorem 27.
This is the algebraic part of the passage from Theorem 26 to Theorem 27. -/
theorem budgetPolynomial_admissible (c : ℕ → ℝ) (hc : ∀ ν, 0 < c ν)
    (hsum : Summable c) (lam : ℝ) (hbudget : ∑' ν, c ν / (1 + c ν) ≤ 2 * lam)
    (s : Finset ℕ) :
    0 < (budgetPolynomial c s).eval 1 ∧
      (∀ z : ℂ, aeval z (budgetPolynomial c s) = 0 → z.im = 0 ∧ z.re < 0) ∧
      (derivative (budgetPolynomial c s)).eval 1 / (budgetPolynomial c s).eval 1 ≤
        2 * lam := by
  refine ⟨budgetPolynomial_eval_pos c s (fun ν _ => hc ν) (by norm_num),
    (fun z hz => budgetPolynomial_roots c s (fun ν _ => hc ν) hz), ?_⟩
  rw [budgetPolynomial_log_derivative c s (fun ν _ => hc ν) (by norm_num)]
  simp only [mul_one]
  have hnonneg : ∀ ν, 0 ≤ c ν / (1 + c ν) :=
    fun ν => div_nonneg (hc ν).le (by linarith [hc ν])
  have hle : ∀ ν, c ν / (1 + c ν) ≤ c ν := by
    intro ν
    apply (div_le_iff₀ (by linarith [hc ν] : 0 < 1 + c ν)).mpr
    nlinarith [sq_nonneg (c ν)]
  have hsummable := Summable.of_nonneg_of_le hnonneg hle hsum
  exact (hsummable.sum_le_tsum s (fun ν _ => hnonneg ν)).trans hbudget

/-- **de Bruijn's Theorem 26.** `f` a real polynomial with all roots real and negative, `0 < lam`, `f'(1)/f(1) ≤ 2·lam`
(with `f(1) > 0`): `∫ e^{−lam cosh² u} f(cosh u) cos(zu) du` has only real zeros. -/
theorem deBruijn_budget_poly (f : ℝ[X]) (hf0 : 0 < f.eval 1)
    (hroots : ∀ x : ℂ, aeval x f = 0 → x.im = 0 ∧ x.re < 0) (lam : ℝ) (hlam : 0 < lam)
    (hbudget : (derivative f).eval 1 / f.eval 1 ≤ 2 * lam) :
    ∀ z : ℂ, budgetTransform lam (fun u => f.eval (Real.cosh u)) z = 0 → z.im = 0 := by
  -- Source checked against `Refs/papers/debruijn1950.pdf`, printed pp. 219–220
  -- (2026-09-06). The actual proof is a least-strip argument, not a total-positivity
  -- argument. Lemma 3 first supplies a finite common zero strip for each degree bound.
  -- Put f₁ = f' - 2·lam·X·f. Its unique nonnegative root a lies in [0,1]; after
  -- dividing by X-a, f₂ has negative roots interlacing those of f and still satisfies
  -- the budget. Integration by parts gives z·Ψ as the transform of
  -- C₂(u)·f₂(cosh u)·(cosh u-a)·i·sinh u. The two strong universal factors shrink
  -- the least common strip, forcing its width to be zero.
  -- `PhaseDoor.stripApprox_sinhShift` and `stripApprox_coshShift` now supply the
  -- operator steps on StripApprox. `BudgetReduction.exists_budget_reduction`
  -- now proves the degree-preserving polynomial step for normalized finite products,
  -- using a positive quotient instead of interlacing. Remaining work includes the
  -- normalization/factorization bridge for general f, the degree-uniform initial
  -- strip (Lemma 3, whose proof the paper itself omits), and the
  -- integration/approximation-class assembly for this kernel.
  sorry

/-- **de Bruijn's Theorem 27 (infinite product).** `c : ℕ → ℝ`, `c ν > 0`, `Summable c`, `∑' ν, c ν/(1 + c ν) ≤ 2·lam` ⟹
`∫ e^{−lam cosh² u} ∏'(1 + c ν cosh u) cos(zu) du` has only real zeros. -/
theorem deBruijn_budget_prod (c : ℕ → ℝ) (hc : ∀ ν, 0 < c ν) (hsum : Summable c) (lam : ℝ) (hlam : 0 < lam)
    (hbudget : ∑' ν, c ν / (1 + c ν) ≤ 2 * lam) :
    ∀ z : ℂ, budgetTransform lam (fun u => ∏' ν, (1 + c ν * Real.cosh u)) z = 0 → z.im = 0 := by
  -- `budgetPolynomial_admissible` proves every finite product meets the exact
  -- hypotheses of Theorem 26; that algebraic bridge does not depend on its sorry.
  -- The remaining passage is locally uniform convergence of the transforms,
  -- followed by Hurwitz and positivity at z=0 to exclude an identically zero limit.
  -- A common majorant on |Im z| ≤ R comes from
  -- ∏_{ν∈s}(1+cν cosh u) ≤ exp((∑'ν,cν) cosh u), so the quadratic decay
  -- exp(-lam cosh²u) dominates both the product and exp(R·|u|).
  -- This analytic limit argument can be formalized independently; the final
  -- real-zero conclusion also needs the still-unproved polynomial theorem above.
  sorry

/-! ## §3 The height-Gram shape on the Brandt module -/

/-- **A Hecke-self-adjoint inner product** on the Brandt module (the Petersson / height form): positive definite, and every `T n`
self-adjoint for it. -/
structure HeckeInnerProduct {H N : ℕ} (S : HeckeTower H N) where
  ip : (Fin H → ℝ) → (Fin H → ℝ) → ℝ
  symm : ∀ v w, ip v w = ip w v
  add_left : ∀ u v w, ip (u + v) w = ip u w + ip v w
  smul_left : ∀ (c : ℝ) v w, ip (c • v) w = c * ip v w
  pos : ∀ v, v ≠ 0 → 0 < ip v v
  selfAdjoint : ∀ n v w, ip ((S.T n).map (Int.cast : ℤ → ℝ) *ᵥ v) w = ip v ((S.T n).map (Int.cast : ℤ → ℝ) *ᵥ w)

/-- The height Gram over Hecke indices: `⟨T_m v, T_n v⟩`. -/
def heightGram {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (v : Fin H → ℝ) (m n : ℕ) : ℝ :=
  P.ip ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) ((S.T n).map (Int.cast : ℤ → ℝ) *ᵥ v)

/-- Bilinearity of `ip` in the left argument, summed over a `Finset` (induction on the sum, using
only `add_left` and the `c = 0` case of `smul_left` for the empty step). -/
private theorem HeckeInnerProduct.sum_ip_left {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    {ι : Type*} (t : Finset ι) (f : ι → Fin H → ℝ) (w : Fin H → ℝ) :
    P.ip (∑ i ∈ t, f i) w = ∑ i ∈ t, P.ip (f i) w := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := P.smul_left 0 w w
    simpa using h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.add_left, ih]

/-- Bilinearity of `ip` in the right argument, summed over a `Finset` (via `symm` and
`sum_ip_left`). -/
private theorem HeckeInnerProduct.sum_ip_right {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    {ι : Type*} (t : Finset ι) (f : ι → Fin H → ℝ) (u : Fin H → ℝ) :
    P.ip u (∑ i ∈ t, f i) = ∑ i ∈ t, P.ip u (f i) := by
  rw [P.symm u, P.sum_ip_left t f u]
  exact Finset.sum_congr rfl (fun i _ => P.symm (f i) u)

/-- Scaling in the right argument (via `symm` and `smul_left`). -/
private theorem HeckeInnerProduct.smul_right {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    (c : ℝ) (u v : Fin H → ℝ) : P.ip u (c • v) = c * P.ip u v := by
  rw [P.symm u (c • v), P.smul_left c v u, P.symm v u]

/-- `ip w w ≥ 0` for every `w` (the zero vector via `smul_left` at `c = 0`, everything else via
`pos`). -/
private theorem HeckeInnerProduct.ip_self_nonneg {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S)
    (w : Fin H → ℝ) : 0 ≤ P.ip w w := by
  rcases eq_or_ne w 0 with h0 | h0
  · subst h0
    have h := P.smul_left 0 0 0
    simp only [zero_smul, zero_mul] at h
    exact h.ge
  · exact (P.pos w h0).le

/-- **The Gram is positive semidefinite** (it is a Gram): `Σ_{m,n ∈ s} g m g n ⟨T_m v, T_n v⟩ = ⟨Σ g m T_m v, Σ g n T_n v⟩ ≥ 0`. -/
theorem heightGram_posSemidef {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (v : Fin H → ℝ)
    (s : Finset ℕ) (g : ℕ → ℝ) :
    0 ≤ ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n := by
  classical
  set w : Fin H → ℝ := ∑ m ∈ s, g m • ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) with hwdef
  have hkey : (∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n) = P.ip w w := by
    have h1 : P.ip w w = ∑ m ∈ s, P.ip (g m • (S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) w := by
      conv_lhs => rw [hwdef]
      exact P.sum_ip_left s _ w
    rw [h1]
    apply Finset.sum_congr rfl
    intro m _
    rw [P.smul_left]
    have h2 : P.ip ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) w
        = ∑ n ∈ s, g n * heightGram P v m n := by
      conv_lhs => rw [hwdef]
      rw [P.sum_ip_right s _ ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v)]
      apply Finset.sum_congr rfl
      intro n _
      rw [P.smul_right]
      rfl
    rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hkey]
  exact P.ip_self_nonneg w

/-- **On any simultaneous Hecke eigenline the height Gram is one perfect
square.**  This is the cusp-line analogue of `heightGram_photon_sq`: if
`T_n v = lambda(n) v` on the finite support, then the complete double Gram is
the squared Hecke polynomial times the height `⟨v,v⟩`.  In a
Gross--Zagier realization, `⟨v,v⟩` is the Neron--Tate height of the
chosen Heegner component; the existence and normalization of that realization
are not asserted by this algebraic theorem. -/
theorem heightGram_eigen_sq {H N : ℕ} {S : HeckeTower H N}
    (P : HeckeInnerProduct S) (v : Fin H → ℝ) (s : Finset ℕ)
    (g lambda : ℕ → ℝ)
    (heigen : ∀ n ∈ s,
      (S.T n).map (Int.cast : ℤ → ℝ) *ᵥ v = lambda n • v) :
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n =
      (∑ n ∈ s, g n * lambda n) ^ 2 * P.ip v v := by
  have hgram : ∀ m ∈ s, ∀ n ∈ s,
      heightGram P v m n = lambda m * lambda n * P.ip v v := by
    intro m hm n hn
    unfold heightGram
    rw [heigen m hm, heigen n hn, P.smul_left, P.smul_right]
    ring
  calc
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P v m n =
        ∑ m ∈ s, ∑ n ∈ s,
          (g m * lambda m) * (g n * lambda n) * P.ip v v := by
            apply Finset.sum_congr rfl
            intro m hm
            apply Finset.sum_congr rfl
            intro n hn
            rw [hgram m hm n hn]
            ring
    _ = ∑ m ∈ s, (∑ n ∈ s,
          (g m * lambda m) * (g n * lambda n)) * P.ip v v := by
            apply Finset.sum_congr rfl
            intro m _
            rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, ∑ n ∈ s,
          (g m * lambda m) * (g n * lambda n)) * P.ip v v := by
            rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, g m * lambda m) *
          (∑ n ∈ s, g n * lambda n) * P.ip v v := by
            rw [← Finset.sum_mul_sum]
    _ = (∑ n ∈ s, g n * lambda n) ^ 2 * P.ip v v := by ring

/-- **On the photon the Gram is a perfect square** (the Rankin–Selberg obstruction as a theorem): with `T_n 𝟙 = σ₁(n) 𝟙` on good
indices, `Σ_{m,n ∈ s} g m g n ⟨T_m 𝟙, T_n 𝟙⟩ = (Σ_{m ∈ s} g m σ₁(m))² · ⟨𝟙, 𝟙⟩` whenever every `m ∈ s` is positive and coprime to `N`. -/
theorem heightGram_photon_sq {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (s : Finset ℕ) (g : ℕ → ℝ)
    (hs : ∀ m ∈ s, 0 < m ∧ Nat.Coprime m N) :
    ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P (fun _ => (1 : ℝ)) m n
      = (∑ m ∈ s, g m * (ArithmeticFunction.sigma 1 m : ℝ)) ^ 2 * P.ip (fun _ => 1) (fun _ => 1) := by
  have hmap : ∀ m ∈ s, (S.T m).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ))
      = (ArithmeticFunction.sigma 1 m : ℝ) • (fun _ => (1 : ℝ)) := by
    intro m hm
    obtain ⟨hm0, hcop⟩ := hs m hm
    funext i
    have hrow := RHClose.HeckeLOperator.row_sum_eq_sigma S m hm0 hcop i
    have hlhs : ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ))) i
        = ∑ j, ((S.T m i j : ℤ) : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hlhs]
    have hcast : (∑ j, ((S.T m i j : ℤ) : ℝ)) = ((∑ j, S.T m i j : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, hrow]
    simp
  have hgram : ∀ m ∈ s, ∀ n ∈ s, heightGram P (fun _ => (1 : ℝ)) m n
      = (ArithmeticFunction.sigma 1 m : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ)
        * P.ip (fun _ => 1) (fun _ => 1) := by
    intro m hm n hn
    unfold heightGram
    rw [hmap m hm, hmap n hn, P.smul_left, P.smul_right]
    ring
  calc ∑ m ∈ s, ∑ n ∈ s, g m * g n * heightGram P (fun _ => (1 : ℝ)) m n
      = ∑ m ∈ s, ∑ n ∈ s, (g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (g n * (ArithmeticFunction.sigma 1 n : ℝ)) * P.ip (fun _ => 1) (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        rw [hgram m hm n hn]
        ring
    _ = ∑ m ∈ s, (∑ n ∈ s, (g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (g n * (ArithmeticFunction.sigma 1 n : ℝ))) * P.ip (fun _ => 1) (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, ∑ n ∈ s, (g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (g n * (ArithmeticFunction.sigma 1 n : ℝ))) * P.ip (fun _ => 1) (fun _ => 1) := by
        rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, g m * (ArithmeticFunction.sigma 1 m : ℝ))
          * (∑ n ∈ s, g n * (ArithmeticFunction.sigma 1 n : ℝ))
          * P.ip (fun _ => 1) (fun _ => 1) := by
        rw [← Finset.sum_mul_sum]
    _ = (∑ m ∈ s, g m * (ArithmeticFunction.sigma 1 m : ℝ)) ^ 2 * P.ip (fun _ => 1) (fun _ => 1) := by
        ring

#print axioms heightGram_eigen_sq

end

end RHClose.DeBruijnBudget
