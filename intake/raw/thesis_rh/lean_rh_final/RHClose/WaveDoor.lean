/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.LaguerrePolya
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# RHClose.WaveDoor — the translation flow `F_a = ξ(s−a) + ξ(s+a)`: RH ⟺ real-rooted for every `a > 0` (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Source (read whole 2026-09-05, `Refs/papers/debruijn1950.md`):** de Bruijn 1950, Lemma 1, Theorem 3 (for a real
polynomial with roots in `|Im| ≤ Δ` and `λ ≥ Δ`, `ξf(z+iλ) + ξ*f(z−iλ)` is real-rooted: pair conjugate roots,
`|f(z+iλ)|² − |f(z−iλ)|² = 8yλ(x² + y² + λ² − Δ²) > 0` for `y > 0`), Theorem 7 (Hurwitz), and remark (7.4):
`∫φ(t)cosh(¼t)e^{izt}dt` is real-rooted, i.e. **`ξ(s − ½) + ξ(s + ½)` has all its zeros on `Re s = ½`**, unconditionally,
from the trivial strip `0 < Re ρ < 1`. He asks for a proof of (7.4) "which does not use the known fact that `ζ(s) ≠ 0`
for `Re s > 1`… Such a proof might open the way to the Riemann hypothesis."

**The door.** In the tree's coordinates `Xi_line z = ξ(½ + iz)`, translating `s` by `±a` is translating `z` by `∓ia`:
`waveAvg a Xi_line z = Xi_line (z + ia) + Xi_line (z − ia)`. As `a → 0` this tends to `2·Xi_line` locally uniformly
(continuity of an entire function), so by Hurwitz: **if `waveAvg a Xi_line` is real-rooted for every `a > 0`, RH holds.**
Conversely, on the approximation class, real-rootedness of `f` gives real-rootedness of `waveAvg a f` for every `a ≥ 0`
(Theorem 3 with `Δ = 0`). And with the strip class at `Δ = ½` (which `Xi_line` inhabits by Hadamard — the one classical
theorem absent from every corpus), Theorem 3 with `λ = ½` gives (7.4): `waveAvg (½) Xi_line` is real-rooted. So RH and
de Bruijn's theorem are the endpoints `a = 0` and `a = ½` of one explicit family; `waveAvg a` is `2cosh(a∂)` in `s`, the
d'Alembert (wave) flow, and de Bruijn's Theorem 13 exchanges it for the heat flow at `2t = a²`. Nothing here decides
any `a < ½`.

**Stands on:** `RHClose/LaguerrePolya.lean` (`RealRootedApprox`, `eval_differentiable`, the proof of `rh_of_realRootedApprox`),
`RiemannHypothesis/LeeYangBridge.lean` (`Xi_line`, `Xi_line_differentiable`, `Xi_line_ne_zero`, `affine_inverse`,
`affine_inverse_im`), `RiemannHypothesis/HurwitzZeros.lean` (`im_eq_zero_of_limit`), `RiemannHypothesis/Xi.lean`
(`Xi.xi_zero_iff`), `RHClose/NewmanMonotone.lean` (`realRootedApprox_of_tendstoLocallyUniformly`, the diagonal closure;
`im_eq_zero_of_add_deriv`'s logarithmic-derivative pattern), Mathlib (`Polynomial.roots`, `Polynomial.map` under
`starRingEnd`, `Complex.normSq`, `tendstoLocallyUniformly_iff_forall_isCompact`, `IsCompact.uniformContinuousOn_of_continuous`).
Searched (2026-09-05): `cosh.*root`, `translat.*zero`, `universal factor`, `Hermite.*Biehler`, `wave.*zero` — none in
Mathlib, SpherePacking, or the sibling trees.
-/

namespace RHClose.WaveDoor

open Complex Filter Topology Polynomial RiemannHypothesis.LeeYangBridge RHClose.LaguerrePolya

noncomputable section

/-- **The translation average** `f(z + ia) + f(z − ia)`: in `s = ½ + iz` this is `ξ(s − a) + ξ(s + a)`. -/
def waveAvg (a : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := fun z => f (z + (a : ℂ) * I) + f (z - (a : ℂ) * I)

theorem waveAvg_differentiable (a : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (waveAvg a f) := by
  unfold waveAvg
  exact (hf.comp (differentiable_id.add_const _)).add (hf.comp (differentiable_id.sub_const _))

/-- As `a → 0`, `waveAvg a f → 2f` locally uniformly, for `f` entire (uniform continuity on compact sets). -/
theorem waveAvg_tendsto_two {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    TendstoLocallyUniformly (fun n : ℕ => waveAvg (1 / ((n : ℝ) + 1)) f) (fun z => 2 * f z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) (R + 1)) := isCompact_closedBall _ _
  have hunifcont : UniformContinuousOn f (Metric.closedBall (0 : ℂ) (R + 1)) :=
    hcompact.uniformContinuousOn_of_continuous hf.continuous.continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunifcont (ε / 2) (half_pos hε)
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (isOpen_Iio.mem_nhds hδpos)
  have hev2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < 1 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (isOpen_Iio.mem_nhds one_pos)
  filter_upwards [hev1, hev2] with n hn1 hn2 z hzK
  have hzRnorm : ‖z‖ ≤ R := by
    have hmem := hR hzK
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  set lam : ℝ := 1 / ((n : ℝ) + 1) with hlamdef
  have hlampos : 0 < lam := by rw [hlamdef]; positivity
  have hnormI : ‖(lam : ℂ) * I‖ = lam := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlampos]
  have hzplus : z + (lam : ℂ) * I ∈ Metric.closedBall (0 : ℂ) (R + 1) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    calc ‖z + (lam : ℂ) * I‖ ≤ ‖z‖ + ‖(lam : ℂ) * I‖ := norm_add_le _ _
      _ ≤ R + 1 := by rw [hnormI]; linarith [hn2]
  have hzminus : z - (lam : ℂ) * I ∈ Metric.closedBall (0 : ℂ) (R + 1) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    calc ‖z - (lam : ℂ) * I‖ ≤ ‖z‖ + ‖(lam : ℂ) * I‖ := norm_sub_le _ _
      _ ≤ R + 1 := by rw [hnormI]; linarith [hn2]
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) (R + 1) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    linarith [hzRnorm]
  have hdistplus : dist z (z + (lam : ℂ) * I) < δ := by
    rw [dist_eq_norm]
    have heq : z - (z + (lam : ℂ) * I) = -((lam : ℂ) * I) := by ring
    rw [heq, norm_neg, hnormI]
    exact hn1
  have hdistminus : dist z (z - (lam : ℂ) * I) < δ := by
    rw [dist_eq_norm]
    have heq : z - (z - (lam : ℂ) * I) = (lam : ℂ) * I := by ring
    rw [heq, hnormI]
    exact hn1
  have hboundplus : dist (f z) (f (z + (lam : ℂ) * I)) < ε / 2 :=
    hδ z hzmem (z + (lam : ℂ) * I) hzplus hdistplus
  have hboundminus : dist (f z) (f (z - (lam : ℂ) * I)) < ε / 2 :=
    hδ z hzmem (z - (lam : ℂ) * I) hzminus hdistminus
  show dist (2 * f z) (waveAvg lam f z) < ε
  unfold waveAvg
  rw [dist_eq_norm] at hboundplus hboundminus ⊢
  calc ‖2 * f z - (f (z + (lam : ℂ) * I) + f (z - (lam : ℂ) * I))‖
      = ‖(f z - f (z + (lam : ℂ) * I)) + (f z - f (z - (lam : ℂ) * I))‖ := by ring_nf
    _ ≤ ‖f z - f (z + (lam : ℂ) * I)‖ + ‖f z - f (z - (lam : ℂ) * I)‖ := norm_add_le _ _
    _ < ε := by linarith [hboundplus, hboundminus]

/-- `Xi_line` real-rooted ⟹ RH (the affine substitution, as in `rh_of_realRootedApprox`). -/
theorem rh_of_Xi_line_realRooted (h : ∀ z : ℂ, Xi_line z = 0 → z.im = 0) :
    RiemannHypothesis.RiemannHypothesis := by
  intro ρ hρ
  obtain ⟨hζ, hre0, hre1⟩ := hρ
  have hξ : RiemannHypothesis.Xi.xi ρ = 0 :=
    (RiemannHypothesis.Xi.xi_zero_iff ρ).mpr ⟨hζ, hre0, hre1⟩
  have hXiline : Xi_line (-I * (ρ - 1 / 2)) = 0 := by
    unfold Xi_line
    rw [affine_inverse]
    exact hξ
  have htim := h _ hXiline
  rw [affine_inverse_im] at htim
  linarith

/-- **THE WAVE DOOR.** If `ξ(s − a) + ξ(s + a)` has all its zeros on `Re s = ½` for every `a > 0`, then RH. -/
theorem rh_of_waveAvg_realRooted_all
    (h : ∀ a : ℝ, 0 < a → ∀ z : ℂ, waveAvg a Xi_line z = 0 → z.im = 0) :
    RiemannHypothesis.RiemannHypothesis := by
  apply rh_of_Xi_line_realRooted
  intro z hz
  have hg0 : (fun w => 2 * Xi_line w) ≠ 0 := by
    intro h0
    exact Xi_line_ne_zero (funext fun w => by
      have := congrFun h0 w
      simpa using this)
  have hz0 : (fun w => 2 * Xi_line w) z = 0 := by simp [hz]
  exact RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit
    (f := fun n => waveAvg (1 / ((n : ℝ) + 1)) Xi_line)
    (g := fun w => 2 * Xi_line w)
    (fun n => waveAvg_differentiable _ Xi_line_differentiable)
    (Xi_line_differentiable.const_mul 2)
    (Filter.Eventually.of_forall (fun n => h _ (by positivity)))
    (waveAvg_tendsto_two Xi_line_differentiable)
    hg0
    hz0

/-! ## de Bruijn's Theorem 3, disc-free case (`λ ≥ Δ`), on real polynomials -/

/-- **de Bruijn's Lemma 1, one conjugate pair.** For `r = a + ib`, `z = x + iy`, `λ ≥ |b|`, `y > 0`:
`|z + iλ − r|²|z + iλ − r̄|² − |z − iλ − r|²|z − iλ − r̄|² = 8yλ((x − a)² + y² + λ² − b²) > 0`. -/
theorem pair_norm_sq_diff (z r : ℂ) (lam : ℝ) :
    normSq (z + lam * I - r) * normSq (z + lam * I - (starRingEnd ℂ) r)
      - normSq (z - lam * I - r) * normSq (z - lam * I - (starRingEnd ℂ) r)
      = 8 * z.im * lam * ((z.re - r.re) ^ 2 + z.im ^ 2 + lam ^ 2 - r.im ^ 2) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Multiset product version of the strict rearrangement inequality: a pointwise-nonnegative,
pointwise-strictly-smaller family, compared against a pointwise-strictly-positive family, gives a
strict product inequality (needs only `f ≥ 0`, not `f > 0`, unlike the Mathlib `GroupWithZero`
lemma `Multiset.prod_map_lt_prod_map`, since here the smaller side can vanish at isolated roots). -/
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

/-- If two complex numbers sum to zero they have equal `normSq` (one is minus the other). -/
private theorem normSq_eq_of_sum_eq_zero {a b : ℂ} (h : a + b = 0) : normSq a = normSq b := by
  have : a = -b := by linear_combination h
  rw [this, Complex.normSq_neg]

/-- **de Bruijn's Theorem 3 (disc-free case).** A real polynomial `P` with all complex roots in `|Im| ≤ Δ` and `λ ≥ Δ`:
`P(z + iλ) + P(z − iλ)` has only real zeros. (Roots of a real polynomial pair with their conjugates; `pair_norm_sq_diff`
makes `|P(z+iλ)| > |P(z−iλ)|` for `Im z > 0`, and symmetrically for `Im z < 0`.) -/
theorem real_poly_waveAvg_realRooted (P : ℝ[X]) (hP : P ≠ 0) (Δ lam : ℝ) (hΔ : 0 ≤ Δ) (hlam : Δ ≤ lam)
    (hroots : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ) :
    ∀ z : ℂ, aeval (z + (lam : ℂ) * I) P + aeval (z - (lam : ℂ) * I) P = 0 → z.im = 0 := by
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
    rcases eq_or_lt_of_le (hΔ.trans hlam) with hlam0 | hlampos
    · intro z hz
      have hΔ0 : Δ = 0 := le_antisymm (hlam0 ▸ hlam) hΔ
      rw [← hlam0] at hz
      simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at hz
      have hx0 : aeval z P = 0 := by
        have h2 : (2 : ℂ) * aeval z P = 0 := by linear_combination hz
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have habs := hroots z hx0
      rw [hΔ0] at habs
      exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    · have hQrootsim : ∀ r ∈ Q.roots, r.im ^ 2 ≤ lam ^ 2 := by
        intro r hr
        have hreval : Q.eval r = 0 := (Polynomial.mem_roots hQne).mp hr
        have hPeval : aeval r P = 0 := by rw [haeval]; exact hreval
        have habsle : |r.im| ≤ lam := (hroots r hPeval).trans hlam
        nlinarith [sq_abs r.im, abs_nonneg r.im]
      have keyPos : ∀ z : ℂ, 0 < z.im →
          normSq (Q.eval (z - (lam : ℂ) * I)) < normSq (Q.eval (z + (lam : ℂ) * I)) := by
        intro z hzim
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
          have hrim : r.im ^ 2 ≤ lam ^ 2 := hQrootsim r hr
          have hne1 : z + (lam : ℂ) * I - r ≠ 0 := by
            intro heq
            have him : (z + (lam : ℂ) * I).im = r.im := by rw [sub_eq_zero] at heq; rw [heq]
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im] at him
            nlinarith [him, hzim, hrim]
          have hne2 : z + (lam : ℂ) * I - (starRingEnd ℂ) r ≠ 0 := by
            intro heq
            have him : (z + (lam : ℂ) * I).im = ((starRingEnd ℂ) r).im := by
              rw [sub_eq_zero] at heq; rw [heq]
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.conj_im] at him
            nlinarith [him, hzim, hrim]
          exact mul_pos (normSq_pos.mpr hne1) (normSq_pos.mpr hne2)
        have hpt : ∀ r ∈ Q.roots,
            normSq (z - (lam : ℂ) * I - r) * normSq (z - (lam : ℂ) * I - (starRingEnd ℂ) r)
              < normSq (z + (lam : ℂ) * I - r) * normSq (z + (lam : ℂ) * I - (starRingEnd ℂ) r) := by
          intro r hr
          have heq := pair_norm_sq_diff z r lam
          have hrim : r.im ^ 2 ≤ lam ^ 2 := hQrootsim r hr
          have hparen_pos : 0 < (z.re - r.re) ^ 2 + z.im ^ 2 + lam ^ 2 - r.im ^ 2 := by
            nlinarith [sq_nonneg (z.re - r.re), pow_pos hzim 2, hrim]
          have hcoeff_pos : 0 < 8 * z.im * lam * ((z.re - r.re) ^ 2 + z.im ^ 2 + lam ^ 2 - r.im ^ 2) := by
            have h8 : (0 : ℝ) < 8 := by norm_num
            exact mul_pos (mul_pos (mul_pos h8 hzim) hlampos) hparen_pos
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
      rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
      · exfalso
        set z' := (starRingEnd ℂ) z with hz'def
        have hz'im : 0 < z'.im := by
          rw [hz'def, Complex.conj_im]; linarith
        have hk := keyPos z' hz'im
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
      · exact hzero
      · exfalso
        have hk := keyPos z hpos
        have heqnormSq : normSq (Q.eval (z + (lam : ℂ) * I)) = normSq (Q.eval (z - (lam : ℂ) * I)) := by
          apply normSq_eq_of_sum_eq_zero
          rw [← haeval, ← haeval]; exact hz
        linarith

/-! ## The strip class and the two endpoints -/

/-- **The strip class**: locally uniform limits of REAL polynomials with all roots in `|Im| ≤ Δ`. At `Δ = 0` this is
(the real-coefficient form of) `RealRootedApprox`. -/
def StripApprox (Δ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ p : ℕ → ℝ[X],
    (∀ k, ∀ z : ℂ, aeval z (p k) = 0 → |z.im| ≤ Δ) ∧
    TendstoLocallyUniformly (fun k z => aeval z (p k)) f atTop

/-- A real polynomial, evaluated via `aeval` in `ℂ`, is an entire function of the complex argument
(it is the complex evaluation of the coefficientwise-real-to-complex map of the polynomial). -/
private theorem aeval_poly_differentiable (q : ℝ[X]) : Differentiable ℂ (fun z : ℂ => aeval z q) := by
  have heq : (fun z : ℂ => aeval z q) = fun z => (q.map (algebraMap ℝ ℂ)).eval z := by
    funext z
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  exact (q.map (algebraMap ℝ ℂ)).differentiable

/-- **A fixed complex translation preserves locally uniform convergence.** -/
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

/-- **Theorem 3 on the class**: `StripApprox Δ f`, `λ ≥ Δ` ⟹ `waveAvg λ f` is real-rooted (translates of the
approximants converge locally uniformly to the translates of `f`; Hurwitz; `f ≠ 0` needed). -/
theorem waveAvg_realRooted_of_stripApprox {Δ lam : ℝ} (hΔ : 0 ≤ Δ) (hlam : Δ ≤ lam) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : waveAvg lam f ≠ 0) (h : StripApprox Δ f) :
    ∀ z : ℂ, waveAvg lam f z = 0 → z.im = 0 := by
  obtain ⟨p, hroots, hconv⟩ := h
  have hpk_ne : ∀ k, p k ≠ 0 := by
    intro k hpk0
    have hzero : aeval (((Δ + 1 : ℝ) : ℂ) * I) (p k) = 0 := by rw [hpk0]; simp
    have hbound := hroots k _ hzero
    have him : (((Δ + 1 : ℝ) : ℂ) * I).im = Δ + 1 := by simp [Complex.mul_im]
    rw [him, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Δ + 1)] at hbound
    linarith
  have hqreal : ∀ k, ∀ z : ℂ, waveAvg lam (fun z => aeval z (p k)) z = 0 → z.im = 0 :=
    fun k => real_poly_waveAvg_realRooted (p k) (hpk_ne k) Δ lam hΔ hlam (hroots k)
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
  exact RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit
    hqdiff (waveAvg_differentiable lam hf) (Filter.Eventually.of_forall hqreal) hqconv hf0 hz

/-- **de Bruijn (7.4), modulo the strip class**: if `Xi_line` is a limit of real polynomials with roots in `|Im| ≤ ½`
(true by Hadamard's factorisation and `0 < Re ρ < 1`, not proved here), then `ξ(s − ½) + ξ(s + ½)` has all its zeros on
`Re s = ½`. -/
theorem deBruijn_seven_four_of_stripApprox (h : StripApprox (1 / 2) Xi_line)
    (h0 : waveAvg (1 / 2) Xi_line ≠ 0) :
    ∀ z : ℂ, waveAvg (1 / 2) Xi_line z = 0 → z.im = 0 :=
  waveAvg_realRooted_of_stripApprox (by norm_num) le_rfl Xi_line_differentiable h0 h

/-- **The other endpoint, on the class**: `StripApprox 0 f` (real-rooted approximants) ⟹ `waveAvg a f` real-rooted for
every `a ≥ 0`. So on the class, RH-at-`a = 0` propagates to every `a`; the door above is the converse. -/
theorem waveAvg_realRooted_of_realRooted_class {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : StripApprox 0 f)
    (a : ℝ) (ha : 0 ≤ a) (h0 : waveAvg a f ≠ 0) :
    ∀ z : ℂ, waveAvg a f z = 0 → z.im = 0 :=
  waveAvg_realRooted_of_stripApprox le_rfl ha hf h0 h

end

end RHClose.WaveDoor
