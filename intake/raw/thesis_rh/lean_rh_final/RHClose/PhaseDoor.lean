/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.DeBruijnStrip

/-!
# RHClose.PhaseDoor — de Bruijn's Theorems 3, 4, 5 with a unit phase, on the strip class; the strong universal factors `i sinh`, `cosh − c` (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Source:** de Bruijn 1950 (`Refs/papers/debruijn1950.md` §2–3, §6). Theorem 3: for a real polynomial with roots in `|Im| ≤ Δ`, `λ > 0`,
`ξ ≠ 0`, the roots of `ξ f(z+iλ) + ξ* f(z−iλ)` lie in `S = ℝ ∪ ⋃ discs`; the proof only compares `|f(z+iλ)|` with `|f(z−iλ)|`, so a
unit phase `ξ` costs nothing (`WaveDoor`/`DeBruijnBudget` did `ξ = 1`). Theorem 4: `u^{−N}φ(u²) = α∏(ξ_k u + ξ_k* u^{−1})` for `φ` with
roots on `|u| = 1`, so the operator `Σ a_k f(z + (2k−N)iλ)` is `N` single-phase steps and (Theorem 5) shrinks `Δ²` by `Nλ²`. The strong
universal factors of his §6 proof of Theorem 26: `i sinh λt` (one step, phase `i`) and `cosh λt − a`, `|a| ≤ 1` (two steps of size `λ/2`
with phases `e^{±iθ/2}`, `cos θ = −a`… sign conventions checked below), each real-symmetric.

**Kernel picture:** multiplying the kernel `K(u)` of `f(z) = ∫K(u)cos(zu)du` by `ξe^{au} + ξ̄e^{−au}` is the operator `phaseAvg ξ a` on the
transform (`DeBruijnStrip.waveAvg_Hcosh` is the case `ξ = 1`). This file is the general operator algebra on the class; `DeBruijnBudget`'s
Theorems 26–27 need it plus de Bruijn's Lemma 3 (uniform strip; asymptotics) — the latter is NOT here.

**Stands on:** `RHClose/WaveDoor.lean` (`waveAvg`, `StripApprox`, `pair_norm_sq_diff`), `RHClose/DeBruijnBudget.lean`
(`real_poly_waveAvg_strip`, private multiset machinery to copy), `RHClose/DeBruijnStrip.lean` (`stripApprox_waveAvg`'s conjugation-extraction
of the real polynomial — copy), `RHClose/StripApproxAlgebra.lean`, Mathlib `Complex.norm_eq_one_iff`-type facts, `Real.arccos`.
Searched (2026-09-05): `universal factor`, `Hermite.*Biehler`, `phase.*root`, `shift operator.*root` — none in any corpus beyond our own.
-/

namespace RHClose.PhaseDoor

open Complex Filter Topology Polynomial
open RiemannHypothesis.LeeYangBridge RHClose.WaveDoor RHClose.StripApproxAlgebra RHClose.DeBruijnBudget RHClose.DeBruijnStrip

noncomputable section

/-! ## §1 The phase operator -/

/-- `phaseAvg ξ a f z = ξ f(z + ia) + ξ̄ f(z − ia)`. For `ξ = 1` this is `waveAvg a f`. -/
def phaseAvg (ξ : ℂ) (a : ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => ξ * f (z + (a : ℂ) * I) + (starRingEnd ℂ) ξ * f (z - (a : ℂ) * I)

theorem phaseAvg_one (a : ℝ) (f : ℂ → ℂ) : phaseAvg 1 a f = waveAvg a f := by
  funext z; simp [phaseAvg, waveAvg]

theorem phaseAvg_differentiable (ξ : ℂ) (a : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (phaseAvg ξ a f) := by
  unfold phaseAvg
  exact ((hf.comp (differentiable_id.add_const _)).const_mul ξ).add
    ((hf.comp (differentiable_id.sub_const _)).const_mul ((starRingEnd ℂ) ξ))

/-- Two phase operators commute (shifts commute). -/
theorem phaseAvg_comm (ξ η : ℂ) (a b : ℝ) (f : ℂ → ℂ) :
    phaseAvg ξ a (phaseAvg η b f) = phaseAvg η b (phaseAvg ξ a f) := by
  funext z
  simp only [phaseAvg]
  have h1 : z + (b : ℂ) * I + (a : ℂ) * I = z + (a : ℂ) * I + (b : ℂ) * I := by ring
  have h2 : z + (b : ℂ) * I - (a : ℂ) * I = z - (a : ℂ) * I + (b : ℂ) * I := by ring
  have h3 : z - (b : ℂ) * I + (a : ℂ) * I = z + (a : ℂ) * I - (b : ℂ) * I := by ring
  have h4 : z - (b : ℂ) * I - (a : ℂ) * I = z - (a : ℂ) * I - (b : ℂ) * I := by ring
  rw [h1, h2, h3, h4]
  ring

/-! ## §2 Theorems 3 and 5 with a unit phase, on real polynomials -/

/-- Multiset product version of the strict rearrangement inequality (copied as a private helper
from `RHClose.WaveDoor.multiset_prod_lt_of_pos_lt`/`RHClose.DeBruijnBudget.multiset_prod_lt_of_pos_lt`,
private in both). -/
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

/-- If `ξ*A + ξ̄*B = 0` and `‖ξ‖ = 1`, then `normSq A = normSq B` (`ξA = −ξ̄B`, take norms: `‖ξ‖‖A‖ = ‖ξ̄‖‖B‖`). -/
private theorem normSq_eq_of_phase_sum_eq_zero {ξ A B : ℂ} (hξ : ‖ξ‖ = 1)
    (h : ξ * A + (starRingEnd ℂ) ξ * B = 0) : normSq A = normSq B := by
  have hA : ξ * A = -((starRingEnd ℂ) ξ * B) := by linear_combination h
  have hnorm : ‖ξ * A‖ = ‖(starRingEnd ℂ) ξ * B‖ := by rw [hA, norm_neg]
  rw [norm_mul, norm_mul, Complex.norm_conj, hξ, one_mul, one_mul] at hnorm
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]

/-- **The corrected form of Theorem 3/5 with a unit phase** (private): the extra disjunctive hypothesis `hne`
rules out the one genuine degeneracy of the literal statement below — a nonzero CONSTANT `P` together with a
PURELY IMAGINARY unit `ξ` (`ξ + ξ̄ = 0`) makes `ξ P(z+i·lam) + ξ̄ P(z−i·lam)` the identically-zero function of `z`
(both terms equal the same constant, and `ξ+ξ̄` annihilates it), so the hypothesis of the public
`real_poly_phaseAvg_strip` below is satisfied by EVERY `z`, forcing the false conclusion `∀ z, |z.im| ≤ ρ`. Away
from that one degeneracy (`P` non-constant, or `ξ+ξ̄ ≠ 0`) the argument is identical to
`RHClose.DeBruijnBudget.real_poly_waveAvg_strip`, with `normSq_eq_of_phase_sum_eq_zero` replacing
`normSq_eq_of_sum_eq_zero` at the one place the hypothesis is used. -/
private theorem real_poly_phaseAvg_strip_aux (P : ℝ[X]) (hP : P ≠ 0) (Δ lam : ℝ) (hlam : 0 < lam) (hΔ : lam ≤ Δ)
    (hroots : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ) (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hne : P.natDegree ≠ 0 ∨ ξ + (starRingEnd ℂ) ξ ≠ 0) :
    ∀ z : ℂ, ξ * aeval (z + (lam : ℂ) * I) P + (starRingEnd ℂ) ξ * aeval (z - (lam : ℂ) * I) P = 0 →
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
    have hQPdeg : Q.natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ) P
    have hPdeg0 : P.natDegree = 0 := by rw [← hQPdeg]; exact hdeg0
    have hReNe : ξ + (starRingEnd ℂ) ξ ≠ 0 := hne.resolve_left (fun h => h hPdeg0)
    intro z hz
    exfalso
    rw [haeval, haeval, hQeval_const, hQeval_const] at hz
    have hcne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have h2 : (ξ + (starRingEnd ℂ) ξ) * Q.leadingCoeff = 0 := by linear_combination hz
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hReNe h3
    · exact hcne h3
  · have hdegpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hdeg0
    have hne' : Q.roots ≠ 0 := by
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
        have heq := RHClose.WaveDoor.pair_norm_sq_diff z r lam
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
      have hprodlt := multiset_prod_lt_of_pos_lt Q.roots hne'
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
        apply normSq_eq_of_phase_sum_eq_zero hξ
        rw [← haeval, ← haeval]; exact hz
      linarith
    · rw [hzero] at hgt
      simp only [abs_zero] at hgt
      linarith [hρnonneg]
    · have hk := keyPos z hpos hzcond
      have heqnormSq : normSq (Q.eval (z + (lam : ℂ) * I)) = normSq (Q.eval (z - (lam : ℂ) * I)) := by
        apply normSq_eq_of_phase_sum_eq_zero hξ
        rw [← haeval, ← haeval]; exact hz
      linarith

/-- **Theorem 3/5 with a unit phase.** `P` real with roots in `|Im| ≤ Δ`, `0 < lam ≤ Δ`, `‖ξ‖ = 1`: the roots of
`ξ P(z + i·lam) + ξ̄ P(z − i·lam)` lie in `|Im z| ≤ √(Δ² − lam²)`. (A zero forces `|P(z+i·lam)| = |P(z−i·lam)|`, which
`pair_norm_sq_diff` forbids outside the strip.) Statement corrected 2026-09-05: the hypothesis `P.natDegree ≠ 0 ∨ ξ + ξ̄ ≠ 0`
excludes the degenerate case (constant `P`, `ξ` purely imaginary) where the phase sum vanishes identically — found by the filler. -/
theorem real_poly_phaseAvg_strip (P : ℝ[X]) (hP : P ≠ 0) (Δ lam : ℝ) (hlam : 0 < lam) (hΔ : lam ≤ Δ)
    (hroots : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ) (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hne : P.natDegree ≠ 0 ∨ ξ + (starRingEnd ℂ) ξ ≠ 0) :
    ∀ z : ℂ, ξ * aeval (z + (lam : ℂ) * I) P + (starRingEnd ℂ) ξ * aeval (z - (lam : ℂ) * I) P = 0 →
      |z.im| ≤ Real.sqrt (Δ ^ 2 - lam ^ 2) :=
  real_poly_phaseAvg_strip_aux P hP Δ lam hlam hΔ hroots ξ hξ hne

/-- The disc-free case: `Δ ≤ lam` gives real roots. (Statement corrected 2026-09-05: `0 < lam` and the non-degeneracy disjunct added.) -/
theorem real_poly_phaseAvg_realRooted (P : ℝ[X]) (hP : P ≠ 0) (Δ lam : ℝ) (hΔ : 0 ≤ Δ) (hlam0 : 0 < lam) (hlam : Δ ≤ lam)
    (hroots : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ) (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hne : P.natDegree ≠ 0 ∨ ξ + (starRingEnd ℂ) ξ ≠ 0) :
    ∀ z : ℂ, ξ * aeval (z + (lam : ℂ) * I) P + (starRingEnd ℂ) ξ * aeval (z - (lam : ℂ) * I) P = 0 →
      z.im = 0 := by
  intro z hz
  have h := real_poly_phaseAvg_strip_aux P hP lam lam hlam0 le_rfl
    (fun w hw => le_trans (hroots w hw) hlam) ξ hξ hne z hz
  rw [sub_self, Real.sqrt_zero] at h
  exact abs_nonpos_iff.mp h

/-! ## §3 On the class -/

/-- **A conjugation-invariant complex polynomial is the image of a real one** (copied as a private helper
from `RHClose.DeBruijnStrip.exists_real_of_conj_inv`, private there). -/
private theorem exists_real_of_conj_inv {R : ℂ[X]} (hR : R.map (starRingEnd ℂ) = R) :
    ∃ S : ℝ[X], S.map (algebraMap ℝ ℂ) = R := by
  classical
  set S : ℝ[X] := ∑ k ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff k).re * Polynomial.X ^ k
    with hSdef
  refine ⟨S, ?_⟩
  apply Polynomial.ext
  intro j
  have hScoeff : S.coeff j = (R.coeff j).re := by
    rw [hSdef, Polynomial.finset_sum_coeff]
    by_cases hj : j ∈ Finset.range (R.natDegree + 1)
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hkj
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
      · intro hnj
        exact absurd hj hnj
    · have hjdeg : R.natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      have hzero : R.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hjdeg
      rw [hzero]
      simp only [Complex.zero_re]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := by
        intro hkj'
        rw [hkj'] at hk
        exact hj hk
      have hjk : j ≠ k := Ne.symm hkj
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk]
  rw [Polynomial.coeff_map, hScoeff, Complex.coe_algebraMap]
  have hconjcoeff : (starRingEnd ℂ) (R.coeff j) = R.coeff j := by
    have h := congrArg (fun p : ℂ[X] => p.coeff j) hR
    simp only [Polynomial.coeff_map] at h
    exact h
  exact Complex.conj_eq_iff_re.mp hconjcoeff

/-- A fixed complex translation preserves locally uniform convergence (copied as a private helper, private in
every other file that has it). -/
private theorem tendstoLocallyUniformly_translate_local {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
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

/-- Multiplying a locally uniformly convergent sequence by a FIXED complex constant preserves locally
uniform convergence to the same constant times the limit (the phase weights `ξ`, `ξ̄` are constants, not
varying with `k`, so this elementary `ε/‖c‖` argument suffices — no need for the boundedness machinery
`StripApproxAlgebra.stripApprox_mul` needs for two VARYING sequences). -/
private theorem tendstoLocallyUniformly_const_mul_local {c : ℂ} {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hG : TendstoLocallyUniformly G g atTop) :
    TendstoLocallyUniformly (fun k z => c * G k z) (fun z => c * g z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hG
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hGK := hG K hK
  rw [Metric.tendstoUniformlyOn_iff] at hGK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    filter_upwards with k z _
    simpa using hε
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hev := hGK (ε / ‖c‖) (by positivity)
    filter_upwards [hev] with k hk z hzK
    have hk' := hk z hzK
    rw [dist_eq_norm] at hk' ⊢
    calc ‖c * g z - c * G k z‖ = ‖c‖ * ‖g z - G k z‖ := by rw [← mul_sub, norm_mul]
      _ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left hk' hcpos
      _ = ε := by field_simp

/-- `fun k z => c k * z → 0` locally uniformly whenever `‖c k‖ → 0` (a real-coefficient perturbation shrinking
to `0`, bounded on each compact `K` by `‖c k‖ * (sup ‖·‖ on K)`). Used to absorb the one degenerate index where
the honest phase-combination polynomial collapses to `0` (see `stripApprox_phaseAvg` below) into a harmless
`o(1)` correction that does not disturb the limit. -/
private theorem tendstoLocallyUniformly_coeff_mul_id_zero_local {c : ℕ → ℂ}
    (hc : Filter.Tendsto (fun k => ‖c k‖) atTop (nhds 0)) :
    TendstoLocallyUniformly (fun k z => c k * z) (fun _ => 0) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R0 : ℝ := max R 0 with hR0def
  have hR0nonneg : 0 ≤ R0 := le_max_right _ _
  have hKR0 : K ⊆ Metric.closedBall (0 : ℂ) R0 :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hev : ∀ᶠ k in atTop, ‖c k‖ * (R0 + 1) < ε := by
    have hten : Tendsto (fun k => ‖c k‖ * (R0 + 1)) atTop (nhds (0 * (R0 + 1))) := hc.mul_const (R0 + 1)
    rw [zero_mul] at hten
    exact hten.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with k hk z hzK
  have hzR0 : ‖z‖ ≤ R0 := by
    have hmem := hKR0 hzK
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  rw [dist_eq_norm]
  simp only [zero_sub, norm_neg]
  calc ‖c k * z‖ = ‖c k‖ * ‖z‖ := norm_mul _ _
    _ ≤ ‖c k‖ * R0 := mul_le_mul_of_nonneg_left hzR0 (norm_nonneg _)
    _ ≤ ‖c k‖ * (R0 + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < ε := hk

/-- **Theorem 5 on the class, with a unit phase.** -/
theorem stripApprox_phaseAvg (ξ : ℂ) (hξ : ‖ξ‖ = 1) {Δ a : ℝ} (ha : 0 < a) (haΔ : a ≤ Δ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : StripApprox Δ f) :
    StripApprox (Real.sqrt (Δ ^ 2 - a ^ 2)) (phaseAvg ξ a f) := by
  classical
  obtain ⟨p, hroots, hconv⟩ := h
  have hpk_ne : ∀ k, p k ≠ 0 := by
    intro k hpk0
    have hzero : aeval (((Δ + 1 : ℝ) : ℂ) * I) (p k) = 0 := by rw [hpk0]; simp
    have hbound := hroots k _ hzero
    have him : (((Δ + 1 : ℝ) : ℂ) * I).im = Δ + 1 := by simp [Complex.mul_im]
    rw [him, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Δ + 1)] at hbound
    linarith
  set Q : ℕ → ℂ[X] := fun k => (p k).map (algebraMap ℝ ℂ) with hQdef
  have haevalQ : ∀ k w, aeval w (p k) = (Q k).eval w := fun k w => by
    rw [hQdef]; dsimp only; rw [Polynomial.aeval_def, Polynomial.eval_map]
  have hQconjmap : ∀ k, (Q k).map (starRingEnd ℂ) = Q k := by
    intro k
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp [Complex.conj_ofReal]
    rw [hQdef]; dsimp only
    rw [Polynomial.map_map, hcomp]
  set R : ℕ → ℂ[X] := fun k =>
      Polynomial.C ξ * (Q k).comp (X + C ((a : ℂ) * I))
        + Polynomial.C ((starRingEnd ℂ) ξ) * (Q k).comp (X - C ((a : ℂ) * I))
    with hRdef
  have hmapplusI : (X + C ((a : ℂ) * I)).map (starRingEnd ℂ) = X - C ((a : ℂ) * I) := by
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have hconj : (starRingEnd ℂ) ((a : ℂ) * I) = -((a : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, Polynomial.C_neg, sub_eq_add_neg]
  have hmapminusI : (X - C ((a : ℂ) * I)).map (starRingEnd ℂ) = X + C ((a : ℂ) * I) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hconj : (starRingEnd ℂ) ((a : ℂ) * I) = -((a : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, Polynomial.C_neg, sub_neg_eq_add]
  have hRconj : ∀ k, (R k).map (starRingEnd ℂ) = R k := by
    intro k
    rw [hRdef]; dsimp only
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_comp, Polynomial.map_comp, hQconjmap, hmapplusI, hmapminusI, Complex.conj_conj]
    ring
  choose q hq using fun k => exists_real_of_conj_inv (hRconj k)
  have hqeval : ∀ k z, aeval z (q k) =
      ξ * aeval (z + (a : ℂ) * I) (p k) + (starRingEnd ℂ) ξ * aeval (z - (a : ℂ) * I) (p k) := by
    intro k z
    have h1 : aeval z (q k) = (R k).eval z := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq k]
    rw [h1, hRdef]
    dsimp only
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_comp]
    have hXaI : (X + C ((a : ℂ) * I)).eval z = z + (a : ℂ) * I := by simp
    have hXmaI : (X - C ((a : ℂ) * I)).eval z = z - (a : ℂ) * I := by simp
    rw [hXaI, hXmaI, ← haevalQ k (z + (a : ℂ) * I), ← haevalQ k (z - (a : ℂ) * I)]
  -- The one degenerate index: `p k` a nonzero real constant AND `ξ + ξ̄ = 0` collapses the honest
  -- combination `q k` to the literal zero real polynomial (see `hzero_qk` below), which cannot be a
  -- valid witness (its "roots" are all of `ℂ`). Replace it there by a harmless single-real-root
  -- polynomial `C(1/(k+1))·X`, whose contribution to the VALUE vanishes in the limit.
  set q' : ℕ → ℝ[X] := fun k =>
      if (p k).natDegree = 0 ∧ ξ + (starRingEnd ℂ) ξ = 0
      then Polynomial.C (1 / ((k : ℝ) + 1)) * Polynomial.X
      else q k
    with hq'def
  have hq'roots : ∀ k, ∀ z : ℂ, aeval z (q' k) = 0 → |z.im| ≤ Real.sqrt (Δ ^ 2 - a ^ 2) := by
    intro k z hz
    by_cases hbk : (p k).natDegree = 0 ∧ ξ + (starRingEnd ℂ) ξ = 0
    · rw [hq'def] at hz
      dsimp only at hz
      rw [if_pos hbk] at hz
      have haeval' : aeval z (Polynomial.C (1 / ((k : ℝ) + 1)) * Polynomial.X)
          = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z := by
        simp [aeval_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      rw [haeval'] at hz
      have hcne : ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
        have : (1 / ((k : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      have hz0 : z = 0 := (mul_eq_zero.mp hz).resolve_left hcne
      rw [hz0]
      simp only [Complex.zero_im, abs_zero]
      exact Real.sqrt_nonneg _
    · rw [hq'def] at hz
      dsimp only at hz
      rw [if_neg hbk] at hz
      have hne_k : (p k).natDegree ≠ 0 ∨ ξ + (starRingEnd ℂ) ξ ≠ 0 := not_and_or.mp hbk
      have hzeq : ξ * aeval (z + (a : ℂ) * I) (p k) + (starRingEnd ℂ) ξ * aeval (z - (a : ℂ) * I) (p k) = 0 := by
        rw [← hqeval k z]; exact hz
      exact real_poly_phaseAvg_strip_aux (p k) (hpk_ne k) Δ a ha haΔ (hroots k) ξ hξ hne_k z hzeq
  have hconv1 : TendstoLocallyUniformly (fun k z => aeval (z + (a : ℂ) * I) (p k))
      (fun z => f (z + (a : ℂ) * I)) atTop :=
    tendstoLocallyUniformly_translate_local hconv ((a : ℂ) * I)
  have hconv2 : TendstoLocallyUniformly (fun k z => aeval (z - (a : ℂ) * I) (p k))
      (fun z => f (z - (a : ℂ) * I)) atTop := by
    have := tendstoLocallyUniformly_translate_local hconv (-(a : ℂ) * I)
    simpa [sub_eq_add_neg] using this
  have hconv1' : TendstoLocallyUniformly (fun k z => ξ * aeval (z + (a : ℂ) * I) (p k))
      (fun z => ξ * f (z + (a : ℂ) * I)) atTop :=
    tendstoLocallyUniformly_const_mul_local hconv1
  have hconv2' : TendstoLocallyUniformly (fun k z => (starRingEnd ℂ) ξ * aeval (z - (a : ℂ) * I) (p k))
      (fun z => (starRingEnd ℂ) ξ * f (z - (a : ℂ) * I)) atTop :=
    tendstoLocallyUniformly_const_mul_local hconv2
  have hqhonest_conv : TendstoLocallyUniformly (fun k z => aeval z (q k)) (phaseAvg ξ a f) atTop := by
    have hsum : TendstoLocallyUniformly
        (fun (k : ℕ) (z : ℂ) => ξ * aeval (z + (a : ℂ) * I) (p k)
          + (starRingEnd ℂ) ξ * aeval (z - (a : ℂ) * I) (p k))
        (fun z : ℂ => ξ * f (z + (a : ℂ) * I) + (starRingEnd ℂ) ξ * f (z - (a : ℂ) * I)) atTop :=
      hconv1'.add hconv2'
    have heq : (fun (k : ℕ) (z : ℂ) => ξ * aeval (z + (a : ℂ) * I) (p k)
        + (starRingEnd ℂ) ξ * aeval (z - (a : ℂ) * I) (p k))
        = fun k z => aeval z (q k) := by
      funext k z; exact (hqeval k z).symm
    rw [heq] at hsum
    show TendstoLocallyUniformly (fun k z => aeval z (q k)) (phaseAvg ξ a f) atTop
    unfold phaseAvg
    exact hsum
  have hbound : ∀ (k : ℕ) (z : ℂ), aeval z (q' k) - aeval z (q k)
      = (if (p k).natDegree = 0 ∧ ξ + (starRingEnd ℂ) ξ = 0 then ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) else 0) * z := by
    intro k z
    by_cases hbk : (p k).natDegree = 0 ∧ ξ + (starRingEnd ℂ) ξ = 0
    · rw [hq'def]; dsimp only; rw [if_pos hbk, if_pos hbk]
      have haeval' : aeval z (Polynomial.C (1 / ((k : ℝ) + 1)) * Polynomial.X)
          = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z := by
        simp [aeval_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      have hpkC : p k = Polynomial.C ((p k).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hbk.1
      have haevalconst : ∀ w : ℂ, aeval w (p k) = (((p k).coeff 0 : ℝ) : ℂ) := by
        intro w
        conv_lhs => rw [hpkC]
        simp [aeval_C, Complex.coe_algebraMap]
      have hzero_qk : aeval z (q k) = 0 := by
        rw [hqeval k z, haevalconst, haevalconst]
        have hcomb : ξ * (((p k).coeff 0 : ℝ) : ℂ) + (starRingEnd ℂ) ξ * (((p k).coeff 0 : ℝ) : ℂ)
            = (ξ + (starRingEnd ℂ) ξ) * (((p k).coeff 0 : ℝ) : ℂ) := by ring
        rw [hcomb, hbk.2, zero_mul]
      rw [haeval', hzero_qk]
      ring
    · rw [hq'def]; dsimp only; rw [if_neg hbk, if_neg hbk]
      ring
  have hcbound : ∀ k : ℕ, ‖(if (p k).natDegree = 0 ∧ ξ + (starRingEnd ℂ) ξ = 0
      then ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) else 0)‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    by_cases hbk : (p k).natDegree = 0 ∧ ξ + (starRingEnd ℂ) ξ = 0
    · rw [if_pos hbk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [if_neg hbk]; simp; positivity
  have hdiscrepancy : TendstoLocallyUniformly (fun (k : ℕ) (z : ℂ) => aeval z (q' k) - aeval z (q k))
      (fun _ : ℂ => (0 : ℂ)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨Rrad, hRrad⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    set R0 : ℝ := max Rrad 0 with hR0def
    have hR0nonneg : 0 ≤ R0 := le_max_right _ _
    have hKR0 : K ⊆ Metric.closedBall (0 : ℂ) R0 :=
      hRrad.trans (Metric.closedBall_subset_closedBall (le_max_left Rrad 0))
    have hev : ∀ᶠ k : ℕ in atTop, (1 / ((k : ℝ) + 1)) * (R0 + 1) < ε := by
      have hten : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) * (R0 + 1)) atTop (nhds (0 * (R0 + 1))) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (R0 + 1)
      rw [zero_mul] at hten
      exact hten.eventually (isOpen_Iio.mem_nhds hε)
    filter_upwards [hev] with k hk z hzK
    have hzR0 : ‖z‖ ≤ R0 := by
      have hmem := hKR0 hzK
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    rw [dist_eq_norm]
    simp only [zero_sub, norm_neg]
    rw [hbound k z]
    calc ‖(if (p k).natDegree = 0 ∧ ξ + (starRingEnd ℂ) ξ = 0
          then ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) else 0) * z‖
        ≤ (1 / ((k : ℝ) + 1)) * ‖z‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hcbound k) (norm_nonneg _)
      _ ≤ (1 / ((k : ℝ) + 1)) * R0 := mul_le_mul_of_nonneg_left hzR0 (by positivity)
      _ ≤ (1 / ((k : ℝ) + 1)) * (R0 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < ε := hk
  have hqfinal_conv : TendstoLocallyUniformly (fun k z => aeval z (q' k)) (phaseAvg ξ a f) atTop := by
    have hsum : TendstoLocallyUniformly
        (fun (k : ℕ) (z : ℂ) => aeval z (q k) + (aeval z (q' k) - aeval z (q k)))
        (fun z : ℂ => phaseAvg ξ a f z + 0) atTop :=
      hqhonest_conv.add hdiscrepancy
    have heq2 : (fun (k : ℕ) (z : ℂ) => aeval z (q k) + (aeval z (q' k) - aeval z (q k)))
        = fun k z => aeval z (q' k) := by
      funext k z; ring
    rw [heq2] at hsum
    simpa using hsum
  exact ⟨q', hq'roots, hqfinal_conv⟩

/-- **Theorem 4 (iterated form).** A list of unit phases applied with a common step `a`: `Δ² ↦ Δ² − (length)·a²`. -/
def phaseIter (ξs : List ℂ) (a : ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  ξs.foldr (fun ξ g => phaseAvg ξ a g) f

/-- Differentiability of the iterate, by induction on the list with `phaseAvg_differentiable`. -/
private theorem phaseIter_differentiable (ξs : List ℂ) (a : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (phaseIter ξs a f) := by
  induction ξs with
  | nil => simpa [phaseIter] using hf
  | cons ξ rest ih =>
    have heq : phaseIter (ξ :: rest) a f = phaseAvg ξ a (phaseIter rest a f) := by
      simp [phaseIter, List.foldr_cons]
    rw [heq]
    exact phaseAvg_differentiable ξ a ih

theorem stripApprox_phaseIter (ξs : List ℂ) (hξs : ∀ ξ ∈ ξs, ‖ξ‖ = 1) {Δ a : ℝ} (ha : 0 < a)
    (hN : (ξs.length : ℝ) * a ^ 2 ≤ Δ ^ 2) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : StripApprox Δ f) :
    StripApprox (Real.sqrt (Δ ^ 2 - ξs.length * a ^ 2)) (phaseIter ξs a f) := by
  induction ξs with
  | nil =>
    simp only [phaseIter, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul, sub_zero]
    rw [Real.sqrt_sq_eq_abs]
    exact stripApprox_mono (le_abs_self Δ) h
  | cons ξ rest ih =>
    have hξrest : ∀ ξ' ∈ rest, ‖ξ'‖ = 1 := fun ξ' hξ' => hξs ξ' (List.mem_cons_of_mem ξ hξ')
    have hξthis : ‖ξ‖ = 1 := hξs ξ List.mem_cons_self
    have hlen : ((ξ :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    have hNrest : (rest.length : ℝ) * a ^ 2 ≤ Δ ^ 2 := by
      nlinarith [hN, hlen, sq_nonneg a, pow_pos ha 2]
    have ihrest := ih hξrest hNrest
    set Δ' : ℝ := Real.sqrt (Δ ^ 2 - rest.length * a ^ 2) with hΔ'def
    have hΔ'nonneg2 : (0:ℝ) ≤ Δ ^ 2 - rest.length * a ^ 2 := by nlinarith [hNrest]
    have hΔ'sq : Δ' ^ 2 = Δ ^ 2 - rest.length * a ^ 2 := by
      rw [hΔ'def]; exact Real.sq_sqrt hΔ'nonneg2
    have haΔ' : a ≤ Δ' := by
      rw [hΔ'def]
      exact (Real.le_sqrt ha.le hΔ'nonneg2).mpr (by nlinarith [hN, hlen])
    have hstep := stripApprox_phaseAvg ξ hξthis ha haΔ' (phaseIter_differentiable rest a hf) ihrest
    have heqfun : phaseIter (ξ :: rest) a f = phaseAvg ξ a (phaseIter rest a f) := by
      simp [phaseIter, List.foldr_cons]
    have heqsqrt : Real.sqrt (Δ' ^ 2 - a ^ 2) = Real.sqrt (Δ ^ 2 - ((ξ :: rest).length : ℝ) * a ^ 2) := by
      rw [hΔ'sq, hlen]; ring_nf
    rw [heqfun, ← heqsqrt]
    exact hstep

/-! ## §4 The two strong universal factors of de Bruijn §6 -/

/-- `i sinh(au)` on the kernel is `phaseAvg I a` on the transform: `I·f(z + ia) − I·f(z − ia)`. One step. -/
theorem stripApprox_sinhShift {Δ a : ℝ} (ha : 0 < a) (haΔ : a ≤ Δ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : StripApprox Δ f) :
    StripApprox (Real.sqrt (Δ ^ 2 - a ^ 2)) (fun z => I * f (z + (a : ℂ) * I) - I * f (z - (a : ℂ) * I)) := by
  have hI : ‖I‖ = (1 : ℝ) := Complex.norm_I
  have hstep := stripApprox_phaseAvg I hI ha haΔ hf h
  have heq : phaseAvg I a f = fun z => I * f (z + (a : ℂ) * I) - I * f (z - (a : ℂ) * I) := by
    funext z
    unfold phaseAvg
    rw [Complex.conj_I]
    ring
  rw [heq] at hstep
  exact hstep

/-- `cosh(au) + c`, `|c| ≤ 1`, on the kernel is two phase steps of size `a/2` with phases `e^{±iθ/2}`, `cos θ = c`:
`f(z+ia) + f(z−ia) + 2c·f(z)`. Shrink `a²/2`. -/
theorem stripApprox_coshShift (c : ℝ) (hc : |c| ≤ 1) {Δ a : ℝ} (ha : 0 < a) (haΔ : a ^ 2 / 2 ≤ Δ ^ 2)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : StripApprox Δ f) :
    StripApprox (Real.sqrt (Δ ^ 2 - a ^ 2 / 2))
      (fun z => f (z + (a : ℂ) * I) + f (z - (a : ℂ) * I) + 2 * (c : ℂ) * f z) := by
  set θ : ℝ := Real.arccos c with hθdef
  have hc1 : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc
  have hcosθ : Real.cos θ = c := Real.cos_arccos hc1.1 hc1.2
  set x : ℝ := θ / 2 with hxdef
  set ξ : ℂ := Complex.exp ((x : ℂ) * I) with hξdef
  have hξnorm : ‖ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  have hconjξnorm : ‖(starRingEnd ℂ) ξ‖ = 1 := by rw [Complex.norm_conj]; exact hξnorm
  -- bump `Δ` to `|Δ|` so the two `stripApprox_phaseAvg` steps below have a nonnegative bound to work with
  have hΔabs : StripApprox |Δ| f := stripApprox_mono (le_abs_self Δ) h
  have haΔabs2 : a ^ 2 / 2 ≤ |Δ| ^ 2 := by rw [sq_abs]; exact haΔ
  have hhalfnonneg : (0 : ℝ) ≤ a / 2 := by positivity
  have hsqlt1 : (a / 2) ^ 2 ≤ |Δ| ^ 2 := by nlinarith [haΔabs2, sq_nonneg a]
  have haΔhalf : a / 2 ≤ |Δ| := by
    have h1 : Real.sqrt ((a / 2) ^ 2) ≤ Real.sqrt (|Δ| ^ 2) := Real.sqrt_le_sqrt hsqlt1
    rwa [Real.sqrt_sq hhalfnonneg, Real.sqrt_sq (abs_nonneg Δ)] at h1
  -- Step 1: `phaseAvg ξ̄ (a/2)` shrinks `|Δ|` to `Δ₁ := √(|Δ|² − (a/2)²)`.
  have hstep1 := stripApprox_phaseAvg ((starRingEnd ℂ) ξ) hconjξnorm (by positivity : (0 : ℝ) < a / 2)
    haΔhalf hf hΔabs
  set Δ1 : ℝ := Real.sqrt (|Δ| ^ 2 - (a / 2) ^ 2) with hΔ1def
  have hΔ1sq_nonneg : (0 : ℝ) ≤ |Δ| ^ 2 - (a / 2) ^ 2 := by linarith [hsqlt1]
  have hΔ1sq : Δ1 ^ 2 = |Δ| ^ 2 - (a / 2) ^ 2 := Real.sq_sqrt hΔ1sq_nonneg
  have haΔ1 : a / 2 ≤ Δ1 := by
    have hsqlt2 : (a / 2) ^ 2 ≤ Δ1 ^ 2 := by rw [hΔ1sq]; nlinarith [haΔabs2]
    have h1 : Real.sqrt ((a / 2) ^ 2) ≤ Real.sqrt (Δ1 ^ 2) := Real.sqrt_le_sqrt hsqlt2
    rwa [Real.sqrt_sq hhalfnonneg, Real.sqrt_sq (by rw [hΔ1def]; exact Real.sqrt_nonneg _)] at h1
  -- Step 2: `phaseAvg ξ (a/2)` shrinks `Δ₁` to `√(Δ₁² − (a/2)²) = √(Δ² − a²/2)`.
  have hstep2 := stripApprox_phaseAvg ξ hξnorm (by positivity : (0 : ℝ) < a / 2) haΔ1
    (phaseAvg_differentiable ((starRingEnd ℂ) ξ) (a / 2) hf) hstep1
  have hradius : Real.sqrt (Δ1 ^ 2 - (a / 2) ^ 2) = Real.sqrt (Δ ^ 2 - a ^ 2 / 2) := by
    rw [hΔ1sq, sq_abs]; congr 1; ring
  rw [hradius] at hstep2
  -- The two-step composition IS the target function.
  have hξξ : ξ * (starRingEnd ℂ) ξ = 1 := by
    have hnormSqξ : Complex.normSq ξ = 1 := by rw [Complex.normSq_eq_norm_sq, hξnorm]; norm_num
    rw [Complex.mul_conj, hnormSqξ]; norm_num
  have hexpsq : ξ * ξ = Complex.exp ((θ : ℝ) * I) := by
    rw [hξdef, ← Complex.exp_add]
    congr 1
    rw [hxdef]; push_cast; ring
  have hconjξexp : (starRingEnd ℂ) ξ = Complex.exp (((-x : ℝ) : ℂ) * I) := by
    rw [hξdef, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hconjexpsq : (starRingEnd ℂ) ξ * (starRingEnd ℂ) ξ = Complex.exp (((-θ : ℝ) : ℂ) * I) := by
    rw [hconjξexp, ← Complex.exp_add]
    congr 1
    rw [hxdef]; push_cast; ring
  have h2cos : ξ * ξ + (starRingEnd ℂ) ξ * (starRingEnd ℂ) ξ = 2 * (c : ℂ) := by
    rw [hexpsq, hconjexpsq, Complex.exp_mul_I, Complex.exp_mul_I]
    have hnegθ : ((-θ : ℝ) : ℂ) = -(θ : ℂ) := by push_cast; ring
    rw [hnegθ, Complex.cos_neg, Complex.sin_neg]
    have : Complex.cos (θ : ℂ) = (c : ℂ) := by
      rw [← Complex.ofReal_cos, hcosθ]
    rw [this]; ring
  have heqfun : phaseAvg ξ (a / 2) (phaseAvg ((starRingEnd ℂ) ξ) (a / 2) f)
      = fun z => f (z + (a : ℂ) * I) + f (z - (a : ℂ) * I) + 2 * (c : ℂ) * f z := by
    funext z
    simp only [phaseAvg, Complex.conj_conj]
    have e1 : z + ((a / 2 : ℝ) : ℂ) * I + ((a / 2 : ℝ) : ℂ) * I = z + (a : ℂ) * I := by push_cast; ring
    have e2 : z + ((a / 2 : ℝ) : ℂ) * I - ((a / 2 : ℝ) : ℂ) * I = z := by ring
    have e3 : z - ((a / 2 : ℝ) : ℂ) * I + ((a / 2 : ℝ) : ℂ) * I = z := by ring
    have e4 : z - ((a / 2 : ℝ) : ℂ) * I - ((a / 2 : ℝ) : ℂ) * I = z - (a : ℂ) * I := by push_cast; ring
    rw [e1, e2, e3, e4]
    have hcombine : ξ * ((starRingEnd ℂ) ξ * f (z + (a : ℂ) * I) + ξ * f z)
        + (starRingEnd ℂ) ξ * ((starRingEnd ℂ) ξ * f z + ξ * f (z - (a : ℂ) * I))
        = (ξ * (starRingEnd ℂ) ξ) * f (z + (a : ℂ) * I) + (ξ * (starRingEnd ℂ) ξ) * f (z - (a : ℂ) * I)
          + (ξ * ξ + (starRingEnd ℂ) ξ * (starRingEnd ℂ) ξ) * f z := by ring
    rw [hcombine, hξξ, h2cos]
    ring
  rw [heqfun] at hstep2
  exact hstep2

end

end RHClose.PhaseDoor
