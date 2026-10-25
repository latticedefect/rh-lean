/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.LeeYangDoor
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues

/-!
# RHClose.TypedDoorUnsatisfiable — the typed Lee–Yang door cannot be entered (ledger 2026-09-03rr §A)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on:** `RHClose/LeeYangDoor.lean` (`typedApproximant_phase_real`,
`isingZ_diag_circle_conj`), `RiemannHypothesis/LeeYangBridge.lean` (`Xi_line`,
`Xi_line_differentiable`, `Xi_line_at_I_div_two`, `LeeYangRepresentation`),
`RiemannHypothesis/XiConj.lean` (`xi_conj`-type conjugation of `Xi.xi`; read whole and use its
exact name), `RiemannHypothesis/Xi.lean` (`Xi.xi`, `Xi.xi_zero`, the functional equation
`xi (1 - s) = xi s` if present — else derive from Mathlib `completedRiemannZeta₀_one_sub`),
`ClassicalRH/LeeYang/Brandt167.lean` (`isingZ_diag_eq_sum`, `isingWeight`), Mathlib
(`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` / `AnalyticOnNhd.eq_of_frequently_eq`,
`Differentiable.analyticOnNhd`, `riemannZeta_two`, `completedRiemannZeta_one_sub`,
`Complex.Gamma_one`, `TendstoLocallyUniformly.tendsto_at`, `Metric.tendstoUniformlyOn_iff`,
`IsCompact.exists_forall_le`, `Complex.abs_arg_le_pi`, `Complex.arg_mul_coe_angle`).

## The argument (elementary; no corpus lemma carries it — searched `phase`, `rotating`,
`locally uniform.*real`, `Lee.Yang.*unsat` over the three corpora, no hits)

Let `f_k(t) = c_k · isingZ_diag(n_k, J_k, β_k, e^{i s_k t})` be a sequence in the typed door, converging
locally uniformly to `Ξ := Xi_line`. Write `θ_k = s_k n_k / 2 > 0`.

1. `Ξ` is real on `ℝ` (`Xi_line_real`): `conj Ξ(t) = Ξ(conj t)` from the conjugation symmetry of
   `Xi.xi` and the functional equation `ξ(1-s) = ξ(s)`.
2. `Ξ` is not constant on `ℝ` (`Xi_line_not_const_on_real`): if it were, the identity theorem
   (`ℝ` has accumulation points; `Ξ` entire) makes `Ξ` constant on `ℂ`, but `Ξ(i/2) = ξ(0) = ½`
   and `Ξ(3i/2) = ξ(-1) = π/6` (functional equation + `riemannZeta_two`).
3. Each `f_k` is a phase times a real function: `f_k(t) = c_k e^{iθ_k t} R_k(t)`, `R_k(t) ∈ ℝ` for
   real `t` (`LeeYangDoor.typedApproximant_phase_real`), with `R_k(t) = Σ_S w_k(S) e^{i s_k t(|S| - n_k/2)}`.
4. Bandwidth bound (`approximant_lipschitz_of_phase`): for real `t`,
   `‖f_k(t) - f_k(0)‖ ≤ ‖f_k(0)‖ · 2 θ_k |t|` — since `|e^{i s t m} - 1| ≤ |s t m| ≤ θ_k |t|` for
   `|m| ≤ n_k/2` and the weights are positive (`R_k(0) = Σ w_k(S) > 0`).
5. There is `t₀ ∈ ℝ` with `Ξ(t₀) ≠ 0` (else `Ξ ≡ 0` on `ℝ`, so on `ℂ`, contradicting `Ξ(i/2) = ½`),
   and by continuity an interval `[t₀ - b, t₀ + b]` on which `|Ξ| ≥ δ > 0`.
6. Phase sweep (`phase_increment_small`): uniform convergence on that interval gives, for large
   `k` and all `t` in it, `|f_k(t) - Ξ(t)| < ε δ`, so `f_k(t)/f_k(t₀)` is within `O(ε)` of the real
   nonzero number `Ξ(t)/Ξ(t₀)`; its argument is `θ_k (t - t₀)` modulo `π`; a continuous function
   of `t` that stays within `O(ε)` of `πℤ` on an interval of length `2b` cannot move by `π`, so
   `θ_k · 2b ≤ O(ε)`: `θ_k → 0`.
7. With `θ_k → 0`, step 4 gives `f_k(t) - f_k(t₀) → 0` for every real `t` (as `f_k(t₀) → Ξ(t₀)`),
   hence `Ξ(t) = Ξ(t₀)` for all real `t`: contradiction with step 2.

Order of work for the sorry-filler: `Xi_line_conj` → `Xi_line_real` → `Xi_line_at_three_I_div_two`
→ `Xi_line_not_const_on_real` → `exists_real_ne_zero` → `approximant_lipschitz_of_phase` →
`phase_increment_small` → `typed_door_unsatisfiable`.
-/

namespace RHClose.TypedDoor

open Complex Filter Topology
open scoped Real ComplexConjugate
open RiemannHypothesis.LeeYangBridge ClassicalRH.LeeYang.NSpinFull ClassicalRH.LeeYang.Brandt167

noncomputable section

/-! ## Step 1–2: `Ξ` on the real axis -/

/-- `conj (Xi_line t) = Xi_line (conj t)`: conjugation symmetry of `ξ` plus `ξ(1 - s) = ξ(s)`
(`½ + conj t · I = conj(½ - t I) = conj(1 - (½ + t I))`). -/
theorem Xi_line_conj (t : ℂ) : conj (Xi_line t) = Xi_line (conj t) := by
  unfold Xi_line
  have hone_sub : ∀ s : ℂ, RiemannHypothesis.Xi.xi (1 - s) = RiemannHypothesis.Xi.xi s := by
    intro s
    unfold RiemannHypothesis.Xi.xi
    rw [completedRiemannZeta₀_one_sub]
    ring
  have hpt : conj (1 - (1/2 + t * I)) = (1:ℂ)/2 + (conj t) * I := by
    simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  have hconj := RiemannHypothesis.Xi.xi_conj (1 - (1/2 + t * I))
  rw [hpt] at hconj
  rw [hconj, hone_sub]

/-- `Ξ` is real on the real axis. -/
theorem Xi_line_real (t : ℝ) : (Xi_line t).im = 0 := by
  have h := Xi_line_conj (t : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

/-- `Xi_line (3I/2) = ξ(-1) = π/6` (functional equation to `ξ(2)`, `riemannZeta_two`). -/
theorem Xi_line_at_three_I_div_two : Xi_line (3 * I / 2) = π / 6 := by
  have harg : (1:ℂ)/2 + (3*I/2)*I = -1 := by
    have hII : I * I = -1 := Complex.I_mul_I
    have h : (3*I/2)*I = 3*(I*I)/2 := by ring
    rw [h, hII]; ring
  have hxineg1 : RiemannHypothesis.Xi.xi (-1) = (Real.pi:ℂ) / 6 := by
    have hGam2 : Complex.Gammaℝ 2 = 1 / (Real.pi:ℂ) := by
      rw [Complex.Gammaℝ_def]; norm_num; rw [Complex.cpow_neg_one]
    have hGam2ne : Complex.Gammaℝ 2 ≠ 0 := by
      rw [hGam2]; exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hrz2 : riemannZeta 2 = completedRiemannZeta 2 / Complex.Gammaℝ 2 :=
      riemannZeta_def_of_ne_zero (two_ne_zero)
    have hcz2 : completedRiemannZeta 2 = riemannZeta 2 * Complex.Gammaℝ 2 := by
      rw [hrz2]; field_simp
    have hcz2' : completedRiemannZeta 2 = (Real.pi:ℂ) / 6 := by
      rw [hcz2, hGam2, riemannZeta_two]
      have hpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    have heq0 : completedRiemannZeta 2 = completedRiemannZeta₀ 2 - 1/2 - 1/(1-2) :=
      completedRiemannZeta_eq 2
    have hZ0_2 : completedRiemannZeta₀ (2:ℂ) = (Real.pi:ℂ)/6 - 1/2 := by
      rw [hcz2'] at heq0
      linear_combination -heq0
    have hZ0_neg1 : completedRiemannZeta₀ (-1 : ℂ) = completedRiemannZeta₀ (2:ℂ) := by
      have h := completedRiemannZeta₀_one_sub (2:ℂ)
      norm_num at h
      exact h
    unfold RiemannHypothesis.Xi.xi
    rw [hZ0_neg1, hZ0_2]
    ring
  unfold Xi_line
  rw [harg, hxineg1]

/-- Helper: a predicate holding at every nonzero real (cast into `ℂ`) holds frequently in the
punctured neighbourhood of `0` in `ℂ`. Feeds the identity theorem below. -/
private theorem frequently_real_of_forall {P : ℂ → Prop} (h : ∀ t : ℝ, t ≠ 0 → P (t : ℂ)) :
    ∃ᶠ z in nhdsWithin (0:ℂ) {(0:ℂ)}ᶜ, P z := by
  rw [Filter.frequently_iff]
  intro s hs
  rw [Metric.mem_nhdsWithin_iff] at hs
  obtain ⟨ε, hε, hsub⟩ := hs
  refine ⟨((ε/2 : ℝ) : ℂ), hsub ?_, h (ε/2) (by positivity)⟩
  constructor
  · simp
    rw [abs_of_pos (by positivity)]
    linarith
  · simp
    positivity

/-- `Ξ` is not constant on `ℝ`: the identity theorem would make it constant on `ℂ`, against
`Xi_line (I/2) = ½` and `Xi_line (3I/2) = π/6`. -/
theorem Xi_line_not_const_on_real : ¬ ∀ t : ℝ, Xi_line t = Xi_line 0 := by
  intro hconst
  set c := Xi_line 0 with hc
  have hanalytic1 : AnalyticOnNhd ℂ Xi_line Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr Xi_line_differentiable
  have hanalytic2 : AnalyticOnNhd ℂ (fun _ : ℂ => c) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr (differentiable_const c)
  have hfreq : ∃ᶠ z in nhdsWithin (0:ℂ) {(0:ℂ)}ᶜ, Xi_line z = c :=
    frequently_real_of_forall (fun t _ => hconst t)
  have heq : Xi_line = (fun _ : ℂ => c) :=
    AnalyticOnNhd.eq_of_frequently_eq hanalytic1 hanalytic2 hfreq
  have h1 : Xi_line (I/2) = c := by rw [heq]
  have h2 : Xi_line (3*I/2) = c := by rw [heq]
  rw [Xi_line_at_I_div_two] at h1
  rw [Xi_line_at_three_I_div_two] at h2
  have h3 : (1/2 : ℂ) = (Real.pi:ℂ)/6 := h1.trans h2.symm
  have h4 : (1/2 : ℝ) = Real.pi/6 := by
    have := congrArg Complex.re h3
    simpa using this
  have h5 : Real.pi > 3 := Real.pi_gt_three
  linarith

/-- Some real point where `Ξ ≠ 0` (else `Ξ ≡ 0` on `ℝ`, hence on `ℂ`, against `Xi_line (I/2) = ½`). -/
theorem exists_real_ne_zero : ∃ t₀ : ℝ, Xi_line t₀ ≠ 0 := by
  by_contra h
  push_neg at h
  have hanalytic1 : AnalyticOnNhd ℂ Xi_line Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr Xi_line_differentiable
  have hanalytic2 : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr (differentiable_const (0:ℂ))
  have hfreq : ∃ᶠ z in nhdsWithin (0:ℂ) {(0:ℂ)}ᶜ, Xi_line z = 0 :=
    frequently_real_of_forall (fun t _ => h t)
  have heq : Xi_line = (fun _ : ℂ => (0:ℂ)) :=
    AnalyticOnNhd.eq_of_frequently_eq hanalytic1 hanalytic2 hfreq
  have h1 : Xi_line (I/2) = 0 := by rw [heq]
  rw [Xi_line_at_I_div_two] at h1
  norm_num at h1

/-! ## Step 3–4: the approximants -/

/-- The typed approximant of `LeeYangRepresentation`, as a named function. -/
def typedApproximant (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (c : ℂ) (t : ℂ) : ℂ :=
  c * isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t))

/-- **Bandwidth bound.** For real `t`,
`‖f(t) - f(0)‖ ≤ ‖f(0)‖ · (s n) · |t|` where `f = typedApproximant n J β s c`: from
`isingZ_diag_eq_sum`, `f(t) = c Σ_S e^{i s t |S|} w(S)` with `w(S) > 0`, `|e^{i s t m} - 1| ≤ s |t| m ≤ s n |t|`,
and `‖f(0)‖ = |c| Σ_S w(S)`. (Any constant of the form `C · s · n · |t|` is fine; adjust if `2` or
`n/2` is more convenient — the statement may be weakened to `‖f(0)‖ · (2 * s * n) * |t|` if needed,
report the change.) -/
theorem approximant_lipschitz_of_phase (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (c : ℂ)
    (hs : 0 ≤ s) (t : ℝ) :
    ‖typedApproximant n J β s c t - typedApproximant n J β s c 0‖ ≤
      ‖typedApproximant n J β s c 0‖ * (s * n) * |t| := by
  have hshow0 : typedApproximant n J β s c (0:ℂ) = c * isingZ_diag n J β 1 := by
    show c * isingZ_diag n J β (Complex.exp (I * (s:ℂ) * (0:ℂ))) = c * isingZ_diag n J β 1
    norm_num
  have hshowt : typedApproximant n J β s c (t:ℂ)
      = c * isingZ_diag n J β (Complex.exp (I * (s:ℂ) * (t:ℂ))) := rfl
  rw [hshowt, hshow0, isingZ_diag_eq_sum, isingZ_diag_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hbound : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      ‖c * ((Complex.exp (I * (s:ℂ) * (t:ℂ))) ^ S.card *
          (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)) -
        c * ((1:ℂ) ^ S.card * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ))‖ ≤
      ‖c‖ * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S) * (s * n * |t|) := by
    intro S _
    have hpow : (Complex.exp (I * (s:ℂ) * (t:ℂ))) ^ S.card
        = Complex.exp (I * ((s * t * S.card : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hw_pos : 0 ≤ ClassicalRH.LeeYang.Brandt167.isingWeight n J β S :=
      (Real.exp_pos _).le
    have hrw : c * ((Complex.exp (I * (s:ℂ) * (t:ℂ))) ^ S.card *
          (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)) -
        c * ((1:ℂ) ^ S.card * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)) =
        (c * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)) *
          (Complex.exp (I * ((s * t * S.card : ℝ) : ℂ)) - 1) := by
      rw [hpow]; ring
    rw [hrw, norm_mul]
    have hb1 : ‖Complex.exp (I * ((s * t * S.card : ℝ) : ℂ)) - 1‖ ≤ |s * t * S.card| :=
      Real.norm_exp_I_mul_ofReal_sub_one_le
    have hb2 : |s * t * (S.card : ℝ)| ≤ s * n * |t| := by
      have hcardnn : (0:ℝ) ≤ (S.card:ℝ) := Nat.cast_nonneg _
      simp only [abs_mul, abs_of_nonneg hs, abs_of_nonneg hcardnn]
      have hScard_le : (S.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast S.card_le_univ.trans_eq (by simp)
      nlinarith [abs_nonneg t, mul_nonneg hs (abs_nonneg t)]
    have hnormc : ‖(c * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ))‖
        = ‖c‖ * ClassicalRH.LeeYang.Brandt167.isingWeight n J β S := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_pos]
    rw [hnormc]
    have hfinal : ‖Complex.exp (I * ((s * t * S.card : ℝ) : ℂ)) - 1‖ ≤ s * n * |t| :=
      hb1.trans hb2
    exact mul_le_mul_of_nonneg_left hfinal (mul_nonneg (norm_nonneg c) hw_pos)
  have hstep1 := norm_sum_le (Finset.univ : Finset (Finset (Fin n)))
    (fun S => c * ((Complex.exp (I * (s:ℂ) * (t:ℂ))) ^ S.card *
        (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)) -
      c * ((1:ℂ) ^ S.card * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)))
  have hstep2 := Finset.sum_le_sum hbound
  have hsum_ge : ‖∑ S : Finset (Fin n), (c * ((Complex.exp (I * (s:ℂ) * (t:ℂ))) ^ S.card *
        (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)) -
      c * ((1:ℂ) ^ S.card * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ)))‖
      ≤ ∑ S : Finset (Fin n), ‖c‖ * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S) *
          (s * n * |t|) := hstep1.trans hstep2
  have hsumc : ∑ S : Finset (Fin n), c * ((1:ℂ) ^ S.card *
        (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ))
      = c * ((∑ S : Finset (Fin n), ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S _ => by ring)
  have hnn : (0:ℝ) ≤ ∑ S : Finset (Fin n), ClassicalRH.LeeYang.Brandt167.isingWeight n J β S :=
    Finset.sum_nonneg (fun S _ => (Real.exp_pos _).le)
  have hsumrw : (∑ S : Finset (Fin n), ‖c‖ * (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S) *
        (s * n * |t|)) =
      ‖∑ S : Finset (Fin n), c * ((1:ℂ) ^ S.card *
          (ClassicalRH.LeeYang.Brandt167.isingWeight n J β S : ℂ))‖ * (s * n) * |t| := by
    rw [hsumc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  rw [hsumrw] at hsum_ge
  exact hsum_ge

/-- For real `t`, `e^{-i s n t/2} · isingZ_diag(e^{i s t})` is real
(`LeeYangDoor.typedApproximant_phase_real`), restated for `typedApproximant`:
`typedApproximant n J β s c t = c · e^{i s n t/2} · r(t)` with `r(t) ∈ ℝ`. -/
theorem typedApproximant_eq_phase_mul_real (n : ℕ) (J : Fin n → Fin n → ℝ)
    (hJsymm : ∀ i j, J i j = J j i) (β s : ℝ) (c : ℂ) (t : ℝ) :
    ∃ r : ℝ, typedApproximant n J β s c t =
      c * Complex.exp (I * (s : ℂ) * (n : ℂ) * (t : ℂ) / 2) * (r : ℂ) := by
  have hphase_re := RHClose.LeeYangDoor.typedApproximant_phase_real n J hJsymm β s t
  set w : ℂ := Complex.exp (-(I * (s:ℂ) * (n:ℂ) * (t:ℂ)) / 2) *
    isingZ_diag n J β (Complex.exp (I * (s:ℂ) * (t:ℂ))) with hwdef
  refine ⟨w.re, ?_⟩
  have hwreal : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hphase_re]
  have hshowt : typedApproximant n J β s c (t:ℂ)
      = c * isingZ_diag n J β (Complex.exp (I * (s:ℂ) * (t:ℂ))) := rfl
  have hexp_cancel : Complex.exp (I * (s:ℂ) * (n:ℂ) * (t:ℂ) / 2) *
      Complex.exp (-(I * (s:ℂ) * (n:ℂ) * (t:ℂ)) / 2) = 1 := by
    have hz : (I * (s:ℂ) * (n:ℂ) * (t:ℂ) / 2 + -(I * (s:ℂ) * (n:ℂ) * (t:ℂ)) / 2) = 0 := by ring
    rw [← Complex.exp_add, hz, Complex.exp_zero]
  rw [hshowt, ← hwreal, hwdef]
  calc c * isingZ_diag n J β (Complex.exp (I * (s:ℂ) * (t:ℂ)))
      = c * ((Complex.exp (I * (s:ℂ) * (n:ℂ) * (t:ℂ) / 2) *
          Complex.exp (-(I * (s:ℂ) * (n:ℂ) * (t:ℂ)) / 2)) *
          isingZ_diag n J β (Complex.exp (I * (s:ℂ) * (t:ℂ)))) := by rw [hexp_cancel]; ring
    _ = c * Complex.exp (I * (s:ℂ) * (n:ℂ) * (t:ℂ) / 2) *
          (Complex.exp (-(I * (s:ℂ) * (n:ℂ) * (t:ℂ)) / 2) *
            isingZ_diag n J β (Complex.exp (I * (s:ℂ) * (t:ℂ)))) := by ring

/-! ## Step 5–7: the contradiction -/

/-- **Phase sweep.** If `g(t) = c e^{iθ t} r(t)` with `r(t) ∈ ℝ`, `θ ≥ 0`, and `g` is within `ε ‖L(t)‖`
of a real nonvanishing continuous `L` on `[a, a + ℓ]` with `ε < 1/16` (tightened from the `1/4`
in the docstring sketch — the elementary `sin`-based route below needs the extra room; the
conclusion `θ ℓ ≤ 4 ε` is UNCHANGED), then `θ ℓ ≤ 4 ε`.

Route actually taken (elementary, avoids `Complex.arg`): let `u(t) := g(t)/L(t)`, within `ε` of
`1`. The ratio `v(t) := u(t)/u(a) = λ(t) · e^{iθ(t-a)}` for a REAL `λ(t)` (since `r`, `L` are real
and nonzero on the interval — nonzero because `ε < 1` already rules out `r(t) = 0`/`c = 0` via
`hclose`), and `‖v(t) - 1‖ ≤ 2ε/(1-ε)`. Extracting the imaginary part gives
`|sin(θ(t-a))| ≤ [2ε/(1-ε)] / [1 - 2ε/(1-ε)] = 2ε/(1-3ε)` for EVERY `t` in the interval — a
pointwise fact needing no continuity of `r` or `L` (the phase `θ(t-a)` is manifestly continuous
in `t` on its own, being affine). A pigeonhole step (if `θℓ ≥ π/2` the intermediate point where
`θ(t-a) = π/2` forces `sin = 1`, contradicting the uniform bound once `2ε/(1-3ε) < 1`) gives
`θℓ < π/2`; then `Real.mul_le_sin` converts the `sin` bound at `t = a+ℓ` into `θℓ ≤ (π/2)·2ε/(1-3ε)`,
which is `≤ 4ε` once `ε < 1/16` (using `π < 3.15`). -/
theorem phase_increment_small {c : ℂ} {θ a ℓ ε : ℝ} (hθ : 0 ≤ θ) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hε' : ε < 1 / 16) {r : ℝ → ℝ} {L : ℝ → ℂ}
    (hL : ∀ t ∈ Set.Icc a (a + ℓ), (L t).im = 0 ∧ L t ≠ 0)
    (hclose : ∀ t ∈ Set.Icc a (a + ℓ),
      ‖c * Complex.exp (I * (θ : ℂ) * (t : ℂ)) * (r t : ℂ) - L t‖ ≤ ε * ‖L t‖) :
    θ * ℓ ≤ 4 * ε := by
  set g : ℝ → ℂ := fun t => c * Complex.exp (I * (θ:ℂ) * (t:ℂ)) * (r t : ℂ) with hgdef
  have hu : ∀ t ∈ Set.Icc a (a + ℓ), ‖g t / L t - 1‖ ≤ ε := by
    intro t ht
    have hLt_ne := (hL t ht).2
    have hLt_pos : 0 < ‖L t‖ := norm_pos_iff.mpr hLt_ne
    have hcl := hclose t ht
    have heq : g t / L t - 1 = (g t - L t)/L t := by rw [sub_div, div_self hLt_ne]
    rw [heq, norm_div, div_le_iff₀ hLt_pos]
    linarith [hcl]
  have hu_ge : ∀ t ∈ Set.Icc a (a + ℓ), 1 - ε ≤ ‖g t / L t‖ := by
    intro t ht
    have h1 := hu t ht
    have h2 : ‖(1:ℂ)‖ - ‖g t / L t‖ ≤ ‖(1:ℂ) - g t / L t‖ := norm_sub_norm_le _ _
    rw [norm_one] at h2
    have h3 : (1:ℂ) - g t/L t = -(g t/L t - 1) := by ring
    rw [h3, norm_neg] at h2
    linarith
  have ha_mem : a ∈ Set.Icc a (a + ℓ) := ⟨le_refl a, by linarith⟩
  have haℓ_mem : (a + ℓ) ∈ Set.Icc a (a + ℓ) := ⟨by linarith, le_refl _⟩
  have hgt_ne : ∀ t ∈ Set.Icc a (a + ℓ), g t ≠ 0 := by
    intro t ht
    have hpos : 0 < 1 - ε := by linarith
    have hge := hu_ge t ht
    have hnormpos : 0 < ‖g t / L t‖ := lt_of_lt_of_le hpos hge
    have hdiv_ne : g t / L t ≠ 0 := norm_pos_iff.mp hnormpos
    intro hgz
    rw [hgz, zero_div] at hdiv_ne
    exact hdiv_ne rfl
  have hc_ne : c ≠ 0 := by
    have := hgt_ne a ha_mem
    rw [hgdef] at this
    simp only at this
    intro hcz
    apply this
    rw [hcz]; ring
  have hr_ne : ∀ t ∈ Set.Icc a (a + ℓ), r t ≠ 0 := by
    intro t ht
    have hgne := hgt_ne t ht
    rw [hgdef] at hgne
    simp only at hgne
    intro hrz
    apply hgne
    rw [hrz]; simp
  have hLt_real : ∀ t ∈ Set.Icc a (a + ℓ), L t = ((L t).re : ℂ) := by
    intro t ht
    have him := (hL t ht).1
    apply Complex.ext
    · simp
    · simp [him]
  have hua_ne : g a / L a ≠ 0 := by
    have hLa_ne := (hL a ha_mem).2
    exact div_ne_zero (hgt_ne a ha_mem) hLa_ne
  have hv_eq : ∀ t ∈ Set.Icc a (a + ℓ), ∃ lam : ℝ,
      (g t / L t) / (g a / L a) = (lam : ℂ) * Complex.exp (I * (θ:ℂ) * ((t:ℂ) - (a:ℂ))) := by
    intro t ht
    have hLt_ne := (hL t ht).2
    have hLa_ne := (hL a ha_mem).2
    have hrt_ne := hr_ne t ht
    have hra_ne := hr_ne a ha_mem
    set lam : ℝ := (r t * (L a).re) / (r a * (L t).re) with hlamdef
    refine ⟨lam, ?_⟩
    rw [hgdef]
    simp only
    have hLt_real' := hLt_real t ht
    have hLa_real' := hLt_real a ha_mem
    rw [hLt_real', hLa_real']
    have hLtre_ne : (L t).re ≠ 0 := by
      intro h; apply hLt_ne; rw [hLt_real']; simp [h]
    have hLare_ne : (L a).re ≠ 0 := by
      intro h; apply hLa_ne; rw [hLa_real']; simp [h]
    rw [hlamdef]
    push_cast
    have hexp_ne : Complex.exp (I * (θ:ℂ) * (a:ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hcast_rt : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt_ne
    have hcast_ra : (r a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hra_ne
    have hcast_Lt : ((L t).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLtre_ne
    have hcast_La : ((L a).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLare_ne
    field_simp
    rw [← Complex.exp_add]
    congr 1
    ring
  have hratio_bound : ∀ t ∈ Set.Icc a (a + ℓ),
      ‖(g t / L t) / (g a / L a) - 1‖ ≤ 2 * ε / (1 - ε) := by
    intro t ht
    have hu_t := hu t ht
    have hu_a := hu a ha_mem
    have hua_ge := hu_ge a ha_mem
    set u : ℂ := g t / L t
    set ua : ℂ := g a / L a
    have heq : u / ua - 1 = ((u - 1) - (ua - 1)) / ua := by field_simp; ring
    rw [heq, norm_div]
    have hnum : ‖(u-1) - (ua-1)‖ ≤ 2*ε := by
      calc ‖(u-1)-(ua-1)‖ ≤ ‖u-1‖ + ‖ua-1‖ := norm_sub_le _ _
        _ ≤ ε + ε := by linarith
        _ = 2*ε := by ring
    have huapos : 0 < ‖ua‖ := lt_of_lt_of_le (by linarith) hua_ge
    have h1mε : (0:ℝ) < 1 - ε := by linarith
    calc ‖(u-1)-(ua-1)‖ / ‖ua‖ ≤ (2*ε) / ‖ua‖ := div_le_div_of_nonneg_right hnum huapos.le
      _ ≤ (2*ε)/(1-ε) := div_le_div_of_nonneg_left (by linarith) h1mε hua_ge
  have hsin_of_close : ∀ (lam x δ : ℝ), δ < 1 → 0 ≤ δ →
      ‖(lam:ℂ) * Complex.exp (I * (x:ℂ)) - 1‖ ≤ δ → |Real.sin x| ≤ δ / (1 - δ) := by
    intro lam x δ hδ hδ0 h
    have hexp : Complex.exp (I * (x:ℂ)) = Complex.cos (x:ℂ) + Complex.sin (x:ℂ) * I := by
      rw [mul_comm I (x:ℂ), Complex.exp_mul_I]
    have him : ((lam:ℂ) * Complex.exp (I*(x:ℂ)) - 1).im = lam * Real.sin x := by
      rw [hexp]
      simp [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.sin_ofReal_im,
        Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.cos_ofReal_re]
    have hbound_im : |lam * Real.sin x| ≤ δ := by
      have hle := Complex.abs_im_le_norm ((lam:ℂ) * Complex.exp (I*(x:ℂ)) - 1)
      rw [him] at hle
      exact hle.trans h
    have hnorm : ‖(lam:ℂ) * Complex.exp (I*(x:ℂ))‖ = |lam| := by
      rw [norm_mul, mul_comm I (x:ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have hge : 1 - δ ≤ |lam| := by
      have h2 : ‖(1:ℂ)‖ - ‖(lam:ℂ) * Complex.exp (I*(x:ℂ))‖ ≤
          ‖(1:ℂ) - (lam:ℂ) * Complex.exp (I*(x:ℂ))‖ := norm_sub_norm_le _ _
      rw [norm_one, hnorm] at h2
      have h3 : (1:ℂ) - (lam:ℂ) * Complex.exp (I*(x:ℂ)) =
          -((lam:ℂ)*Complex.exp (I*(x:ℂ)) - 1) := by ring
      rw [h3, norm_neg] at h2
      linarith [h]
    have hlampos : 0 < |lam| := by linarith
    rw [abs_mul] at hbound_im
    have hstep1 : |Real.sin x| ≤ δ / |lam| := by
      rw [le_div_iff₀ hlampos]
      nlinarith [hbound_im]
    have hstep2 : δ / |lam| ≤ δ / (1-δ) :=
      div_le_div_of_nonneg_left hδ0 (by linarith) hge
    linarith [hstep1, hstep2]
  have hδnonneg : (0:ℝ) ≤ 2*ε/(1-ε) := div_nonneg (by linarith) (by linarith)
  have hδlt1 : (2*ε)/(1-ε) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hsin_bound : ∀ t ∈ Set.Icc a (a + ℓ), |Real.sin (θ * (t - a))| ≤ 2*ε/(1-3*ε) := by
    intro t ht
    obtain ⟨lam, hlam⟩ := hv_eq t ht
    have hrb := hratio_bound t ht
    rw [hlam] at hrb
    have hx : (I * (θ:ℂ) * ((t:ℂ) - (a:ℂ))) = I * ((θ * (t - a) : ℝ):ℂ) := by
      push_cast; ring
    rw [hx] at hrb
    have hthis := hsin_of_close lam (θ*(t-a)) (2*ε/(1-ε)) hδlt1 hδnonneg hrb
    have heqfrac : (2*ε/(1-ε)) / (1 - 2*ε/(1-ε)) = 2*ε/(1-3*ε) := by
      have h1 : (1:ℝ) - ε ≠ 0 := by linarith
      have h2 : (1:ℝ) - 3*ε ≠ 0 := by linarith
      field_simp
      ring
    rw [heqfrac] at hthis
    exact hthis
  -- final combination
  set δ'' : ℝ := 2*ε/(1-3*ε) with hδ''def
  have h1m3ε : (0:ℝ) < 1 - 3*ε := by linarith
  have hδ''nonneg : 0 ≤ δ'' := by positivity
  have hδ''lt1 : δ'' < 1 := by
    rw [hδ''def, div_lt_one h1m3ε]
    linarith
  have hle_pi2 : θ * ℓ ≤ π / 2 := by
    by_contra hgt
    push_neg at hgt
    have hθpos : 0 < θ := by
      rcases eq_or_lt_of_le hθ with h0 | hpos
      · exfalso; rw [← h0] at hgt; simp at hgt; linarith [Real.pi_pos]
      · exact hpos
    set t' : ℝ := a + (π/2)/θ with ht'def
    have ht'_mem : t' ∈ Set.Icc a (a + ℓ) := by
      constructor
      · rw [ht'def]; have : 0 ≤ (π/2)/θ := by positivity
        linarith
      · rw [ht'def]
        have : (π/2)/θ ≤ ℓ := by
          rw [div_le_iff₀ hθpos]
          linarith
        linarith
    have hsin_t' : θ * (t' - a) = π/2 := by
      rw [ht'def]
      field_simp
      ring
    have hcontra := hsin_bound t' ht'_mem
    rw [hsin_t', Real.sin_pi_div_two] at hcontra
    simp at hcontra
    linarith [hδ''lt1]
  have hsin_le : Real.sin (θ * ℓ) ≤ δ'' := by
    have hb := hsin_bound (a+ℓ) haℓ_mem
    have heq : θ*((a+ℓ)-a) = θ*ℓ := by ring
    rw [heq] at hb
    have hnn : 0 ≤ Real.sin (θ*ℓ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
    rw [abs_of_nonneg hnn] at hb
    exact hb
  have hmulsin := Real.mul_le_sin (by positivity : (0:ℝ) ≤ θ*ℓ) hle_pi2
  have hpi : 0 < π := Real.pi_pos
  have hcomb : 2*(θ*ℓ)/π ≤ δ'' := by
    have heq2 : 2/π*(θ*ℓ) = 2*(θ*ℓ)/π := by ring
    rw [← heq2]
    exact hmulsin.trans hsin_le
  have hcomb2 : 2*(θ*ℓ) ≤ δ'' * π := (div_le_iff₀ hpi).mp hcomb
  have hstep : θ*ℓ ≤ (π/2) * δ'' := by nlinarith [hcomb2]
  have hfinal : (π/2) * δ'' ≤ 4 * ε := by
    rw [hδ''def]
    rw [show (π/2) * (2*ε/(1-3*ε)) = π*ε/(1-3*ε) by ring]
    rw [div_le_iff₀ h1m3ε]
    have hpi4 : π < 3.15 := Real.pi_lt_d2
    nlinarith [hpi4, hε, hε']
  linarith [hstep, hfinal]

/-- **The typed door cannot be entered** (ledger 2026-09-03rr §A as a theorem). -/
theorem typed_door_unsatisfiable : ¬ LeeYangRepresentation := by
  rintro ⟨n, J, β, s, c, hβ, hs, hJnn, hJsymm, hcne, hconv⟩
  obtain ⟨t₀, ht₀⟩ := exists_real_ne_zero
  set δ : ℝ := ‖Xi_line t₀‖ / 2 with hδdef
  have hXit0_pos : 0 < ‖Xi_line t₀‖ := norm_pos_iff.mpr ht₀
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  have hcontR : ContinuousAt (fun t : ℝ => Xi_line (t:ℂ)) t₀ :=
    (Xi_line_differentiable.continuous.comp Complex.continuous_ofReal).continuousAt
  have hev := (Metric.continuousAt_iff'.mp hcontR) δ hδpos
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨b, hbpos, hb⟩ := hev
  set b' : ℝ := b / 2 with hb'def
  have hb'pos : 0 < b' := by positivity
  have hδ_bound : ∀ t ∈ Set.Icc t₀ (t₀ + b'), δ ≤ ‖Xi_line (t:ℂ)‖ := by
    intro t ht
    have hdist : dist t t₀ < b := by
      rw [Real.dist_eq]
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, hb'def]
    have := hb hdist
    have hrev : ‖Xi_line t₀‖ - ‖Xi_line (t:ℂ)‖ ≤ ‖Xi_line t₀ - Xi_line (t:ℂ)‖ := norm_sub_norm_le _ _
    rw [Complex.dist_eq] at this
    have hswap : ‖Xi_line (t:ℂ) - Xi_line t₀‖ = ‖Xi_line t₀ - Xi_line (t:ℂ)‖ := norm_sub_rev _ _
    rw [hswap] at this
    linarith
  set K : Set ℂ := Complex.ofReal '' Set.Icc t₀ (t₀ + b') with hKdef
  have hK : IsCompact K := (isCompact_Icc).image Complex.continuous_ofReal
  have hSN_tendsto : Tendsto (fun k => s k * (n k : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set εφ : ℝ := min (η * b' / 16) (1/32) with hεφdef
    have hεφpos : 0 < εφ := lt_min (by positivity) (by norm_num)
    have hεφlt : εφ < 1/16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεφle : εφ ≤ η*b'/16 := min_le_left _ _
    have hunifOn : TendstoUniformlyOn
        (fun k t => c k * isingZ (n k) (J k) (β k)
          (fun _ => Complex.exp (I * (s k:ℂ) * t))) Xi_line atTop K :=
      tendstoLocallyUniformly_iff_forall_isCompact.mp hconv K hK
    have hunif := Metric.tendstoUniformlyOn_iff.mp hunifOn (εφ*δ) (by positivity)
    rw [eventually_atTop] at hunif
    obtain ⟨N, hN⟩ := hunif
    refine ⟨N, fun k hk => ?_⟩
    have hsk : 0 < s k := hs k
    set θ : ℝ := s k * (n k : ℝ) / 2 with hθdef
    have hθnn : 0 ≤ θ := by rw [hθdef]; positivity
    have hr : ∀ t : ℝ, ∃ r : ℝ, typedApproximant (n k) (J k) (β k) (s k) (c k) t =
        c k * Complex.exp (I * (θ:ℂ) * (t:ℂ)) * (r : ℂ) := by
      intro t
      obtain ⟨r, hr⟩ := typedApproximant_eq_phase_mul_real (n k) (J k) (hJsymm k) (β k) (s k) (c k) t
      refine ⟨r, ?_⟩
      rw [hr, hθdef]
      push_cast
      ring_nf
    choose rfun hrfun using hr
    have hclose : ∀ t ∈ Set.Icc t₀ (t₀ + b'),
        ‖c k * Complex.exp (I * (θ:ℂ) * (t:ℂ)) * (rfun t : ℂ) - Xi_line (t:ℂ)‖
          ≤ εφ * ‖Xi_line (t:ℂ)‖ := by
      intro t ht
      rw [← hrfun t]
      have htK : (t:ℂ) ∈ K := by rw [hKdef]; exact ⟨t, ht, rfl⟩
      have hNk := hN k hk (t:ℂ) htK
      rw [Complex.dist_eq] at hNk
      have hswap : ‖typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ) - Xi_line (t:ℂ)‖
          = ‖Xi_line (t:ℂ) - typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ)‖ :=
        norm_sub_rev _ _
      rw [hswap]
      have hδb := hδ_bound t ht
      have hbound1 : ‖Xi_line (t:ℂ) - typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ)‖
          < εφ * δ := hNk
      have hbound2 : εφ * δ ≤ εφ * ‖Xi_line (t:ℂ)‖ :=
        mul_le_mul_of_nonneg_left hδb hεφpos.le
      linarith
    have hLprop : ∀ t ∈ Set.Icc t₀ (t₀ + b'), (Xi_line (t:ℂ)).im = 0 ∧ Xi_line (t:ℂ) ≠ 0 := by
      intro t ht
      refine ⟨Xi_line_real t, ?_⟩
      have hδb := hδ_bound t ht
      have hpos : 0 < ‖Xi_line (t:ℂ)‖ := lt_of_lt_of_le hδpos hδb
      exact norm_pos_iff.mp hpos
    have hpis := phase_increment_small hθnn hb'pos hεφpos hεφlt hLprop hclose
    rw [Real.dist_eq, sub_zero]
    have hnn : 0 ≤ s k * (n k:ℝ) := by positivity
    rw [abs_of_nonneg hnn]
    rw [hθdef] at hpis
    nlinarith [hpis, hεφle, hb'pos]
  -- final contradiction: Xi_line is constant on ℝ
  apply Xi_line_not_const_on_real
  intro t
  have hconvU : TendstoLocallyUniformlyOn
      (fun k z => c k * isingZ (n k) (J k) (β k) (fun _ => Complex.exp (I * (s k:ℂ) * z)))
      Xi_line atTop Set.univ := hconv.tendstoLocallyUniformlyOn
  have hft : Tendsto (fun k => typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ))
      atTop (𝓝 (Xi_line (t:ℂ))) := hconvU.tendsto_at (Set.mem_univ (t:ℂ))
  have hf0 : Tendsto (fun k => typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ))
      atTop (𝓝 (Xi_line (0:ℂ))) := hconvU.tendsto_at (Set.mem_univ (0:ℂ))
  have hnormf0 : Tendsto (fun k => ‖typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)‖)
      atTop (𝓝 ‖Xi_line (0:ℂ)‖) := hf0.norm
  have hRHS : Tendsto (fun k => ‖typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)‖ *
      (s k * (n k:ℝ)) * |t|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)‖ *
        (s k * (n k:ℝ))) atTop (𝓝 (‖Xi_line (0:ℂ)‖ * 0)) := hnormf0.mul hSN_tendsto
    have h2 := h1.mul (tendsto_const_nhds (x := |t|))
    simpa using h2
  have hLip : ∀ k, ‖typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ) -
      typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)‖ ≤
      ‖typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)‖ * (s k * (n k:ℝ)) * |t| :=
    fun k => approximant_lipschitz_of_phase (n k) (J k) (β k) (s k) (c k) (hs k).le t
  have hsqueeze : Tendsto (fun k => ‖typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ) -
      typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) hLip hRHS
  have hdiff0 : Tendsto (fun k => typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ) -
      typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hsqueeze
  have hdiffval : Tendsto (fun k => typedApproximant (n k) (J k) (β k) (s k) (c k) (t:ℂ) -
      typedApproximant (n k) (J k) (β k) (s k) (c k) (0:ℂ)) atTop
      (𝓝 (Xi_line (t:ℂ) - Xi_line (0:ℂ))) := hft.sub hf0
  have heq : Xi_line (t:ℂ) - Xi_line (0:ℂ) = 0 := tendsto_nhds_unique hdiffval hdiff0
  have hXieq : Xi_line (t:ℂ) = Xi_line (0:ℂ) := sub_eq_zero.mp heq
  simpa using hXieq

end

end RHClose.TypedDoor

/-- The original Lee–Yang door theorem name, backed by the completed phase-obstruction proof.
Import `RHClose.TypedDoorUnsatisfiable` to use this compatibility alias. -/
theorem RHClose.LeeYangDoor.typed_door_unsatisfiable :
    ¬ RiemannHypothesis.LeeYangBridge.LeeYangRepresentation :=
  RHClose.TypedDoor.typed_door_unsatisfiable
