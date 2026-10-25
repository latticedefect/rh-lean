/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.Hadamard
import RiemannHypothesis.XiConj
import RHClose.WaveDoor
import RHClose.StripApproxAlgebra

/-!
# RHClose.XiStripApprox — `Xi_line` is a limit of real polynomials with roots in `|Im| ≤ ½`; de Bruijn's (7.4) unconditional (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search paid (2026-09-05):** the Hadamard factorisation of `ξ` is ALREADY in the kernel —
`RiemannHypothesis/Hadamard.lean` (namespace `RiemannHypothesis.Xi`): `xi_eq_exp_mul_xiProduct : ∃ A B : ℂ, ∀ s, xi s =
cexp (A + B*s) * xiProduct s`, `xiProduct s = ∏' u : XiZeros, xiFactor u s`, `xiFactor u s = ((1 − s/u)·e^{s/u})^{xiDivisor u}`,
`xiFactor_multipliableLocallyUniformlyOn`, `xiZeros_summable_inv_sq`, `xiZeros_finite_norm_le`; all pure trio (own print).
This file is ASSEMBLY on it: de Bruijn's Theorem 6 for `ξ` (`Refs/papers/debruijn1950.md` §3), i.e. `StripApprox ½ Xi_line`,
and hence his (7.4) with no hypothesis left.

**The argument.** In `z` (`Xi_line z = xi (½ + iz)`) a zero `u` of `ξ` sits at `zOf u = −i(u − ½)`, with `|Im (zOf u)| = |Re u − ½|
≤ ½` (trivial strip). The zero set is closed under `u ↦ 1 − u` (functional equation) and `u ↦ ū` (`xi_conj`), so in `z` it is closed
under `z ↦ −z` and `z ↦ z̄`. Take the symmetric exhaustion `S_n = {u : |u − ½| ≤ n}` (finite, closed under both). The partial
products `P_n(s) = e^{A+Bs}∏_{u∈S_n} xiFactor u s` converge to `xi` locally uniformly (`MultipliableLocallyUniformlyOn` along the
monotone exhaustion, `Filter.tendsto_atTop_finset_of_monotone`). In `z`, `P_n(½ + iz) = c_n · e^{β_n z} · R_n(z)` where `R_n` is
the monic polynomial with roots `zOf u` (`u ∈ S_n`, with multiplicity) — REAL, since its root multiset is conjugation-closed — and
`β_n = i(B + Σ_{u∈S_n} 1/u)`, `c_n ∈ ℂ`. Pairing `u` with `1 − u` gives `Σ_{S_n} 1/u = Σ_{pairs} 1/(u(1−u))`, real; `B` is real
(real-symmetry of `ξ` and of the product); so `β_n ∈ iℝ`, and `β_n → 0` because the limit `Xi_line` is even. Hence
`(Re c_n)·R_n → Xi_line` locally uniformly (`e^{β_n z} → 1` locally uniformly; `Im c_n → 0` from `P_n(½) → ξ(½) ∈ ℝ`), each
`(Re c_n)·R_n` a real polynomial with roots in `|Im| ≤ ½`: `StripApprox ½ Xi_line`. Then `WaveDoor.deBruijn_seven_four_of_stripApprox`
gives (7.4), with `waveAvg ½ Xi_line ≠ 0` from its value `ξ(0) + ξ(1) = 1` at `z = 0`.

**Stands on:** `RiemannHypothesis/Hadamard.lean` (names above), `RiemannHypothesis/Xi.lean` (`xi_zero_iff`, `IsNontrivialZero`,
the functional equation), `RiemannHypothesis/XiConj.lean` (`xi_conj`), `RiemannHypothesis/LeeYangBridge.lean` (`Xi_line`,
`Xi_line_at_I_div_two`), `RHClose/WaveDoor.lean` (`StripApprox`, `deBruijn_seven_four_of_stripApprox`),
`RHClose/StripApproxAlgebra.lean` (closure lemmas), Mathlib (`MultipliableLocallyUniformlyOn`, `Filter.tendsto_atTop_finset_of_monotone`,
`Polynomial.map`, `Polynomial.roots`, `Complex.tendsto_one_add_div_pow_exp`).
-/

namespace RHClose.XiStripApprox

open Complex Filter Topology Polynomial RiemannHypothesis.Xi RiemannHypothesis.LeeYangBridge RHClose.WaveDoor

noncomputable section

/-! ## §1 The zero set in `z`-coordinates -/

/-- The `z`-coordinate of a point `u` of the `s`-plane: `zOf u = −i(u − ½)`, so `½ + (zOf u)·i = u`. -/
def zOf (u : ℂ) : ℂ := -I * (u - 1 / 2)

theorem half_add_zOf_mul_I (u : ℂ) : (1 : ℂ) / 2 + zOf u * I = u := by
  unfold zOf
  exact RiemannHypothesis.LeeYangBridge.affine_inverse u

theorem Xi_line_zOf {u : ℂ} (h : xi u = 0) : Xi_line (zOf u) = 0 := by
  unfold Xi_line
  rw [half_add_zOf_mul_I]
  exact h

/-- The trivial strip: a zero of `ξ` has `0 < Re u < 1`, so `|Im (zOf u)| = |Re u − ½| ≤ ½`. -/
theorem zOf_im_abs_le {u : ℂ} (h : xi u = 0) : |(zOf u).im| ≤ 1 / 2 := by
  obtain ⟨-, hre0, hre1⟩ := (xi_zero_iff u).mp h
  have him : (zOf u).im = 1 / 2 - u.re := by
    unfold zOf
    simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [him, abs_le]
  constructor <;> linarith

/-- Zeros of `ξ` are closed under `u ↦ 1 − u` (functional equation) and under conjugation (`xi_conj`). -/
theorem xi_zero_one_sub {u : ℂ} (h : xi u = 0) : xi (1 - u) = 0 := by
  have hone_sub : xi (1 - u) = xi u := by
    unfold xi
    rw [completedRiemannZeta₀_one_sub]
    ring
  rw [hone_sub, h]

theorem xi_zero_conj {u : ℂ} (h : xi u = 0) : xi ((starRingEnd ℂ) u) = 0 :=
  RiemannHypothesis.Xi.xi_zero_conj h

/-- **A holomorphic function's conj-conj reflection is holomorphic**, with conjugated derivative:
if `f` has derivative `f'` at `z`, then `w ↦ conj (f (conj w))` has derivative `conj f'` at `conj z`
(the slope of the reflected function at `conj z` is the conjugate of the slope of `f` at `z`,
pulled back along the homeomorphism `conj`). -/
private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasDerivAt (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) ((starRingEnd ℂ) f')
      ((starRingEnd ℂ) z) := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have htendsto : Tendsto (fun w : ℂ => (starRingEnd ℂ) w) (𝓝[≠] ((starRingEnd ℂ) z)) (𝓝[≠] z) := by
    have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    have h1 : ContinuousAt (starRingEnd ℂ) ((starRingEnd ℂ) z) := hcont.continuousAt
    have h2 := h1.tendsto
    rw [Complex.conj_conj] at h2
    apply Tendsto.inf h2
    rw [tendsto_principal_principal]
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
    intro hc
    apply hw
    have := congrArg (starRingEnd ℂ) hc
    simpa using this
  have hcomp : Tendsto ((starRingEnd ℂ) ∘ slope f z ∘ (starRingEnd ℂ))
      (𝓝[≠] ((starRingEnd ℂ) z)) (𝓝 ((starRingEnd ℂ) f')) :=
    (Complex.continuous_conj.continuousAt (x := f')).tendsto.comp (h.comp htendsto)
  apply hcomp.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
  have hwz : (starRingEnd ℂ) w ≠ z := by
    intro hc
    apply hw
    have := congrArg (starRingEnd ℂ) hc
    simpa using this
  have hne1 : w - (starRingEnd ℂ) z ≠ 0 := by
    intro hc
    apply hw
    linear_combination hc
  simp only [Function.comp_apply, slope_def_field]
  rw [map_div₀]
  have hconjden : (starRingEnd ℂ) ((starRingEnd ℂ) w - z) = w - (starRingEnd ℂ) z := by
    simp
  rw [hconjden, map_sub, Complex.conj_conj]

/-- **The conj-conj reflection of an analytic function is analytic** at the reflected point. -/
private theorem analyticAt_conj_comp_conj {A : ℂ → ℂ} {z₀ : ℂ} (hA : AnalyticAt ℂ A z₀) :
    AnalyticAt ℂ (fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t))) ((starRingEnd ℂ) z₀) := by
  have hevA : ∀ᶠ y in nhds z₀, DifferentiableAt ℂ A y :=
    hA.eventually_analyticAt.mono (fun y hy => hy.differentiableAt)
  rw [Metric.eventually_nhds_iff] at hevA
  obtain ⟨ε, hεpos, hballA⟩ := hevA
  have hballB : DifferentiableOn ℂ (fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t)))
      (Metric.ball ((starRingEnd ℂ) z₀) ε) := by
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    have hdA : DifferentiableAt ℂ A ((starRingEnd ℂ) t) := by
      apply hballA
      rw [Metric.mem_ball] at ht
      rw [dist_eq_norm] at ht ⊢
      have heq : (starRingEnd ℂ) t - z₀ = (starRingEnd ℂ) (t - (starRingEnd ℂ) z₀) := by simp
      rw [heq, Complex.norm_conj]
      exact ht
    have hres := (hasDerivAt_conj_comp_conj hdA.hasDerivAt).differentiableAt
    rwa [Complex.conj_conj] at hres
  exact (hballB.analyticOnNhd Metric.isOpen_ball) _ (Metric.mem_ball_self hεpos)

/-- `ξ` reflected through conjugation twice is itself (unwinding `xi_conj`). -/
private theorem xi_reflect (t : ℂ) : xi t = (starRingEnd ℂ) (xi ((starRingEnd ℂ) t)) := by
  have h := RiemannHypothesis.Xi.xi_conj ((starRingEnd ℂ) t)
  rwa [Complex.conj_conj] at h

/-- **Multiplicities are conjugation-invariant**: a zero `u` of `ξ` and its conjugate `ū` carry the
same order (transport the local factorization at `u` through `xi_reflect`). -/
private theorem xiDivisor_conj (u₀ : XiZeros) :
    xiDivisor ((starRingEnd ℂ) u₀.val) = xiDivisor u₀.val := by
  obtain ⟨A, hAan, hA0, hev⟩ := xi_locally_eq_pow_smul u₀
  set m : ℕ := (xiDivisor u₀.val).toNat with hmdef
  set B : ℂ → ℂ := fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t)) with hBdef
  have hBan : AnalyticAt ℂ B ((starRingEnd ℂ) u₀.val) := analyticAt_conj_comp_conj hAan
  have hB0 : B ((starRingEnd ℂ) u₀.val) ≠ 0 := by
    rw [hBdef]
    simp only [Complex.conj_conj]
    intro hc
    exact hA0 ((starRingEnd ℂ).injective (by simpa using hc))
  have htendsto : Tendsto (fun t : ℂ => (starRingEnd ℂ) t) (nhds ((starRingEnd ℂ) u₀.val)) (nhds u₀.val) := by
    have := (Complex.continuous_conj.continuousAt (x := (starRingEnd ℂ) u₀.val)).tendsto
    simpa using this
  have hpull := htendsto.eventually hev
  have heqxi : ∀ᶠ t in nhds ((starRingEnd ℂ) u₀.val), xi t = (t - (starRingEnd ℂ) u₀.val) ^ m • B t := by
    filter_upwards [hpull] with t ht
    have hr := xi_reflect t
    rw [ht] at hr
    rw [hr]
    simp only [smul_eq_mul, map_mul, map_pow]
    rw [hBdef]
    congr 2
    simp
  have hordereq : analyticOrderAt xi ((starRingEnd ℂ) u₀.val) = (m : ℕ∞) :=
    (xi_differentiable.analyticAt _).analyticOrderAt_eq_natCast.mpr ⟨B, hBan, hB0, heqxi⟩
  have hmeroU : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  have hdiv2 : xiDivisor ((starRingEnd ℂ) u₀.val) = (m : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      (xi_differentiable.analyticAt _).meromorphicOrderAt_eq, hordereq]
    rfl
  have hZnn : (0 : ℤ) ≤ xiDivisor u₀.val := by exact_mod_cast xiDivisor_nonneg u₀.val
  have hdiv1 : xiDivisor u₀.val = (m : ℤ) := by rw [hmdef]; exact (Int.toNat_of_nonneg hZnn).symm
  rw [hdiv2, hdiv1]

/-- Conjugation as a self-map of `XiZeros` (an involution, by `xi_zero_conj`). -/
private def conjZeroMap (u : XiZeros) : XiZeros :=
  ⟨(starRingEnd ℂ) u.val, RiemannHypothesis.Xi.xi_zero_conj u.property⟩

private theorem conjZeroMap_involutive : Function.Involutive conjZeroMap := by
  intro u
  apply Subtype.ext
  show (starRingEnd ℂ) ((starRingEnd ℂ) u.val) = u.val
  simp

/-- Conjugation as a bijection of `XiZeros`. -/
private def conjZeroEquiv : XiZeros ≃ XiZeros :=
  Function.Involutive.toPerm conjZeroMap conjZeroMap_involutive

/-- Each genus-1 factor conjugates through the reflected zero. -/
private theorem xiFactor_conj (u : XiZeros) (s : ℂ) :
    xiFactor (conjZeroEquiv u) ((starRingEnd ℂ) s) = (starRingEnd ℂ) (xiFactor u s) := by
  have hval : (conjZeroEquiv u).val = (starRingEnd ℂ) u.val := rfl
  unfold xiFactor
  rw [hval, xiDivisor_conj u, map_pow, map_mul, map_sub, map_one, map_div₀, ← Complex.exp_conj,
    map_div₀]

/-- **The Hadamard product is real-symmetric.** -/
private theorem xiProduct_conj (s : ℂ) :
    xiProduct ((starRingEnd ℂ) s) = (starRingEnd ℂ) (xiProduct s) := by
  have hmul : Multipliable (fun u : XiZeros => xiFactor u s) := xiFactor_multipliable s
  have hprodconj : HasProd (fun u : XiZeros => (starRingEnd ℂ) (xiFactor u s)) ((starRingEnd ℂ) (xiProduct s)) :=
    hmul.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
  have hreindex : HasProd (fun u : XiZeros => xiFactor (conjZeroEquiv u) ((starRingEnd ℂ) s))
      ((starRingEnd ℂ) (xiProduct s)) := by
    have heq : (fun u : XiZeros => xiFactor (conjZeroEquiv u) ((starRingEnd ℂ) s))
        = fun u => (starRingEnd ℂ) (xiFactor u s) := funext (fun u => xiFactor_conj u s)
    rw [heq]
    exact hprodconj
  have h1 : (∏' u : XiZeros, xiFactor (conjZeroEquiv u) ((starRingEnd ℂ) s)) = (starRingEnd ℂ) (xiProduct s) :=
    hreindex.tprod_eq
  rw [← h1]
  exact (Equiv.tprod_eq conjZeroEquiv (fun v => xiFactor v ((starRingEnd ℂ) s))).symm

/-- `B` in `xi_eq_exp_mul_xiProduct` is real: `ξ` and the canonical product are both real-symmetric. -/
theorem hadamard_B_real : ∃ A : ℂ, ∃ B : ℝ, ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s := by
  obtain ⟨A₀, B₀, hAB⟩ := xi_eq_exp_mul_xiProduct
  set E : ℂ → ℂ := fun s => cexp (A₀ + B₀ * s) with hEdef
  have hEcont : Continuous E := by rw [hEdef]; fun_prop
  have hL : Continuous (fun s => (starRingEnd ℂ) (E s)) := Complex.continuous_conj.comp hEcont
  have hR : Continuous (fun s => E ((starRingEnd ℂ) s)) := hEcont.comp Complex.continuous_conj
  have heqOn : Set.EqOn (fun s => (starRingEnd ℂ) (E s)) (fun s => E ((starRingEnd ℂ) s))
      {s : ℂ | xi s ≠ 0} := by
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    have hPne : xiProduct s ≠ 0 := xiProduct_ne_zero hs
    have hconjPne : (starRingEnd ℂ) (xiProduct s) ≠ 0 := by simpa using hPne
    have h1 : (starRingEnd ℂ) (xi s) = xi ((starRingEnd ℂ) s) := (RiemannHypothesis.Xi.xi_conj s).symm
    have h2 : xi s = E s * xiProduct s := hAB s
    have h3 : xi ((starRingEnd ℂ) s) = E ((starRingEnd ℂ) s) * xiProduct ((starRingEnd ℂ) s) :=
      hAB ((starRingEnd ℂ) s)
    rw [xiProduct_conj] at h3
    rw [h2, map_mul] at h1
    rw [h3] at h1
    exact mul_right_cancel₀ hconjPne h1
  have hdense : Dense {s : ℂ | xi s ≠ 0} := by
    have hcnt := (RiemannHypothesis.Xi.xiZeroSet_countable).dense_compl ℂ
    simpa [Set.compl_setOf] using hcnt
  have hall : (fun s => (starRingEnd ℂ) (E s)) = (fun s => E ((starRingEnd ℂ) s)) :=
    Continuous.ext_on hdense hL hR heqOn
  have hfun : ∀ s : ℂ, (starRingEnd ℂ) (E s) = E ((starRingEnd ℂ) s) := fun s => congrFun hall s
  have hstep1 : ∀ w : ℂ, cexp ((starRingEnd ℂ) A₀ + (starRingEnd ℂ) B₀ * w) = cexp (A₀ + B₀ * w) := by
    intro w
    have h := hfun ((starRingEnd ℂ) w)
    rw [Complex.conj_conj] at h
    simp only [hEdef] at h
    rw [← Complex.exp_conj] at h
    rw [map_add, map_mul, Complex.conj_conj] at h
    exact h
  have hstep2 : ∀ w : ℂ, cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * w) = 1 := by
    intro w
    have h1 := hstep1 w
    have h2 : cexp ((starRingEnd ℂ) A₀ + (starRingEnd ℂ) B₀ * w) * cexp (-(A₀ + B₀ * w))
        = cexp (A₀ + B₀ * w) * cexp (-(A₀ + B₀ * w)) := by rw [h1]
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at h2
    rw [← h2]
    congr 1
    ring
  have hderiv0 : ((starRingEnd ℂ) B₀ - B₀) = 0 := by
    have hh : (fun w => cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * w)) = fun _ => (1 : ℂ) :=
      funext hstep2
    have hd1 : HasDerivAt (fun w => cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * w))
        (cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * (0 : ℂ)) * ((starRingEnd ℂ) B₀ - B₀)) 0 := by
      have hcomp := (Complex.hasDerivAt_exp
          (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * (0 : ℂ))).comp 0
        (((hasDerivAt_const (0 : ℂ) (((starRingEnd ℂ) A₀ - A₀))).add
          ((hasDerivAt_id (0 : ℂ)).const_mul ((starRingEnd ℂ) B₀ - B₀))))
      simpa using hcomp
    rw [hh] at hd1
    have hd2 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 0 := hasDerivAt_const 0 1
    have hu := hd1.unique hd2
    rw [hstep2 0] at hu
    simpa using hu
  have hBreal : (starRingEnd ℂ) B₀ = B₀ := by linear_combination hderiv0
  have hB0im : B₀.im = 0 := Complex.conj_eq_iff_im.mp hBreal
  refine ⟨A₀, B₀.re, fun s => ?_⟩
  have hcast : (↑B₀.re : ℂ) = B₀ := by
    apply Complex.ext
    · simp
    · simp [hB0im]
  rw [hcast]
  exact hAB s

/-! ## §2 The symmetric exhaustion and the partial products -/

/-- The zeros with `|u − ½| ≤ n`, as a `Finset` of `XiZeros` (finite by `xiZeros_finite_norm_le`; closed under `u ↦ 1 − u`
and conjugation). -/
def zerosBall (n : ℕ) : Finset XiZeros := by
  classical
  exact (Set.Finite.toFinset (s := {u : XiZeros | ‖u.val - 1 / 2‖ ≤ n})
    (Set.Finite.subset (RiemannHypothesis.Xi.xiZeros_finite_norm_le (n + 1)) (by
      intro u hu
      simp only [Set.mem_setOf_eq] at hu ⊢
      have h1 : ‖u.val‖ = ‖(u.val - 1 / 2) + 1 / 2‖ := by ring_nf
      have h2 : ‖u.val‖ ≤ ‖u.val - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by rw [h1]; exact norm_add_le _ _
      have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h4 : ((n : ℝ) + 1 / 2) ≤ (n : ℝ) + 1 := by linarith
      linarith [hu])))

theorem zerosBall_mono {m n : ℕ} (h : m ≤ n) : zerosBall m ⊆ zerosBall n := by
  unfold zerosBall
  intro u hu
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hu ⊢
  exact hu.trans (by exact_mod_cast h)

theorem zerosBall_exhaust (F : Finset XiZeros) : ∃ n, F ⊆ zerosBall n := by
  classical
  obtain ⟨R, hR⟩ := (F.image (fun u => ‖u.val - 1 / 2‖)).exists_le
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, fun u hu => ?_⟩
  unfold zerosBall
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hle := hR _ (Finset.mem_image_of_mem _ hu)
  linarith

/-- The partial products along the exhaustion converge to `ξ` locally uniformly. -/
theorem tendsto_partialProduct (A : ℂ) (B : ℝ) (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly
      (fun n s => cexp (A + (B : ℂ) * s) * ∏ u ∈ zerosBall n, xiFactor u s) xi atTop := by
  have htlu : TendstoLocallyUniformlyOn (fun (F : Finset XiZeros) s => ∏ u ∈ F, xiFactor u s)
      xiProduct atTop Set.univ :=
    xiFactor_multipliableLocallyUniformlyOn.hasProdLocallyUniformlyOn
  have htlu' : TendstoLocallyUniformly (fun (F : Finset XiZeros) s => ∏ u ∈ F, xiFactor u s)
      xiProduct atTop := tendstoLocallyUniformlyOn_univ.mp htlu
  have htend : Filter.Tendsto zerosBall atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone (fun m n h => zerosBall_mono h)
      (fun x => (zerosBall_exhaust {x}).imp (fun n hn => hn (Finset.mem_singleton_self x)))
  have hcompu : TendstoLocallyUniformly (fun n s => ∏ u ∈ zerosBall n, xiFactor u s) xiProduct atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at htlu' ⊢
    intro K hK
    have hK' := htlu' K hK
    rw [Metric.tendstoUniformlyOn_iff] at hK' ⊢
    intro ε hε
    exact htend.eventually (hK' ε hε)
  have hbdd : ∀ (f : ℂ → ℂ), Continuous f →
      ∀ x, Filter.IsBoundedUnder (· ≤ ·) (nhds x) (fun y => dist (f y) 0) :=
    fun f hf x => ((hf.dist continuous_const).tendsto x).isBoundedUnder_le
  have hconstseq : TendstoLocallyUniformly (fun (_ : ℕ) (s : ℂ) => cexp (A + (B : ℂ) * s))
      (fun s => cexp (A + (B : ℂ) * s)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards with n z _
    simp only [dist_self]
    exact hε
  have hEcont : Continuous (fun s : ℂ => cexp (A + (B : ℂ) * s)) := by fun_prop
  have hPcont : Continuous xiProduct := xiProduct_differentiable.continuous
  have hmul := hconstseq.mul₀_of_isBoundedUnder hcompu (hbdd _ hEcont) (hbdd _ hPcont)
  have heq1 : (fun (_ : ℕ) (s : ℂ) => cexp (A + (B : ℂ) * s)) *
      (fun n s => ∏ u ∈ zerosBall n, xiFactor u s)
      = fun n s => cexp (A + (B : ℂ) * s) * ∏ u ∈ zerosBall n, xiFactor u s := rfl
  have heq2 : (fun s : ℂ => cexp (A + (B : ℂ) * s)) * xiProduct = xi := by
    funext s
    exact (hAB s).symm
  rw [heq1, heq2] at hmul
  exact hmul

/-! ## §3 The real polynomial with the zeros of `S_n` as roots -/

/-- The functional equation `ξ(1−s) = ξ(s)`. -/
private theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- **The analytic order of `ξ` is invariant under `s ↦ 1 − s`** (the functional equation composed
with the degree-1 map `s ↦ 1 − s`, via `AnalyticAt.analyticOrderAt_comp`). -/
private theorem analyticOrderAt_xi_one_sub (w : ℂ) :
    analyticOrderAt xi (1 - w) = analyticOrderAt xi w := by
  have hcomp : xi ∘ (fun s : ℂ => 1 - s) = xi := funext (fun s => xi_one_sub s)
  have hg : AnalyticAt ℂ (fun s : ℂ => 1 - s) w := by fun_prop
  have hf' : AnalyticAt ℂ xi ((fun s : ℂ => 1 - s) w) := xi_differentiable.analyticAt _
  have hoc := hf'.analyticOrderAt_comp hg
  rw [hcomp] at hoc
  have hbase : analyticOrderAt (fun s : ℂ => s - w) w = (1 : ℕ) := by
    have hAn : AnalyticAt ℂ (fun s : ℂ => s - w) w := by fun_prop
    exact hAn.analyticOrderAt_eq_natCast.mpr
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall (fun z => by simp)⟩
  have hlin : analyticOrderAt (fun s : ℂ => (fun s : ℂ => 1 - s) s - (fun s : ℂ => 1 - s) w) w = 1 := by
    have heq : (fun s : ℂ => (1 : ℂ) - s - (1 - w)) = -(fun s : ℂ => s - w) := by
      funext s; simp
    show analyticOrderAt (fun s : ℂ => (1 : ℂ) - s - (1 - w)) w = 1
    rw [heq, analyticOrderAt_neg]
    exact hbase
  rw [hlin, mul_one] at hoc
  exact hoc.symm

/-- The `xiDivisor` of any point is the `toNat`-cast of `xi`'s analytic order there (general
bridge, reused for both the conjugation and the `1 − s` reflection). -/
private theorem xiDivisor_eq_of_analyticOrderAt_eq {z : ℂ} {m : ℕ}
    (horder : analyticOrderAt xi z = (m : ℕ∞)) : xiDivisor z = (m : ℤ) := by
  have hmeroU : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
    (xi_differentiable.analyticAt _).meromorphicOrderAt_eq, horder]
  rfl

/-- **Multiplicities are invariant under `u ↦ 1 − u`.** -/
private theorem xiDivisor_one_sub (u₀ : XiZeros) :
    xiDivisor (1 - u₀.val) = xiDivisor u₀.val := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (xi_analyticOrderAt_ne_top u₀.val)
  rw [xiDivisor_eq_of_analyticOrderAt_eq ((analyticOrderAt_xi_one_sub u₀.val).trans hm.symm),
    xiDivisor_eq_of_analyticOrderAt_eq hm.symm]

/-- The reflection `u ↦ 1 − ū` as a self-map of `XiZeros` (functional equation + conjugation). -/
private def sigmaZeroMap (u : XiZeros) : XiZeros :=
  ⟨1 - (starRingEnd ℂ) u.val, xi_zero_one_sub (xi_zero_conj u.property)⟩

private theorem sigmaZeroMap_involutive : Function.Involutive sigmaZeroMap := by
  intro u
  apply Subtype.ext
  show (1 : ℂ) - (starRingEnd ℂ) (1 - (starRingEnd ℂ) u.val) = u.val
  simp

/-- The reflection `u ↦ 1 − ū` as a bijection of `XiZeros`. -/
private def sigmaZeroEquiv : XiZeros ≃ XiZeros :=
  Function.Involutive.toPerm sigmaZeroMap sigmaZeroMap_involutive

private theorem sigmaZeroEquiv_val (u : XiZeros) :
    (sigmaZeroEquiv u).val = 1 - (starRingEnd ℂ) u.val := rfl

/-- The `z`-coordinate of the reflected zero is the conjugate of the original's. -/
private theorem sigmaZeroMap_zOf (u : XiZeros) :
    zOf (sigmaZeroEquiv u).val = (starRingEnd ℂ) (zOf u.val) := by
  rw [sigmaZeroEquiv_val]
  unfold zOf
  have h1 : (1 : ℂ) - (starRingEnd ℂ) u.val - 1 / 2 = (starRingEnd ℂ) (1 / 2 - u.val) := by
    simp only [map_sub, map_one, map_div₀, map_ofNat]
    ring
  rw [h1]
  simp only [map_mul, map_neg, Complex.conj_I, map_sub]
  ring

/-- The reflection preserves the ball `‖u − ½‖ ≤ n`. -/
private theorem sigmaZeroMap_preserves_ball (u : XiZeros) :
    ‖(sigmaZeroEquiv u).val - 1 / 2‖ = ‖u.val - 1 / 2‖ := by
  rw [sigmaZeroEquiv_val]
  have h1 : (1 : ℂ) - (starRingEnd ℂ) u.val - 1 / 2 = (starRingEnd ℂ) (1 / 2 - u.val) := by
    simp only [map_sub, map_one, map_div₀, map_ofNat]
    ring
  rw [h1, Complex.norm_conj, ← norm_neg (1 / 2 - u.val)]
  congr 1
  ring

/-- The reflection preserves multiplicity. -/
private theorem xiDivisor_sigmaZeroMap (u : XiZeros) :
    xiDivisor (sigmaZeroEquiv u).val = xiDivisor u.val := by
  rw [sigmaZeroEquiv_val,
    xiDivisor_one_sub ⟨(starRingEnd ℂ) u.val, RiemannHypothesis.Xi.xi_zero_conj u.property⟩]
  exact xiDivisor_conj u

private instance : DecidableEq XiZeros := Classical.decEq _

/-- The reflection preserves each `zerosBall n` as a set. -/
private theorem zerosBall_sigma_invariant (n : ℕ) :
    (zerosBall n).image sigmaZeroEquiv = zerosBall n := by
  have hmem : ∀ u : XiZeros, u ∈ zerosBall n → sigmaZeroEquiv u ∈ zerosBall n := by
    intro u hu
    unfold zerosBall at hu ⊢
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hu ⊢
    rwa [sigmaZeroMap_preserves_ball]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hmem u hu
  · intro u hu
    refine Finset.mem_image.mpr ⟨sigmaZeroEquiv u, hmem u hu, ?_⟩
    exact sigmaZeroMap_involutive u

/-- The polynomial `∏_{u ∈ S_n} (X − zOf u)^{mult}` over `ℂ` is the image of a REAL polynomial (its root multiset is closed
under conjugation because `S_n` and the zero set are). -/
theorem exists_real_zeroPoly (n : ℕ) :
    ∃ P : ℝ[X], P.map (algebraMap ℝ ℂ) =
      ∏ u ∈ zerosBall n, (X - C (zOf u.val)) ^ (xiDivisor u.val).toNat := by
  classical
  set Q : ℂ[X] := ∏ u ∈ zerosBall n, (X - C (zOf u.val)) ^ (xiDivisor u.val).toNat with hQdef
  have hterm : ∀ u : XiZeros, ((X - C (zOf u.val)) ^ (xiDivisor u.val).toNat).map (starRingEnd ℂ)
      = (X - C (zOf (sigmaZeroEquiv u).val)) ^ (xiDivisor (sigmaZeroEquiv u).val).toNat := by
    intro u
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      xiDivisor_sigmaZeroMap, sigmaZeroMap_zOf]
  have hQconj : Q.map (starRingEnd ℂ) = Q := by
    calc Q.map (starRingEnd ℂ)
        = ∏ u ∈ zerosBall n, ((X - C (zOf u.val)) ^ (xiDivisor u.val).toNat).map (starRingEnd ℂ) := by
          rw [hQdef, Polynomial.map_prod]
      _ = ∏ u ∈ zerosBall n,
            (X - C (zOf (sigmaZeroEquiv u).val)) ^ (xiDivisor (sigmaZeroEquiv u).val).toNat :=
          Finset.prod_congr rfl (fun u _ => hterm u)
      _ = ∏ v ∈ (zerosBall n).image sigmaZeroEquiv, (X - C (zOf v.val)) ^ (xiDivisor v.val).toNat :=
          (Finset.prod_image (f := fun v : XiZeros => (X - C (zOf v.val)) ^ (xiDivisor v.val).toNat)
            (s := zerosBall n) (g := sigmaZeroEquiv) sigmaZeroEquiv.injective.injOn).symm
      _ = ∏ v ∈ zerosBall n, (X - C (zOf v.val)) ^ (xiDivisor v.val).toNat := by
          rw [zerosBall_sigma_invariant]
      _ = Q := hQdef.symm
  set P : ℝ[X] := ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff k).re * Polynomial.X ^ k
    with hPdef
  refine ⟨P, ?_⟩
  apply Polynomial.ext
  intro j
  have hPcoeff : P.coeff j = (Q.coeff j).re := by
    rw [hPdef, Polynomial.finset_sum_coeff]
    by_cases hj : j ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hkj
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
      · intro hnj
        exact absurd hj hnj
    · have hjdeg : Q.natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      have hzero : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hjdeg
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
  rw [Polynomial.coeff_map, hPcoeff, Complex.coe_algebraMap]
  have hconjcoeff : (starRingEnd ℂ) (Q.coeff j) = Q.coeff j := by
    have h := congrArg (fun p : ℂ[X] => p.coeff j) hQconj
    simp only [Polynomial.coeff_map] at h
    exact h
  exact Complex.conj_eq_iff_re.mp hconjcoeff

/-! ## §4 The theorem and de Bruijn's (7.4) -/

/-- Each genus-1 factor, read in `z`-coordinates: `xiFactor u (½+zI) = ((-I/u)(z-zOf u)·e^{1/(2u)}·e^{zI/u})^m`. -/
private theorem xiFactor_half_add (u : XiZeros) (z : ℂ) :
    xiFactor u (1 / 2 + z * I) =
      ((-I / u.val) * (z - zOf u.val) * cexp (1 / (2 * u.val)) * cexp (z * I / u.val))
        ^ (xiDivisor u.val).toNat := by
  have hune : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
  unfold xiFactor
  congr 1
  have hz : u.val - (1 / 2 + z * I) = -I * (z - zOf u.val) := by
    have h := half_add_zOf_mul_I u.val
    calc u.val - (1 / 2 + z * I) = (1 / 2 + zOf u.val * I) - (1 / 2 + z * I) := by rw [h]
      _ = -I * (z - zOf u.val) := by ring
  have hsub : (1 : ℂ) - (1 / 2 + z * I) / u.val = (-I / u.val) * (z - zOf u.val) := by
    field_simp
    linear_combination (-2 : ℂ) * half_add_zOf_mul_I u.val
  have hexp : cexp ((1 / 2 + z * I) / u.val) = cexp (1 / (2 * u.val)) * cexp (z * I / u.val) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
  rw [hsub, hexp]
  ring

/-- The real polynomial with roots `zOf u`, `u ∈ zerosBall n` (a fixed choice from `exists_real_zeroPoly`). -/
private noncomputable def zStripP (n : ℕ) : ℝ[X] := (exists_real_zeroPoly n).choose

private theorem zStripP_spec (n : ℕ) :
    (zStripP n).map (algebraMap ℝ ℂ) =
      ∏ u ∈ zerosBall n, (X - C (zOf u.val)) ^ (xiDivisor u.val).toNat :=
  (exists_real_zeroPoly n).choose_spec

/-- The total multiplicity of the zeros in `zerosBall n`. -/
private noncomputable def zStripD (n : ℕ) : ℕ := ∑ u ∈ zerosBall n, (xiDivisor u.val).toNat

/-- The complex constant collecting all the `z`-independent factors of the partial product. -/
private noncomputable def zStripκ (A : ℂ) (B : ℝ) (n : ℕ) : ℂ :=
  cexp (A + (B : ℂ) / 2) *
    ∏ u ∈ zerosBall n, ((-I / u.val) * cexp (1 / (2 * u.val))) ^ (xiDivisor u.val).toNat

/-- The exponential rate of the partial product, read in `z`-coordinates. -/
private noncomputable def zStripβ (B : ℝ) (n : ℕ) : ℂ :=
  I * ((B : ℂ) + ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)

/-- **The exact algebraic decomposition** of the `n`-th partial product, in `z`-coordinates:
`e^{A+B(½+zI)}∏_{u∈S_n} xiFactor u (½+zI) = κ_n · e^{β_n z} · P_n(z)`. -/
private theorem partialProduct_eq (A : ℂ) (B : ℝ) (n : ℕ) (z : ℂ) :
    cexp (A + (B : ℂ) * (1 / 2 + z * I)) * ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I)
      = zStripκ A B n * cexp (zStripβ B n * z) * aeval z (zStripP n) := by
  have hterm : ∀ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I) =
      ((-I / u.val) * cexp (1 / (2 * u.val))) ^ (xiDivisor u.val).toNat
        * (z - zOf u.val) ^ (xiDivisor u.val).toNat
        * cexp (z * I / u.val) ^ (xiDivisor u.val).toNat := by
    intro u _
    rw [xiFactor_half_add]
    rw [show (-I / u.val) * (z - zOf u.val) * cexp (1 / (2 * u.val)) * cexp (z * I / u.val)
        = ((-I / u.val) * cexp (1 / (2 * u.val))) * (z - zOf u.val) * cexp (z * I / u.val) from
      by ring]
    rw [mul_pow, mul_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hexpsplit : cexp (A + (B : ℂ) * (1 / 2 + z * I))
      = cexp (A + (B : ℂ) / 2) * cexp ((B : ℂ) * z * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hpoly : ∏ u ∈ zerosBall n, (z - zOf u.val) ^ (xiDivisor u.val).toNat = aeval z (zStripP n) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, zStripP_spec, Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro u _
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hexpprod : ∏ u ∈ zerosBall n, cexp (z * I / u.val) ^ (xiDivisor u.val).toNat
      = cexp (z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val) := by
    have step1 : ∀ u ∈ zerosBall n, cexp (z * I / u.val) ^ (xiDivisor u.val).toNat
        = cexp (((xiDivisor u.val).toNat : ℂ) * (z * I / u.val)) := by
      intro u _
      rw [Complex.exp_nat_mul]
    rw [Finset.prod_congr rfl step1, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hune : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
    field_simp
  rw [hexpsplit, hpoly, hexpprod]
  unfold zStripκ zStripβ
  have hβsplit : I * ((B : ℂ) + ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val) * z
      = (B : ℂ) * z * I + z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val := by
    ring
  rw [hβsplit]
  have hexp2 : cexp ((B : ℂ) * z * I + z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)
      = cexp ((B : ℂ) * z * I) * cexp (z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val) :=
    Complex.exp_add _ _
  rw [hexp2]
  ring

/-- The reflection preserves the ball `‖u − ½‖ ≤ n` (plain conjugation). -/
private theorem conjZeroMap_preserves_ball (u : XiZeros) :
    ‖(conjZeroEquiv u).val - 1 / 2‖ = ‖u.val - 1 / 2‖ := by
  show ‖(starRingEnd ℂ) u.val - 1 / 2‖ = ‖u.val - 1 / 2‖
  have h1 : (starRingEnd ℂ) u.val - 1 / 2 = (starRingEnd ℂ) (u.val - 1 / 2) := by
    simp [map_sub, map_ofNat]
  rw [h1, Complex.norm_conj]

/-- Plain conjugation preserves each `zerosBall n` as a set. -/
private theorem zerosBall_conj_invariant (n : ℕ) :
    (zerosBall n).image conjZeroEquiv = zerosBall n := by
  have hmem : ∀ u : XiZeros, u ∈ zerosBall n → conjZeroEquiv u ∈ zerosBall n := by
    intro u hu
    unfold zerosBall at hu ⊢
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hu ⊢
    rwa [conjZeroMap_preserves_ball]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hmem u hu
  · intro u hu
    exact Finset.mem_image.mpr ⟨conjZeroEquiv u, hmem u hu, conjZeroMap_involutive u⟩

/-- **The reciprocal-multiplicity sum over `zerosBall n` is real**: `zerosBall n` is conjugation-invariant
with matching multiplicities, so the sum equals its own conjugate. -/
private theorem sum_reciprocal_conj_invariant (n : ℕ) :
    (starRingEnd ℂ) (∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)
      = ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val := by
  have hterm : ∀ u ∈ zerosBall n, (starRingEnd ℂ) (((xiDivisor u.val).toNat : ℂ) / u.val)
      = ((xiDivisor (conjZeroEquiv u).val).toNat : ℂ) / (conjZeroEquiv u).val := by
    intro u _
    have hdiv : (xiDivisor (conjZeroEquiv u).val).toNat = (xiDivisor u.val).toNat := by
      show (xiDivisor ((starRingEnd ℂ) u.val)).toNat = (xiDivisor u.val).toNat
      rw [xiDivisor_conj u]
    rw [hdiv, map_div₀]
    congr 1
    simp
  calc (starRingEnd ℂ) (∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)
      = ∑ u ∈ zerosBall n, (starRingEnd ℂ) (((xiDivisor u.val).toNat : ℂ) / u.val) := map_sum _ _ _
    _ = ∑ u ∈ zerosBall n, ((xiDivisor (conjZeroEquiv u).val).toNat : ℂ) / (conjZeroEquiv u).val :=
        Finset.sum_congr rfl hterm
    _ = ∑ v ∈ (zerosBall n).image conjZeroEquiv, ((xiDivisor v.val).toNat : ℂ) / v.val :=
        (Finset.sum_image (f := fun v : XiZeros => ((xiDivisor v.val).toNat : ℂ) / v.val)
          (s := zerosBall n) (g := conjZeroEquiv) conjZeroEquiv.injective.injOn).symm
    _ = ∑ v ∈ zerosBall n, ((xiDivisor v.val).toNat : ℂ) / v.val := by rw [zerosBall_conj_invariant]

/-- **`β n` is purely imaginary**: `B` is real (`hadamard_B_real`) and the reciprocal-multiplicity
sum is real (`sum_reciprocal_conj_invariant`). -/
private theorem zStripβ_re_zero (B : ℝ) (n : ℕ) : (zStripβ B n).re = 0 := by
  unfold zStripβ
  have hSreal : (∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val).im = 0 :=
    Complex.conj_eq_iff_im.mp (sum_reciprocal_conj_invariant n)
  have hsum_im : ((B : ℂ) + ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val).im = 0 := by
    simp [hSreal]
  simp [Complex.mul_re, hsum_im]

/-- The reflection `u ↦ 1 − u` as a self-map of `XiZeros` (the functional equation alone, no conjugation). -/
private def oneSubZeroMap (u : XiZeros) : XiZeros := ⟨1 - u.val, xi_zero_one_sub u.property⟩

private theorem oneSubZeroMap_involutive : Function.Involutive oneSubZeroMap := by
  intro u
  apply Subtype.ext
  show (1 : ℂ) - (1 - u.val) = u.val
  ring

/-- The reflection `u ↦ 1 − u` as a bijection of `XiZeros`. -/
private def oneSubZeroEquiv : XiZeros ≃ XiZeros :=
  Function.Involutive.toPerm oneSubZeroMap oneSubZeroMap_involutive

private theorem oneSubZeroEquiv_val (u : XiZeros) : (oneSubZeroEquiv u).val = 1 - u.val := rfl

/-- The `z`-coordinate of the `1 − u` reflection is the negative of the original's. -/
private theorem oneSubZeroMap_zOf (u : XiZeros) :
    zOf (oneSubZeroEquiv u).val = -zOf u.val := by
  rw [oneSubZeroEquiv_val]
  unfold zOf
  ring

/-- The `1 − u` reflection preserves the ball `‖u − ½‖ ≤ n`. -/
private theorem oneSubZeroMap_preserves_ball (u : XiZeros) :
    ‖(oneSubZeroEquiv u).val - 1 / 2‖ = ‖u.val - 1 / 2‖ := by
  rw [oneSubZeroEquiv_val, show (1 : ℂ) - u.val - 1 / 2 = -(u.val - 1 / 2) from by ring, norm_neg]

/-- The `1 − u` reflection preserves multiplicity. -/
private theorem xiDivisor_oneSubZeroMap (u : XiZeros) :
    xiDivisor (oneSubZeroEquiv u).val = xiDivisor u.val := by
  rw [oneSubZeroEquiv_val]
  exact xiDivisor_one_sub u

/-- The `1 − u` reflection preserves each `zerosBall n` as a set. -/
private theorem zerosBall_oneSub_invariant (n : ℕ) :
    (zerosBall n).image oneSubZeroEquiv = zerosBall n := by
  have hmem : ∀ u : XiZeros, u ∈ zerosBall n → oneSubZeroEquiv u ∈ zerosBall n := by
    intro u hu
    unfold zerosBall at hu ⊢
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hu ⊢
    rwa [oneSubZeroMap_preserves_ball]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hmem u hu
  · intro u hu
    exact Finset.mem_image.mpr ⟨oneSubZeroEquiv u, hmem u hu, oneSubZeroMap_involutive u⟩

/-- `aeval` of `zStripP n` unfolds to the product of `z`-space linear factors. -/
private theorem zStripP_eval (n : ℕ) (w : ℂ) :
    aeval w (zStripP n) = ∏ u ∈ zerosBall n, (w - zOf u.val) ^ (xiDivisor u.val).toNat := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, zStripP_spec, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro u _
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- **`P n` has definite parity**: `P n (−z) = (−1)^{D n} · P n (z)`, from the `u ↦ 1−u`
reflection of the roots. -/
private theorem zStripP_neg (n : ℕ) (z : ℂ) :
    aeval (-z) (zStripP n) = (-1 : ℂ) ^ (zStripD n) * aeval z (zStripP n) := by
  rw [zStripP_eval, zStripP_eval]
  have hterm : ∀ u ∈ zerosBall n, (-z - zOf u.val) ^ (xiDivisor u.val).toNat
      = (-1 : ℂ) ^ (xiDivisor u.val).toNat
        * (z - zOf (oneSubZeroEquiv u).val) ^ (xiDivisor (oneSubZeroEquiv u).val).toNat := by
    intro u _
    rw [xiDivisor_oneSubZeroMap, oneSubZeroMap_zOf,
      show (-z - zOf u.val) = (-1 : ℂ) * (z - -zOf u.val) from by ring, mul_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  unfold zStripD
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.prod_image (f := fun v : XiZeros => (z - zOf v.val) ^ (xiDivisor v.val).toNat)
    (s := zerosBall n) (g := oneSubZeroEquiv) oneSubZeroEquiv.injective.injOn,
    zerosBall_oneSub_invariant]

/-- **A fixed complex affine substitution preserves locally uniform convergence** (mirrors
`RHClose.WaveDoor`'s private `tendstoLocallyUniformly_translate`, generalized from translation to
`z ↦ a + b·z`). -/
private theorem tendstoLocallyUniformly_affine {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly g f atTop) (a b : ℂ) :
    TendstoLocallyUniformly (fun k z => g k (a + z * b)) (fun z => f (a + z * b)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hconv ⊢
  intro K hK
  have hKc : IsCompact ((fun z : ℂ => a + z * b) '' K) := hK.image (by fun_prop)
  have hUnif := hconv _ hKc
  rw [Metric.tendstoUniformlyOn_iff] at hUnif ⊢
  intro ε hε
  filter_upwards [hUnif ε hε] with k hk z hzK
  exact hk (a + z * b) (Set.mem_image_of_mem _ hzK)

/-- **The `n`-th partial product, read in `z`-coordinates, converges to `Xi_line` locally uniformly.** -/
private theorem G_tendsto (A : ℂ) (B : ℝ) (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly
      (fun n z => cexp (A + (B : ℂ) * (1 / 2 + z * I)) * ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I))
      Xi_line atTop := by
  have h1 := tendsto_partialProduct A B hAB
  have h2 := tendstoLocallyUniformly_affine h1 (1 / 2 : ℂ) I
  have heq : (fun z : ℂ => xi (1 / 2 + z * I)) = Xi_line := rfl
  rwa [heq] at h2

/-- `Xi_line (-I/2) = ξ(1) = ½`. -/
private theorem Xi_line_neg_I_div_two : Xi_line (-I / 2) = 1 / 2 := by
  have heq : (1 : ℂ) / 2 + (-I / 2) * I = 1 := by
    have hII : I * I = -1 := Complex.I_mul_I
    linear_combination (-(1 : ℂ) / 2) * hII
  unfold Xi_line
  rw [heq, xi_one]

/-- Pointwise limits from a locally uniform limit. -/
private theorem tendstoLocallyUniformly_tendsto_at {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hg : TendstoLocallyUniformly g f atTop) (a : ℂ) :
    Filter.Tendsto (fun n => g n a) atTop (nhds (f a)) :=
  (tendstoLocallyUniformlyOn_univ.mpr hg).tendsto_at (Set.mem_univ a)

/-- `κ n` never vanishes. -/
private theorem zStripκ_ne_zero (A : ℂ) (B : ℝ) (n : ℕ) : zStripκ A B n ≠ 0 := by
  unfold zStripκ
  apply mul_ne_zero (Complex.exp_ne_zero _)
  apply Finset.prod_ne_zero_iff.mpr
  intro u _
  apply pow_ne_zero
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (xiZero_ne_zero u))
    (Complex.exp_ne_zero _)

/-- `aeval (I/2) (zStripP n)` never vanishes: `I/2 = zOf u` would force `u = 0`, never a zero of `ξ`. -/
private theorem zStripP_eval_I_div_two_ne_zero (n : ℕ) : aeval (I / 2) (zStripP n) ≠ 0 := by
  rw [zStripP_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro u _
  apply pow_ne_zero
  intro hc
  have hz0 : zOf u.val = I / 2 := by linear_combination -hc
  have h := half_add_zOf_mul_I u.val
  rw [hz0] at h
  have hII : I * I = -1 := Complex.I_mul_I
  have hu0 : u.val = 0 := by linear_combination (-1 : ℂ) * h + (1 / 2 : ℂ) * hII
  exact xiZero_ne_zero u hu0

/-- The real part of `x·(I/2)` is `-x.im/2`, regardless of `x.re`. -/
private theorem re_mul_I_div_two (x : ℂ) : (x * (I / 2)).re = -x.im / 2 := by
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- The real part of `x·(-I/2)` is `x.im/2`, regardless of `x.re`. -/
private theorem re_mul_neg_I_div_two (x : ℂ) : (x * (-I / 2)).re = x.im / 2 := by
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- **`β n → 0`**: the exact identity at `z = I/2, -I/2`, both of which see `Xi_line = ½`, gives an
exact formula for the ratio of norms `‖G n (I/2)‖ / ‖G n (-I/2)‖ = e^{-(β n).im}` (the sign-`(-1)^{D n}`
ambiguity of `P n (-I/2)` disappears under `‖·‖`); the ratio tends to `1`, forcing `(β n).im → 0`,
and `(β n).re = 0` always (`zStripβ_re_zero`), so `β n → 0`. -/
private theorem β_tendsto_zero (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    Filter.Tendsto (zStripβ B) atTop (nhds 0) := by
  have hG := G_tendsto A B hAB
  have hGp := tendstoLocallyUniformly_tendsto_at hG (I / 2)
  have hGm := tendstoLocallyUniformly_tendsto_at hG (-I / 2)
  rw [Xi_line_at_I_div_two] at hGp
  rw [Xi_line_neg_I_div_two] at hGm
  have hfp : Filter.Tendsto
      (fun n => ‖cexp (A + (B : ℂ) * (1 / 2 + (I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (I / 2) * I)‖) atTop (nhds ‖(1 / 2 : ℂ)‖) :=
    hGp.norm
  have hfm : Filter.Tendsto
      (fun n => ‖cexp (A + (B : ℂ) * (1 / 2 + (-I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (-I / 2) * I)‖) atTop (nhds ‖(1 / 2 : ℂ)‖) :=
    hGm.norm
  have hval : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hval] at hfp hfm
  have hratio := hfp.div hfm (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have heq : ∀ n, ‖cexp (A + (B : ℂ) * (1 / 2 + (I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (I / 2) * I)‖ /
      ‖cexp (A + (B : ℂ) * (1 / 2 + (-I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (-I / 2) * I)‖
      = Real.exp (-(zStripβ B n).im) := by
    intro n
    have hp := partialProduct_eq A B n (I / 2)
    have hm := partialProduct_eq A B n (-I / 2)
    have hPneg : aeval (-I / 2 : ℂ) (zStripP n) = (-1 : ℂ) ^ (zStripD n) * aeval (I / 2) (zStripP n) := by
      have hz := zStripP_neg n (I / 2)
      rwa [show -(I / 2 : ℂ) = -I / 2 from by ring] at hz
    rw [hp, hm, hPneg]
    have hκne : ‖zStripκ A B n‖ ≠ 0 := norm_ne_zero_iff.mpr (zStripκ_ne_zero A B n)
    have hwne : ‖aeval (I / 2) (zStripP n)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (zStripP_eval_I_div_two_ne_zero n)
    have hnorm1 : ‖(-1 : ℂ) ^ zStripD n‖ = 1 := by
      rw [norm_pow]; simp
    simp only [norm_mul, Complex.norm_exp, hnorm1, one_mul, re_mul_I_div_two, re_mul_neg_I_div_two]
    have hdenom_ne : ‖zStripκ A B n‖ * Real.exp ((zStripβ B n).im / 2) * ‖aeval (I / 2) (zStripP n)‖ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hκne (Real.exp_ne_zero _)) hwne
    rw [div_eq_iff hdenom_ne,
      show Real.exp (-(zStripβ B n).im)
          * (‖zStripκ A B n‖ * Real.exp ((zStripβ B n).im / 2) * ‖aeval (I / 2) (zStripP n)‖)
        = ‖zStripκ A B n‖ * ‖aeval (I / 2) (zStripP n)‖
            * (Real.exp (-(zStripβ B n).im) * Real.exp ((zStripβ B n).im / 2)) from by ring,
      ← Real.exp_add,
      show -(zStripβ B n).im + (zStripβ B n).im / 2 = -(zStripβ B n).im / 2 from by ring]
    ring
  have hratio' : Filter.Tendsto (fun n => Real.exp (-(zStripβ B n).im)) atTop (nhds 1) := by
    have : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [this] at hratio
    exact hratio.congr heq
  have hlog : Filter.Tendsto (fun n => -(zStripβ B n).im) atTop (nhds 0) := by
    have hc : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have h2 := hc.tendsto.comp hratio'
    simp only [Function.comp_def, Real.log_exp, Real.log_one] at h2
    exact h2
  have himtendsto : Filter.Tendsto (fun n => (zStripβ B n).im) atTop (nhds 0) := by
    have := hlog.neg
    simpa using this
  have hrewrite : ∀ n, zStripβ B n = ((zStripβ B n).im : ℂ) * I := by
    intro n
    have h := Complex.re_add_im (zStripβ B n)
    rw [zStripβ_re_zero] at h
    simpa using h.symm
  have hcont : Filter.Tendsto (fun n => ((zStripβ B n).im : ℂ) * I) atTop (nhds (0 : ℂ)) := by
    have hcast : Filter.Tendsto (fun n => ((zStripβ B n).im : ℂ)) atTop (nhds (0 : ℂ)) := by
      have := himtendsto.ofReal
      simpa using this
    simpa using hcast.mul_const I
  exact hcont.congr (fun n => (hrewrite n).symm)

/-- **`e^{β_n z} → 1` locally uniformly**, from `β_n → 0` (`Complex.norm_exp_sub_one_le`: `‖e^x-1‖≤2‖x‖` for `‖x‖≤1`). -/
private theorem exp_β_tendsto_one {β : ℕ → ℂ} (hβ : Filter.Tendsto β atTop (nhds 0)) :
    TendstoLocallyUniformly (fun n z => cexp (β n * z)) (fun _ => 1) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R0 : ℝ := max R 1 with hR0def
  have hR0pos : 0 < R0 := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hKR0 : K ⊆ Metric.closedBall (0 : ℂ) R0 :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hnormβ : Filter.Tendsto (fun n => ‖β n‖) atTop (nhds 0) := by
    have := hβ.norm; simpa using this
  have hev1 : ∀ᶠ n in atTop, ‖β n‖ < 1 / R0 := by
    have h1 : (0 : ℝ) < 1 / R0 := by positivity
    exact hnormβ.eventually (isOpen_Iio.mem_nhds h1)
  have hev2 : ∀ᶠ n in atTop, 2 * ‖β n‖ * R0 < ε := by
    have h1 : Filter.Tendsto (fun n => 2 * ‖β n‖ * R0) atTop (nhds (2 * 0 * R0)) :=
      (hnormβ.const_mul 2).mul_const R0
    simp only [mul_zero, zero_mul] at h1
    exact h1.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev1, hev2] with n hn1 hn2 z hzK
  have hzR0 : ‖z‖ ≤ R0 := by
    have hmem := hKR0 hzK
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  have hle : ‖β n * z‖ ≤ ‖β n‖ * R0 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hzR0 (norm_nonneg _)
  have hnorm_le1 : ‖β n * z‖ ≤ 1 := by
    calc ‖β n * z‖ ≤ ‖β n‖ * R0 := hle
      _ ≤ (1 / R0) * R0 := mul_le_mul_of_nonneg_right hn1.le hR0pos.le
      _ = 1 := by field_simp
  have hbound := Complex.norm_exp_sub_one_le hnorm_le1
  calc dist (1 : ℂ) (cexp (β n * z)) = ‖cexp (β n * z) - 1‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ 2 * ‖β n * z‖ := hbound
    _ ≤ 2 * (‖β n‖ * R0) := by linarith [hle]
    _ = 2 * ‖β n‖ * R0 := by ring
    _ < ε := hn2

/-- **`κ_n · P_n → Xi_line` locally uniformly**: `κ_n P_n(z) = G_n(z)·e^{-β_n z}`, a product of the two
locally uniform limits `G_n → Xi_line` and `e^{-β_n z} → 1`. -/
private theorem κP_tendsto (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly (fun n z => zStripκ A B n * aeval z (zStripP n)) Xi_line atTop := by
  have hG := G_tendsto A B hAB
  have hβ0 := β_tendsto_zero A B hAB
  have hβneg0 : Filter.Tendsto (fun n => -(zStripβ B n)) atTop (nhds 0) := by
    have := hβ0.neg; simpa using this
  have hexp := exp_β_tendsto_one hβneg0
  have hbdd : ∀ (f : ℂ → ℂ), Continuous f →
      ∀ x, Filter.IsBoundedUnder (· ≤ ·) (nhds x) (fun y => dist (f y) 0) :=
    fun f hf x => ((hf.dist continuous_const).tendsto x).isBoundedUnder_le
  have hXicont : Continuous Xi_line := Xi_line_differentiable.continuous
  have hconstcont : Continuous (fun _ : ℂ => (1 : ℂ)) := continuous_const
  have hmul := hG.mul₀_of_isBoundedUnder hexp (hbdd _ hXicont) (hbdd _ hconstcont)
  have heq1 : (fun n z => cexp (A + (B : ℂ) * (1 / 2 + z * I)) * ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I)) *
      (fun n z => cexp (-(zStripβ B n) * z))
      = fun n z => zStripκ A B n * aeval z (zStripP n) := by
    funext n z
    show cexp (A + (B : ℂ) * (1 / 2 + z * I)) * (∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I)) *
        cexp (-(zStripβ B n) * z) = zStripκ A B n * aeval z (zStripP n)
    rw [partialProduct_eq]
    rw [show zStripκ A B n * cexp (zStripβ B n * z) * aeval z (zStripP n) * cexp (-(zStripβ B n) * z)
        = zStripκ A B n * aeval z (zStripP n) * (cexp (zStripβ B n * z) * cexp (-(zStripβ B n) * z)) from
      by ring,
      ← Complex.exp_add, show zStripβ B n * z + -(zStripβ B n) * z = 0 from by ring, Complex.exp_zero,
      mul_one]
  have heq2 : Xi_line * (fun _ : ℂ => (1 : ℂ)) = Xi_line := by funext z; simp
  rw [heq1, heq2] at hmul
  exact hmul

/-- A real polynomial commutes with conjugation under `aeval`. -/
private theorem zStripP_conj_eval (n : ℕ) (z : ℂ) :
    aeval ((starRingEnd ℂ) z) (zStripP n) = (starRingEnd ℂ) (aeval z (zStripP n)) := by
  have hkey := Polynomial.aeval_algHom_apply Complex.conjAe z (zStripP n)
  rwa [Complex.conjAe_coe] at hkey

/-- `w n := aeval (I/2) (P n)` conjugates to `(-1)^{D n} · w n` (parity of `P n`, seen through conjugation). -/
private theorem wn_conj_eq (n : ℕ) :
    (starRingEnd ℂ) (aeval (I / 2) (zStripP n)) = (-1 : ℂ) ^ (zStripD n) * aeval (I / 2) (zStripP n) := by
  have h1 : (starRingEnd ℂ) (I / 2 : ℂ) = -I / 2 := by
    have h1a : (I / 2 : ℂ) = I * (2 : ℂ)⁻¹ := by ring
    rw [h1a, map_mul, Complex.conj_I, map_inv₀, map_ofNat]
    ring
  rw [← zStripP_conj_eval, h1]
  have hz := zStripP_neg n (I / 2)
  rwa [show -(I / 2 : ℂ) = -I / 2 from by ring] at hz

/-- **`(-1)^{D n} = 1` eventually.** From `κ_n w_n → ½` and `κ_n w_n (-1)^{D n} → ½`
(`κP_tendsto` at `z = I/2, -I/2`), the exact quotient `1 - (-1)^{D n} = [κ_n w_n(1-(-1)^{D n})]/(κ_n w_n) → 0`;
a `{0,2}`-valued sequence tending to `0` is eventually `0`. -/
private theorem zStripD_even_eventually (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    ∀ᶠ n in atTop, ((-1 : ℂ) ^ (zStripD n)) = 1 := by
  have hκP := κP_tendsto A B hAB
  have hp := tendstoLocallyUniformly_tendsto_at hκP (I / 2)
  have hm := tendstoLocallyUniformly_tendsto_at hκP (-I / 2)
  rw [Xi_line_at_I_div_two] at hp
  rw [Xi_line_neg_I_div_two] at hm
  have heqm : ∀ n, zStripκ A B n * aeval (-I / 2) (zStripP n)
      = zStripκ A B n * aeval (I / 2) (zStripP n) * (-1 : ℂ) ^ (zStripD n) := by
    intro n
    have hz := zStripP_neg n (I / 2)
    rw [show -(I / 2 : ℂ) = -I / 2 from by ring] at hz
    rw [hz]; ring
  have hm' := hm.congr heqm
  have hne : ∀ n, zStripκ A B n * aeval (I / 2) (zStripP n) ≠ 0 :=
    fun n => mul_ne_zero (zStripκ_ne_zero A B n) (zStripP_eval_I_div_two_ne_zero n)
  have hsub : Filter.Tendsto
      (fun n => zStripκ A B n * aeval (I / 2) (zStripP n) * (1 - (-1 : ℂ) ^ (zStripD n))) atTop (nhds 0) := by
    have hd := hp.sub hm'
    have heq2 : (fun n => zStripκ A B n * aeval (I / 2) (zStripP n)
        - zStripκ A B n * aeval (I / 2) (zStripP n) * (-1 : ℂ) ^ (zStripD n))
        = fun n => zStripκ A B n * aeval (I / 2) (zStripP n) * (1 - (-1 : ℂ) ^ (zStripD n)) := by
      funext n; ring
    rwa [heq2, sub_self] at hd
  have hratio : Filter.Tendsto (fun n => (1 : ℂ) - (-1 : ℂ) ^ (zStripD n)) atTop (nhds 0) := by
    have heq3 : ∀ n, (1 : ℂ) - (-1 : ℂ) ^ (zStripD n)
        = (zStripκ A B n * aeval (I / 2) (zStripP n) * (1 - (-1 : ℂ) ^ (zStripD n)))
          / (zStripκ A B n * aeval (I / 2) (zStripP n)) := by
      intro n
      rw [mul_comm (zStripκ A B n * aeval (I / 2) (zStripP n)), mul_div_assoc, div_self (hne n), mul_one]
    have h4 := hsub.div hp (by norm_num : (1 / 2 : ℂ) ≠ 0)
    have h4' : Filter.Tendsto (fun n => zStripκ A B n * aeval (I / 2) (zStripP n) * (1 - (-1 : ℂ) ^ (zStripD n))
        / (zStripκ A B n * aeval (I / 2) (zStripP n))) atTop (nhds 0) := by
      simpa using h4
    exact h4'.congr (fun n => (heq3 n).symm)
  have hev : ∀ᶠ n in atTop, ‖(1 : ℂ) - (-1 : ℂ) ^ (zStripD n) - 0‖ < 1 :=
    hratio.eventually (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [hev] with n hn
  rcases Nat.even_or_odd (zStripD n) with he | ho
  · exact he.neg_one_pow
  · exfalso
    rw [ho.neg_one_pow] at hn
    norm_num at hn

/-- **`w n` is eventually real.** -/
private theorem wn_real_eventually (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    ∀ᶠ n in atTop, (aeval (I / 2) (zStripP n)).im = 0 := by
  filter_upwards [zStripD_even_eventually A B hAB] with n hn
  have h := wn_conj_eq n
  rw [hn, one_mul] at h
  exact Complex.conj_eq_iff_im.mp h

/-- **`|Im κ_n| / ‖κ_n‖ → 0` eventually.** For `n` with `w n` real and nonzero (eventually), `Im κ_n = Im (κ_n w_n)/(w n).re`
and `‖κ_n‖ = ‖κ_n w_n‖/|(w n).re|`, so the ratio equals `|Im(κ_n w_n)| / ‖κ_n w_n‖ → |Im (½)|/‖½‖ = 0`. -/
private theorem im_κ_over_norm_tendsto_zero (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    Filter.Tendsto (fun n => |(zStripκ A B n).im| / ‖zStripκ A B n‖) atTop (nhds 0) := by
  have hκP := κP_tendsto A B hAB
  have hp := tendstoLocallyUniformly_tendsto_at hκP (I / 2)
  rw [Xi_line_at_I_div_two] at hp
  have hIm : Filter.Tendsto (fun n => (zStripκ A B n * aeval (I / 2) (zStripP n)).im) atTop (nhds (0 : ℝ)) := by
    have hcont := Complex.continuous_im.tendsto (1 / 2 : ℂ)
    have hcomp := hcont.comp hp
    simpa using hcomp
  have hNorm : Filter.Tendsto (fun n => ‖zStripκ A B n * aeval (I / 2) (zStripP n)‖) atTop (nhds (1 / 2 : ℝ)) := by
    have := hp.norm
    simpa using this
  have hratio : Filter.Tendsto
      (fun n => |(zStripκ A B n * aeval (I / 2) (zStripP n)).im| / ‖zStripκ A B n * aeval (I / 2) (zStripP n)‖)
      atTop (nhds 0) := by
    have h1 := hIm.abs
    simp only [abs_zero] at h1
    have h2 := h1.div hNorm (by norm_num : (1 / 2 : ℝ) ≠ 0)
    simpa using h2
  refine hratio.congr' ?_
  filter_upwards [wn_real_eventually A B hAB] with n hwn
  have hwn_ne : aeval (I / 2) (zStripP n) ≠ 0 := zStripP_eval_I_div_two_ne_zero n
  have hwn_re_ne : (aeval (I / 2) (zStripP n)).re ≠ 0 := by
    intro hc
    apply hwn_ne
    apply Complex.ext <;> simp [hc, hwn]
  have hIm_eq : (zStripκ A B n * aeval (I / 2) (zStripP n)).im
      = (zStripκ A B n).im * (aeval (I / 2) (zStripP n)).re := by
    rw [Complex.mul_im, hwn, mul_zero, zero_add]
  have hNorm_eq : ‖zStripκ A B n * aeval (I / 2) (zStripP n)‖
      = ‖zStripκ A B n‖ * |(aeval (I / 2) (zStripP n)).re| := by
    rw [norm_mul]
    congr 1
    have hw_eq : aeval (I / 2) (zStripP n) = ((aeval (I / 2) (zStripP n)).re : ℂ) := by
      apply Complex.ext <;> simp [hwn]
    rw [hw_eq, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  rw [hIm_eq, hNorm_eq, abs_mul]
  exact mul_div_mul_right _ _ (abs_ne_zero.mpr hwn_re_ne)

/-- **`(κ n).re ≠ 0` eventually**: if `re = 0` the ratio `|Im κ_n|/‖κ_n‖` is exactly `1`, contradicting
its tending to `0`. -/
private theorem zStripκ_re_ne_zero_eventually (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    ∀ᶠ n in atTop, (zStripκ A B n).re ≠ 0 := by
  have h := im_κ_over_norm_tendsto_zero A B hAB
  have hev := h.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev] with n hn hc
  have hκne := zStripκ_ne_zero A B n
  have himne : (zStripκ A B n).im ≠ 0 := by
    intro hc2
    apply hκne
    exact Complex.ext hc hc2
  have hzeq : zStripκ A B n = ((zStripκ A B n).im : ℂ) * I := by
    have hre := Complex.re_add_im (zStripκ A B n)
    rw [hc] at hre
    simpa using hre.symm
  have hnormeq : ‖zStripκ A B n‖ = |(zStripκ A B n).im| := by
    conv_lhs => rw [hzeq]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [hnormeq, div_self (abs_ne_zero.mpr himne)] at hn
  norm_num at hn

/-- **`(κ n).im · P n → 0` locally uniformly**: `‖(κ n).im · P n(z)‖ = (|Im κ n|/‖κ n‖) · ‖κ n · P n(z)‖`, the first
factor `→ 0` (`im_κ_over_norm_tendsto_zero`) and the second is locally bounded (`κP_tendsto` converges). -/
private theorem zStripQ'_tendsto_zero (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly (fun n z => ((zStripκ A B n).im : ℂ) * aeval z (zStripP n)) (fun _ => 0) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hκP := κP_tendsto A B hAB
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hκP
  have hunif := hκP K hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hunif 1 one_pos)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn Xi_line_differentiable.continuous.continuousOn
  set M' : ℝ := |M| + 1 with hM'def
  have hM'pos : 0 < M' := by positivity
  have hratio := im_κ_over_norm_tendsto_zero A B hAB
  have hev2 : ∀ᶠ n in atTop, |(zStripκ A B n).im| / ‖zStripκ A B n‖ < ε / M' :=
    hratio.eventually (isOpen_Iio.mem_nhds (div_pos hε hM'pos))
  filter_upwards [Filter.eventually_ge_atTop N1, hev2] with n hn1 hn2 z hzK
  have hκκKz := hN1 n hn1 z hzK
  have htri : ‖zStripκ A B n * aeval z (zStripP n)‖
      ≤ ‖Xi_line z‖ + dist (Xi_line z) (zStripκ A B n * aeval z (zStripP n)) := by
    have heq : zStripκ A B n * aeval z (zStripP n)
        = Xi_line z - (Xi_line z - zStripκ A B n * aeval z (zStripP n)) := by ring
    rw [dist_eq_norm]
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  have hκnbound : ‖zStripκ A B n * aeval z (zStripP n)‖ ≤ M' := by
    calc ‖zStripκ A B n * aeval z (zStripP n)‖
        ≤ ‖Xi_line z‖ + dist (Xi_line z) (zStripκ A B n * aeval z (zStripP n)) := htri
      _ ≤ M + 1 := by
          have h1 := hM z hzK
          have h2 : dist (Xi_line z) (zStripκ A B n * aeval z (zStripP n)) < 1 := hκκKz
          linarith
      _ ≤ M' := by rw [hM'def]; linarith [le_abs_self M]
  have hκne := zStripκ_ne_zero A B n
  have hκnormpos : (0 : ℝ) < ‖zStripκ A B n‖ := norm_pos_iff.mpr hκne
  have hQ'norm : ‖((zStripκ A B n).im : ℂ) * aeval z (zStripP n)‖
      = (|(zStripκ A B n).im| / ‖zStripκ A B n‖) * ‖zStripκ A B n * aeval z (zStripP n)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    field_simp
  show dist (0 : ℂ) (((zStripκ A B n).im : ℂ) * aeval z (zStripP n)) < ε
  rw [dist_eq_norm, zero_sub, norm_neg, hQ'norm]
  have hratio_nonneg : 0 ≤ |(zStripκ A B n).im| / ‖zStripκ A B n‖ := by positivity
  calc (|(zStripκ A B n).im| / ‖zStripκ A B n‖) * ‖zStripκ A B n * aeval z (zStripP n)‖
      ≤ (|(zStripκ A B n).im| / ‖zStripκ A B n‖) * M' :=
        mul_le_mul_of_nonneg_left hκnbound hratio_nonneg
    _ < (ε / M') * M' := mul_lt_mul_of_pos_right hn2 hM'pos
    _ = ε := by field_simp

/-- Multiplying by a fixed complex constant preserves locally uniform convergence. -/
private theorem tendstoLocallyUniformly_const_mul {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (c : ℂ)
    (hG : TendstoLocallyUniformly G g atTop) :
    TendstoLocallyUniformly (fun n z => c * G n z) (fun z => c * g z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hG ⊢
  intro K hK
  have hunif := hG K hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  rcases eq_or_ne c 0 with hc0 | hc0
  · filter_upwards with n z _
    simp [hc0, hε]
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / ‖c‖) (by positivity))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz => ?_⟩
    have h1 := hN n hn z hz
    rw [dist_eq_norm] at h1 ⊢
    have heq : c * g z - c * G n z = c * (g z - G n z) := by ring
    rw [heq, norm_mul]
    calc ‖c‖ * ‖g z - G n z‖ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left h1 hcpos
      _ = ε := by field_simp

/-- **`κ_n.re · P_n → Xi_line` locally uniformly**: `κ_n.re · P_n = κ_n · P_n − I·(κ_n.im · P_n)`,
the first term `→ Xi_line` (`κP_tendsto`) and the second `→ 0` (`zStripQ'_tendsto_zero`). -/
private theorem zStripQ_tendsto_XiLine (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly (fun n z => ((zStripκ A B n).re : ℂ) * aeval z (zStripP n)) Xi_line atTop := by
  have hκP := κP_tendsto A B hAB
  have hQ' := zStripQ'_tendsto_zero A B hAB
  have hIQ' := tendstoLocallyUniformly_const_mul I hQ'
  have heq0 : (fun z : ℂ => I * (fun _ : ℂ => (0 : ℂ)) z) = fun _ : ℂ => (0 : ℂ) := by
    funext z; simp
  rw [heq0] at hIQ'
  have hmul := hκP.sub hIQ'
  have heqf : (Xi_line - fun _ : ℂ => (0 : ℂ)) = Xi_line := by funext z; simp
  rw [heqf] at hmul
  have heq : ∀ n z, ((zStripκ A B n).re : ℂ) * aeval z (zStripP n)
      = zStripκ A B n * aeval z (zStripP n) - I * (((zStripκ A B n).im : ℂ) * aeval z (zStripP n)) := by
    intro n z
    have h := Complex.re_add_im (zStripκ A B n)
    linear_combination aeval z (zStripP n) * h
  have hGeq : ((fun n z => zStripκ A B n * aeval z (zStripP n))
      - fun n z => I * (((zStripκ A B n).im : ℂ) * aeval z (zStripP n)))
      = fun n z => ((zStripκ A B n).re : ℂ) * aeval z (zStripP n) := by
    funext n z; exact (heq n z).symm
  rwa [hGeq] at hmul

/-- Changing a locally uniformly convergent sequence on an eventual (cofinite-in-`atTop`) set of indices does not
change the limit. -/
private theorem tendstoLocallyUniformly_congr_eventually {G G' : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hG : TendstoLocallyUniformly G g atTop) (heq : ∀ᶠ n in atTop, ∀ z, G n z = G' n z) :
    TendstoLocallyUniformly G' g atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hG ⊢
  intro K hK
  exact (hG K hK).congr (heq.mono (fun n hn z _ => hn z))

/-- **The assembly, parametrised by the strip.** If every zero `u` of `ξ` has `|Im (zOf u)| ≤ Δ`, then `Xi_line ∈ StripApprox Δ`. -/
theorem stripApprox_Xi_line_of_bound (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (h : ∀ u : ℂ, xi u = 0 → |(zOf u).im| ≤ Δ) : StripApprox Δ Xi_line := by
  classical
  obtain ⟨A, B, hAB⟩ := hadamard_B_real
  set p : ℕ → ℝ[X] := fun n =>
    if (zStripκ A B n).re = 0 then C (1 / ((n : ℝ) + 1)) else C (zStripκ A B n).re * zStripP n
    with hpdef
  refine ⟨p, ?_, ?_⟩
  · intro k z hz
    rw [hpdef] at hz
    simp only at hz
    by_cases hc : (zStripκ A B k).re = 0
    · rw [if_pos hc] at hz
      exfalso
      rw [aeval_C, Complex.coe_algebraMap] at hz
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact absurd (Complex.ofReal_eq_zero.mp hz) hpos.ne'
    · rw [if_neg hc] at hz
      rw [map_mul, aeval_C, Complex.coe_algebraMap] at hz
      have hcne : ((zStripκ A B k).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hz' : aeval z (zStripP k) = 0 := (mul_eq_zero.mp hz).resolve_left hcne
      rw [zStripP_eval, Finset.prod_eq_zero_iff] at hz'
      obtain ⟨u, hu, hpow⟩ := hz'
      have hzu0 : z - zOf u.val = 0 := by
        by_contra hne
        exact (pow_ne_zero _ hne) hpow
      have hzu : z = zOf u.val := by linear_combination hzu0
      rw [hzu]
      exact h u.val u.property
  · have hkey := zStripQ_tendsto_XiLine A B hAB
    apply tendstoLocallyUniformly_congr_eventually hkey
    filter_upwards [zStripκ_re_ne_zero_eventually A B hAB] with n hn z
    rw [hpdef]
    simp only [if_neg hn]
    rw [map_mul, aeval_C, Complex.coe_algebraMap]

/-- **de Bruijn's Theorem 6 for `ξ`, in the tree's class:** `Xi_line` is a locally uniform limit of real polynomials with all
roots in `|Im| ≤ ½`. -/
theorem stripApprox_half_Xi_line : StripApprox (1 / 2) Xi_line :=
  stripApprox_Xi_line_of_bound (1 / 2) (by norm_num) (fun u hu => zOf_im_abs_le hu)

/-- `waveAvg ½ Xi_line` is not the zero function: at `z = 0` it is `ξ(0) + ξ(1) = 1`. -/
theorem waveAvg_half_Xi_line_ne_zero : waveAvg (1 / 2) Xi_line ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  unfold waveAvg at h0
  simp only [Pi.zero_apply] at h0
  have h1 : Xi_line ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) = 1 / 2 := by
    have heq : (0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * I = I / 2 := by push_cast; ring
    rw [heq]
    exact Xi_line_at_I_div_two
  have h2 : Xi_line ((0 : ℂ) - ((1 / 2 : ℝ) : ℂ) * I) = 1 / 2 := by
    have heq : (1 : ℂ) / 2 + ((0 : ℂ) - ((1 / 2 : ℝ) : ℂ) * I) * I = 1 := by
      have hII : I * I = -1 := Complex.I_mul_I
      push_cast
      linear_combination (-(1:ℂ)/2) * hII
    unfold Xi_line
    rw [heq, xi_one]
  rw [h1, h2] at h0
  norm_num at h0

/-- **de Bruijn (7.4), unconditional:** `ξ(s − ½) + ξ(s + ½)` has all its zeros on `Re s = ½`. -/
theorem deBruijn_seven_four : ∀ z : ℂ, waveAvg (1 / 2) Xi_line z = 0 → z.im = 0 :=
  deBruijn_seven_four_of_stripApprox stripApprox_half_Xi_line waveAvg_half_Xi_line_ne_zero

end

end RHClose.XiStripApprox
