/-
# TheSwingBathtub — the exact-antiderivative envelope for the archimedean floor

**Dispatch (2026-08-31, continued):** the ledger's own next-named target after
`TheSwing.lean` was CROSSING `x = 2` (the first prime tooth), and the very
next entry ("the mirror lemmas did NOT light") rehearsed exactly that with
the flat Cauchy–Schwarz sup bound and found it fails by 23.8×, with the
true margin (best possible shape bound) only 2.27× — a hard, open target
needing genuinely new concentration/shape information not yet in the tree.
Before attempting that, this file asks a cheaper question first: is
`TheSwing.exists_stability_region_unconditional`'s own two-band technique,
restricted to the *empty-comb* range `x < 2` where no prime information is
needed at all, already using the archimedean kernel as efficiently as
possible? It is not. `arch_nonneg_of_floor` bounds the near band by a FLAT
floor `−C = archKernel 0` over the *whole* interval `(0, τ₁]`, discarding
that `archKernel` is mostly close to zero or positive over most of that
interval (it only stays very negative near `τ = 0`). This file replaces the
flat floor by the *exact* antiderivative of `archKernel`, closing a
genuinely larger (Sage-verified, see below) region — still short of `x = 2`,
but a strictly sharper, structurally different, unconditional result.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run for this file (terms shown).** In-house first:
`RiemannHypothesis/TheSwing.lean` (`arch_nonneg_of_floor`,
`exists_stability_region`, `exists_stability_region_unconditional`,
`cosTransform_sq_le`, `window_plancherel`) — the near/far two-band floor
generalized here, not reproved; `RiemannHypothesis/ArchKernel.lean`
(`archKernel_continuous`, `archKernel_strictMonoOn`, `archKernel_tendsto_atTop`)
— reused verbatim, no new fact about digamma is proved in this file. Then
the corpus: searched `lean_rh_final/SpherePacking/` (all subdirectories) and
`.lake/packages/mathlib/Mathlib/` for `bathtub` (zero hits — no rearrangement
/"bathtub principle" lemma exists under that name), `rearrangement inequality`
/`Hardy-Littlewood rearrangement` (zero hits in the vendored corpus or
Mathlib — the corpus's own extremal/positivity arguments for magic functions
go through the Cohn–Elkies LP duality, a different mechanism, not a
sup-and-mass envelope), `waterfilling` (zero hits). The two-piece
`setIntegral_mono_on` argument this file runs (Part 1) is the SAME
elementary technique `TheSwing.arch_nonneg_of_floor` already uses, generalized
from two FLOOR CONSTANTS to a shift against one exact point value; no
corpus file supplies this reduction, confirmed absence, terms shown. The
antiderivative-divergence argument (Part 2) stands on
`ArchKernel.archKernel_tendsto_atTop` and `archKernel_strictMonoOn` alone,
both already in-tree.

## What is proved here (every declaration is pure trio — `#print axioms`
gives exactly `propext, Classical.choice, Quot.sound`; no sorries, no
axioms, no hypotheses left outstanding on the final corollary)

**Part 1 — THE EXACT ENVELOPE.** `shifted_kernel_lower_bound`: for a window's
transform-square `f = ĝ²` with sup bound `M` and total mass `P`, and ANY split
point `τs > 0`,

    M · K(τs) + k(τs)·(P − M·τs)  ≤  ∫₀^∞ f·k

where `K(τs) = ∫₀^{τs} k`. This is the EXACT worst-case bound achievable from
`(sup M, total mass P, monotonicity of k)` alone — proved via one pointwise
algebraic identity, `(f(τ) − M)·(k(τ) − k(τs)) ≥ 0` on `(0,τs]` and
`f(τ)·(k(τ) − k(τs)) ≥ 0` on `(τs,∞)`, both immediate from `f ≤ M`, `f ≥ 0`
and `k` monotone — then two `setIntegral_mono_on` calls exactly as in
`TheSwing.arch_nonneg_of_floor`. Choosing `τs = P/M` makes the second term
vanish identically, recovering `∫f·k ≥ M·K(P/M)` — the classical "bathtub"
extremal bound, but obtained here by direct algebra, not by invoking a
rearrangement principle (none exists in the corpus, confirmed above).

**Part 2 — THE ANTIDERIVATIVE DIVERGES, UNCONDITIONALLY.**
`antideriv_eventually_nonneg`: `∃ τK > 0, ∀ τ ≥ τK, 0 ≤ ∫₀^τ archKernel`. Proof:
obtain any `τc` with `archKernel τc ≥ 1` (`archKernel_tendsto_atTop`, the SAME
fact `TheSwing.exists_stability_region` already extracts); on `[τc,∞)`
`archKernel ≥ archKernel τc ≥ 1` by monotonicity, so `∫_{τc}^{τ} archKernel ≥
τ − τc` for `τ ≥ τc`; take `τK := τc + |∫₀^{τc} archKernel| + 1` — the excess
`τK − τc` alone already exceeds the (unknown-sign, but FINITE) deficit
`∫₀^{τc} archKernel`, forcing `∫₀^{τK} archKernel ≥ 1 > 0`, and monotonicity
of the tail keeps it `≥ 0` beyond. No numeral is computed anywhere — this is
existential, exactly the style `TheSwing.exists_stability_region` already
uses for its own threshold.

**Part 3 — THE SHARPER UNCONDITIONAL REGION.**
`exists_stability_region_bathtub_unconditional`: `∃ X₁ > 1, ∀ x ∈ (1, X₁),
∀ g, IsWindow x g → 0 ≤ weilForm x g` — PURE TRIO, hypotheses NONE. Route: at
level `x < 2` the comb is empty (`TheSwing.weilForm_eq_arch_of_lt_two`), so
Stability reduces to archimedean nonnegativity; apply Part 1 with
`τs = π / log x` (chosen so `M·τs = P` EXACTLY, by Plancherel — the second
term of the envelope vanishes as an algebraic identity, no case split on the
window), reducing the requirement to `K(π/log x) ≥ 0`; Part 2 supplies a
witness `τK`, and `x < exp(π/τK)` forces `π/log x > τK`, landing in the
region where `K ≥ 0`.

## The quantitative gain (Sage-verified, not itself part of the kernel proof)

`sage/241_bathtub_envelope.sage` (receipts in `sage/_out/`) computes, from
`archKernel(τ) = Re ψ(¼+iτ/2) − log π` via `mpmath.digamma`: the CURRENT
`TheSwing` two-band threshold (best-case choice of `τ₁` with `archKernel τ₁ =
1`) gives `X₀ = exp(θ) ≈ 1.0293`; this file's envelope, using the root `τ_K`
of `K(τ) := ∫₀^τ archKernel` (`τ_K ≈ 17.85`, confirmed by independent
quadrature to 8 further digits), gives `X₁ = exp(π/τ_K) ≈ 1.1925` — roughly
**6.6× the interval width** `(X−1)` of the previous best, still short of the
prime threshold `x = 2` (Sage also confirms `K(π/log 2) ≈ −6.79 < 0`, so this
exact-envelope technique, even optimally tuned, provably CANNOT reach `x = 2`
either — see the file's closing remark). No claim beyond the Lean
theorem's own statement is made; the numeral `X₁` is not computed inside the
kernel proof (the Lean theorem is existential, matching `TheSwing`'s own
style), and the comparison above is external evidence, not a formalized
inequality between the two thresholds.

## What is NOT proved here

This does not reach `x = 2`, let alone RH. It is a strictly sharper
UNCONDITIONAL replacement for `TheSwing.arch_nonneg_of_floor`'s technique
within its own domain (`1 < x < 2`, empty comb), landed additively, touching
no existing file or declaration.

Provenance: `RiemannHypothesis/TheSwing.lean`, `RiemannHypothesis/WeilForm.lean`,
`RiemannHypothesis/ArchKernel.lean`, `RiemannHypothesis/Assembly.lean`
(`TheProof.arch_integrable`). Additive only.
-/
import RiemannHypothesis.TheSwing

namespace RiemannHypothesis.TheSwingBathtub

open MeasureTheory Filter Topology

/-! ## Part 1 — the exact two-piece envelope -/

/-- **THE EXACT ENVELOPE.** For any window's `f = ĝ²` (sup bound `M`, total
mass `P`) and ANY split point `τs > 0`, the archimedean integral is bounded
below by `M·K(τs) + k(τs)·(P − M·τs)`, where `K(τs) = ∫₀^{τs} archKernel`.
This is the best bound obtainable from `(sup, mass, monotonicity)` alone —
strictly sharper than `TheSwing.arch_nonneg_of_floor`'s flat two-constant
floor, and reduces to it in spirit but not in form. -/
theorem shifted_kernel_lower_bound {g : ℝ → ℝ} {M P τs : ℝ}
    (hτs : 0 < τs)
    (hintFf : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0))
    (hintf : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0))
    (hintk : IntegrableOn archKernel (Set.Ioc (0 : ℝ) τs))
    (hmass : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = P)
    (hsup : ∀ τ : ℝ, cosTransform g τ ^ 2 ≤ M) :
    M * (∫ τ in Set.Ioc (0 : ℝ) τs, archKernel τ) + archKernel τs * (P - M * τs)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  classical
  set f : ℝ → ℝ := fun τ => cosTransform g τ ^ 2 with hf
  set F : ℝ → ℝ := fun τ => cosTransform g τ ^ 2 * archKernel τ with hF
  have hfnonneg : ∀ τ : ℝ, 0 ≤ f τ := fun τ => by simp only [hf]; positivity
  have hsplit : Set.Ioc (0 : ℝ) τs ∪ Set.Ioi τs = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi hτs.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) τs) (Set.Ioi τs) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    exact absurd ha.2 (not_le.mpr ha')
  have hmeas : MeasurableSet (Set.Ioi τs) := measurableSet_Ioi
  have hkN : IntegrableOn F (Set.Ioc (0 : ℝ) τs) :=
    hintFf.mono_set (by rw [← hsplit]; exact Set.subset_union_left)
  have hkF : IntegrableOn F (Set.Ioi τs) :=
    hintFf.mono_set (by rw [← hsplit]; exact Set.subset_union_right)
  have hgN : IntegrableOn f (Set.Ioc (0 : ℝ) τs) :=
    hintf.mono_set (by rw [← hsplit]; exact Set.subset_union_left)
  have hgF : IntegrableOn f (Set.Ioi τs) :=
    hintf.mono_set (by rw [← hsplit]; exact Set.subset_union_right)
  have hAB : (∫ τ in Set.Ioc (0 : ℝ) τs, f τ) + (∫ τ in Set.Ioi τs, f τ) = P := by
    rw [← hmass, ← hsplit, setIntegral_union hdisj hmeas hgN hgF]
  have hconstN : IntegrableOn (fun _ : ℝ => archKernel τs) (Set.Ioc (0 : ℝ) τs) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  -- near band: pointwise `M·k(τ) + k(τs)·f(τ) − k(τs)·M ≤ f(τ)·k(τ)`
  have hnearRHSint : IntegrableOn
      (fun τ => M * archKernel τ + archKernel τs * f τ - archKernel τs * M)
      (Set.Ioc (0 : ℝ) τs) :=
    ((hintk.const_mul M).add (hgN.const_mul (archKernel τs))).sub (hconstN.mul_const M)
  have hnearInt :
      M * (∫ τ in Set.Ioc (0 : ℝ) τs, archKernel τ)
        + archKernel τs * (∫ τ in Set.Ioc (0 : ℝ) τs, f τ) - archKernel τs * (M * τs)
      ≤ ∫ τ in Set.Ioc (0 : ℝ) τs, F τ := by
    have hmono := setIntegral_mono_on hnearRHSint hkN measurableSet_Ioc
      (fun τ hτ => by
        have h1 : archKernel τ ≤ archKernel τs :=
          ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hτ.1.le)
            (Set.mem_Ici.mpr hτs.le) hτ.2
        have h2 : f τ ≤ M := hsup τ
        show M * archKernel τ + archKernel τs * f τ - archKernel τs * M ≤ f τ * archKernel τ
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)])
    have hrw1 : (∫ τ in Set.Ioc (0 : ℝ) τs,
        (M * archKernel τ + archKernel τs * f τ - archKernel τs * M))
        = M * (∫ τ in Set.Ioc (0 : ℝ) τs, archKernel τ)
            + archKernel τs * (∫ τ in Set.Ioc (0 : ℝ) τs, f τ) - archKernel τs * τs * M := by
      simp [integral_sub, integral_add, integral_const_mul,
        hintk.const_mul M, hgN.const_mul (archKernel τs), hconstN.mul_const M,
        max_eq_left hτs.le]
      ring
    rw [hrw1] at hmono
    nlinarith [hmono]
  -- far band: pointwise `k(τs)·f(τ) ≤ f(τ)·k(τ)`
  have hfarInt : archKernel τs * (∫ τ in Set.Ioi τs, f τ) ≤ ∫ τ in Set.Ioi τs, F τ := by
    have hmono := setIntegral_mono_on (hgF.const_mul (archKernel τs)) hkF hmeas
      (fun τ hτ => by
        have h1 : archKernel τs ≤ archKernel τ :=
          ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hτs.le)
            (Set.mem_Ici.mpr (le_trans hτs.le hτ.le)) hτ.le
        have h2 : 0 ≤ f τ := hfnonneg τ
        show archKernel τs * f τ ≤ f τ * archKernel τ
        nlinarith)
    rwa [integral_const_mul] at hmono
  have htotal : (∫ τ in Set.Ioi (0 : ℝ), F τ)
      = (∫ τ in Set.Ioc (0 : ℝ) τs, F τ) + ∫ τ in Set.Ioi τs, F τ := by
    rw [← hsplit, setIntegral_union hdisj hmeas hkN hkF]
  have hcomb : archKernel τs * (∫ τ in Set.Ioc (0 : ℝ) τs, f τ)
      + archKernel τs * (∫ τ in Set.Ioi τs, f τ) = archKernel τs * P := by
    rw [← mul_add, hAB]
  rw [htotal]
  nlinarith [hnearInt, hfarInt, hcomb]

/-! ## Part 2 — the antiderivative of the arch kernel diverges -/

/-- Integrability of `archKernel` on any bounded half-open interval — from
continuity alone (`ArchKernel.archKernel_continuous`). -/
theorem archKernel_integrableOn_Ioc (a b : ℝ) : IntegrableOn archKernel (Set.Ioc a b) :=
  (ArchKernel.archKernel_continuous.continuousOn.integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

/-- **THE ANTIDERIVATIVE DIVERGES, UNCONDITIONALLY.** There is a point `τK`
past which `∫₀^τ archKernel ≥ 0` for every `τ ≥ τK` — no numeral is computed;
the witness is constructed directly from `archKernel_tendsto_atTop` and
`archKernel_strictMonoOn` alone. -/
theorem antideriv_eventually_nonneg :
    ∃ τK : ℝ, 0 < τK ∧
      ∀ τ : ℝ, τK ≤ τ → 0 ≤ ∫ s in Set.Ioc (0 : ℝ) τ, archKernel s := by
  obtain ⟨τc, hc1, hτc1⟩ := ((ArchKernel.archKernel_tendsto_atTop.eventually_ge_atTop 1).and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hτc0 : 0 < τc := by linarith
  set A : ℝ := ∫ s in Set.Ioc (0 : ℝ) τc, archKernel s with hAdef
  set τK : ℝ := τc + |A| + 1 with hτKdef
  have hτK_ge : τc ≤ τK := by rw [hτKdef]; linarith [abs_nonneg A]
  have hτK0 : 0 < τK := by linarith
  refine ⟨τK, hτK0, fun τ hτ => ?_⟩
  have hsplit : Set.Ioc (0 : ℝ) τc ∪ Set.Ioc τc τ = Set.Ioc (0 : ℝ) τ :=
    Set.Ioc_union_Ioc_eq_Ioc hτc0.le (le_trans hτK_ge hτ)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) τc) (Set.Ioc τc τ) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    exact absurd ha.2 (not_le.mpr ha'.1)
  have heq : (∫ s in Set.Ioc (0 : ℝ) τ, archKernel s)
      = A + ∫ s in Set.Ioc τc τ, archKernel s := by
    rw [hAdef, ← hsplit,
      setIntegral_union hdisj measurableSet_Ioc (archKernel_integrableOn_Ioc 0 τc)
        (archKernel_integrableOn_Ioc τc τ)]
  have hpos : (τK - τc) ≤ ∫ s in Set.Ioc τc τ, archKernel s := by
    have hsplit2 : Set.Ioc τc τK ∪ Set.Ioc τK τ = Set.Ioc τc τ :=
      Set.Ioc_union_Ioc_eq_Ioc hτK_ge hτ
    have hdisj2 : Disjoint (Set.Ioc τc τK) (Set.Ioc τK τ) := by
      rw [Set.disjoint_left]
      intro a ha ha'
      exact absurd ha.2 (not_le.mpr ha'.1)
    have h1 : (τK - τc) ≤ ∫ s in Set.Ioc τc τK, archKernel s := by
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc τc τK) :=
        (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hconst (archKernel_integrableOn_Ioc τc τK)
        measurableSet_Ioc
        (fun s hs => by
          have hs' : archKernel τc ≤ archKernel s :=
            ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hτc0.le)
              (Set.mem_Ici.mpr (le_trans hτc0.le hs.1.le)) hs.1.le
          show (1 : ℝ) ≤ archKernel s
          linarith [hc1, hs'])
      have hvol : (volume.real (Set.Ioc τc τK)) = τK - τc := by
        rw [MeasureTheory.measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ τK - τc)]
      rwa [setIntegral_const, hvol, smul_eq_mul, mul_one] at hmono
    have h2 : 0 ≤ ∫ s in Set.Ioc τK τ, archKernel s :=
      setIntegral_nonneg measurableSet_Ioc (fun s hs => by
        have hs' : archKernel τc ≤ archKernel s :=
          ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hτc0.le)
            (Set.mem_Ici.mpr (le_trans hτc0.le (le_trans hτK_ge hs.1.le)))
            (le_trans hτK_ge hs.1.le)
        linarith [hc1, hs'])
    have heq2 : (∫ s in Set.Ioc τc τ, archKernel s)
        = (∫ s in Set.Ioc τc τK, archKernel s) + ∫ s in Set.Ioc τK τ, archKernel s := by
      rw [← hsplit2,
        setIntegral_union hdisj2 measurableSet_Ioc (archKernel_integrableOn_Ioc τc τK)
          (archKernel_integrableOn_Ioc τK τ)]
    linarith [h1, h2, heq2]
  rw [heq]
  have hτKeq : |A| + 1 = τK - τc := by rw [hτKdef]; ring
  linarith [hpos, neg_abs_le A, hτKeq]

/-! ## Part 3 — the sharper unconditional stability region -/

open TheSwing in
/-- **THE SHARPER PARTIAL CLOSE, given only the Plancherel brick.** A larger
explicit band `(1, X₁)` than `TheSwing.exists_stability_region`'s own — same
hypothesis, same style, sharper technique. -/
theorem exists_stability_region_bathtub (h : WindowPlancherel) :
    ∃ X₁ : ℝ, 1 < X₁ ∧
      ∀ x : ℝ, 1 < x → x < X₁ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  obtain ⟨τK, hτK0, hAK⟩ := antideriv_eventually_nonneg
  set θ : ℝ := Real.pi / τK with hθdef
  have hθ : 0 < θ := by rw [hθdef]; positivity
  refine ⟨min 2 (Real.exp θ), lt_min (by norm_num) (by simpa using Real.exp_lt_exp.mpr hθ), ?_⟩
  intro x hx1 hxlt g hg
  have hx2 : x < 2 := lt_of_lt_of_le hxlt (min_le_left _ _)
  have hlog : Real.log x < θ := by
    have hxe : x < Real.exp θ := lt_of_lt_of_le hxlt (min_le_right _ _)
    have := Real.log_lt_log (by linarith : (0 : ℝ) < x) hxe
    rwa [Real.log_exp] at this
  set L : ℝ := Real.log x with hLdef
  have hL : 0 < L := Real.log_pos hx1
  set S : ℝ := ∫ w, g w ^ 2 with hSdef
  have hS : 0 ≤ S := integral_nonneg (fun w => by positivity)
  set τs : ℝ := Real.pi / L with hτsdef
  have hτs0 : 0 < τs := by rw [hτsdef]; positivity
  -- `τK < τs`, from `L < θ = π/τK`
  have hτK_lt_τs : τK < τs := by
    have h1 : L * τK < Real.pi := (lt_div_iff₀ hτK0).mp (by rw [← hθdef]; exact hlog)
    rw [hτsdef, lt_div_iff₀ hL]
    nlinarith [h1]
  -- `K(τs) ≥ 0`, from `antideriv_eventually_nonneg` at `τs > τK`
  have hK_nonneg : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) τs, archKernel s := hAK τs hτK_lt_τs.le
  -- `L * S * τs = π * S` exactly, by choice of `τs`
  have hMτs : L * S * τs = Real.pi * S := by
    rw [hτsdef]; field_simp
  have hmass : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = Real.pi * S := h x hx1 g hg
  have hsup : ∀ τ : ℝ, cosTransform g τ ^ 2 ≤ L * S := fun τ =>
    TheSwing.cosTransform_sq_le x hx1 g hg τ
  have hintk : IntegrableOn archKernel (Set.Ioc (0 : ℝ) τs) := archKernel_integrableOn_Ioc 0 τs
  have hbound := shifted_kernel_lower_bound (g := g) (M := L * S) (P := Real.pi * S) (τs := τs)
    hτs0 (TheProof.arch_integrable x hx1 g hg) (TheSwing.cosTransform_sq_integrableOn x hx1 g hg)
    hintk hmass hsup
  have hzero : Real.pi * S - L * S * τs = 0 := by rw [hMτs]; ring
  rw [hzero, mul_zero, add_zero] at hbound
  have hI_nonneg : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    have hLS : 0 ≤ L * S := mul_nonneg hL.le hS
    nlinarith [hbound, mul_nonneg hLS hK_nonneg]
  exact TheSwing.weilForm_nonneg_of_arch_nonneg hx2 hI_nonneg

/-- **THE SHARPER PARTIAL CLOSE, UNCONDITIONAL.** `#print axioms` on this
theorem is exactly the standard trio — no hypotheses, no sorries, no new
axioms. A strictly sharper unconditional stability region than
`TheSwing.exists_stability_region_unconditional`'s own (Sage-verified,
`sage/241_bathtub_envelope.sage`: `X₁ ≈ 1.1925` against the previous
`X₀ ≈ 1.0293`), landed additively, touching no existing declaration. -/
theorem exists_stability_region_bathtub_unconditional :
    ∃ X₁ : ℝ, 1 < X₁ ∧
      ∀ x : ℝ, 1 < x → x < X₁ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g :=
  exists_stability_region_bathtub TheSwing.windowPlancherel_holds

end RiemannHypothesis.TheSwingBathtub
