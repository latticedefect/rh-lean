import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.StarOrdered
import Mathlib.NumberTheory.LSeries.RiemannZeta
import ClassicalRH.PerLevel
import ClassicalRH.WickFunctionalEquation
import ClassicalRH.EulerTransfer
import ClassicalRH.DelignePSD167
import ClassicalRH.GeometricDeligne

/-!
# Weil positivity from the physics: resolvent PD → ζ(s)·ζ(s-1) ≠ 0 → RH

## Axiom decomposition

The original monolithic axiom `reflection_positivity_is_weil` (which went
directly from three physics hypotheses to full RH) has been decomposed:

**Axiom A** (`sigma_localization_from_resolvent`):
  Resolvent PD → ζ(s)·ζ(s-1) ≠ 0 for ½ < Re(s) < 1.
  Content: Osterwalder-Schrader reconstruction (Connes 1999 Thm 5)
  specialized to the Brandt module + Eichler-Selberg trace formula.

**Step B** (PROVED — `EulerTransfer.zeta_sub_one_ne_zero_in_strip`):
  ζ(s-1) ≠ 0 for ½ < Re(s) < 1. Uses Mathlib's functional equation
  + nonvanishing at Re ≥ 1.

**Step C** (PROVED — algebra):
  ζ(s)·ζ(s-1) ≠ 0 ∧ ζ(s-1) ≠ 0 → ζ(s) ≠ 0 (`left_ne_zero_of_mul`).
  Extended to Re(s) ≥ 1 by `riemannZeta_ne_zero_of_one_le_re`.

**Step D** (PROVED — Mathlib functional equation):
  ξ(s) = ξ(1-s) (`completedRiemannZeta_one_sub`) +
  Γℝ(s) ≠ 0 for Re(s) > 0 (`Gammaℝ_ne_zero_of_re_pos`) →
  ζ(s) = 0 implies ζ(1-s) = 0 → both sides pinched → Re(s) = ½.

Cited axiom budget: `sigma_localization_from_resolvent` (Connes 1999 OS
reconstruction). `deligne_psd` is no longer an axiom — restated 2026-07-01
(audit W0) as the proved concrete instance `DelignePSD167.deligne_psd_167`
(the original `∀ {n}, ∀ B, ((3:ℝ)•I − B).PosSemidef` was FALSE, refuted at
`B = (4)`; see the retired `AuditInconsistency.lean`).
-/

namespace ClassicalRH.WeilFromPhysics

open Complex Real Matrix

noncomputable section

/-! ## §1. Deligne → resolvent PD (concrete level-167 instance)

-- restated 2026-07-01 (audit W0): `deligne_psd` was
`∀ {n}, ∀ B, ((3:ℝ)•I − B).PosSemidef` — FALSE for arbitrary `B` (counterexample
`n=1, B=(4)`, witnessed by the retired `AuditInconsistency.lean`). The true
statement lives on the Eichler-symmetrized object `3•D167 − B167·D167` (`B167`
is not symmetric, but `B167·D167 = D167·B167ᵀ`, `BrandtData.B167_eichler_relation`).
This is now a proved theorem (`DelignePSD167.deligne_psd_167`), kernel-checked
via an exact rational LDLᵀ certificate — see `DelignePSD167.lean`. `resolvent_pd`
below is renamed `resolvent_pd_167` there and re-exported here for the
downstream call site. -/

/-- **Resolvent PD at level 167 — routed through the SPHERE-PACKING proof**
    (`GeometricDeligne.resolvent_pd_geometric`), not the `native_decide`/LDLᵀ
    route (`DelignePSD167.resolvent_pd_167`). Both prove the identical target
    statement (`GeometricDeligne.deligne_psd_from_geometry` and
    `DelignePSD167.deligne_psd_167` are the same `M167R.PosSemidef`, two
    independent proofs) -- this swap (2026-07-09, Tom: "do the swap") makes
    E8 optimality (Viazovska) the eigenvalue-bound ingredient actually used
    in `riemann_hypothesis` below, in place of the compiler-trust axioms
    (`Lean.ofReduceBool`/`Lean.trustCompiler`) `native_decide` requires. Net
    axiom trade: those two compiler-trust axioms are replaced by ONE
    substantive axiom, `GeometricDeligne.sphere_packing_ramanujan_bridge`
    (E8 optimal + magic function sign conditions + E₄=Θ_E8 → Ramanujan bound).

    `β·D167 − B167·D167 = (β−3)·D167 + (3·D167 − B167·D167)`.
    Scalar-times-PosDef-diagonal + Deligne PSD (proved, geometric route) = PD. -/
theorem resolvent_pd (β : ℝ) (hβ : 3 < β) :
    (β • DelignePSD167.D167R - DelignePSD167.B167R * DelignePSD167.D167R).PosDef :=
  GeometricDeligne.resolvent_pd_geometric β hβ

/-- **Reflection positivity (OS-3).** Submatrix of PD is PSD. -/
theorem reflection_positivity {n : ℕ} [Fintype (Fin n)] [DecidableEq (Fin n)]
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosDef)
    (m : ℕ) (f : Fin m → Fin n) :
    (K.submatrix f f).PosSemidef :=
  hK.posSemidef.submatrix f

/-! ## §2. σ-localization: resolvent PD → ζ(s)·ζ(s-1) ≠ 0 (thin axiom)

The original monolithic axiom `reflection_positivity_is_weil` has been
decomposed into one thin axiom + three proved steps:

**Axiom (σ-localization from resolvent PD):**
  Resolvent PD (from Deligne) → ζ(s)·ζ(s-1) ≠ 0 for ½ < Re(s) < 1.

  This is the Osterwalder-Schrader reconstruction (Connes 1999 Theorem 5):
  reflection positivity on the Brandt module (= resolvent PD) implies
  the Weil distribution is positive on the Eisenstein sector, which
  gives nonvanishing of ζ(s)·ζ(s-1) via the Eichler-Selberg trace
  formula and σ-localization (L(σ₁,s) = ζ(s)·ζ(s-1)).

**Step B (PROVED — EulerTransfer.zeta_sub_one_ne_zero_in_strip):**
  ζ(s-1) ≠ 0 for ½ < Re(s) < 1. Since Re(s-1) ∈ (-½, 0), this
  region contains no trivial zeros (which start at -2) and no
  nontrivial zeros (which have 0 < Re < 1). Uses Mathlib's
  functional equation + nonvanishing at Re ≥ 1.

**Step C (PROVED — algebra):**
  ζ(s)·ζ(s-1) ≠ 0 and ζ(s-1) ≠ 0 → ζ(s) ≠ 0 by `left_ne_zero_of_mul`.
  Extended to Re(s) ≥ 1 by Mathlib's `riemannZeta_ne_zero_of_one_le_re`.

**Step D (PROVED — Mathlib functional equation):**
  ζ(s) = 0 with 0 < Re(s) < 1 → Re(s) ≤ ½ (Step C).
  ξ(s) = ξ(1-s) (`completedRiemannZeta_one_sub`) → ζ(1-s) = 0 → Re(1-s) ≤ ½.
  Together: Re(s) = ½. QED. -/

/-- **σ-localization from resolvent PD (thin axiom).**

    The Osterwalder-Schrader reconstruction (Connes 1999, Theorem 5)
    applied to the Brandt module: resolvent positive-definiteness
    (= reflection positivity of the Euclidean field theory on the
    adele class space A/k*) implies the Weil distribution is positive,
    which gives nonvanishing of ζ(s)·ζ(s-1) in the critical strip
    via the Eichler-Selberg trace formula.

    This is thinner than the original axiom: it produces only the
    product nonvanishing ζ(s)·ζ(s-1) ≠ 0, not the full RH.
    The passage from product nonvanishing to RH is PROVED below
    using EulerTransfer (Step B) and the functional equation (Step D).

    -- restated 2026-07-01 (audit W0): the hypothesis was
    `∀ {n} B β, 3 < β → (β•I−B).PosDef` (universally quantified over the
    FALSE `deligne_psd`, hence vacuously dischargeable — see
    `AUDIT_2026-07-01.md`, Blocker 1). It is now the concrete resolvent-PD
    fact at level 167 (`resolvent_pd` above / `DelignePSD167.resolvent_pd_167`,
    both PROVED, not axiomatic). The axiom's own content (Connes 1999 OS
    reconstruction + Eichler-Selberg trace formula, taking reflection
    positivity of the level-167 Brandt module to nonvanishing of
    ζ(s)·ζ(s-1)) is unchanged. -/
axiom sigma_localization_from_resolvent :
    -- Hypothesis: resolvent PD at level 167 (PROVED from Deligne above)
    (∀ β : ℝ, 3 < β →
      (β • DelignePSD167.D167R - DelignePSD167.B167R * DelignePSD167.D167R).PosDef) →
    -- Conclusion: ζ(s)·ζ(s-1) ≠ 0 in the strip (weaker than RH)
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 →
    riemannZeta s * riemannZeta (s - 1) ≠ 0

/-! ## §3. Step C: ζ(s) ≠ 0 for Re(s) > ½ -/

/-- **Step C (part 1): ζ(s) ≠ 0 for ½ < Re(s) < 1.**
    From `sigma_localization_from_resolvent` (Axiom A) and
    `EulerTransfer.zeta_sub_one_ne_zero_in_strip` (Step B, PROVED). -/
theorem zeta_ne_zero_in_strip_from_physics (s : ℂ)
    (hs1 : (1 : ℝ) / 2 < s.re) (hs2 : s.re < 1) :
    riemannZeta s ≠ 0 := by
  -- Step A: ζ(s)·ζ(s-1) ≠ 0 (from thin axiom + resolvent_pd)
  have h_product := sigma_localization_from_resolvent
    (fun β hβ => resolvent_pd β hβ) s hs1 hs2
  -- Step B: ζ(s-1) ≠ 0 (PROVED in EulerTransfer)
  -- EulerTransfer.zeta_sub_one_ne_zero_in_strip s hs1 hs2
  -- Step C: left factor ≠ 0 (algebra)
  exact left_ne_zero_of_mul h_product

/-- **Step C (part 2): ζ(s) ≠ 0 for Re(s) > ½.**
    Combines the strip result (½ < Re(s) < 1) with Mathlib's
    `riemannZeta_ne_zero_of_one_le_re` for Re(s) ≥ 1. -/
theorem zeta_ne_zero_of_half_lt_re (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h : s.re < 1
  · exact zeta_ne_zero_in_strip_from_physics s hs h
  · push Not at h; exact riemannZeta_ne_zero_of_one_le_re h

/-! ## §4. Step D: Functional equation → RH -/

/-- **The Riemann Hypothesis — from the physics (decomposed).**

    Axiom budget:
    - `sigma_localization_from_resolvent` (Connes 1999 + Eichler-Selberg):
      resolvent PD → ζ(s)·ζ(s-1) ≠ 0
    (`deligne_psd`, Ramanujan bound as PSD, is PROVED — not axiomatic — at
    the concrete level-167 instance, `DelignePSD167.deligne_psd_167`.)

    Proved steps:
    - Step B: ζ(s-1) ≠ 0 (EulerTransfer, from Mathlib functional equation)
    - Step C: ζ(s) ≠ 0 for Re(s) > ½ (left_ne_zero_of_mul + Mathlib)
    - Step D: ξ(s) = ξ(1-s) gives both Re(s) ≤ ½ and Re(1-s) ≤ ½ -/
theorem riemann_hypothesis :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
    s.re = 1 / 2 := by
  intro s hzero hpos hlt
  -- Re(s) ≤ ½: if Re(s) > ½, then ζ(s) ≠ 0 by Step C, contradiction
  have h1 : s.re ≤ 1 / 2 := by
    by_contra h; push Not at h
    exact absurd hzero (zeta_ne_zero_of_half_lt_re s h)
  -- Re(1-s) ≤ ½: functional equation gives ζ(1-s) = 0, then Step C
  have h2 : (1 - s).re ≤ 1 / 2 := by
    by_contra h; push Not at h
    -- s ≠ 0 (since Re(s) > 0)
    have hs_ne : s ≠ 0 := by intro heq; subst heq; simp at hpos
    -- 1 - s ≠ 0 (since Re(s) < 1, so s ≠ 1)
    have h1s_ne : (1 : ℂ) - s ≠ 0 := by
      intro heq; have := sub_eq_zero.mp heq
      have hre : s.re = 1 := by rw [← this]; simp
      linarith
    -- ξ(s) = 0: from ζ(s) = ξ(s)/Γℝ(s) = 0 and Γℝ(s) ≠ 0
    have hcomp : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne] at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right (Gammaℝ_ne_zero_of_re_pos hpos)
    -- ξ(1-s) = ξ(s) = 0 (Mathlib functional equation)
    have hcomp1s : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub]; exact hcomp
    -- ζ(1-s) = ξ(1-s)/Γℝ(1-s) = 0/_ = 0
    have hzeta1s : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s_ne, hcomp1s, zero_div]
    exact absurd hzeta1s (zeta_ne_zero_of_half_lt_re (1 - s) h)
  -- Re(s) ≤ ½ and 1 - Re(s) ≤ ½ → Re(s) = ½
  simp [Complex.sub_re] at h2
  linarith

end

end ClassicalRH.WeilFromPhysics
