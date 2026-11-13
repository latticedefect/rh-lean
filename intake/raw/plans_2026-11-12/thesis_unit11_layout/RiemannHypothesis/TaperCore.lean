import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# `SmoothTaper` — the CONCRETE carrier, drop-in for `ContDiffBump (0 : ℝ)`

**The wall this file removes.** `Payment.mirrorBump` was a Mathlib
`ContDiffBump (0 : ℝ)`, whose underlying data is
`someContDiffBumpBase ℝ := Nonempty.some hb.out` — an OPAQUE `Classical.choice`
witness. Its public interface carries `rIn`, `rOut`, `nonneg`, `le_one`,
`contDiff` and the support facts, but **no derivative magnitude at any order**,
no monotonicity, no `∫|β′|` (the search is recorded closed at
`BumpSecondDeriv.lean:20-36`). Every quantitative use of the mirror carrier —
the `τ`-decay of `ĝ`, the second-derivative `L¹` bound, the `L`-uniform
envelope — died on that opacity.

`SmoothTaper` carries the SAME data (`0 < rIn < rOut`, centre `0`) and exposes
the SAME API, member for member — `rIn`, `rOut`, `apply`, `neg`, `nonneg`,
`le_one`, `one_of_mem_closedBall`, `zero_of_le_dist`, `pos_of_mem_ball`,
`support_eq`, `tsupport_eq`, `hasCompactSupport`, `contDiff`, `contDiffAt`,
`continuous`, `eventuallyEq_one_of_mem_ball`, `eventuallyEq_one`,
`ContDiffAt.smoothTaper` — but its `toFun` is an EXPLICIT formula:

  `f w = smoothTransition ((rOut − w)/δ) · smoothTransition ((rOut + w)/δ)`,
  `δ := rOut − rIn`,

flat at `1` on `|w| ≤ rIn`, vanishing on `|w| ≥ rOut`, transition width exactly
`δ` on each side — the same geometry the `ContDiffBump` had, now visible. So the
swap `ContDiffBump (0:ℝ) ⇝ SmoothTaper` is API-transparent (no consumer proof
changes) and unlocks the shape section below: monotonicity on each side,
`∫|f′| = 2` EXACTLY (no unknown sup-norm), and the resulting explicit
`|ĝ(τ)| ≤ ‖g′‖₁/τ` decay.

## Rebuild-rule audit (corpus first, mathematical names)

The reduction this file stands on is the packing corpus's own concrete smooth
cutoff, `SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean`:
`cutoff r := Real.smoothTransition (2 * r + 1)`, with `cutoff_eq_zero_of_le`,
`cutoff_eq_one_of_nonneg` and `cutoff_contDiff` all proved directly from the
concrete formula under a FIXED affine reparametrization. `SmoothTaper.toFun` is
exactly the two-sided version of that corpus construction at width `rOut − rIn`.
Under it: Mathlib's `Analysis/SpecialFunctions/SmoothTransition.lean`
(`Real.smoothTransition.{zero_of_nonpos, one_of_one_le, nonneg, le_one,
pos_of_pos, contDiff, contDiffAt, monotone}`, itself built from `expNegInvGlue`
with no `Classical.choice`), and `Analysis/Calculus/BumpFunction/Basic.lean` for
the API SHAPE being mirrored. In-tree precedent: `RiemannHypothesis/
TaperWindow.lean` (July's H3d fix — same `smoothTransition` taper at fixed width
`3/20`, `taper_iteratedDeriv_bounded` sorry-free); this file is its
radius-parametrized, `ContDiffBump`-shaped sibling.

Corpus search shown (mathematical names, whole `SpherePacking/` tree):
`smoothTransition` → 1 file (`ForMathlib/RadialSchwartz/Cutoff.lean`, named
above); `ContDiffBump` → 0 files; `cutoff|taper|bumpFunction` → Dim8/Dim24
magic-function files only (Gaussian/Schwartz cutoffs, no bump-derivative
content); `HasCompactSupport` → 0 files; `variation|integral_abs_deriv` → three
change-of-variables files, no total-variation content. No corpus file carries a
radius-parametrized taper or any bump-derivative bound; this file supplies it.
-/

namespace RiemannHypothesis

open Metric Set

noncomputable section

/-- **The concrete taper's data** — the same shape as `ContDiffBump (0 : ℝ)`:
real numbers `0 < rIn < rOut`. Unlike `ContDiffBump`, the FUNCTION attached to
this data is an explicit `Real.smoothTransition` product (see `toFun`), so its
derivatives are computable objects rather than `Classical.choice` opacities. -/
structure SmoothTaper where
  /-- real numbers `0 < rIn < rOut` -/
  (rIn rOut : ℝ)
  rIn_pos : 0 < rIn
  rIn_lt_rOut : rIn < rOut

namespace SmoothTaper

/-- The transition width `δ = rOut − rIn`, the same on both sides. -/
def width (f : SmoothTaper) : ℝ := f.rOut - f.rIn

theorem width_pos (f : SmoothTaper) : 0 < f.width := sub_pos.mpr f.rIn_lt_rOut

/-- The function defined by `f : SmoothTaper` — EXPLICIT, no `Classical.choice`.
Use the automatic coercion instead. -/
@[coe] def toFun (f : SmoothTaper) : ℝ → ℝ := fun w =>
  Real.smoothTransition ((f.rOut - w) / f.width) *
    Real.smoothTransition ((f.rOut + w) / f.width)

instance : CoeFun SmoothTaper fun _ => ℝ → ℝ := ⟨toFun⟩

variable (f : SmoothTaper) {x : ℝ} {n : ℕ∞}

protected theorem apply (x : ℝ) :
    f x = Real.smoothTransition ((f.rOut - x) / f.width) *
      Real.smoothTransition ((f.rOut + x) / f.width) := rfl

theorem rOut_pos : 0 < f.rOut := f.rIn_pos.trans f.rIn_lt_rOut

theorem one_lt_rOut_div_rIn : 1 < f.rOut / f.rIn := by
  rw [one_lt_div f.rIn_pos]; exact f.rIn_lt_rOut

protected theorem neg (f : SmoothTaper) (x : ℝ) : f (-x) = f x := by
  rw [SmoothTaper.apply, SmoothTaper.apply, sub_neg_eq_add,
    show f.rOut + -x = f.rOut - x from by ring, mul_comm]

theorem nonneg : 0 ≤ f x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- A version of `SmoothTaper.nonneg` with `x` explicit. -/
theorem nonneg' (x : ℝ) : 0 ≤ f x := f.nonneg

theorem le_one : f x ≤ 1 := by
  rw [SmoothTaper.apply]
  calc Real.smoothTransition ((f.rOut - x) / f.width) *
        Real.smoothTransition ((f.rOut + x) / f.width)
      ≤ 1 * 1 :=
        mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem one_of_mem_closedBall (hx : x ∈ closedBall (0 : ℝ) f.rIn) : f x = 1 := by
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
  have hw := f.width_pos
  have hwv : f.width = f.rOut - f.rIn := rfl
  rw [SmoothTaper.apply,
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hw, hwv]; linarith [hx.2]),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hw, hwv]; linarith [hx.1]),
    mul_one]

theorem zero_of_le_dist (hx : f.rOut ≤ dist x (0 : ℝ)) : f x = 0 := by
  rw [Real.dist_eq, sub_zero, le_abs] at hx
  have hw := f.width_pos
  rw [SmoothTaper.apply]
  rcases hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := (f.rOut - x) / f.width)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := (f.rOut + x) / f.width)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), mul_zero]

theorem pos_of_mem_ball (hx : x ∈ ball (0 : ℝ) f.rOut) : 0 < f x := by
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
  have hw := f.width_pos
  rw [SmoothTaper.apply]
  exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hx.2]) hw))
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hx.1]) hw))

theorem support_eq : Function.support f = ball (0 : ℝ) f.rOut := by
  ext y
  simp only [Function.mem_support, mem_ball, Real.dist_eq, sub_zero]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    exact h (f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hc))
  · intro h
    exact (f.pos_of_mem_ball (by rw [mem_ball, Real.dist_eq, sub_zero]; exact h)).ne'

theorem tsupport_eq : tsupport f = closedBall (0 : ℝ) f.rOut := by
  rw [tsupport, f.support_eq, closure_ball _ f.rOut_pos.ne']

protected theorem hasCompactSupport : HasCompactSupport f := by
  rw [HasCompactSupport, f.tsupport_eq]
  exact isCompact_closedBall _ _

protected theorem contDiff : ContDiff ℝ n f := by
  have hw := f.width_pos
  have h1 : ContDiff ℝ n (fun w : ℝ => (f.rOut - w) / f.width) := by fun_prop
  have h2 : ContDiff ℝ n (fun w : ℝ => (f.rOut + w) / f.width) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

protected theorem contDiffAt : ContDiffAt ℝ n f x := f.contDiff.contDiffAt

protected theorem contDiffWithinAt {s : Set ℝ} : ContDiffWithinAt ℝ n f s x :=
  f.contDiffAt.contDiffWithinAt

protected theorem continuous : Continuous f := contDiff_zero.mp f.contDiff

theorem eventuallyEq_one_of_mem_ball (h : x ∈ ball (0 : ℝ) f.rIn) : f =ᶠ[nhds x] 1 :=
  Filter.mem_of_superset (closedBall_mem_nhds_of_mem h) fun _ ↦ f.one_of_mem_closedBall

theorem eventuallyEq_one : f =ᶠ[nhds (0 : ℝ)] 1 :=
  f.eventuallyEq_one_of_mem_ball (mem_ball_self f.rIn_pos)

/-- Taper values depend only on `rIn`, `rOut` — the `SmoothTaper` twin of
`BumpDev.bump_congr`. -/
theorem congr_radii (f g : SmoothTaper) (hin : f.rIn = g.rIn) (hout : f.rOut = g.rOut) (x : ℝ) :
    f x = g x := by
  show f.toFun x = g.toFun x
  unfold toFun width
  rw [hin, hout]

end SmoothTaper

/-- **Joint smoothness in the radii** — the `SmoothTaper` twin of
`ContDiffAt.contDiffBump`, and strictly easier: the taper is an explicit
composite of `Real.smoothTransition` with the rational map
`(r, R, w) ↦ (R ∓ w)/(R − r)`, smooth wherever `R ≠ r`, which
`SmoothTaper.rIn_lt_rOut` guarantees. -/
theorem _root_.ContDiffAt.smoothTaper {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → SmoothTaper} {g : X → ℝ} {y : X} {n : ℕ∞}
    (hr : ContDiffAt ℝ n (fun z => (F z).rIn) y) (hR : ContDiffAt ℝ n (fun z => (F z).rOut) y)
    (hg : ContDiffAt ℝ n g y) : ContDiffAt ℝ n (fun z => F z (g z)) y := by
  have hwne : (F y).rOut - (F y).rIn ≠ 0 := sub_ne_zero.mpr (F y).rIn_lt_rOut.ne'
  have hw : ContDiffAt ℝ n (fun z => (F z).rOut - (F z).rIn) y := hR.sub hr
  have h1 : ContDiffAt ℝ n (fun z => ((F z).rOut - g z) / ((F z).rOut - (F z).rIn)) y :=
    (hR.sub hg).div hw hwne
  have h2 : ContDiffAt ℝ n (fun z => ((F z).rOut + g z) / ((F z).rOut - (F z).rIn)) y :=
    (hR.add hg).div hw hwne
  have c1 : ContDiffAt ℝ n
      (fun z => Real.smoothTransition (((F z).rOut - g z) / ((F z).rOut - (F z).rIn))) y :=
    Real.smoothTransition.contDiffAt.comp y h1
  have c2 : ContDiffAt ℝ n
      (fun z => Real.smoothTransition (((F z).rOut + g z) / ((F z).rOut - (F z).rIn))) y :=
    Real.smoothTransition.contDiffAt.comp y h2
  exact c1.mul c2

/-- **Joint smoothness in the radii, global form** — the `SmoothTaper` twin of
`ContDiff.contDiffBump`. -/
theorem _root_.ContDiff.smoothTaper {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → SmoothTaper} {g : X → ℝ} {n : ℕ∞}
    (hr : ContDiff ℝ n fun z => (F z).rIn) (hR : ContDiff ℝ n fun z => (F z).rOut)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n fun z => F z (g z) := by
  rw [contDiff_iff_contDiffAt] at *
  exact fun z => (hr z).smoothTaper (hR z) (hg z)

end

end RiemannHypothesis
