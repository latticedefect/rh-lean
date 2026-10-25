import SpherePacking.Dim8.MagicFunction.g.CohnElkies.TheoremG1
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralA
import RiemannHypothesis.WeilForm

/-!
# The Door — Phase A of the close (drafted skeleton, statements first)

The approved path (plans/steady-growing-breeze.md; provenance:
PROOF_SKETCH "THE OBJECT" + "THE TRANSPORT IS EXACT", staked 2026-07-03):
carry the d8 magic function's radial profile `gRadial : 𝓢(ℝ, ℂ)` into the
window (log) coordinate, so that its two kernel-proved certificate
properties (`g_cohnElkies₁`: spatial sign beyond √2; `g_cohnElkies₂`:
spectral positivity) become window-side facts feeding the certificate's
sectors and weights (Phase B).

The transport substitution is `u = e^{2w}` (radius² ↦ log coordinate):
`∫ windowF(w)·e^{−w/2} dw = ∫₀^∞ gRadial(u)·u^{−5/4} du = Mellin(−1/4)` —
the staked identity, numerically verified by the Sage 160 family.

FILLED (2026-07-04, keystone method, all pure trio): A3a via the
corpus's own substitution pattern (`Integration/InvChangeOfVariables.lean`,
exp-twin) + Mathlib's 1-dim Jacobian formula; A4a via the witness vector
`EuclideanSpace.single 0 (e^w)` through `g_apply_eq_gRadial_norm_sq`;
A4b directly from `g_cohnElkies₂`. Next: A2 (the Mellin transit) and the
head/tail split feeding Phase B's sectors.
-/

namespace RiemannHypothesis.Door

open MeasureTheory
open scoped FourierTransform

/-- **A3: the transported d8 profile** — the magic function's radial
profile in the log coordinate (`u = e^{2w}`), real part, with the
substitution's factor 2. -/
noncomputable def windowF (w : ℝ) : ℝ :=
  2 * (MagicFunction.g.CohnElkies.gRadial (Real.exp (2 * w))).re

/-- **A3a (formal shell — see `windowF_pole_overlap_on` for the
load-bearing form).** The whole-line substitution identity. HONESTY
NOTE (caught 2026-07-04 while reading IntegralA.lean): at this
unwindowed exponent both sides are non-integrable near the boundary
(gRadial(0) = g(0) = 1, so the u-side integrand ~ u^{−5/4} at 0⁺;
the w-side ~ e^{−w/2} at −∞), hence both Bochner integrals are junk 0
and this equation, though kernel-proved, carries no analytic content.
The windowed form below (compact support — the actual window class)
is the contentful statement Phase B consumes. -/
lemma windowF_pole_overlap :
    ∫ w : ℝ, windowF w * Real.exp (-w / 2)
      = ∫ u in Set.Ioi (0 : ℝ),
          (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4) := by
  -- the corpus's own substitution pattern (Integration/InvChangeOfVariables.lean),
  -- exp-twin: image set + HasDerivWithinAt + InjOn, then the 1-dim Jacobian formula
  have himg : Set.Ioi (0 : ℝ) = (fun w : ℝ => Real.exp (2 * w)) '' Set.univ := by
    rw [Set.image_univ]
    have hcomp : (fun w : ℝ => Real.exp (2 * w)) = Real.exp ∘ (fun w : ℝ => 2 * w) := rfl
    rw [hcomp, Set.range_comp, (mul_left_surjective₀ (by norm_num : (2 : ℝ) ≠ 0)).range_eq,
      Set.image_univ, Real.range_exp]
  have hderiv : ∀ w ∈ Set.univ, HasDerivWithinAt (fun w : ℝ => Real.exp (2 * w))
      (Real.exp (2 * w) * 2) Set.univ w := by
    intro w _
    have hinner : HasDerivAt (fun w : ℝ => 2 * w) 2 w := by
      simpa using (hasDerivAt_id w).const_mul 2
    exact (HasDerivAt.exp hinner).hasDerivWithinAt
  have hinj : Set.InjOn (fun w : ℝ => Real.exp (2 * w)) Set.univ := by
    intro x _ y _ hxy
    have h2 : 2 * x = 2 * y := Real.exp_injective hxy
    linarith
  calc ∫ w : ℝ, windowF w * Real.exp (-w / 2)
      = ∫ w in Set.univ, |Real.exp (2 * w) * 2| •
          ((MagicFunction.g.CohnElkies.gRadial (Real.exp (2 * w))).re *
            (Real.exp (2 * w)) ^ (-(5 : ℝ) / 4)) := by
        rw [MeasureTheory.setIntegral_univ]
        congr 1
        funext w
        have habs : |Real.exp (2 * w) * 2| = Real.exp (2 * w) * 2 := abs_of_pos (by positivity)
        have hpow : (Real.exp (2 * w)) ^ (-(5 : ℝ) / 4) = Real.exp (-(5 * w) / 2) := by
          rw [← Real.exp_mul]; congr 1; ring
        have hcollect : Real.exp (2 * w) * Real.exp (-(5 * w) / 2) = Real.exp (-w / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [smul_eq_mul, habs, hpow]
        unfold windowF
        rw [← hcollect]
        ring
    _ = ∫ u in Set.Ioi (0 : ℝ),
          (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4) := by
        rw [himg]
        exact (MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
          hderiv hinj (fun u => (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4))).symm

/-- **A3a-windowed: the pole overlap IS the Mellin value on every
window** — the load-bearing transport identity. For a window supported
in `w ∈ (a, b]`, the mirror-mode pairing of the transported profile
equals the truncated Mellin integral of `gRadial` at the shifted point
`−1/4` over `u ∈ (e^{2a}, e^{2b}]` — compactly away from `u = 0`, so
every integral here is genuinely convergent. Proof = the corpus's own
`Ioc` substitution pattern (`Integration/InvChangeOfVariables.lean`). -/
lemma windowF_pole_overlap_on (a b : ℝ) :
    ∫ w in Set.Ioc a b, windowF w * Real.exp (-w / 2)
      = ∫ u in Set.Ioc (Real.exp (2 * a)) (Real.exp (2 * b)),
          (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4) := by
  have himg : Set.Ioc (Real.exp (2 * a)) (Real.exp (2 * b))
      = (fun w : ℝ => Real.exp (2 * w)) '' Set.Ioc a b := by
    ext v
    constructor
    · intro hv
      have hpos : (0 : ℝ) < v := lt_trans (Real.exp_pos _) hv.1
      refine ⟨Real.log v / 2, ⟨?_, ?_⟩, ?_⟩
      · have := Real.log_lt_log (Real.exp_pos _) hv.1
        rw [Real.log_exp] at this
        linarith
      · have := Real.log_le_log hpos hv.2
        rw [Real.log_exp] at this
        linarith
      · show Real.exp (2 * (Real.log v / 2)) = v
        rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.exp_log hpos
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Real.exp_lt_exp.mpr (by linarith [hw.1]), Real.exp_le_exp.mpr (by linarith [hw.2])⟩
  have hderiv : ∀ w ∈ Set.Ioc a b, HasDerivWithinAt (fun w : ℝ => Real.exp (2 * w))
      (Real.exp (2 * w) * 2) (Set.Ioc a b) w := by
    intro w _
    have hinner : HasDerivAt (fun w : ℝ => 2 * w) 2 w := by
      simpa using (hasDerivAt_id w).const_mul 2
    exact (HasDerivAt.exp hinner).hasDerivWithinAt
  have hinj : Set.InjOn (fun w : ℝ => Real.exp (2 * w)) (Set.Ioc a b) := by
    intro x _ y _ hxy
    have h2 : 2 * x = 2 * y := Real.exp_injective hxy
    linarith
  calc ∫ w in Set.Ioc a b, windowF w * Real.exp (-w / 2)
      = ∫ w in Set.Ioc a b, |Real.exp (2 * w) * 2| •
          ((MagicFunction.g.CohnElkies.gRadial (Real.exp (2 * w))).re *
            (Real.exp (2 * w)) ^ (-(5 : ℝ) / 4)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
        intro w _
        show windowF w * Real.exp (-w / 2)
          = |Real.exp (2 * w) * 2| •
              ((MagicFunction.g.CohnElkies.gRadial (Real.exp (2 * w))).re *
                (Real.exp (2 * w)) ^ (-(5 : ℝ) / 4))
        have habs : |Real.exp (2 * w) * 2| = Real.exp (2 * w) * 2 := abs_of_pos (by positivity)
        have hpow : (Real.exp (2 * w)) ^ (-(5 : ℝ) / 4) = Real.exp (-(5 * w) / 2) := by
          rw [← Real.exp_mul]; congr 1; ring
        have hcollect : Real.exp (2 * w) * Real.exp (-(5 * w) / 2) = Real.exp (-w / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [smul_eq_mul, habs, hpow]
        unfold windowF
        rw [← hcollect]
        ring
    _ = ∫ u in Set.Ioc (Real.exp (2 * a)) (Real.exp (2 * b)),
          (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4) := by
        rw [himg]
        exact (MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
          hderiv hinj (fun u => (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4))).symm

/-- **A4a: the spatial sign crosses the door** — `windowF ≤ 0` beyond the
seam `w ≥ (log 2)/2` (i.e. `u = e^{2w} ≥ 2 = (√2)²`; `g_cohnElkies₁`
evaluated on the radial line through `g = gRadial(‖x‖²)`). -/
lemma windowF_nonpos_far {w : ℝ} (hw : Real.log 2 / 2 ≤ w) :
    windowF w ≤ 0 := by
  set x : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single 0 (Real.exp w) with hxdef
  have hnorm : ‖x‖ = Real.exp w := by
    rw [hxdef, EuclideanSpace.norm_single]
    exact abs_of_pos (Real.exp_pos w)
  have h2le : (2 : ℝ) ≤ Real.exp (2 * w) := by
    have hlog : Real.log 2 ≤ 2 * w := by linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (2 * w) := Real.exp_le_exp.mpr hlog
  have hsq : Real.exp (2 * w) = Real.exp w ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hge : ‖x‖ ≥ Real.sqrt 2 := by
    rw [hnorm]
    have := Real.sqrt_le_sqrt h2le
    rwa [hsq, Real.sqrt_sq (Real.exp_pos w).le] at this
  have h1 := MagicFunction.g.CohnElkies.g_cohnElkies₁ x hge
  have h2 := MagicFunction.g.CohnElkies.g_apply_eq_gRadial_norm_sq x
  have h3 : ‖x‖ ^ (2 : ℕ) = Real.exp (2 * w) := by rw [hnorm, hsq]
  unfold windowF
  rw [← h3, ← h2]
  linarith

/-- **A4b: the spectral positivity, packing side** (re-exported here as
the door's input; its window-side form is Phase B1's sector
nonnegativity). -/
lemma spectral_nonneg_input :
    ∀ x : EuclideanSpace ℝ (Fin 8), 0 ≤ (𝓕 _root_.g x).re :=
  fun x => MagicFunction.g.CohnElkies.g_cohnElkies₂ x

/-- **A2a: the seam split.** The windowed Mellin piece splits at the seam
`u = 2` — f's critical radius (√2)², the image of the w-seam `(log 2)/2`
through the door. Head `(c, 2]` + tail `(2, d]`; integrability on each
piece from continuity (Schwartz × rpow) away from `u = 0`. -/
lemma mellin_piece_split {c d : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (h2d : 2 ≤ d) :
    ∫ u in Set.Ioc c d, (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4)
      = (∫ u in Set.Ioc c 2, (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4))
        + ∫ u in Set.Ioc 2 d, (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4) := by
  have hint : ∀ {c' d' : ℝ}, 0 < c' →
      MeasureTheory.IntegrableOn
        (fun u : ℝ => (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4))
        (Set.Ioc c' d') := by
    intro c' d' hc'
    have hcont : ContinuousOn
        (fun u : ℝ => (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4))
        (Set.Icc c' d') := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hc' hu.1)
      exact ((Complex.continuous_re.comp
        (MagicFunction.g.CohnElkies.gRadial).continuous).continuousAt.mul
        (Real.continuousAt_rpow_const u _ (Or.inl hu0))).continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← Set.Ioc_union_Ioc_eq_Ioc hc2 h2d]
  refine MeasureTheory.setIntegral_union ?_ measurableSet_Ioc (hint hc) (hint (by norm_num))
  exact Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx2.1 (not_lt.mpr hx1.2)

/-- **A2b: the tail in the corpus's kernel-proved Laplace form.** On the
tail `(2, d]` the integrand rewrites pointwise by `gRadial_eq_integral_A`
(read whole): `gRadial(u) = (π/2160)·sin²(πu/2)·∫₀^∞ A(t)e^{−πut} dt` —
the incomplete-Gamma/Laplace shape the sketch's skeleton staked for the
Mellin transit. -/
lemma mellinTail_eq_laplace {d : ℝ} :
    ∫ u in Set.Ioc 2 d, (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4)
      = ∫ u in Set.Ioc 2 d,
          (((Real.pi : ℂ) / 2160) * ((Real.sin (Real.pi * u / 2) : ℝ) : ℂ) ^ (2 : ℕ) *
            (∫ t in Set.Ioi (0 : ℝ), ((MagicFunction.g.CohnElkies.A t : ℝ) : ℂ) *
              Real.exp (-Real.pi * u * t))).re * u ^ (-(5 : ℝ) / 4) := by
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
  intro u hu
  show (MagicFunction.g.CohnElkies.gRadial u).re * u ^ (-(5 : ℝ) / 4) = _
  rw [MagicFunction.g.CohnElkies.gRadial_eq_integral_A hu.1]

end RiemannHypothesis.Door
