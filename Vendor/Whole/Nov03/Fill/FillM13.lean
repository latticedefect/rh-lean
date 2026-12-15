-- MOVED from intake/raw/plans_2026-11-03/fill/FillM13.lean@b75b7a677 (whole file, raw).
import Mathlib
import Definitions.Def_RH_Thesis_Zeros
import Definitions.Def_RH_Thesis_Polya
import Theorems.Thm_RH_Thesis_Polya_H_zero
import Theorems.Thm_RH_Thesis_Polya_xiLine_eq_xi
import Theorems.Thm_RH_Thesis_Polya_rh_of_realRooted_near_zero
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_P2M_DeBruijnNewman_debruijn_newman_constant_nonneg

/-!
# Fill M13 (2026-11-03): de Bruijn's strip theorem for the thesis heat flow, and the glue from a zero-free half-plane

Intake (not built). See `NOTES_M13.md` next to this file.

**Normalisation.**  The sealed flow is `H t z = ∫_{u>0} e^{t u²} Φ(u) cos(z u) du` with `Φ(u) = Φ_CNV(u/2)`, so
`H 0 = Ξ/4`, `Ξ(z) = ξ(½ + i z)`, and the zero `ρ = ½ + i z` has `|Im z| = |Re ρ − ½|`.  It satisfies `∂_t H = −∂_z² H`
(differentiate under the integral: `∂_t` brings down `u²`, `∂_z²` brings down `−u²`).  The one-zero-pair model
`e^{−s∂²}((z−x)² + y²) = (z−x)² + y² − 2s` shows the strip `|Im z| ≤ δ` contracts by `δ² ↦ δ² − 2s`, so the time to become
real-rooted is `δ²/2`.  The classical Rodgers–Tao / P2M `H` is `H_CNV(t, w)` with `Φ_CNV`; the substitution `u = 2v` gives
`H t z = 2 · H_CNV(4t, 2z)` (`H_eq_two_mul_cnv`, proved here), so `Λ_thesis = Λ_CNV / 4`, and the constant `δ²/2` here is the
classical `b²/2` (`b = 2δ`, `t_cl = 4t`): the same theorem.  The `DeBruijnLadder` values `(θ − ½)²/2` (9/128, 1/18, 1/32, 0
at 7/8, 5/6, 3/4, 1/2) are in the THESIS normalisation (strip `δ = θ − ½` in the `z` variable).

Parts:  0. the bridge to the P2M `DeBruijnNewman.H` (`Λ ≥ 0` in the thesis normalisation);  1. `StripAt`, `DeBruijnStrip`,
`DeBruijnContraction` (named Props: de Bruijn 1950, not formalisable here), Newman monotonicity from `DeBruijnStrip`;
2. the glue (zero-free `Re s > θ` ⇒ `StripAt 0 (θ − ½)` ⇒ `RealRooted t` for `t ≥ (θ − ½)²/2`) and the bootstrap;
3. where it ends: `RealRooted 0 ↔ RH`, `Λ ≥ 0`, `Λ ≤ 0 ⇒ RH`.
-/

open Complex MeasureTheory Set Pointwise

namespace RH.Plans.FillM13

open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-! ## Part 0. The bridge to the P2M `DeBruijnNewman.H` -/

/-- The thesis kernel is the P2M kernel dilated by 2: `Φ(2v) = Φ_CNV(v)`. -/
theorem phi_two_mul (v : ℝ) : RH.Thesis.Polya.Phi (2 * v) = DeBruijnNewman.Phi v := by
  unfold RH.Thesis.Polya.Phi DeBruijnNewman.Phi
  have e1 : 9 * (2 * v) / 2 = 9 * v := by ring
  have e2 : 5 * (2 * v) / 2 = 5 * v := by ring
  have e3 : 2 * (2 * v) = 4 * v := by ring
  simp only [e1, e2, e3]
  set f : ℕ → ℝ := fun n =>
    (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * v) - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * v)) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * v))) with hf
  have h0 : f 0 = 0 := by simp [hf]
  have hs : (fun n : ℕ =>
      (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * v)
        - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * v))
      * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * v)))) = fun n => f (n + 1) := by
    funext n; simp [hf]
  rw [hs]
  by_cases hsum : Summable f
  · rw [hsum.tsum_eq_zero_add, h0, zero_add]
  · have hsum' : ¬ Summable (fun n => f (n + 1)) := fun h => hsum ((summable_nat_add_iff 1).1 h)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum']

/-- **Normalisation lemma.**  `H t z = 2 · H_CNV(4t, 2z)`. -/
theorem H_eq_two_mul_cnv (t : ℝ) (z : ℂ) :
    RH.Thesis.Polya.H t z = 2 * DeBruijnNewman.H (4 * t) (2 * z) := by
  unfold RH.Thesis.Polya.H DeBruijnNewman.H
  have := integral_comp_mul_left_Ioi
    (fun u : ℝ => ((Real.exp (t * u ^ 2) * RH.Thesis.Polya.Phi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ)))
    (0 : ℝ) (b := 2) (by norm_num)
  simp only [mul_zero] at this
  have hpt : ∀ x : ℝ,
      ((Real.exp (t * (2 * x) ^ 2) * RH.Thesis.Polya.Phi (2 * x) : ℝ) : ℂ) * Complex.cos (z * ((2 * x : ℝ) : ℂ))
        = ((Real.exp (4 * t * x ^ 2) * DeBruijnNewman.Phi x : ℝ) : ℂ) * Complex.cos (2 * z * (x : ℂ)) := by
    intro x
    rw [phi_two_mul]
    have : t * (2 * x) ^ 2 = 4 * t * x ^ 2 := by ring
    rw [this]
    congr 2
    push_cast; ring
  simp only [hpt] at this
  rw [this]
  rw [Complex.real_smul]
  push_cast
  ring

/-- `H t` is real-rooted iff the P2M `H (4t)` has only real zeros. -/
theorem realRooted_iff_hasOnlyRealZeros (t : ℝ) :
    RealRooted t ↔ DeBruijnNewman.HasOnlyRealZeros (4 * t) := by
  constructor
  · intro h w hw
    have hz : RH.Thesis.Polya.H t (w / 2) = 0 := by
      rw [H_eq_two_mul_cnv]
      have : 2 * (w / 2) = w := by ring
      rw [this, hw, mul_zero]
    have := h _ hz
    simpa using this
  · intro h z hz
    rw [H_eq_two_mul_cnv] at hz
    have hz' : DeBruijnNewman.H (4 * t) (2 * z) = 0 := by
      rcases mul_eq_zero.1 hz with h2 | h2
      · norm_num at h2
      · exact h2
    have := h _ hz'
    simpa using this

/-- **`Λ ≥ 0` in the thesis normalisation** (from the P2M theorem `Λ ≥ 0` and the dilation `t ↦ 4t`):
if `H t` is real-rooted then `0 ≤ t`. -/
theorem nonneg_of_realRooted {t : ℝ} (h : RealRooted t) : 0 ≤ t := by
  have := (RH.P2M.DeBruijnNewman.debruijn_newman_constant_nonneg).2 (4 * t)
    ((realRooted_iff_hasOnlyRealZeros t).1 h)
  linarith

/-- The thesis-normalisation de Bruijn–Newman constant: the infimum of the real-rooted times of `H`. -/
noncomputable def LambdaT : ℝ := sInf {t : ℝ | RealRooted t}

/-- `Λ_thesis = Λ_CNV / 4`. -/
theorem lambdaT_eq : LambdaT = DeBruijnNewman.Lambda / 4 := by
  unfold LambdaT DeBruijnNewman.Lambda
  have hset : {t : ℝ | RealRooted t} = (1 / 4 : ℝ) • {t : ℝ | DeBruijnNewman.HasOnlyRealZeros t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · intro h
      exact ⟨4 * t, (realRooted_iff_hasOnlyRealZeros t).1 h, by ring⟩
    · rintro ⟨s, hs, rfl⟩
      rw [realRooted_iff_hasOnlyRealZeros]
      have : 4 * (1 / 4 * s) = s := by ring
      rwa [this]
  rw [hset, Real.sInf_smul_of_nonneg (by norm_num)]
  simp only [smul_eq_mul]
  ring

theorem lambdaT_nonneg : 0 ≤ LambdaT :=
  Real.sInf_nonneg (fun _ h => nonneg_of_realRooted h)

theorem bddBelow_realRooted : BddBelow {t : ℝ | RealRooted t} :=
  ⟨0, fun _ h => nonneg_of_realRooted h⟩

/-! ## Part 1. The zero strip, and de Bruijn's theorem as a named Prop -/

/-- The zero strip of the flow at time `t`: every zero of `H t` has `|Im z| ≤ δ`. -/
def StripAt (t δ : ℝ) : Prop := ∀ z : ℂ, H t z = 0 → |z.im| ≤ δ

theorem realRooted_iff_stripAt_zero (t : ℝ) : RealRooted t ↔ StripAt t 0 := by
  constructor
  · intro h z hz; simp [h z hz]
  · intro h z hz
    exact abs_nonpos_iff.mp (h z hz)

theorem StripAt.mono {t δ δ' : ℝ} (h : StripAt t δ) (hδ : δ ≤ δ') : StripAt t δ' :=
  fun z hz => (h z hz).trans hδ

/-- **De Bruijn's theorem (1950, Thm 13), thesis normalisation, as a named hypothesis.**
If every zero of `H t₀` lies in the strip `|Im z| ≤ δ`, then `H t` is real-rooted for all `t ≥ t₀ + δ²/2`.

The constant is forced by the equation `∂_t H = −∂_z² H` of this normalisation (the model `e^{−s∂²}((z−x)²+y²) =
(z−x)²+y²−2s`); it equals the classical `b²/2` under `t_cl = 4t`, `b = 2δ` (`H_eq_two_mul_cnv`).  NOT proved here: the standard
proof needs the Laguerre–Pólya class and its closure under `e^{−s∂²}` (Hadamard product of the order-1 entire function `H t₀`,
Hurwitz for the limit of the finite-section polynomials), none of which is in Mathlib at the pin.  See `NOTES_M13.md`. -/
def DeBruijnStrip : Prop :=
  ∀ t₀ δ : ℝ, 0 ≤ δ → StripAt t₀ δ → ∀ t : ℝ, t₀ + δ ^ 2 / 2 ≤ t → RealRooted t

/-- **De Bruijn's contraction (strong form), as a named hypothesis.**  The strip shrinks along the flow:
`StripAt t₀ δ ⇒ StripAt t √(δ² − 2(t − t₀))` for `t ≥ t₀` (`Real.sqrt` of a negative number is `0`, so this is real-rooted from
`t₀ + δ²/2` on).  Polymath15 states this as `√(max(y₀² − 2(t − t₀), 0))` in the classical normalisation, where the evolution
equation `∂_t H = −∂_x² H` is the same. -/
def DeBruijnContraction : Prop :=
  ∀ t₀ δ : ℝ, 0 ≤ δ → StripAt t₀ δ → ∀ t : ℝ, t₀ ≤ t → StripAt t (Real.sqrt (δ ^ 2 - 2 * (t - t₀)))

/-- The strong form implies the real-rooted form. -/
theorem deBruijnStrip_of_contraction (hC : DeBruijnContraction) : DeBruijnStrip := by
  intro t₀ δ hδ hS t ht
  have h0 : t₀ ≤ t := by nlinarith [sq_nonneg δ]
  have := hC t₀ δ hδ hS t h0
  have hneg : δ ^ 2 - 2 * (t - t₀) ≤ 0 := by linarith
  rw [Real.sqrt_eq_zero_of_nonpos hneg] at this
  exact (realRooted_iff_stripAt_zero t).2 this

/-- **Newman monotonicity** (`RealRooted t₀ ⇒ RealRooted t` for `t ≥ t₀`) is the `δ = 0` case of `DeBruijnStrip`. -/
theorem realRooted_mono (hDB : DeBruijnStrip) {t₀ t : ℝ} (h : RealRooted t₀) (ht : t₀ ≤ t) : RealRooted t :=
  hDB t₀ 0 le_rfl ((realRooted_iff_stripAt_zero t₀).1 h) t (by simpa using ht)

/-- `DeBruijnStrip` consequence at `t₀ = 0`: the form `DeBruijnTransfer δ` of `Connect.lean` / `STITCHES.md` M13. -/
theorem deBruijnTransfer_of_strip (hDB : DeBruijnStrip) {δ : ℝ} (hδ : 0 ≤ δ) :
    StripAt 0 δ → ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t :=
  fun hS t ht => hDB 0 δ hδ hS t (by simpa using ht)

/-- The set of real-rooted times is upward closed (given `DeBruijnStrip`), so it is the ray `[Λ, ∞)` or empty. -/
theorem realRooted_ray (hDB : DeBruijnStrip) {t : ℝ} (hne : ∃ s, RealRooted s) (h : LambdaT < t) :
    RealRooted t := by
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ {t : ℝ | RealRooted t}, s < t := by
    have := (csInf_lt_iff bddBelow_realRooted hne).1 h
    exact this
  exact realRooted_mono hDB hs hst.le

/-! ## Part 2. The glue: a zero-free half-plane, the zero strip, real-rootedness -/

/-- `H 0 z = 0 ↔ ½ + i z` is a nontrivial zero of ζ. -/
theorem H_zero_eq_zero_iff (z : ℂ) :
    H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1 / 2 + I * z) := by
  rw [RH.Thesis.Polya.H_zero z, mul_eq_zero, RH.Thesis.Polya.xiLine_eq_xi, RH.Thesis.Xi.xi_zero_iff]
  simp

/-- A zero-free `Re s > θ` puts every nontrivial zero within `θ − ½` of the critical line (functional equation). -/
theorem near_line_of_zero_free {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
    {ρ : ℂ} (h : RH.Thesis.IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 := by
  have hn : ∀ n : ℕ, ρ ≠ -n := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    linarith [h.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1' : ρ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith [h.2.2]
  have hz1 : riemannZeta (1 - ρ) = 0 := by rw [riemannZeta_one_sub hn h1', h.1, mul_zero]
  have h1 : ρ.re ≤ θ := by
    by_contra hc
    exact hzf ρ (lt_of_not_ge hc) h.1
  have h2 : (1 - ρ).re ≤ θ := by
    by_contra hc
    exact hzf (1 - ρ) (lt_of_not_ge hc) hz1
  simp only [Complex.sub_re, Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Zero-free `Re s > θ` ⇒ the zeros of `H 0` lie in the strip `|Im z| ≤ θ − ½`.**  (`Re (½ + i z) = ½ − Im z`.) -/
theorem stripAt_zero_of_zero_free {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    StripAt 0 (θ - 1 / 2) := by
  intro z hz
  have h := near_line_of_zero_free hzf ((H_zero_eq_zero_iff z).1 hz)
  have hre : (1 / 2 + I * z : ℂ).re = 1 / 2 - z.im := by simp; ring
  rw [hre] at h
  have : (1 / 2 - z.im - 1 / 2) = -z.im := by ring
  rwa [this, abs_neg] at h

/-- The de Bruijn time of a zero-free half-plane `Re s > θ` (thesis normalisation). -/
noncomputable def lambdaBound (θ : ℝ) : ℝ := (θ - 1 / 2) ^ 2 / 2

/-- **The glue.**  With de Bruijn's theorem: a zero-free half-plane `Re s > θ` (`θ ≥ ½`) makes `H t` real-rooted for every
`t ≥ (θ − ½)²/2`. -/
theorem realRooted_of_zero_free (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, lambdaBound θ ≤ t → RealRooted t := fun t ht =>
  deBruijnTransfer_of_strip hDB (by linarith) (stripAt_zero_of_zero_free hzf) t ht

/-- **`Λ ∈ [0, (θ − ½)²/2]`** (thesis normalisation) from a zero-free half-plane `Re s > θ`: `0` is the P2M theorem, the
upper bound is the glue. -/
theorem lambdaT_le_of_zero_free (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    0 ≤ LambdaT ∧ LambdaT ≤ lambdaBound θ :=
  ⟨lambdaT_nonneg, csInf_le bddBelow_realRooted (realRooted_of_zero_free hDB hθ hzf _ le_rfl)⟩

/-- The same in the classical (P2M, Rodgers–Tao) normalisation: `Λ ≤ 2 (θ − ½)²`, i.e. `4·(θ − ½)²/2`.  With `θ = 1`
this is de Bruijn's `Λ ≤ 1/2`. -/
theorem lambda_cnv_le_of_zero_free (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    DeBruijnNewman.Lambda ≤ 2 * (θ - 1 / 2) ^ 2 := by
  have h := (lambdaT_le_of_zero_free hDB hθ hzf).2
  rw [lambdaT_eq] at h
  unfold lambdaBound at h
  linarith

/-- Unconditional zero-free region: `ζ ≠ 0` for `Re s > 1` (Mathlib). Hence, given only `DeBruijnStrip`: `Λ_thesis ≤ 1/8`
(`Λ_CNV ≤ 1/2`, de Bruijn's original bound). -/
theorem lambdaT_le_eighth (hDB : DeBruijnStrip) : LambdaT ≤ 1 / 8 := by
  have := (lambdaT_le_of_zero_free hDB (θ := 1) (by norm_num)
    (fun s hs => riemannZeta_ne_zero_of_one_lt_re hs)).2
  unfold lambdaBound at this
  norm_num at this
  linarith

/-- OpenAI's `7/8` through the glue: `Λ_thesis ≤ 9/128`, given the `7/8` zero-free hypothesis and `DeBruijnStrip`. -/
theorem lambdaT_le_of_sevenEighths (hDB : DeBruijnStrip) (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    LambdaT ≤ 9 / 128 := by
  have := (lambdaT_le_of_zero_free hDB (θ := 7 / 8) (by norm_num) hzf).2
  unfold lambdaBound at this
  norm_num at this
  linarith

/-! ### The bootstrap along the flow -/

/-- The strip radius at time `t` for a start strip `δ` at time `0`: `√(δ² − 2t)`. -/
noncomputable def stripRadius (δ t : ℝ) : ℝ := Real.sqrt (δ ^ 2 - 2 * t)

/-- **Bootstrap (strip contraction from a zero-free half-plane).**  With `DeBruijnContraction`: `Re s > θ` zero-free
gives, for every `t ≥ 0`, `StripAt t √((θ − ½)² − 2t)`; the radius reaches `0` at `t = lambdaBound θ`. -/
theorem stripAt_of_zero_free (hC : DeBruijnContraction) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    StripAt t (stripRadius (θ - 1 / 2) t) := by
  have := hC 0 (θ - 1 / 2) (by linarith) (stripAt_zero_of_zero_free hzf) t ht
  simpa [stripRadius] using this

/-- At `t = 0` the bootstrap radius is the initial `δ`: no gain at the origin. -/
theorem stripRadius_zero {δ : ℝ} (hδ : 0 ≤ δ) : stripRadius δ 0 = δ := by
  unfold stripRadius
  simp [Real.sqrt_sq hδ]

/-- The radius is strictly positive exactly before the de Bruijn time. -/
theorem stripRadius_pos_iff {δ t : ℝ} : 0 < stripRadius δ t ↔ t < δ ^ 2 / 2 := by
  unfold stripRadius
  rw [Real.sqrt_pos]
  constructor <;> intro h <;> linarith

theorem stripRadius_eq_zero {δ t : ℝ} (h : δ ^ 2 / 2 ≤ t) : stripRadius δ t = 0 := by
  unfold stripRadius
  exact Real.sqrt_eq_zero_of_nonpos (by linarith)

/-- **The bootstrap is self-consistent and gives nothing new:** contracting for `s` and then `s'` is contracting for `s + s'`
(for `s ≤ δ²/2`).  So iterating the step cannot improve the time `δ²/2`, nor the strip at `t = 0`. -/
theorem stripRadius_add {δ s s' : ℝ} (hs : s ≤ δ ^ 2 / 2) :
    stripRadius (stripRadius δ s) s' = stripRadius δ (s + s') := by
  unfold stripRadius
  have : 0 ≤ δ ^ 2 - 2 * s := by linarith
  rw [Real.sq_sqrt this]
  congr 1
  ring

/-- Bootstrap to real-rootedness: from the contraction, `Re s > θ` zero-free gives `RealRooted t` for `t ≥ lambdaBound θ`
(the same threshold as the glue; `DeBruijnContraction` is the strong form). -/
theorem realRooted_of_zero_free_of_contraction (hC : DeBruijnContraction) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, lambdaBound θ ≤ t → RealRooted t := fun t ht =>
  realRooted_of_zero_free (deBruijnStrip_of_contraction hC) hθ hzf t ht

/-! ## Part 3. Where it ends -/

/-- **`H 0` is real-rooted iff RH.**  (`⇐`: a zero of `H 0` is a nontrivial zero `½ + i z`; RH puts it on `Re = ½`, i.e.
`Im z = 0`.  `⇒`: the sealed `rh_of_realRooted_near_zero` with `t = 0`.) -/
theorem realRooted_zero_iff_rh : RealRooted 0 ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h
    exact RH.Thesis.Polya.rh_of_realRooted_near_zero (fun ε hε => ⟨0, le_rfl, hε, h⟩)
  · intro hRH z hz
    have hn := (H_zero_eq_zero_iff z).1 hz
    have hre : (1 / 2 + I * z : ℂ).re = 1 / 2 - z.im := by simp; ring
    have hnt : ∀ n : ℕ, (1 / 2 + I * z : ℂ) ≠ -2 * ((n : ℂ) + 1) := by
      intro n hn'
      have h1 := congrArg Complex.re hn'
      have h2 : 0 < (1 / 2 + I * z : ℂ).re := hn.2.1
      have h3 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [h3] at h1
      have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hne1 : (1 / 2 + I * z : ℂ) ≠ 1 := by
      intro h1
      have := hn.2.2
      rw [h1] at this
      simp at this
    have := hRH (1 / 2 + I * z) hn.1 (by
      rintro ⟨n, hn'⟩
      exact hnt n (by rw [hn'])) hne1
    rw [hre] at this
    linarith

/-- `Λ ≤ 0` (with a real-rooted time to start from) is RH.  Unconditional: no use of `DeBruijnStrip`. -/
theorem rh_of_lambdaT_le_zero (hne : ∃ s, RealRooted s) (h : LambdaT ≤ 0) : _root_.RiemannHypothesis := by
  apply RH.Thesis.Polya.rh_of_realRooted_near_zero
  intro ε hε
  have hlt : LambdaT < ε := lt_of_le_of_lt h hε
  obtain ⟨s, hs, hsε⟩ := (csInf_lt_iff bddBelow_realRooted hne).1 hlt
  exact ⟨s, nonneg_of_realRooted hs, hsε, hs⟩

/-- RH forces `Λ = 0`: with `Λ ≥ 0` (P2M) and `H 0` real-rooted (RH). -/
theorem lambdaT_eq_zero_of_rh (hRH : _root_.RiemannHypothesis) : LambdaT = 0 :=
  le_antisymm (csInf_le bddBelow_realRooted ((realRooted_zero_iff_rh).2 hRH)) lambdaT_nonneg

/-- **The chain's exact output, and its limit.**  Given `DeBruijnStrip`: for every `θ ≥ ½` with a zero-free `Re s > θ`,
`0 ≤ Λ ≤ (θ − ½)²/2`; and `Λ ≤ 0` is RH.  The only `θ` for which the upper bound is `0` is `θ = ½`, i.e. RH itself. -/
theorem chain_ends_at_rh (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    (0 ≤ LambdaT ∧ LambdaT ≤ lambdaBound θ) ∧ (lambdaBound θ = 0 ↔ θ = 1 / 2) ∧
      (LambdaT ≤ 0 → _root_.RiemannHypothesis) := by
  refine ⟨lambdaT_le_of_zero_free hDB hθ hzf, ?_, ?_⟩
  · unfold lambdaBound
    constructor
    · intro h
      have : (θ - 1 / 2) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    · intro h; rw [h]; norm_num
  · intro h
    exact rh_of_lambdaT_le_zero ⟨_, realRooted_of_zero_free hDB hθ hzf _ le_rfl⟩ h

end RH.Plans.FillM13

#print axioms RH.Plans.FillM13.phi_two_mul
#print axioms RH.Plans.FillM13.H_eq_two_mul_cnv
#print axioms RH.Plans.FillM13.nonneg_of_realRooted
#print axioms RH.Plans.FillM13.lambdaT_eq
#print axioms RH.Plans.FillM13.deBruijnStrip_of_contraction
#print axioms RH.Plans.FillM13.realRooted_mono
#print axioms RH.Plans.FillM13.stripAt_zero_of_zero_free
#print axioms RH.Plans.FillM13.realRooted_of_zero_free
#print axioms RH.Plans.FillM13.lambdaT_le_eighth
#print axioms RH.Plans.FillM13.stripAt_of_zero_free
#print axioms RH.Plans.FillM13.stripRadius_add
#print axioms RH.Plans.FillM13.realRooted_zero_iff_rh
#print axioms RH.Plans.FillM13.rh_of_lambdaT_le_zero
#print axioms RH.Plans.FillM13.lambdaT_eq_zero_of_rh
#print axioms RH.Plans.FillM13.chain_ends_at_rh
