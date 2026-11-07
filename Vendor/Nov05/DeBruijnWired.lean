-- VENDORED from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together): the module laid out at Gate A as Plans.Nov05.DeBruijnWired, minus the
-- declarations frozen in ['Def_RH_Jensen_DeBruijnWired'], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'RH.Plans.DoorDeBruijn': 'RH.DoorDeBruijn'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit38. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_Zeros
import Definitions.Def_RH_Thesis_Polya
import Theorems.Thm_RH_Thesis_Polya_H_zero
import Theorems.Thm_RH_Thesis_Polya_xiLine_eq_xi
import Theorems.Thm_RH_Thesis_Polya_rh_of_realRooted_near_zero
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_P2M_DeBruijnNewman_debruijn_newman_constant_nonneg
import Vendor.Nov01.Polya
import Vendor.Nov01.Hadamard
import Vendor.Nov01.Xi
import Vendor.Nov01.RealZeros
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero
import Definitions.Def_RH_Thesis_Hadamard
import Theorems.Thm_RH_Thesis_Xi_xi_eq_exp_mul_xiProduct
import Theorems.Thm_RH_Thesis_Xi_xiFactor_multipliableLocallyUniformlyOn
import Theorems.Thm_RH_Thesis_Xi_xi_conj
import Theorems.Thm_RH_Thesis_Xi_xi_zero_conj
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub
import Definitions.Def_RH_Jensen_DeBruijnWired
import Theorems.Thm_RH_EsTower_sqrt_sq
import Theorems.Thm_RH_FillM8_Map23_hs

-- Intake (not built), 2026-11-05: scratch file work_hammer/DeBruijnWired.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Hammer.DeBruijnWired; `#print axioms` lines dropped.

namespace RH.Hammer.DeBruijnWired

/-!
# Fill M13 (2026-11-03): de Bruijn's strip theorem for the thesis heat flow, and the glue from a zero-free half-plane

Intake (not built). See `NOTES_M13.md` next to this file.

**Normalisation.**  The sealed flow is `H t z = ∫_{u>0} e^{t u²} Φ(u) cos(z u) du` with `Φ(u) = Φ_CNV(u/2)`, so
`H 0 = Ξ/4`, `Ξ(z) = ξ(½ + i z)`, and the zero `ρ = ½ + i z` has `|Im z| = |Re ρ − ½|`.  It satisfies `∂_t H = −∂_z² H`
(differentiate under the integral: `∂_t` brings down `u²`, `∂_z²` brings down `−u²`).  The one-zero-pair model
`e^{−s∂²}((z−x)² + y²) = (z−x)² + y² − 2s` shows the strip `|Im z| ≤ δ` contracts by `δ² ↦ δ² − 2s`, so the time to become
real-rooted is `δ²/2`.  The classical Rodgers–Tao / P2M `H` is `H_CNV(t, w)` with `Φ_CNV`; the substitution `u = 2v` gives
`H t z = 2 · H_CNV(4t, 2z)` (`H_eq_two_mul_cnv_vendored`, proved here), so `Λ_thesis = Λ_CNV / 4`, and the constant `δ²/2` here is the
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
theorem phi_two_mul_vendored (v : ℝ) : RH.Thesis.Polya.Phi (2 * v) = DeBruijnNewman.Phi v := by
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
theorem H_eq_two_mul_cnv_vendored (t : ℝ) (z : ℂ) :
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
    rw [phi_two_mul_vendored]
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
theorem realRooted_iff_hasOnlyRealZeros_vendored (t : ℝ) :
    RealRooted t ↔ DeBruijnNewman.HasOnlyRealZeros (4 * t) := by
  constructor
  · intro h w hw
    have hz : RH.Thesis.Polya.H t (w / 2) = 0 := by
      rw [H_eq_two_mul_cnv_vendored]
      have : 2 * (w / 2) = w := by ring
      rw [this, hw, mul_zero]
    have := h _ hz
    simpa using this
  · intro h z hz
    rw [H_eq_two_mul_cnv_vendored] at hz
    have hz' : DeBruijnNewman.H (4 * t) (2 * z) = 0 := by
      rcases mul_eq_zero.1 hz with h2 | h2
      · norm_num at h2
      · exact h2
    have := h _ hz'
    simpa using this

/-- **`Λ ≥ 0` in the thesis normalisation** (from the P2M theorem `Λ ≥ 0` and the dilation `t ↦ 4t`):
if `H t` is real-rooted then `0 ≤ t`. -/
theorem nonneg_of_realRooted_vendored {t : ℝ} (h : RealRooted t) : 0 ≤ t := by
  have := (RH.P2M.DeBruijnNewman.debruijn_newman_constant_nonneg).2 (4 * t)
    ((realRooted_iff_hasOnlyRealZeros_vendored t).1 h)
  linarith




/-- `Λ_thesis = Λ_CNV / 4`. -/
theorem lambdaT_eq_vendored : LambdaT = DeBruijnNewman.Lambda / 4 := by
  unfold LambdaT DeBruijnNewman.Lambda
  have hset : {t : ℝ | RealRooted t} = (1 / 4 : ℝ) • {t : ℝ | DeBruijnNewman.HasOnlyRealZeros t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · intro h
      exact ⟨4 * t, (realRooted_iff_hasOnlyRealZeros_vendored t).1 h, by ring⟩
    · rintro ⟨s, hs, rfl⟩
      rw [realRooted_iff_hasOnlyRealZeros_vendored]
      have : 4 * (1 / 4 * s) = s := by ring
      rwa [this]
  rw [hset, Real.sInf_smul_of_nonneg (by norm_num)]
  simp only [smul_eq_mul]
  ring

theorem lambdaT_nonneg_vendored : 0 ≤ LambdaT :=
  Real.sInf_nonneg (fun _ h => nonneg_of_realRooted_vendored h)

theorem bddBelow_realRooted_vendored : BddBelow {t : ℝ | RealRooted t} :=
  ⟨0, fun _ h => nonneg_of_realRooted_vendored h⟩

/-! ## Part 1. The zero strip, and de Bruijn's theorem as a named Prop -/




theorem realRooted_iff_stripAt_zero_vendored (t : ℝ) : RealRooted t ↔ StripAt t 0 := by
  constructor
  · intro h z hz; simp [h z hz]
  · intro h z hz
    exact abs_nonpos_iff.mp (h z hz)

theorem StripAt.mono_vendored {t δ δ' : ℝ} (h : StripAt t δ) (hδ : δ ≤ δ') : StripAt t δ' :=
  fun z hz => (h z hz).trans hδ







/-- The strong form implies the real-rooted form. -/
theorem deBruijnStrip_of_contraction_vendored (hC : DeBruijnContraction) : DeBruijnStrip := by
  intro t₀ δ hδ hS t ht
  have h0 : t₀ ≤ t := by nlinarith [sq_nonneg δ]
  have := hC t₀ δ hδ hS t h0
  have hneg : δ ^ 2 - 2 * (t - t₀) ≤ 0 := by linarith
  rw [Real.sqrt_eq_zero_of_nonpos hneg] at this
  exact (realRooted_iff_stripAt_zero_vendored t).2 this

/-- **Newman monotonicity** (`RealRooted t₀ ⇒ RealRooted t` for `t ≥ t₀`) is the `δ = 0` case of `DeBruijnStrip`. -/
theorem realRooted_mono_vendored (hDB : DeBruijnStrip) {t₀ t : ℝ} (h : RealRooted t₀) (ht : t₀ ≤ t) : RealRooted t :=
  hDB t₀ 0 le_rfl ((realRooted_iff_stripAt_zero_vendored t₀).1 h) t (by simpa using ht)

/-- `DeBruijnStrip` consequence at `t₀ = 0`: the form `DeBruijnTransfer δ` of `Connect.lean` / `STITCHES.md` M13. -/
theorem deBruijnTransfer_of_strip_vendored (hDB : DeBruijnStrip) {δ : ℝ} (hδ : 0 ≤ δ) :
    StripAt 0 δ → ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t :=
  fun hS t ht => hDB 0 δ hδ hS t (by simpa using ht)

/-- The set of real-rooted times is upward closed (given `DeBruijnStrip`), so it is the ray `[Λ, ∞)` or empty. -/
theorem realRooted_ray_vendored (hDB : DeBruijnStrip) {t : ℝ} (hne : ∃ s, RealRooted s) (h : LambdaT < t) :
    RealRooted t := by
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ {t : ℝ | RealRooted t}, s < t := by
    have := (csInf_lt_iff bddBelow_realRooted_vendored hne).1 h
    exact this
  exact realRooted_mono_vendored hDB hs hst.le

/-! ## Part 2. The glue: a zero-free half-plane, the zero strip, real-rootedness -/

/-- `H 0 z = 0 ↔ ½ + i z` is a nontrivial zero of ζ. -/
theorem H_zero_eq_zero_iff_vendored (z : ℂ) :
    H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1 / 2 + I * z) := by
  rw [RH.Thesis.Polya.H_zero z, mul_eq_zero, RH.Thesis.Polya.xiLine_eq_xi, RH.Thesis.Xi.xi_zero_iff]
  simp

/-- A zero-free `Re s > θ` puts every nontrivial zero within `θ − ½` of the critical line (functional equation). -/
theorem near_line_of_zero_free_vendored {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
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
theorem stripAt_zero_of_zero_free_vendored {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    StripAt 0 (θ - 1 / 2) := by
  intro z hz
  have h := near_line_of_zero_free_vendored hzf ((H_zero_eq_zero_iff_vendored z).1 hz)
  have hre : (1 / 2 + I * z : ℂ).re = 1 / 2 - z.im := by simp; ring
  rw [hre] at h
  have : (1 / 2 - z.im - 1 / 2) = -z.im := by ring
  rwa [this, abs_neg] at h




/-- **The glue.**  With de Bruijn's theorem: a zero-free half-plane `Re s > θ` (`θ ≥ ½`) makes `H t` real-rooted for every
`t ≥ (θ − ½)²/2`. -/
theorem realRooted_of_zero_free_vendored (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, lambdaBound θ ≤ t → RealRooted t := fun t ht =>
  deBruijnTransfer_of_strip_vendored hDB (by linarith) (stripAt_zero_of_zero_free_vendored hzf) t ht

/-- **`Λ ∈ [0, (θ − ½)²/2]`** (thesis normalisation) from a zero-free half-plane `Re s > θ`: `0` is the P2M theorem, the
upper bound is the glue. -/
theorem lambdaT_le_of_zero_free_vendored (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    0 ≤ LambdaT ∧ LambdaT ≤ lambdaBound θ :=
  ⟨lambdaT_nonneg_vendored, csInf_le bddBelow_realRooted_vendored (realRooted_of_zero_free_vendored hDB hθ hzf _ le_rfl)⟩

/-- The same in the classical (P2M, Rodgers–Tao) normalisation: `Λ ≤ 2 (θ − ½)²`, i.e. `4·(θ − ½)²/2`.  With `θ = 1`
this is de Bruijn's `Λ ≤ 1/2`. -/
theorem lambda_cnv_le_of_zero_free_vendored (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    DeBruijnNewman.Lambda ≤ 2 * (θ - 1 / 2) ^ 2 := by
  have h := (lambdaT_le_of_zero_free_vendored hDB hθ hzf).2
  rw [lambdaT_eq_vendored] at h
  unfold lambdaBound at h
  linarith

/-- Unconditional zero-free region: `ζ ≠ 0` for `Re s > 1` (Mathlib). Hence, given only `DeBruijnStrip`: `Λ_thesis ≤ 1/8`
(`Λ_CNV ≤ 1/2`, de Bruijn's original bound). -/
theorem lambdaT_le_eighth_vendored (hDB : DeBruijnStrip) : LambdaT ≤ 1 / 8 := by
  have := (lambdaT_le_of_zero_free_vendored hDB (θ := 1) (by norm_num)
    (fun s hs => riemannZeta_ne_zero_of_one_lt_re hs)).2
  unfold lambdaBound at this
  norm_num at this
  linarith

/-- OpenAI's `7/8` through the glue: `Λ_thesis ≤ 9/128`, given the `7/8` zero-free hypothesis and `DeBruijnStrip`. -/
theorem lambdaT_le_of_sevenEighths_vendored (hDB : DeBruijnStrip) (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    LambdaT ≤ 9 / 128 := by
  have := (lambdaT_le_of_zero_free_vendored hDB (θ := 7 / 8) (by norm_num) hzf).2
  unfold lambdaBound at this
  norm_num at this
  linarith

/-! ### The bootstrap along the flow -/




/-- **Bootstrap (strip contraction from a zero-free half-plane).**  With `DeBruijnContraction`: `Re s > θ` zero-free
gives, for every `t ≥ 0`, `StripAt t √((θ − ½)² − 2t)`; the radius reaches `0` at `t = lambdaBound θ`. -/
theorem stripAt_of_zero_free_vendored (hC : DeBruijnContraction) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    StripAt t (stripRadius (θ - 1 / 2) t) := by
  have := hC 0 (θ - 1 / 2) (by linarith) (stripAt_zero_of_zero_free_vendored hzf) t ht
  simpa [stripRadius] using this

/-- At `t = 0` the bootstrap radius is the initial `δ`: no gain at the origin. -/
theorem stripRadius_zero_vendored {δ : ℝ} (hδ : 0 ≤ δ) : stripRadius δ 0 = δ := by
  unfold stripRadius
  simp [Real.sqrt_sq hδ]

/-- The radius is strictly positive exactly before the de Bruijn time. -/
theorem stripRadius_pos_iff_vendored {δ t : ℝ} : 0 < stripRadius δ t ↔ t < δ ^ 2 / 2 := by
  unfold stripRadius
  rw [Real.sqrt_pos]
  constructor <;> intro h <;> linarith

theorem stripRadius_eq_zero_vendored {δ t : ℝ} (h : δ ^ 2 / 2 ≤ t) : stripRadius δ t = 0 := by
  unfold stripRadius
  exact Real.sqrt_eq_zero_of_nonpos (by linarith)

/-- **The bootstrap is self-consistent and gives nothing new:** contracting for `s` and then `s'` is contracting for `s + s'`
(for `s ≤ δ²/2`).  So iterating the step cannot improve the time `δ²/2`, nor the strip at `t = 0`. -/
theorem stripRadius_add_vendored {δ s s' : ℝ} (hs : s ≤ δ ^ 2 / 2) :
    stripRadius (stripRadius δ s) s' = stripRadius δ (s + s') := by
  unfold stripRadius
  have : 0 ≤ δ ^ 2 - 2 * s := by linarith
  rw [Real.sq_sqrt this]
  congr 1
  ring

/-- Bootstrap to real-rootedness: from the contraction, `Re s > θ` zero-free gives `RealRooted t` for `t ≥ lambdaBound θ`
(the same threshold as the glue; `DeBruijnContraction` is the strong form). -/
theorem realRooted_of_zero_free_of_contraction_vendored (hC : DeBruijnContraction) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, lambdaBound θ ≤ t → RealRooted t := fun t ht =>
  realRooted_of_zero_free_vendored (deBruijnStrip_of_contraction_vendored hC) hθ hzf t ht

/-! ## Part 3. Where it ends -/

/-- **`H 0` is real-rooted iff RH.**  (`⇐`: a zero of `H 0` is a nontrivial zero `½ + i z`; RH puts it on `Re = ½`, i.e.
`Im z = 0`.  `⇒`: the sealed `rh_of_realRooted_near_zero` with `t = 0`.) -/
theorem realRooted_zero_iff_rh_vendored : RealRooted 0 ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h
    exact RH.Thesis.Polya.rh_of_realRooted_near_zero (fun ε hε => ⟨0, le_rfl, hε, h⟩)
  · intro hRH z hz
    have hn := (H_zero_eq_zero_iff_vendored z).1 hz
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
theorem rh_of_lambdaT_le_zero_vendored (hne : ∃ s, RealRooted s) (h : LambdaT ≤ 0) : _root_.RiemannHypothesis := by
  apply RH.Thesis.Polya.rh_of_realRooted_near_zero
  intro ε hε
  have hlt : LambdaT < ε := lt_of_le_of_lt h hε
  obtain ⟨s, hs, hsε⟩ := (csInf_lt_iff bddBelow_realRooted_vendored hne).1 hlt
  exact ⟨s, nonneg_of_realRooted_vendored hs, hsε, hs⟩

/-- RH forces `Λ = 0`: with `Λ ≥ 0` (P2M) and `H 0` real-rooted (RH). -/
theorem lambdaT_eq_zero_of_rh_vendored (hRH : _root_.RiemannHypothesis) : LambdaT = 0 :=
  le_antisymm (csInf_le bddBelow_realRooted_vendored ((realRooted_zero_iff_rh_vendored).2 hRH)) lambdaT_nonneg_vendored

/-- **The chain's exact output, and its limit.**  Given `DeBruijnStrip`: for every `θ ≥ ½` with a zero-free `Re s > θ`,
`0 ≤ Λ ≤ (θ − ½)²/2`; and `Λ ≤ 0` is RH.  The only `θ` for which the upper bound is `0` is `θ = ½`, i.e. RH itself. -/
theorem chain_ends_at_rh_vendored (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    (0 ≤ LambdaT ∧ LambdaT ≤ lambdaBound θ) ∧ (lambdaBound θ = 0 ↔ θ = 1 / 2) ∧
      (LambdaT ≤ 0 → _root_.RiemannHypothesis) := by
  refine ⟨lambdaT_le_of_zero_free_vendored hDB hθ hzf, ?_, ?_⟩
  · unfold lambdaBound
    constructor
    · intro h
      have : (θ - 1 / 2) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    · intro h; rw [h]; norm_num
  · intro h
    exact rh_of_lambdaT_le_zero_vendored ⟨_, realRooted_of_zero_free_vendored hDB hθ hzf _ le_rfl⟩ h

end RH.Plans.FillM13

open Polynomial Complex

/-!
# FillDeBruijn (2026-11-03): de Bruijn's strip theorem for the thesis heat flow, proved at `t₀ = 0`

Intake (not built).  Companion to `FillM13.lean` (same folder): `StripAt`, `DeBruijnStrip`, `DeBruijnContraction` are
`FillM13`'s statements, verbatim, in `FillM13`'s normalisation (`∂_t H = −∂_z² H`, strip `δ ↦ √(δ² − 2s)`, real-rooted at
`δ²/2`).  Imports only built modules (sealed `Theorems/`, `Definitions/`, and the vendored `Vendor/Nov01/{Polya,Hadamard,Xi,
RealZeros}`); no `so-rry`, no ax-iom beyond `[propext, Classical.choice, Quot.sound]`.

**The idea (the thesis's `RHClose/DeBruijnStrip`, "no derivatives, no Hadamard" for the step, redone and extended).**
`cos(aD) F (z) = (F (z + ia) + F (z − ia)) / 2` multiplies the cosine-transform weight by `cosh (a u)`.  On a real polynomial
whose roots are conjugation-closed and lie in `|Im| ≤ b`, one step moves the strip to `Im² ≤ max (b² − a², 0)`
(`cosStep_eval_ne_zero_vendored`): for `Im z = Y > 0`, `Y² + a² > b²`, every conjugate pair of roots has
`|z + ia − r|·|z + ia − r̄| > |z − ia − r|·|z − ia − r̄|` (the pointwise identity `pair_identity_vendored`:
difference `= 8 a Y (ξ² + Y² + a² − y²)`), hence `|Q (z + ia)| > |Q (z − ia)|` and the sum cannot vanish.  `N` steps
with `a² = 2s/N` shrink `b²` by exactly `2s`, and `cosh (√(2s/N) u)^N → e^{s u²}` (`cosh x ≤ e^{x²/2}`) is the heat flow
`H t ↦ H (t + s)`.  No zero ODE, no implicit function theorem.

* Part 1 (`poly_strip_vendored`): the polynomial case, complete, elementary.
* Part 2: the Fourier side: `cosOp a (ft ψ) = ft (ψ · cosh (a ·))`, and `(cosOp a_k)^[k+1] (H t) → H (t + s)` locally
  uniformly (`tendstoLocallyUniformly_cosOp_H_vendored`, dominated convergence with the exact bound `cosh^{k+1} ≤ e^{s u²}`).
* Part 3: `Ξ` as a locally uniform limit of `κ_n R_n`, `R_n` real polynomials whose roots are zeros of `Ξ`
  (ported from the thesis `RHClose/XiStripApprox.lean`: the repo's Hadamard factorisation of `ξ`, the reality of `B`,
  `β_n ∈ iℝ`, `β_n → 0` by evenness, divisor symmetry under `u ↦ ū`, `u ↦ 1 − u`).
* Parts 4, 7: Hurwitz (sealed `RH.Hurwitz.hurwitz_ne_zero`) twice: once for fixed `N` (limit of the polynomial iterates),
  once for the Trotter limit `N → ∞`; the nonvanishing at one point is `H (I y) = ∫ e^{t u²} Φ cosh (y u) > 0`
  (`Φ ≥ 0`, and `Φ ≢ 0` from `H 0 (I y) = ξ (½ − y) / 4 > 0`, `ξ` real, zero-free on `ℝ`, `ξ (1) = ½`).
* Parts 5, 6, 8: `contraction_gen_vendored`, `StripApprox`, `HadamardStripApprox`; `t₀ = 0` unconditional; the glue.

**What is proved, unconditionally:** `deBruijnContraction_at_zero_vendored`, `deBruijnStrip_at_zero_vendored` (the `t₀ = 0` instances of
`FillM13.DeBruijnContraction`, `.DeBruijnStrip`), `realRooted_of_zero_free_vendored` (zero-free `Re s > θ` ⇒ `RealRooted t` for
`t ≥ (θ − ½)²/2`), `realRooted_of_eighth_vendored` (**`H t` is real-rooted for `t ≥ 1/8`**, i.e. `Λ_thesis ≤ 1/8`, `Λ_CNV ≤ 1/2`),
`stripAt_of_zero_free_vendored`.  `FillM13`'s `deBruijnTransfer_of_strip_vendored`, `realRooted_of_zero_free_vendored`, `lambdaT_le_of_zero_free_vendored`,
`lambda_cnv_le_of_zero_free_vendored`, `lambdaT_le_eighth_vendored`, `lambdaT_le_of_sevenEighths_vendored`, `stripAt_of_zero_free_vendored`, `chain_ends_at_rh_vendored`
use `DeBruijnStrip` / `DeBruijnContraction` only at `t₀ = 0`: substitute `deBruijnStrip_at_zero_vendored`, `deBruijnContraction_at_zero_vendored`
and they hold with no hypothesis.

**What is NOT proved:** `FillM13.DeBruijnStrip` / `DeBruijnContraction` at a general `t₀` (used only by
`realRooted_mono_vendored`, `realRooted_ray_vendored`, Newman monotonicity).  They follow from the single lemma
`HadamardStripApprox` (`deBruijnStrip_of_hadamard_vendored`, `deBruijnContraction_of_hadamard_vendored`, both proved): for every `t₀`, `δ`,
`StripAt t₀ δ → StripApprox (H t₀) δ`, i.e. the Hadamard approximation of `H t₀` by real polynomials with roots in the strip.
Proved at `t₀ = 0` (`stripApprox_zero_vendored`); for `t₀ ≠ 0` the repo has no Hadamard factorisation of `H t₀` (the Hadamard layer is
`ξ`'s).  Trivially true for `t₀ ≥ 1/8` (`deBruijnStrip_of_ge_eighth_vendored`).
-/

namespace RH.Plans.FillDeBruijn

/-- The pointwise identity behind the cosine step. -/
theorem pair_identity_vendored (ξ Y a y : ℝ) :
    (ξ ^ 2 + (Y + a - y) ^ 2) * (ξ ^ 2 + (Y + a + y) ^ 2)
      - (ξ ^ 2 + (Y - a - y) ^ 2) * (ξ ^ 2 + (Y - a + y) ^ 2)
      = 8 * a * Y * (ξ ^ 2 + Y ^ 2 + a ^ 2 - y ^ 2) := by
  ring

theorem multiset_prod_lt_vendored {ι : Type*} (S : Multiset ι) (hS : S ≠ 0) (u v : ι → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) (huv : ∀ i ∈ S, u i < v i) :
    (S.map u).prod < (S.map v).prod := by
  obtain ⟨i₀, hi₀⟩ := Multiset.exists_mem_of_ne_zero hS
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hi₀
  simp only [Multiset.map_cons, Multiset.prod_cons]
  have hT : (T.map u).prod ≤ (T.map v).prod := by
    apply Multiset.prod_map_le_prod_map₀
    · intro i hi; exact hu i (Multiset.mem_cons_of_mem hi)
    · intro i hi; exact (huv i (Multiset.mem_cons_of_mem hi)).le
  have hTpos : 0 < (T.map v).prod := by
    apply Multiset.prod_pos
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
    exact lt_of_le_of_lt (hu i (Multiset.mem_cons_of_mem hi)) (huv i (Multiset.mem_cons_of_mem hi))
  have h0 := hu i₀ (Multiset.mem_cons_self _ _)
  have h1 := huv i₀ (Multiset.mem_cons_self _ _)
  calc u i₀ * (T.map u).prod ≤ u i₀ * (T.map v).prod := mul_le_mul_of_nonneg_left hT h0
    _ < v i₀ * (T.map v).prod := mul_lt_mul_of_pos_right h1 hTpos

/-- Squared norm of a shifted difference, in coordinates. -/
theorem sq_norm_shift_vendored (z r : ℂ) (a : ℝ) (sgn : ℝ) :
    ‖z + (sgn * a : ℝ) * I - r‖ ^ 2 = (z.re - r.re) ^ 2 + (z.im + sgn * a - r.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

theorem pair_lt_vendored (z r : ℂ) (a : ℝ) (ha : 0 < a) (hY : 0 < z.im)
    (hr : r.im ^ 2 < z.im ^ 2 + a ^ 2) :
    ‖z - a * I - r‖ * ‖z - a * I - starRingEnd ℂ r‖
      < ‖z + a * I - r‖ * ‖z + a * I - starRingEnd ℂ r‖ := by
  have e1 : (z + a * I) = z + ((1 : ℝ) * a : ℝ) * I := by simp
  have e2 : (z - a * I) = z + ((-1 : ℝ) * a : ℝ) * I := by simp; ring
  have h1 := sq_norm_shift_vendored z r a 1
  have h2 := sq_norm_shift_vendored z r a (-1)
  have h3 := sq_norm_shift_vendored z (starRingEnd ℂ r) a 1
  have h4 := sq_norm_shift_vendored z (starRingEnd ℂ r) a (-1)
  rw [← e1] at h1 h3
  rw [← e2] at h2 h4
  simp only [Complex.conj_re, Complex.conj_im] at h3 h4
  have key := pair_identity_vendored (z.re - r.re) z.im a r.im
  have hpos : 0 < 8 * a * z.im * ((z.re - r.re) ^ 2 + z.im ^ 2 + a ^ 2 - r.im ^ 2) := by
    have : 0 < (z.re - r.re) ^ 2 + z.im ^ 2 + a ^ 2 - r.im ^ 2 := by nlinarith [sq_nonneg (z.re - r.re)]
    positivity
  have hsq : (‖z - a * I - r‖ * ‖z - a * I - starRingEnd ℂ r‖) ^ 2
      < (‖z + a * I - r‖ * ‖z + a * I - starRingEnd ℂ r‖) ^ 2 := by
    rw [mul_pow, mul_pow, h1, h2, h3, h4]
    have : (z.im + -1 * a - -r.im) = z.im - a + r.im := by ring
    nlinarith [key, hpos]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- **The product inequality.**  For a conjugation-closed nonempty multiset `S` of roots with `Im r ^ 2 < Y ^ 2 + a ^ 2`:
`∏ ‖z - ia - r‖ < ∏ ‖z + ia - r‖` for `Im z = Y > 0`. -/
theorem norm_prod_lt_vendored (S : Multiset ℂ) (hS : S.map (starRingEnd ℂ) = S) (hne : S ≠ 0)
    (a : ℝ) (ha : 0 < a) (z : ℂ) (hY : 0 < z.im)
    (hr : ∀ r ∈ S, r.im ^ 2 < z.im ^ 2 + a ^ 2) :
    (S.map (fun r => ‖z - a * I - r‖)).prod < (S.map (fun r => ‖z + a * I - r‖)).prod := by
  set f : ℂ → ℝ := fun r => ‖z + a * I - r‖ with hf
  set g : ℂ → ℝ := fun r => ‖z - a * I - r‖ with hg
  have hsymf : (S.map f).prod = (S.map (fun r => f (starRingEnd ℂ r))).prod := by
    conv_lhs => rw [← hS]
    rw [Multiset.map_map]; rfl
  have hsymg : (S.map g).prod = (S.map (fun r => g (starRingEnd ℂ r))).prod := by
    conv_lhs => rw [← hS]
    rw [Multiset.map_map]; rfl
  have hf2 : (S.map f).prod ^ 2 = (S.map (fun r => f r * f (starRingEnd ℂ r))).prod := by
    rw [Multiset.prod_map_mul, ← hsymf, pow_two]
  have hg2 : (S.map g).prod ^ 2 = (S.map (fun r => g r * g (starRingEnd ℂ r))).prod := by
    rw [Multiset.prod_map_mul, ← hsymg, pow_two]
  have hlt : (S.map (fun r => g r * g (starRingEnd ℂ r))).prod
      < (S.map (fun r => f r * f (starRingEnd ℂ r))).prod := by
    apply multiset_prod_lt_vendored S hne
    · intro i _; positivity
    · intro i hi; exact pair_lt_vendored z i a ha hY (hr i hi)
  have hsq : (S.map g).prod ^ 2 < (S.map f).prod ^ 2 := by rw [hf2, hg2]; exact hlt
  have : 0 ≤ (S.map f).prod := Multiset.prod_nonneg (by
    intro x hx; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg _)
  exact lt_of_pow_lt_pow_left₀ 2 this hsq

/-! ## The cosine step on a polynomial -/







theorem eval_cosStep_vendored (a : ℝ) (Q : ℂ[X]) (z : ℂ) :
    (cosStep a Q).eval z = (Q.eval (z + a * I) + Q.eval (z - a * I)) / 2 := by
  simp [cosStep, eval_comp]
  ring

theorem eval_eq_prod_vendored (Q : ℂ[X]) (z : ℂ) :
    Q.eval z = Q.leadingCoeff * (Q.roots.map (fun r => z - r)).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Q)
    ((IsAlgClosed.splits Q).natDegree_eq_card_roots.symm)
  conv_lhs => rw [← h]
  simp [eval_multiset_prod, Multiset.map_map]

theorem norm_eval_eq_prod_vendored (Q : ℂ[X]) (z : ℂ) :
    ‖Q.eval z‖ = ‖Q.leadingCoeff‖ * (Q.roots.map (fun r => ‖z - r‖)).prod := by
  rw [eval_eq_prod_vendored, norm_mul]
  congr 1
  have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (Q.roots.map (fun r => z - r))
  simpa [Multiset.map_map, Function.comp_def] using this

theorem roots_conj_of_isReal_vendored {Q : ℂ[X]} (hQ : IsReal Q) :
    Q.roots.map (starRingEnd ℂ) = Q.roots := by
  have h := (IsAlgClosed.splits Q).roots_map (starRingEnd ℂ)
  rw [hQ] at h
  exact h.symm

theorem map_conj_shift_add_vendored (a : ℝ) :
    ((X + C ((a : ℂ) * I) : ℂ[X]).map (starRingEnd ℂ)) = X - C ((a : ℂ) * I) := by
  simp [sub_eq_add_neg]

theorem map_conj_shift_sub_vendored (a : ℝ) :
    ((X - C ((a : ℂ) * I) : ℂ[X]).map (starRingEnd ℂ)) = X + C ((a : ℂ) * I) := by
  simp [sub_eq_add_neg]

theorem isReal_cosStep_vendored {Q : ℂ[X]} (hQ : IsReal Q) (a : ℝ) : IsReal (cosStep a Q) := by
  unfold IsReal at *
  unfold cosStep
  rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_comp, Polynomial.map_comp, hQ,
    map_conj_shift_add_vendored, map_conj_shift_sub_vendored, Polynomial.map_C]
  simp only [map_div₀, map_one, map_ofNat]
  ring

theorem eval_conj_of_isReal_vendored {Q : ℂ[X]} (hQ : IsReal Q) (z : ℂ) :
    Q.eval (starRingEnd ℂ z) = starRingEnd ℂ (Q.eval z) := by
  calc Q.eval (starRingEnd ℂ z) = (Q.map (starRingEnd ℂ)).eval (starRingEnd ℂ z) := by rw [hQ]
    _ = Q.eval₂ (starRingEnd ℂ) (starRingEnd ℂ z) := Polynomial.eval_map _ _
    _ = starRingEnd ℂ (Q.eval z) := Polynomial.eval₂_at_apply _ _

/-- **The cosine step contracts the strip (upper half).**  If a real polynomial of degree `≥ 1` has all roots in `|Im| ≤ b`,
then `cos(aD) Q` has no zero `z` with `Im z > 0` and `Im z ^ 2 > b ^ 2 - a ^ 2`. -/
theorem cosStep_eval_ne_zero_vendored {Q : ℂ[X]} (hQ : IsReal Q) (hdeg : 1 ≤ Q.natDegree) {a : ℝ} (ha : 0 < a)
    {b : ℝ} (hb : ∀ z, Q.eval z = 0 → |z.im| ≤ b) {z : ℂ} (hY : 0 < z.im)
    (hz : b ^ 2 - a ^ 2 < z.im ^ 2) : (cosStep a Q).eval z ≠ 0 := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hdeg
  have hS : Q.roots ≠ 0 := by
    intro h
    have := (IsAlgClosed.splits Q).natDegree_eq_card_roots
    rw [h] at this
    simp at this
    omega
  have hr : ∀ r ∈ Q.roots, r.im ^ 2 < z.im ^ 2 + a ^ 2 := by
    intro r hr
    have h1 := hb r ((mem_roots hQ0).1 hr)
    have h2 : r.im ^ 2 ≤ b ^ 2 := by
      have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      simpa using this
    nlinarith
  have hlt := norm_prod_lt_vendored Q.roots (roots_conj_of_isReal_vendored hQ) hS a ha z hY hr
  have hlc : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hQ0)
  have hnorm : ‖Q.eval (z - a * I)‖ < ‖Q.eval (z + a * I)‖ := by
    rw [norm_eval_eq_prod_vendored, norm_eval_eq_prod_vendored]
    exact mul_lt_mul_of_pos_left hlt hlc
  rw [eval_cosStep_vendored]
  intro h
  have h' : Q.eval (z + a * I) = - Q.eval (z - a * I) := by linear_combination 2 * h
  rw [h', norm_neg] at hnorm
  exact lt_irrefl _ hnorm

theorem natDegree_comp_shift_vendored (Q : ℂ[X]) (c : ℂ) :
    (Q.comp (X + C c)).natDegree = Q.natDegree := by
  rw [natDegree_comp]; simp

theorem natDegree_comp_shift'_vendored (Q : ℂ[X]) (c : ℂ) :
    (Q.comp (X - C c)).natDegree = Q.natDegree := by
  rw [natDegree_comp]; simp

theorem leadingCoeff_comp_shift_vendored (Q : ℂ[X]) (c : ℂ) :
    (Q.comp (X + C c)).leadingCoeff = Q.leadingCoeff := by
  rw [leadingCoeff_comp (by simp)]; simp

theorem leadingCoeff_comp_shift'_vendored (Q : ℂ[X]) (c : ℂ) :
    (Q.comp (X - C c)).leadingCoeff = Q.leadingCoeff := by
  rw [leadingCoeff_comp (by simp)]; simp

theorem natDegree_cosStep_vendored (a : ℝ) {Q : ℂ[X]} (hQ : Q ≠ 0) : (cosStep a Q).natDegree = Q.natDegree := by
  set n := Q.natDegree with hn
  have hle : (Q.comp (X + C ((a : ℂ) * I)) + Q.comp (X - C ((a : ℂ) * I))).natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le (natDegree_comp_shift_vendored _ _).le (natDegree_comp_shift'_vendored _ _).le)
  have hcoef : (Q.comp (X + C ((a : ℂ) * I)) + Q.comp (X - C ((a : ℂ) * I))).coeff n
      = 2 * Q.leadingCoeff := by
    rw [coeff_add]
    have h1 : (Q.comp (X + C ((a : ℂ) * I))).coeff n = Q.leadingCoeff := by
      have := leadingCoeff_comp_shift_vendored Q ((a : ℂ) * I)
      rw [leadingCoeff, natDegree_comp_shift_vendored] at this; exact this
    have h2 : (Q.comp (X - C ((a : ℂ) * I))).coeff n = Q.leadingCoeff := by
      have := leadingCoeff_comp_shift'_vendored Q ((a : ℂ) * I)
      rw [leadingCoeff, natDegree_comp_shift'_vendored] at this; exact this
    rw [h1, h2]; ring
  have hne : (Q.comp (X + C ((a : ℂ) * I)) + Q.comp (X - C ((a : ℂ) * I))).coeff n ≠ 0 := by
    rw [hcoef]; exact mul_ne_zero two_ne_zero (leadingCoeff_ne_zero.2 hQ)
  have h3 : (Q.comp (X + C ((a : ℂ) * I)) + Q.comp (X - C ((a : ℂ) * I))).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle hne
  unfold cosStep
  rw [natDegree_C_mul (by norm_num), h3]

theorem cosStep_C_vendored (a : ℝ) (c : ℂ) : cosStep a (C c) = C c := by
  unfold cosStep
  simp only [Polynomial.C_comp]
  rw [← C_add, ← C_mul]
  congr 1
  ring




theorem good_cosStep_vendored {Q : ℂ[X]} {b : ℝ} (hQ : Good Q b) {a : ℝ} (ha : 0 < a) :
    Good (cosStep a Q) (Real.sqrt (max (b ^ 2 - a ^ 2) 0)) := by
  by_cases hdeg : 1 ≤ Q.natDegree
  · refine ⟨isReal_cosStep_vendored hQ.real a, ?_, ?_⟩
    · intro h0
      have := natDegree_cosStep_vendored a hQ.ne
      rw [h0] at this
      simp at this
      omega
    · intro z hz
      by_contra hcon
      push Not at hcon
      have hsq : max (b ^ 2 - a ^ 2) 0 < |z.im| ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (max (b ^ 2 - a ^ 2) 0) := Real.sqrt_nonneg _
        have := (Real.sqrt_lt' (lt_of_le_of_lt h0 hcon)).1 hcon
        exact this
      have hz2 : b ^ 2 - a ^ 2 < z.im ^ 2 := by
        have : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
        exact lt_of_le_of_lt (le_max_left _ _) (this ▸ hsq)
      rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
      · have hc : (starRingEnd ℂ z).im = - z.im := Complex.conj_im z
        have := cosStep_eval_ne_zero_vendored hQ.real hdeg ha hQ.roots (z := starRingEnd ℂ z)
          (by rw [hc]; linarith) (by rw [hc]; simp only [neg_sq]; exact hz2)
        apply this
        rw [eval_conj_of_isReal_vendored (isReal_cosStep_vendored hQ.real a), hz, map_zero]
      · exfalso
        simp [hzero] at hsq
      · exact cosStep_eval_ne_zero_vendored hQ.real hdeg ha hQ.roots hpos hz2 hz
  · have h0 : Q.natDegree = 0 := by omega
    have hC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hc0 : Q.coeff 0 ≠ 0 := by
      intro h; apply hQ.ne; rw [hC, h]; simp
    have hstep : cosStep a Q = Q := by rw [hC, cosStep_C_vendored]
    rw [hstep]
    refine ⟨hQ.real, hQ.ne, fun z hz => ?_⟩
    exfalso
    rw [hC] at hz
    simp at hz
    exact hc0 hz

theorem good_iter_vendored {Q : ℂ[X]} {b : ℝ} (hb0 : 0 ≤ b) (hQ : Good Q b) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Good ((cosStep a)^[N] Q) (Real.sqrt (max (b ^ 2 - N * a ^ 2) 0)) := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, sub_zero]
    have : max (b ^ 2) 0 = b ^ 2 := max_eq_left (sq_nonneg b)
    rw [this, Real.sqrt_sq hb0]; exact hQ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := good_cosStep_vendored ih ha
    have e : max (Real.sqrt (max (b ^ 2 - n * a ^ 2) 0) ^ 2 - a ^ 2) 0
        = max (b ^ 2 - ((n + 1 : ℕ) : ℝ) * a ^ 2) 0 := by
      rw [Real.sq_sqrt (le_max_right _ _)]
      push_cast
      rcases le_total (b ^ 2 - n * a ^ 2) 0 with h1 | h1
      · rw [max_eq_right h1]
        have : b ^ 2 - (n + 1) * a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
        rw [max_eq_right (by nlinarith [sq_nonneg a]), max_eq_right this]
      · rw [max_eq_left h1]; congr 1; ring
    rw [e] at h
    exact h

/-- **The polynomial case.**  A nonzero real polynomial with all roots in `|Im| ≤ b` is carried by `N` cosine steps
`cos(aD)` to a nonzero real polynomial whose roots satisfy `Im² ≤ max(b² − N a², 0)`. -/
theorem poly_strip_vendored {Q : ℂ[X]} (hQ : IsReal Q) (hQ0 : Q ≠ 0) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ z, Q.eval z = 0 → |z.im| ≤ b) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    IsReal ((cosStep a)^[N] Q) ∧ (cosStep a)^[N] Q ≠ 0 ∧
      ∀ z, ((cosStep a)^[N] Q).eval z = 0 → z.im ^ 2 ≤ max (b ^ 2 - N * a ^ 2) 0 := by
  have h := good_iter_vendored hb0 ⟨hQ, hQ0, hb⟩ ha N
  refine ⟨h.real, h.ne, fun z hz => ?_⟩
  have := h.roots z hz
  have h0 : 0 ≤ Real.sqrt (max (b ^ 2 - N * a ^ 2) 0) := Real.sqrt_nonneg _
  calc z.im ^ 2 = |z.im| ^ 2 := (sq_abs _).symm
    _ ≤ Real.sqrt (max (b ^ 2 - N * a ^ 2) 0) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (le_max_right _ _)

/-! ## Part 2. The cosine operator on the Fourier side -/

open MeasureTheory Set Filter Topology










theorem norm_integrand_le_vendored (ψ : ℝ → ℝ) (z : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖((ψ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))‖ ≤ |ψ u| * Real.exp (‖z‖ * u) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (RH.Thesis.Polya.norm_cos_le_exp _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]

theorem Adm.integrable_vendored {ψ : ℝ → ℝ} (h : Adm ψ) (z : ℂ) :
    IntegrableOn (fun u : ℝ => ((ψ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) (Ioi 0) := by
  refine Integrable.mono' (h.2 ‖z‖) ?_ ?_
  · have := h.1
    exact (by fun_prop : Measurable fun u : ℝ => ((ψ u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u hu => norm_integrand_le_vendored ψ z hu

theorem cosh_le_exp_abs_vendored (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

theorem Adm.mul_cosh_vendored {ψ : ℝ → ℝ} (h : Adm ψ) (a : ℝ) : Adm (fun u => ψ u * Real.cosh (a * u)) := by
  have hm : Measurable fun u => ψ u * Real.cosh (a * u) := h.1.mul (by fun_prop)
  refine ⟨hm, fun L => ?_⟩
  refine Integrable.mono' (h.2 (L + |a|)) ?_ ?_
  · exact (hm.abs.mul (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u hu => ?_
    have hu : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (Real.cosh_pos _)]
    have hc : Real.cosh (a * u) ≤ Real.exp (|a| * u) := by
      refine (cosh_le_exp_abs_vendored _).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_mul, abs_of_pos hu]
    calc |ψ u| * Real.cosh (a * u) * Real.exp (L * u)
        ≤ |ψ u| * Real.exp (|a| * u) * Real.exp (L * u) := by gcongr
      _ = |ψ u| * Real.exp ((L + |a|) * u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem cosOp_ft_vendored {ψ : ℝ → ℝ} (h : Adm ψ) (a : ℝ) :
    cosOp a (ft ψ) = ft (fun u => ψ u * Real.cosh (a * u)) := by
  funext z
  unfold cosOp ft
  rw [← integral_add (h.integrable_vendored _) (h.integrable_vendored _), ← integral_div]
  congr 1
  funext u
  have hc : Complex.cos ((z + a * I) * (u : ℂ)) + Complex.cos ((z - a * I) * (u : ℂ))
      = 2 * Complex.cos (z * (u : ℂ)) * (Real.cosh (a * u) : ℂ) := by
    have e1 : (z + a * I) * (u : ℂ) = z * u + (a * u : ℂ) * I := by ring
    have e2 : (z - a * I) * (u : ℂ) = z * u - (a * u : ℂ) * I := by ring
    rw [e1, e2, Complex.cos_add, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
    rw [show ((Real.cosh (a * u) : ℝ) : ℂ) = Complex.cosh ((a * u : ℝ) : ℂ) from Complex.ofReal_cosh _]
    push_cast
    ring
  show (((ψ u : ℝ) : ℂ) * Complex.cos ((z + a * I) * (u : ℂ))
      + ((ψ u : ℝ) : ℂ) * Complex.cos ((z - a * I) * (u : ℂ))) / 2
      = (((ψ u * Real.cosh (a * u) : ℝ)) : ℂ) * Complex.cos (z * (u : ℂ))
  calc (((ψ u : ℝ) : ℂ) * Complex.cos ((z + a * I) * (u : ℂ))
      + ((ψ u : ℝ) : ℂ) * Complex.cos ((z - a * I) * (u : ℂ))) / 2
      = ((ψ u : ℝ) : ℂ) * ((Complex.cos ((z + a * I) * (u : ℂ)) + Complex.cos ((z - a * I) * (u : ℂ))) / 2) := by ring
    _ = _ := by rw [hc]; push_cast; ring

theorem Adm.mul_cosh_pow_vendored {ψ : ℝ → ℝ} (h : Adm ψ) (a : ℝ) (N : ℕ) :
    Adm (fun u => ψ u * Real.cosh (a * u) ^ N) := by
  induction N with
  | zero => simpa using h
  | succ n ih =>
    have e : (fun u => ψ u * Real.cosh (a * u) ^ (n + 1))
        = fun u => (ψ u * Real.cosh (a * u) ^ n) * Real.cosh (a * u) := by
      funext u; ring
    rw [e]; exact ih.mul_cosh_vendored a

theorem cosOp_iterate_ft_vendored {ψ : ℝ → ℝ} (h : Adm ψ) (a : ℝ) (N : ℕ) :
    (cosOp a)^[N] (ft ψ) = ft (fun u => ψ u * Real.cosh (a * u) ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, cosOp_ft_vendored (h.mul_cosh_pow_vendored a n)]
    congr 1; ext u; ring




theorem H_eq_ft_vendored (t : ℝ) : RH.Thesis.Polya.H t = ft (psiT t) := rfl

theorem adm_psiT_vendored (t : ℝ) : Adm (psiT t) := by
  have hmeas : Measurable (psiT t) := by
    have := RH.Thesis.Polya.Phi_measurable
    unfold psiT; fun_prop
  refine ⟨hmeas, fun L => ?_⟩
  obtain ⟨C, hC0, hC⟩ := RH.Thesis.Polya.Phi_bound
  refine Integrable.mono' ((RH.Thesis.Polya.integrableOn_gauss_dexp t (9 / 2 + L)).const_mul C)
    (hmeas.abs.mul (by fun_prop)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  have hu : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  unfold psiT
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h3 := hC u hu.le
  calc Real.exp (t * u ^ 2) * |RH.Thesis.Polya.Phi u| * Real.exp (L * u)
      ≤ Real.exp (t * u ^ 2) * (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) * Real.exp (L * u) := by
        gcongr
    _ = C * Real.exp (t * u ^ 2 + (9 / 2 + L) * u - Real.pi * Real.exp (2 * u)) := by
        rw [show Real.exp (t * u ^ 2 + (9 / 2 + L) * u - Real.pi * Real.exp (2 * u))
          = Real.exp (t * u ^ 2) * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) * Real.exp (L * u) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
        ring

/-! ### The limit of the cosine steps: `cosh(a_k u)^{k+1} → e^{s u²}` -/




theorem aSeq_sq_vendored {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : aSeq s k ^ 2 = 2 * s / ((k : ℝ) + 1) := by
  unfold aSeq
  rw [Real.sq_sqrt (by positivity)]

theorem aSeq_pos_vendored {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 < aSeq s k := by
  unfold aSeq
  exact Real.sqrt_pos.2 (by positivity)

theorem one_add_sq_div_two_le_cosh_vendored (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsum := Real.hasSum_cosh x
  have hle := hsum.summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg ((even_two_mul i).pow_nonneg x) (by positivity))
  rw [hsum.tsum_eq] at hle
  have heq : (Finset.range 2).sum (fun i => x ^ (2 * i) / ((2 * i).factorial : ℝ)) = 1 + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [heq] at hle

theorem cosh_pow_le_vendored {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (u : ℝ) :
    Real.cosh (aSeq s k * u) ^ (k + 1) ≤ Real.exp (s * u ^ 2) := by
  have h1 := Real.cosh_le_exp_half_sq (aSeq s k * u)
  have h2 : (aSeq s k * u) ^ 2 / 2 = s * u ^ 2 / ((k : ℝ) + 1) := by
    rw [mul_pow, aSeq_sq_vendored hs]; field_simp
  rw [h2] at h1
  calc Real.cosh (aSeq s k * u) ^ (k + 1) ≤ Real.exp (s * u ^ 2 / ((k : ℝ) + 1)) ^ (k + 1) :=
        pow_le_pow_left₀ (Real.cosh_pos _).le h1 _
    _ = Real.exp (s * u ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp

theorem tendsto_cosh_pow_vendored {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Tendsto (fun k : ℕ => Real.cosh (aSeq s k * u) ^ (k + 1)) atTop (𝓝 (Real.exp (s * u ^ 2))) := by
  have hlow : Tendsto (fun k : ℕ => (1 + s * u ^ 2 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1)) atTop
      (𝓝 (Real.exp (s * u ^ 2))) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (1 + s * u ^ 2 / (n : ℝ)) ^ n) 1).2
      (Real.tendsto_one_add_div_pow_exp (s * u ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_)
    (fun k => cosh_pow_le_vendored hs.le k u)
  have h2 : (aSeq s k * u) ^ 2 / 2 = s * u ^ 2 / ((k : ℝ) + 1) := by
    rw [mul_pow, aSeq_sq_vendored hs.le]; field_simp
  have h3 := one_add_sq_div_two_le_cosh_vendored (aSeq s k * u)
  rw [h2] at h3
  push_cast
  exact pow_le_pow_left₀ (by positivity) h3 _

theorem psiT_add_vendored (t s u : ℝ) : psiT (t + s) u = psiT t u * Real.exp (s * u ^ 2) := by
  unfold psiT
  rw [add_mul, Real.exp_add]; ring




theorem errInt_integrable_vendored {t s : ℝ} (hs : 0 < s) (R : ℝ) (k : ℕ) :
    IntegrableOn (fun u => |psiT t u| * |Real.cosh (aSeq s k * u) ^ (k + 1) - Real.exp (s * u ^ 2)| * Real.exp (R * u))
      (Ioi 0) := by
  have hadm := adm_psiT_vendored (t + s)
  refine Integrable.mono' (hadm.2 R) ?_ ?_
  · have h1 := (adm_psiT_vendored t).1
    exact (((h1.abs).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u hu => ?_
    have hu : (0 : ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), psiT_add_vendored, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc0 : 0 ≤ Real.cosh (aSeq s k * u) ^ (k + 1) := by positivity
    have hc1 := cosh_pow_le_vendored hs.le k u
    have : |Real.cosh (aSeq s k * u) ^ (k + 1) - Real.exp (s * u ^ 2)| ≤ Real.exp (s * u ^ 2) := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (s * u ^ 2)]
    calc |psiT t u| * |Real.cosh (aSeq s k * u) ^ (k + 1) - Real.exp (s * u ^ 2)| * Real.exp (R * u)
        ≤ |psiT t u| * Real.exp (s * u ^ 2) * Real.exp (R * u) := by gcongr
      _ = _ := by ring

theorem tendsto_errInt_vendored {t s : ℝ} (hs : 0 < s) (R : ℝ) : Tendsto (errInt t s R) atTop (𝓝 0) := by
  unfold errInt
  have hadm := adm_psiT_vendored (t + s)
  have key := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (k : ℕ) (u : ℝ) =>
      |psiT t u| * |Real.cosh (aSeq s k * u) ^ (k + 1) - Real.exp (s * u ^ 2)| * Real.exp (R * u))
    (f := fun _ => (0 : ℝ))
    (fun u => |psiT t u| * Real.exp (s * u ^ 2) * Real.exp (R * u)) ?_ ?_ ?_ ?_
  · simpa using key
  · intro k
    have h1 := (adm_psiT_vendored t).1
    exact (((h1.abs).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · refine Integrable.mono' (hadm.2 R) ?_ ?_
    · have h1 := (adm_psiT_vendored t).1
      exact (((h1.abs).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), psiT_add_vendored, abs_mul, abs_of_pos (Real.exp_pos _)]
  · intro k
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u hu => ?_
    have hu : (0 : ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hc0 : 0 ≤ Real.cosh (aSeq s k * u) ^ (k + 1) := by positivity
    have hc1 := cosh_pow_le_vendored hs.le k u
    have : |Real.cosh (aSeq s k * u) ^ (k + 1) - Real.exp (s * u ^ 2)| ≤ Real.exp (s * u ^ 2) := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (s * u ^ 2)]
    gcongr
  · refine Eventually.of_forall fun u => ?_
    have h := (tendsto_cosh_pow_vendored hs u).sub_const (Real.exp (s * u ^ 2))
    rw [sub_self] at h
    have h2 := (h.abs.const_mul (|psiT t u|)).mul_const (Real.exp (R * u))
    simpa using h2

theorem ft_dist_le_vendored {t s : ℝ} (hs : 0 < s) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (k : ℕ) :
    dist ((cosOp (aSeq s k))^[k + 1] (RH.Thesis.Polya.H t) z) (RH.Thesis.Polya.H (t + s) z)
      ≤ errInt t s R k := by
  have h1 : (cosOp (aSeq s k))^[k + 1] (RH.Thesis.Polya.H t)
      = ft (fun u => psiT t u * Real.cosh (aSeq s k * u) ^ (k + 1)) := by
    rw [H_eq_ft_vendored]; exact cosOp_iterate_ft_vendored (adm_psiT_vendored t) _ _
  rw [h1, dist_eq_norm, H_eq_ft_vendored]
  unfold ft
  have hadm1 := (adm_psiT_vendored t).mul_cosh_pow_vendored (aSeq s k) (k + 1)
  have hadm2 := adm_psiT_vendored (t + s)
  rw [← integral_sub (hadm1.integrable_vendored z) (hadm2.integrable_vendored z)]
  unfold errInt
  refine norm_integral_le_of_norm_le (errInt_integrable_vendored hs R k) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  have hu : (0 : ℝ) < u := hu
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, psiT_add_vendored]
  have hcos : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (R * u) := by
    refine (RH.Thesis.Polya.norm_cos_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right hz hu.le
  have e : psiT t u * Real.cosh (aSeq s k * u) ^ (k + 1) - psiT t u * Real.exp (s * u ^ 2)
      = psiT t u * (Real.cosh (aSeq s k * u) ^ (k + 1) - Real.exp (s * u ^ 2)) := by ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left hcos (by positivity)

/-- **The Trotter limit.**  `(cos(a_k D))^{k+1} H_t → H_{t+s}` locally uniformly, with `a_k = √(2s/(k+1))`. -/
theorem tendstoLocallyUniformly_cosOp_H_vendored (t : ℝ) {s : ℝ} (hs : 0 < s) :
    TendstoLocallyUniformly
      (fun (k : ℕ) (z : ℂ) => (cosOp (aSeq s k))^[k + 1] (RH.Thesis.Polya.H t) z)
      (RH.Thesis.Polya.H (t + s)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev := (tendsto_errInt_vendored (t := t) hs R).eventually (Iio_mem_nhds hε)
  filter_upwards [hev] with k hk z hzK
  have hzR : ‖z‖ ≤ R := by
    have := hR hzK
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have := ft_dist_le_vendored (t := t) hs hzR k
  rw [dist_comm]
  exact lt_of_le_of_lt this hk

/-! ## Part 3. Real polynomial approximants of `Ξ` from the Hadamard product (ported from the thesis `RHClose/XiStripApprox.lean`) -/

section XiApprox
open RH.Thesis.Xi

/-! ## §1 The zero set in `z`-coordinates -/




theorem half_add_zOf_mul_I_vendored (u : ℂ) : (1 : ℂ) / 2 + zOf u * I = u := by
  unfold zOf
  exact RH.Thesis.Polya.affine_inverse u

theorem xiLine_zOf_vendored {u : ℂ} (h : xi u = 0) : RH.Thesis.Polya.xiLine (zOf u) = 0 := by
  unfold RH.Thesis.Polya.xiLine
  rw [half_add_zOf_mul_I_vendored]
  exact h

/-- The trivial strip: a zero of `ξ` has `0 < Re u < 1`, so `|Im (zOf u)| = |Re u − ½| ≤ ½`. -/
theorem zOf_im_abs_le_vendored {u : ℂ} (h : xi u = 0) : |(zOf u).im| ≤ 1 / 2 := by
  obtain ⟨-, hre0, hre1⟩ := (xi_zero_iff u).mp h
  have him : (zOf u).im = 1 / 2 - u.re := by
    unfold zOf
    simp
  rw [him, abs_le]
  constructor <;> linarith



















/-- Conjugation as a self-map of `XiZeros` (an involution, by `xi_zero_conj`). -/
private def conjZeroMap (u : XiZeros) : XiZeros :=
  ⟨(starRingEnd ℂ) u.val, RH.Thesis.Xi.xi_zero_conj u.property⟩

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
theorem hadamard_B_real_vendored : ∃ A : ℂ, ∃ B : ℝ, ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s := by
  obtain ⟨A₀, B₀, hAB⟩ := xi_eq_exp_mul_xiProduct
  set E : ℂ → ℂ := fun s => cexp (A₀ + B₀ * s) with hEdef
  have hEcont : Continuous E := by rw [hEdef]; fun_prop
  have hL : Continuous (fun s => (starRingEnd ℂ) (E s)) := Complex.continuous_conj.comp hEcont
  have hR : Continuous (fun s => E ((starRingEnd ℂ) s)) := hEcont.comp Complex.continuous_conj
  have heqOn : Set.EqOn (fun s => (starRingEnd ℂ) (E s)) (fun s => E ((starRingEnd ℂ) s))
      {s : ℂ | xi s ≠ 0} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    have hPne : xiProduct s ≠ 0 := xiProduct_ne_zero hs
    have hconjPne : (starRingEnd ℂ) (xiProduct s) ≠ 0 := by simpa using hPne
    have h1 : (starRingEnd ℂ) (xi s) = xi ((starRingEnd ℂ) s) := (RH.Thesis.Xi.xi_conj s).symm
    have h2 : xi s = E s * xiProduct s := hAB s
    have h3 : xi ((starRingEnd ℂ) s) = E ((starRingEnd ℂ) s) * xiProduct ((starRingEnd ℂ) s) :=
      hAB ((starRingEnd ℂ) s)
    rw [xiProduct_conj] at h3
    rw [h2, map_mul] at h1
    rw [h3] at h1
    exact mul_right_cancel₀ hconjPne h1
  have hdense : Dense {s : ℂ | xi s ≠ 0} := by
    have hcnt := (RH.Thesis.Xi.xiZeroSet_countable).dense_compl ℂ
    simpa [Set.compl_ofPred] using hcnt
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
      have h := ((hasDerivAt_id (0 : ℂ)).const_mul ((starRingEnd ℂ) B₀ - B₀)).const_add
        ((starRingEnd ℂ) A₀ - A₀)
      simpa using h.cexp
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




theorem zerosBall_mono_vendored {m n : ℕ} (h : m ≤ n) : zerosBall m ⊆ zerosBall n := by
  unfold zerosBall
  intro u hu
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
  exact hu.trans (by exact_mod_cast h)

theorem zerosBall_exhaust_vendored (F : Finset XiZeros) : ∃ n, F ⊆ zerosBall n := by
  classical
  obtain ⟨R, hR⟩ := (F.image (fun u => ‖u.val - 1 / 2‖)).exists_le
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, fun u hu => ?_⟩
  unfold zerosBall
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hle := hR _ (Finset.mem_image_of_mem _ hu)
  linarith

/-- The partial products along the exhaustion converge to `ξ` locally uniformly. -/
theorem tendsto_partialProduct_vendored (A : ℂ) (B : ℝ) (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly
      (fun n s => cexp (A + (B : ℂ) * s) * ∏ u ∈ zerosBall n, xiFactor u s) xi atTop := by
  have htlu : TendstoLocallyUniformlyOn (fun (F : Finset XiZeros) s => ∏ u ∈ F, xiFactor u s)
      xiProduct atTop Set.univ :=
    xiFactor_multipliableLocallyUniformlyOn.hasProdLocallyUniformlyOn
  have htlu' : TendstoLocallyUniformly (fun (F : Finset XiZeros) s => ∏ u ∈ F, xiFactor u s)
      xiProduct atTop := tendstoLocallyUniformlyOn_univ.mp htlu
  have htend : Filter.Tendsto zerosBall atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone (fun m n h => zerosBall_mono_vendored h)
      (fun x => (zerosBall_exhaust_vendored {x}).imp (fun n hn => hn (Finset.mem_singleton_self x)))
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










theorem xiLine_at_I_div_two_vendored : RH.Thesis.Polya.xiLine (I / 2) = 1 / 2 := by
  have h : (1 : ℂ) / 2 + (I / 2) * I = 0 := by
    have hII : I * I = -1 := Complex.I_mul_I
    linear_combination (1 / 2 : ℂ) * hII
  unfold RH.Thesis.Polya.xiLine
  rw [show (1 : ℂ) / 2 + I / 2 * I = 0 from h, RH.Thesis.Xi.xi_zero]

theorem xiLine_differentiable_vendored : Differentiable ℂ RH.Thesis.Polya.xiLine := by
  unfold RH.Thesis.Polya.xiLine
  exact RH.Thesis.Xi.xi_differentiable.comp (by fun_prop)


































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
    have h := half_add_zOf_mul_I_vendored u.val
    calc u.val - (1 / 2 + z * I) = (1 / 2 + zOf u.val * I) - (1 / 2 + z * I) := by rw [h]
      _ = -I * (z - zOf u.val) := by ring
  have hsub : (1 : ℂ) - (1 / 2 + z * I) / u.val = (-I / u.val) * (z - zOf u.val) := by
    field_simp
    linear_combination (-2 : ℂ) * half_add_zOf_mul_I_vendored u.val
  have hexp : cexp ((1 / 2 + z * I) / u.val) = cexp (1 / (2 * u.val)) * cexp (z * I / u.val) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
  rw [hsub, hexp]
  ring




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
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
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

/-- **`β n` is purely imaginary**: `B` is real (`hadamard_B_real_vendored`) and the reciprocal-multiplicity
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
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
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

/-- **The `n`-th partial product, read in `z`-coordinates, converges to `RH.Thesis.Polya.xiLine` locally uniformly.** -/
private theorem G_tendsto (A : ℂ) (B : ℝ) (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly
      (fun n z => cexp (A + (B : ℂ) * (1 / 2 + z * I)) * ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I))
      RH.Thesis.Polya.xiLine atTop := by
  have h1 := tendsto_partialProduct_vendored A B hAB
  have h2 := tendstoLocallyUniformly_affine h1 (1 / 2 : ℂ) I
  have heq : (fun z : ℂ => xi (1 / 2 + z * I)) = RH.Thesis.Polya.xiLine := rfl
  rwa [heq] at h2

/-- `RH.Thesis.Polya.xiLine (-I/2) = ξ(1) = ½`. -/
private theorem xiLine_neg_I_div_two : RH.Thesis.Polya.xiLine (-I / 2) = 1 / 2 := by
  have heq : (1 : ℂ) / 2 + (-I / 2) * I = 1 := by
    have hII : I * I = -1 := Complex.I_mul_I
    linear_combination (-(1 : ℂ) / 2) * hII
  unfold RH.Thesis.Polya.xiLine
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
  have h := half_add_zOf_mul_I_vendored u.val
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

/-- **`β n → 0`**: the exact identity at `z = I/2, -I/2`, both of which see `RH.Thesis.Polya.xiLine = ½`, gives an
exact formula for the ratio of norms `‖G n (I/2)‖ / ‖G n (-I/2)‖ = e^{-(β n).im}` (the sign-`(-1)^{D n}`
ambiguity of `P n (-I/2)` disappears under `‖·‖`); the ratio tends to `1`, forcing `(β n).im → 0`,
and `(β n).re = 0` always (`zStripβ_re_zero`), so `β n → 0`. -/
private theorem β_tendsto_zero (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    Filter.Tendsto (zStripβ B) atTop (nhds 0) := by
  have hG := G_tendsto A B hAB
  have hGp := tendstoLocallyUniformly_tendsto_at hG (I / 2)
  have hGm := tendstoLocallyUniformly_tendsto_at hG (-I / 2)
  rw [xiLine_at_I_div_two_vendored] at hGp
  rw [xiLine_neg_I_div_two] at hGm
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

/-- **`κ_n · P_n → RH.Thesis.Polya.xiLine` locally uniformly**: `κ_n P_n(z) = G_n(z)·e^{-β_n z}`, a product of the two
locally uniform limits `G_n → RH.Thesis.Polya.xiLine` and `e^{-β_n z} → 1`. -/
private theorem κP_tendsto (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly (fun n z => zStripκ A B n * aeval z (zStripP n)) RH.Thesis.Polya.xiLine atTop := by
  have hG := G_tendsto A B hAB
  have hβ0 := β_tendsto_zero A B hAB
  have hβneg0 : Filter.Tendsto (fun n => -(zStripβ B n)) atTop (nhds 0) := by
    have := hβ0.neg; simpa using this
  have hexp := exp_β_tendsto_one hβneg0
  have hbdd : ∀ (f : ℂ → ℂ), Continuous f →
      ∀ x, Filter.IsBoundedUnder (· ≤ ·) (nhds x) (fun y => dist (f y) 0) :=
    fun f hf x => ((hf.dist continuous_const).tendsto x).isBoundedUnder_le
  have hXicont : Continuous RH.Thesis.Polya.xiLine := xiLine_differentiable_vendored.continuous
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
  have heq2 : RH.Thesis.Polya.xiLine * (fun _ : ℂ => (1 : ℂ)) = RH.Thesis.Polya.xiLine := by funext z; simp
  rw [heq1, heq2] at hmul
  exact hmul

end XiApprox

/-! ## Part 4. Assembly: from the polynomial case to `H` at `t₀ = 0` -/

section Assembly
open RH.Thesis.Xi

theorem eval_cosStep_iterate_vendored (a : ℝ) (Q : ℂ[X]) (N : ℕ) (z : ℂ) :
    ((cosStep a)^[N] Q).eval z = (cosOp a)^[N] (fun w => Q.eval w) z := by
  induction N generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', eval_cosStep_vendored, ih, ih, Function.iterate_succ_apply']
    rfl

theorem cosOp_const_mul_vendored (a : ℝ) (κ : ℂ) (g : ℂ → ℂ) :
    cosOp a (fun w => κ * g w) = fun z => κ * cosOp a g z := by
  funext z; unfold cosOp; ring

theorem cosOp_iterate_const_mul_vendored (a : ℝ) (κ : ℂ) (g : ℂ → ℂ) (N : ℕ) :
    (cosOp a)^[N] (fun w => κ * g w) = fun z => κ * (cosOp a)^[N] g z := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cosOp_const_mul_vendored]

theorem tendstoLocallyUniformly_cosOp_vendored {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly g f atTop) (a : ℝ) :
    TendstoLocallyUniformly (fun n => cosOp a (g n)) (cosOp a f) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  have h1 := h ((fun z : ℂ => z + a * I) '' K) (hK.image (by fun_prop))
  have h2 := h ((fun z : ℂ => z - a * I) '' K) (hK.image (by fun_prop))
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2 ⊢
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε] with n hn1 hn2 z hz
  have e1 := hn1 (z + a * I) (Set.mem_image_of_mem _ hz)
  have e2 := hn2 (z - a * I) (Set.mem_image_of_mem _ hz)
  unfold cosOp
  rw [dist_eq_norm] at e1 e2 ⊢
  have : (f (z + a * I) + f (z - a * I)) / 2 - (g n (z + a * I) + g n (z - a * I)) / 2
      = ((f (z + a * I) - g n (z + a * I)) + (f (z - a * I) - g n (z - a * I))) / 2 := by ring
  rw [this, norm_div]
  have h2n : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2n, div_lt_iff₀ (by norm_num)]
  calc ‖(f (z + a * I) - g n (z + a * I)) + (f (z - a * I) - g n (z - a * I))‖
      ≤ ‖f (z + a * I) - g n (z + a * I)‖ + ‖f (z - a * I) - g n (z - a * I)‖ := norm_add_le _ _
    _ < ε + ε := add_lt_add e1 e2
    _ = ε * 2 := by ring

theorem tendstoLocallyUniformly_cosOp_iterate_vendored {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly g f atTop) (a : ℝ) (N : ℕ) :
    TendstoLocallyUniformly (fun n => (cosOp a)^[N] (g n)) ((cosOp a)^[N] f) atTop := by
  induction N with
  | zero => simpa using h
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact tendstoLocallyUniformly_cosOp_vendored ih a

/-- `ξ` is real and positive on the real line (`ξ(1) = 1/2`, real, and `ξ` has no real zero). -/
theorem xi_real_pos_vendored (σ : ℝ) : 0 < (RH.Thesis.Xi.xi σ).re ∧ (RH.Thesis.Xi.xi σ).im = 0 := by
  have him : ∀ τ : ℝ, (RH.Thesis.Xi.xi τ).im = 0 := by
    intro τ
    have h := RH.Thesis.Xi.xi_conj (τ : ℂ)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  refine ⟨?_, him σ⟩
  by_contra hneg
  push Not at hneg
  have hcont : Continuous (fun τ : ℝ => (RH.Thesis.Xi.xi (τ : ℂ)).re) :=
    Complex.continuous_re.comp (RH.Thesis.Xi.xi_differentiable.continuous.comp Complex.continuous_ofReal)
  have h1 : (RH.Thesis.Xi.xi ((1 : ℝ) : ℂ)).re = 1 / 2 := by simp [RH.Thesis.Xi.xi_one]
  have hivt : (0 : ℝ) ∈ Set.uIcc (RH.Thesis.Xi.xi (σ : ℂ)).re (RH.Thesis.Xi.xi ((1 : ℝ) : ℂ)).re := by
    rw [h1, Set.mem_uIcc]; left; exact ⟨hneg, by norm_num⟩
  obtain ⟨τ, -, hτ⟩ := intermediate_value_uIcc (a := σ) (b := 1) hcont.continuousOn hivt
  have hx : RH.Thesis.Xi.xi (τ : ℂ) = 0 := by
    apply Complex.ext
    · simpa using hτ
    · simpa using him τ
  exact RH.Thesis.xiZero_im_ne_zero_vendored hx (by simp)




theorem posOnImagAxis_cosOp_vendored {g : ℂ → ℂ} (h : PosOnImagAxis g) (a : ℝ) : PosOnImagAxis (cosOp a g) := by
  intro y
  have e1 : (I * (y : ℂ)) + a * I = I * ((y + a : ℝ) : ℂ) := by push_cast; ring
  have e2 : (I * (y : ℂ)) - a * I = I * ((y - a : ℝ) : ℂ) := by push_cast; ring
  unfold cosOp
  rw [e1, e2]
  obtain ⟨h1, h1'⟩ := h (y + a)
  obtain ⟨h2, h2'⟩ := h (y - a)
  constructor
  · simp only [Complex.div_ofNat_re, Complex.add_re]
    linarith
  · simp only [Complex.div_ofNat_im, Complex.add_im, h1', h2']; simp

theorem posOnImagAxis_cosOp_iterate_vendored {g : ℂ → ℂ} (h : PosOnImagAxis g) (a : ℝ) (N : ℕ) :
    PosOnImagAxis ((cosOp a)^[N] g) := by
  induction N with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact posOnImagAxis_cosOp_vendored ih a

theorem posOnImagAxis_xiLine_vendored : PosOnImagAxis RH.Thesis.Polya.xiLine := by
  intro y
  have e : (1 : ℂ) / 2 + I * (y : ℂ) * I = (((1 / 2 - y : ℝ)) : ℂ) := by
    push_cast
    have : I * (y : ℂ) * I = -(y : ℂ) := by
      have hII : I * I = -1 := Complex.I_mul_I
      linear_combination (y : ℂ) * hII
    rw [this]; ring
  unfold RH.Thesis.Polya.xiLine
  rw [e]
  exact xi_real_pos_vendored _




theorem Qn_isReal_vendored (n : ℕ) : IsReal (Qn n) := by
  unfold IsReal Qn
  rw [Polynomial.map_map]
  congr 1
  ext x
  simp

theorem eval_Qn_vendored (n : ℕ) (z : ℂ) : (Qn n).eval z = aeval z (zStripP n) := by
  unfold Qn
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

theorem Qn_ne_zero_vendored (n : ℕ) : Qn n ≠ 0 := by
  have hmonic : (Qn n).Monic := by
    unfold Qn
    rw [zStripP_spec]
    exact Polynomial.monic_prod_of_monic _ _ (fun u _ => (Polynomial.monic_X_sub_C _).pow _)
  exact hmonic.ne_zero

theorem Qn_root_vendored {n : ℕ} {z : ℂ} (hz : (Qn n).eval z = 0) :
    ∃ u : XiZeros, z = zOf u.val := by
  have h : (Qn n) = ∏ u ∈ zerosBall n, (X - C (zOf u.val)) ^ (xiDivisor u.val).toNat := zStripP_spec n
  rw [h, Polynomial.eval_prod] at hz
  obtain ⟨u, -, hu⟩ := Finset.prod_eq_zero_iff.1 hz
  rw [Polynomial.eval_pow, pow_eq_zero_iff'] at hu
  refine ⟨u, ?_⟩
  have := hu.1
  simp at this
  linear_combination this

/-- `H 0` vanishes at `zOf u` for a zero `u` of `ξ`. -/
theorem H_zero_zOf_vendored (u : XiZeros) : RH.Thesis.Polya.H 0 (zOf u.val) = 0 := by
  rw [RH.Thesis.Polya.H_zero_vendored, xiLine_zOf_vendored u.property, mul_zero]

theorem Qn_roots_strip_vendored {δ : ℝ} (hS : ∀ z, RH.Thesis.Polya.H 0 z = 0 → |z.im| ≤ δ) (n : ℕ) :
    ∀ z, (Qn n).eval z = 0 → |z.im| ≤ δ := by
  intro z hz
  obtain ⟨u, rfl⟩ := Qn_root_vendored hz
  exact hS _ (H_zero_zOf_vendored u)

theorem differentiable_cosOp_vendored {g : ℂ → ℂ} (h : Differentiable ℂ g) (a : ℝ) : Differentiable ℂ (cosOp a g) := by
  unfold cosOp
  fun_prop

theorem differentiable_cosOp_iterate_vendored {g : ℂ → ℂ} (h : Differentiable ℂ g) (a : ℝ) (N : ℕ) :
    Differentiable ℂ ((cosOp a)^[N] g) := by
  induction N with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact differentiable_cosOp_vendored ih a

theorem Phi_nonneg_vendored {u : ℝ} (hu : 0 ≤ u) : 0 ≤ RH.Thesis.Polya.Phi u := by
  unfold RH.Thesis.Polya.Phi
  apply tsum_nonneg
  intro n
  apply mul_nonneg _ (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have e : Real.exp (9 * u / 2) = Real.exp (5 * u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h5 := Real.exp_pos (5 * u / 2)
  have hpi := Real.pi_gt_three
  have h2 : (3 : ℝ) ≤ 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
    nlinarith [Real.pi_gt_three]
  have : 0 ≤ Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) *
      (2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) - 3) := by
    apply mul_nonneg (by positivity) (by linarith)
  nlinarith

theorem H_imag_eq_vendored (t y : ℝ) :
    RH.Thesis.Polya.H t (I * (y : ℂ)) = ((∫ u in Ioi (0 : ℝ), psiT t u * Real.cosh (y * u) : ℝ) : ℂ) := by
  rw [H_eq_ft_vendored]
  unfold ft
  rw [← integral_complex_ofReal]
  congr 1
  funext u
  have : Complex.cos (I * (y : ℂ) * (u : ℂ)) = ((Real.cosh (y * u) : ℝ) : ℂ) := by
    rw [show I * (y : ℂ) * (u : ℂ) = ((y * u : ℝ) : ℂ) * I by push_cast; ring, Complex.cos_mul_I]
    exact (Complex.ofReal_cosh _).symm
  rw [this]; push_cast; ring

theorem H_imag_re_pos_vendored {s : ℝ} (hs : 0 ≤ s) (y : ℝ) : 0 < (RH.Thesis.Polya.H s (I * (y : ℂ))).re := by
  rw [H_imag_eq_vendored, Complex.ofReal_re]
  have h0 : RH.Thesis.Polya.H 0 (I * (y : ℂ)) = ((∫ u in Ioi (0 : ℝ), psiT 0 u * Real.cosh (y * u) : ℝ) : ℂ) :=
    H_imag_eq_vendored 0 y
  have hpos : 0 < ∫ u in Ioi (0 : ℝ), psiT 0 u * Real.cosh (y * u) := by
    have h1 := posOnImagAxis_xiLine_vendored y
    have h2 : RH.Thesis.Polya.H 0 (I * (y : ℂ)) = (1 / 4 : ℂ) * RH.Thesis.Polya.xiLine (I * (y : ℂ)) :=
      RH.Thesis.Polya.H_zero_vendored _
    rw [h0] at h2
    have h3 := congrArg Complex.re h2
    simp at h3
    rw [h3]
    have := h1.1
    linarith
  refine lt_of_lt_of_le hpos ?_
  have hadm0 := (adm_psiT_vendored 0).mul_cosh_vendored y
  have hadms := (adm_psiT_vendored s).mul_cosh_vendored y
  have hnn : ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → 0 ≤ psiT t u * Real.cosh (y * u) := by
    intro t _ u hu
    unfold psiT
    have := Phi_nonneg_vendored hu.le
    positivity
  have hint : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun u => psiT t u * Real.cosh (y * u)) (Ioi 0) := by
    intro t ht
    have := ((adm_psiT_vendored t).mul_cosh_vendored y).2 0
    refine this.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact abs_of_nonneg (hnn t ht u hu)
  refine setIntegral_mono_on (hint 0 le_rfl) (hint s hs) measurableSet_Ioi (fun u hu => ?_)
  have hu : (0 : ℝ) < u := hu
  unfold psiT
  have hΦ := Phi_nonneg_vendored hu.le
  have : Real.exp (0 * u ^ 2) ≤ Real.exp (s * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hc := Real.cosh_pos (y * u)
  gcongr




/-! ## Part 7. The general `t₀`: everything but the Hadamard approximation is proved

For an arbitrary start time `t₀` the only input the machinery needs from `H t₀` is `StripApprox (H t₀) δ`: `H t₀` is a locally
uniform limit of (complex multiples of) real polynomials all of whose roots lie in `|Im| ≤ δ`.  For `t₀ = 0` this is proved
above (Part 3).  For `t₀ ≠ 0` it is the Hadamard factorisation of `H t₀`, not in the repo (the repo's Hadamard is `ξ`'s). -/




theorem psi_cosh_nonneg_vendored (t y u : ℝ) (hu : 0 < u) : 0 ≤ psiT t u * Real.cosh (y * u) := by
  unfold psiT
  have := Phi_nonneg_vendored hu.le
  positivity

theorem psi_cosh_integrable_vendored (t y : ℝ) : IntegrableOn (fun u => psiT t u * Real.cosh (y * u)) (Ioi 0) := by
  have := ((adm_psiT_vendored t).mul_cosh_vendored y).2 0
  refine this.congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact abs_of_nonneg (psi_cosh_nonneg_vendored t y u hu)

theorem integral_psi_cosh_pos_vendored (t y : ℝ) : 0 < ∫ u in Ioi (0 : ℝ), psiT t u * Real.cosh (y * u) := by
  have h0 := H_imag_re_pos_vendored (le_refl (0 : ℝ)) y
  rw [H_imag_eq_vendored, Complex.ofReal_re] at h0
  have hae : ∀ t' : ℝ, 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u => psiT t' u * Real.cosh (y * u) := by
    intro t'
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u hu => psi_cosh_nonneg_vendored t' y u hu
  have h1 := (setIntegral_pos_iff_support_of_nonneg_ae (hae 0) (psi_cosh_integrable_vendored 0 y)).1 h0
  refine (setIntegral_pos_iff_support_of_nonneg_ae (hae t) (psi_cosh_integrable_vendored t y)).2 ?_
  have hsub : (Function.support fun u => psiT 0 u * Real.cosh (y * u)) ∩ Ioi 0
      ⊆ (Function.support fun u => psiT t u * Real.cosh (y * u)) ∩ Ioi 0 := by
    rintro u ⟨hu, hu0⟩
    refine ⟨?_, hu0⟩
    intro h
    apply hu
    simp only [psiT] at h ⊢
    have hc := Real.cosh_pos (y * u)
    have he0 := Real.exp_pos (0 * u ^ 2)
    have het := Real.exp_pos (t * u ^ 2)
    have : RH.Thesis.Polya.Phi u = 0 := by
      rcases mul_eq_zero.1 h with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' het.ne'
        · exact h''
      · exact absurd h' hc.ne'
    rw [this]; simp
  exact lt_of_lt_of_le h1 (measure_mono hsub)

theorem H_posImag_vendored (t : ℝ) : PosOnImagAxis (RH.Thesis.Polya.H t) := by
  intro y
  rw [H_imag_eq_vendored]
  exact ⟨by simpa using integral_psi_cosh_pos_vendored t y, by simp⟩

/-- Stage 1, for any `F` with a `StripApprox`. -/
theorem stage1_gen_vendored {F : ℂ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hA : StripApprox F δ) (hpos : PosOnImagAxis F)
    {a : ℝ} (ha : 0 < a) (N : ℕ) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hreg : ∀ w ∈ U, max (δ ^ 2 - N * a ^ 2) 0 < w.im ^ 2) {y : ℝ} (hy : I * (y : ℂ) ∈ U) :
    ∀ w ∈ U, (cosOp a)^[N] F w ≠ 0 := by
  obtain ⟨Q, κ, hQ, hconv⟩ := hA
  set G : ℕ → ℂ → ℂ := fun n z => κ n * (Q n).eval z with hG
  set Fs : ℕ → ℂ → ℂ := fun n => (cosOp a)^[N] (G n) with hFs
  have hFconv : TendstoLocallyUniformly Fs ((cosOp a)^[N] F) atTop :=
    tendstoLocallyUniformly_cosOp_iterate_vendored hconv a N
  have hFeq : ∀ n z, Fs n z = κ n * ((cosStep a)^[N] (Q n)).eval z := by
    intro n z
    rw [hFs, hG]
    simp only
    rw [cosOp_iterate_const_mul_vendored, eval_cosStep_iterate_vendored]
  refine RH.Hurwitz.hurwitz_ne_zero (F := Fs) hU hUc ?_ ?_ (hFconv.tendstoLocallyUniformlyOn) hy ?_
  · intro n
    have : Fs n = fun z => κ n * ((cosStep a)^[N] (Q n)).eval z := funext (hFeq n)
    rw [this]
    exact (Differentiable.differentiableOn (by fun_prop))
  · intro n w hw
    rw [hFeq]
    refine mul_ne_zero (hQ n).2.2.1 ?_
    intro h0
    obtain ⟨-, -, hroots⟩ := poly_strip_vendored (hQ n).1 (hQ n).2.1 hδ (hQ n).2.2.2 ha N
    have := hroots w h0
    exact absurd (hreg w hw) (not_lt.2 this)
  · have hp := posOnImagAxis_cosOp_iterate_vendored hpos a N y
    intro h0
    rw [h0] at hp
    exact absurd hp.1 (by simp)

/-- Stage 2, for any start time `t₀` with a `StripApprox (H t₀) δ`. -/
theorem stage2_gen_vendored {t₀ δ : ℝ} (hδ : 0 ≤ δ) (hA : StripApprox (RH.Thesis.Polya.H t₀) δ)
    {s : ℝ} (hs : 0 < s) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hreg : ∀ w ∈ U, max (δ ^ 2 - 2 * s) 0 < w.im ^ 2) {y : ℝ} (hy : I * (y : ℂ) ∈ U) :
    ∀ w ∈ U, RH.Thesis.Polya.H (t₀ + s) w ≠ 0 := by
  have hconv := tendstoLocallyUniformly_cosOp_H_vendored t₀ hs
  refine RH.Hurwitz.hurwitz_ne_zero
    (F := fun (k : ℕ) (z : ℂ) => (cosOp (aSeq s k))^[k + 1] (RH.Thesis.Polya.H t₀) z) hU hUc ?_ ?_
    (hconv.tendstoLocallyUniformlyOn) hy ?_
  · intro k
    exact (differentiable_cosOp_iterate_vendored (RH.Thesis.Polya.H_differentiable_vendored t₀) _ _).differentiableOn
  · intro k w hw
    refine stage1_gen_vendored hδ hA (H_posImag_vendored t₀) (aSeq_pos_vendored hs k) (k + 1) hU hUc ?_ hy w hw
    intro w' hw'
    have hN : ((k + 1 : ℕ) : ℝ) * aSeq s k ^ 2 = 2 * s := by
      rw [aSeq_sq_vendored hs.le]; push_cast; field_simp
    rw [hN]
    exact hreg w' hw'
  · have hp := H_posImag_vendored (t₀ + s) y
    intro h0
    rw [h0] at hp
    exact absurd hp.1 (by simp)

/-- **The contraction, for any start time with a `StripApprox`.** -/
theorem contraction_gen_vendored {t₀ δ : ℝ} (hδ : 0 ≤ δ) (hS : StripAt t₀ δ)
    (hA : StripApprox (RH.Thesis.Polya.H t₀) δ) {t : ℝ} (ht : t₀ ≤ t) :
    StripAt t (Real.sqrt (δ ^ 2 - 2 * (t - t₀))) := by
  rcases ht.eq_or_lt with rfl | htpos'
  · simpa [Real.sqrt_sq hδ] using hS
  have htpos : 0 < t - t₀ := sub_pos.2 htpos'
  have hH : t = t₀ + (t - t₀) := by ring
  intro z hz
  set r := Real.sqrt (δ ^ 2 - 2 * (t - t₀)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = max (δ ^ 2 - 2 * (t - t₀)) 0 := by
    rw [hr]
    rcases le_total 0 (δ ^ 2 - 2 * (t - t₀)) with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]; ring
  by_contra hcon
  push Not at hcon
  rcases lt_or_gt_of_ne (show z.im ≠ 0 by intro h0; rw [h0] at hcon; simp at hcon; linarith) with hneg | hpos
  · have hlt : z.im < -r := by
      have : r < |z.im| := hcon
      rw [abs_of_neg hneg] at this; linarith
    have key := stage2_gen_vendored hδ hA htpos (U := {w : ℂ | w.im < -r})
      (isOpen_lt Complex.continuous_im continuous_const)
      (convex_halfSpace_im_lt _).isPreconnected ?_ (y := -r - 1) ?_ z hlt
    · exact key (by rw [← hH]; exact hz)
    · intro w hw
      have hw : w.im < -r := hw
      rw [← hr2]; nlinarith
    · show (I * ((-r - 1 : ℝ) : ℂ)).im < -r
      simp
  · have hlt : r < z.im := by
      have : r < |z.im| := hcon
      rwa [abs_of_pos hpos] at this
    have key := stage2_gen_vendored hδ hA htpos (U := {w : ℂ | r < w.im})
      (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt _).isPreconnected ?_ (y := r + 1) ?_ z hlt
    · exact key (by rw [← hH]; exact hz)
    · intro w hw
      have hw : r < w.im := hw
      rw [← hr2]; nlinarith
    · show r < (I * ((r + 1 : ℝ) : ℂ)).im
      simp

/-- `RealRooted` is `StripAt` with `δ = 0`. -/
theorem realRooted_iff_stripAt_zero_vendored (t : ℝ) : RH.Thesis.Polya.RealRooted t ↔ StripAt t 0 := by
  constructor
  · intro h z hz; simp [h z hz]
  · intro h z hz
    exact abs_nonpos_iff.mp (h z hz)

/-! ## Part 8. The statements (as in `FillM13`), what is proved, and the one remaining lemma -/







/-- The strong form implies the real-rooted form (`FillM13.deBruijnStrip_of_contraction_vendored`). -/
theorem deBruijnStrip_of_contraction_vendored (hC : DeBruijnContraction) : DeBruijnStrip := by
  intro t₀ δ hδ hS t ht
  have h0 : t₀ ≤ t := by nlinarith [sq_nonneg δ]
  have := hC t₀ δ hδ hS t h0
  have hneg : δ ^ 2 - 2 * (t - t₀) ≤ 0 := by linarith
  rw [Real.sqrt_eq_zero_of_nonpos hneg] at this
  exact (realRooted_iff_stripAt_zero_vendored t).2 this




/-- **Conditional on `HadamardStripApprox`, the full `DeBruijnContraction` and `DeBruijnStrip`.** -/
theorem deBruijnContraction_of_hadamard_vendored (hH : HadamardStripApprox) : DeBruijnContraction :=
  fun t₀ δ hδ hS _ ht => contraction_gen_vendored hδ hS (hH t₀ δ hδ hS) ht

theorem deBruijnStrip_of_hadamard_vendored (hH : HadamardStripApprox) : DeBruijnStrip :=
  deBruijnStrip_of_contraction_vendored (deBruijnContraction_of_hadamard_vendored hH)

/-- **`t₀ = 0`: the Hadamard approximation, proved.**  `H 0 = Ξ/4` is a locally uniform limit of `κ_n · R_n`, `R_n` the
real polynomial with the first `n` zeros of `Ξ` as roots; all roots of `R_n` are zeros of `H 0`, so lie in `|Im| ≤ δ`. -/
theorem stripApprox_zero_vendored {δ : ℝ} (hS : StripAt 0 δ) : StripApprox (RH.Thesis.Polya.H 0) δ := by
  obtain ⟨A, B, hAB⟩ := hadamard_B_real_vendored
  have hκP := κP_tendsto A B hAB
  refine ⟨fun n => Qn n, fun n => (1 / 4 : ℂ) * zStripκ A B n, fun n => ⟨Qn_isReal_vendored n, Qn_ne_zero_vendored n, ?_,
    Qn_roots_strip_vendored hS n⟩, ?_⟩
  · exact mul_ne_zero (by norm_num) (zStripκ_ne_zero A B n)
  · have hH0 : RH.Thesis.Polya.H 0 = fun z => (1 / 4 : ℂ) * RH.Thesis.Polya.xiLine z :=
      funext RH.Thesis.Polya.H_zero_vendored
    rw [hH0]
    have h4 : TendstoLocallyUniformly (fun (n : ℕ) (z : ℂ) => (1 / 4 : ℂ) * (zStripκ A B n * aeval z (zStripP n)))
        (fun z => (1 / 4 : ℂ) * RH.Thesis.Polya.xiLine z) atTop := by
      rw [tendstoLocallyUniformly_iff_forall_isCompact] at hκP ⊢
      intro K hK
      have := hκP K hK
      rw [Metric.tendstoUniformlyOn_iff] at this ⊢
      intro ε hε
      filter_upwards [this (4 * ε) (by positivity)] with n hn z hz
      have := hn z hz
      rw [dist_eq_norm] at this ⊢
      rw [← mul_sub, norm_mul]
      have e : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [e]; linarith
    convert h4 using 3 with n z
    rw [eval_Qn_vendored]; ring

/-- **`DeBruijnContraction` at `t₀ = 0`, unconditional.** -/
theorem deBruijnContraction_at_zero_vendored : ∀ δ : ℝ, 0 ≤ δ → StripAt 0 δ → ∀ t : ℝ, 0 ≤ t →
    StripAt t (Real.sqrt (δ ^ 2 - 2 * (t - 0))) :=
  fun _ hδ hS _ ht => contraction_gen_vendored hδ hS (stripApprox_zero_vendored hS) ht

/-- **`DeBruijnStrip` at `t₀ = 0`, unconditional:** if every zero of `H 0 = Ξ/4` lies in `|Im z| ≤ δ` then `H t` is
real-rooted for every `t ≥ δ²/2`. -/
theorem deBruijnStrip_at_zero_vendored : ∀ δ : ℝ, 0 ≤ δ → StripAt 0 δ → ∀ t : ℝ, 0 + δ ^ 2 / 2 ≤ t →
    RH.Thesis.Polya.RealRooted t := by
  intro δ hδ hS t ht
  have h0 : 0 ≤ t := by nlinarith [sq_nonneg δ]
  have := contraction_gen_vendored hδ hS (stripApprox_zero_vendored hS) h0
  have hneg : δ ^ 2 - 2 * (t - 0) ≤ 0 := by linarith
  rw [Real.sqrt_eq_zero_of_nonpos hneg] at this
  exact (realRooted_iff_stripAt_zero_vendored t).2 this

/-! ## Part 6. The glue (copied from `FillM13` Part 2, now unconditional) -/

/-- `H 0 z = 0 ↔ ½ + i z` is a nontrivial zero of ζ. -/
theorem H_zero_eq_zero_iff_vendored (z : ℂ) :
    RH.Thesis.Polya.H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1 / 2 + I * z) := by
  rw [RH.Thesis.Polya.H_zero z, mul_eq_zero, RH.Thesis.Polya.xiLine_eq_xi, RH.Thesis.Xi.xi_zero_iff]
  simp

/-- A zero-free `Re s > θ` puts every nontrivial zero within `θ − ½` of the critical line (functional equation). -/
theorem near_line_of_zero_free_vendored {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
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

/-- **Zero-free `Re s > θ` ⇒ the zeros of `H 0` lie in the strip `|Im z| ≤ θ − ½`.** -/
theorem stripAt_zero_of_zero_free_vendored {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    StripAt 0 (θ - 1 / 2) := by
  intro z hz
  have h := near_line_of_zero_free_vendored hzf ((H_zero_eq_zero_iff_vendored z).1 hz)
  have hre : (1 / 2 + I * z : ℂ).re = 1 / 2 - z.im := by simp; ring
  rw [hre] at h
  have : (1 / 2 - z.im - 1 / 2) = -z.im := by ring
  rwa [this, abs_neg] at h

/-- **The glue, unconditional.**  A zero-free half-plane `Re s > θ` (`θ ≥ ½`) makes `H t` real-rooted for every
`t ≥ (θ − ½)²/2`. -/
theorem realRooted_of_zero_free_vendored {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, (θ - 1 / 2) ^ 2 / 2 ≤ t → RH.Thesis.Polya.RealRooted t := fun t ht =>
  deBruijnStrip_at_zero_vendored (θ - 1 / 2) (by linarith) (stripAt_zero_of_zero_free_vendored hzf) t (by simpa using ht)

/-- **de Bruijn's 1950 bound, in the thesis normalisation, unconditionally:** `H t` is real-rooted for every `t ≥ 1/8`
(Mathlib's `ζ ≠ 0` on `Re s > 1`; `1/8 = (1 − ½)²/2`; in the classical normalisation `Λ ≤ 1/2`). -/
theorem realRooted_of_eighth_vendored : ∀ t : ℝ, 1 / 8 ≤ t → RH.Thesis.Polya.RealRooted t := by
  intro t ht
  refine realRooted_of_zero_free_vendored (θ := 1) (by norm_num) (fun s hs => riemannZeta_ne_zero_of_one_lt_re hs) t ?_
  norm_num; linarith

/-- The same through OpenAI's `7/8`: `H t` is real-rooted for `t ≥ 9/128` given the `7/8` zero-free hypothesis. -/
theorem realRooted_of_sevenEighths_vendored (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, 9 / 128 ≤ t → RH.Thesis.Polya.RealRooted t := by
  intro t ht
  refine realRooted_of_zero_free_vendored (θ := 7 / 8) (by norm_num) hzf t ?_
  norm_num; linarith

/-- **The bootstrap along the flow, unconditional** (`FillM13.stripAt_of_zero_free_vendored`): `Re s > θ` zero-free gives, for every
`t ≥ 0`, `StripAt t √((θ − ½)² − 2t)`. -/
theorem stripAt_of_zero_free_vendored {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : StripAt t (Real.sqrt ((θ - 1 / 2) ^ 2 - 2 * t)) := by
  have := deBruijnContraction_at_zero_vendored (θ - 1 / 2) (by linarith) (stripAt_zero_of_zero_free_vendored hzf) t ht
  simpa using this

/-- For `t₀ ≥ 1/8` the strip theorem is already a consequence of `realRooted_of_eighth_vendored`. -/
theorem deBruijnStrip_of_ge_eighth_vendored {t₀ δ : ℝ} (h : 1 / 8 ≤ t₀) :
    ∀ t : ℝ, t₀ + δ ^ 2 / 2 ≤ t → RH.Thesis.Polya.RealRooted t :=
  fun t ht => realRooted_of_eighth_vendored t (by nlinarith [sq_nonneg δ])

end Assembly

end RH.Plans.FillDeBruijn

/-! ## Wiring: `FillDeBruijn`'s proofs discharge `FillM13`'s named hypotheses at `t₀ = 0` -/

namespace RH.Plans.FillM13
open RH.Thesis.Polya

/-- **`DeBruijnTransfer`, filled**: a strip at `t = 0` gives real-rootedness from `δ²/2` on. -/
theorem deBruijnTransfer_filled_vendored (δ : ℝ) (hδ : 0 ≤ δ) (hS : StripAt 0 δ) :
    ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t := fun t ht =>
  RH.Plans.FillDeBruijn.deBruijnStrip_at_zero_vendored δ hδ hS t (by simpa using ht)

/-- **`Λ ≤ (θ − ½)²/2` from any zero-free half-plane**, with no named hypothesis. -/
theorem lambdaT_le_of_zero_free_filled_vendored {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) : LambdaT ≤ (θ - 1 / 2) ^ 2 / 2 :=
  csInf_le bddBelow_realRooted_vendored (RH.Plans.FillDeBruijn.realRooted_of_zero_free_vendored hθ hzf _ le_rfl)

/-- **de Bruijn 1950, in Lean, unconditional**: `Λ_thesis ≤ 1/8` (`Λ_CNV ≤ 1/2`). -/
theorem lambdaT_le_eighth_filled_vendored : LambdaT ≤ 1 / 8 :=
  csInf_le bddBelow_realRooted_vendored (RH.Plans.FillDeBruijn.realRooted_of_eighth_vendored _ le_rfl)

/-- **With a `7/8` zero-free strip**: `Λ_thesis ≤ 9/128`. -/
theorem lambdaT_le_of_sevenEighths_filled_vendored (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    LambdaT ≤ 9 / 128 := by
  have := lambdaT_le_of_zero_free_filled_vendored (θ := 7 / 8) (by norm_num) hzf
  norm_num at this ⊢; linarith

/-- **The squeeze in de Bruijn's coordinate**: `0 ≤ Λ ≤ (θ − ½)²/2`; at `θ = ½` this is `Λ = 0`, i.e. RH. -/
theorem lambdaT_squeeze_vendored {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    0 ≤ LambdaT ∧ LambdaT ≤ (θ - 1 / 2) ^ 2 / 2 :=
  ⟨lambdaT_nonneg_vendored, lambdaT_le_of_zero_free_filled_vendored hθ hzf⟩

end RH.Plans.FillM13

end RH.Hammer.DeBruijnWired
