-- VENDORED from intake/raw/plans_2026-11-01/debruijn/Connect.lean@69e63f27 (whole file, sealed as it is; source sha256 a3117b64bb5e22964e5dd45d5daa72c35da3faeefd3b00ddec524c876ab90eb7): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Thesis_Polya_H_zero
import Theorems.Thm_RH_Thesis_Polya_xiLine_eq_xi
import Theorems.Thm_RH_Thesis_Polya_rh_of_realRooted_near_zero
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Definitions.Def_RH_Thesis_Polya
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Connecting the ported zero-strip ladder to the sealed Pólya heat flow (rh-lean intake, 2026-11-01)

Sealed inputs only (unit 26 `RH.Thesis.Polya`: `H`, `RealRooted`, `H_zero`, `xiLine_eq_xi`, `rh_of_realRooted_near_zero`;
unit 11 `xi_zero_iff`).  `DeBruijnLadder.lean` (same folder) is Pure Mathlib, so the two statements about nontrivial
zeros are restated here (and the only gluing fact needed is `near_line_of_zero_free`, whose proof is re-run on
`RH.Thesis.IsNontrivialZero`, which is defeq to the ladder's copy).

* `H_zero_eq_zero_iff`        : `H 0 z = 0 ↔ IsNontrivialZero (1/2 + I z)`.
* `stripAt_zero_of_zero_free` : ζ ≠ 0 on `Re s > θ`  ⇒  every zero of `H 0` has `|Im z| ≤ θ - 1/2`.
* `realRooted_zero_iff_rh`    : `RealRooted 0 ↔ RiemannHypothesis`  (the sealed direction at `t = 0`, plus its converse).
* `DeBruijnTransfer`          : de Bruijn's theorem as a NAMED HYPOTHESIS (a `Prop` def; not proved here, not ported).
-/

namespace RH.Bridge.DeBruijn

open Complex RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- `H 0 z = 0 ↔ 1/2 + i z` is a nontrivial zero of ζ. -/
theorem H_zero_eq_zero_iff (z : ℂ) :
    H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1 / 2 + I * z) := by
  rw [RH.Thesis.Polya.H_zero z, mul_eq_zero, RH.Thesis.Polya.xiLine_eq_xi,
    RH.Thesis.Xi.xi_zero_iff]
  simp

/-- The ladder's `near_line_of_zero_free`, on the sealed `RH.Thesis.IsNontrivialZero`
(same proof; `RH.Bridge.DeBruijn.IsNontrivialZero` is defeq). -/
theorem near_line_of_zero_free' {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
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

/-- **Zero-free `Re s > θ` ⇒ the zeros of `H 0` lie in the strip `|Im z| ≤ θ - 1/2`.**  (`Re (1/2 + i z) = 1/2 - Im z`.) -/
theorem stripAt_zero_of_zero_free {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
    {z : ℂ} (hz : H 0 z = 0) : |z.im| ≤ θ - 1 / 2 := by
  have h := near_line_of_zero_free' hzf ((H_zero_eq_zero_iff z).1 hz)
  have hre : (1 / 2 + I * z : ℂ).re = 1 / 2 - z.im := by simp; ring
  rw [hre] at h
  have : (1 / 2 - z.im - 1 / 2) = -z.im := by ring
  rwa [this, abs_neg] at h

/-- The same with OpenAI's `7/8` as the hypothesis: zeros of `H 0` have `|Im z| ≤ 3/8`. -/
theorem stripAt_zero_of_sevenEighths (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0)
    {z : ℂ} (hz : H 0 z = 0) : |z.im| ≤ 3 / 8 := by
  have := stripAt_zero_of_zero_free hzf hz
  linarith

/-- The zero strip of the flow at time `t`: every zero of `H t` has `|Im z| ≤ δ`. -/
def StripAt (t δ : ℝ) : Prop := ∀ z : ℂ, H t z = 0 → |z.im| ≤ δ

theorem realRooted_iff_stripAt_zero (t : ℝ) : RealRooted t ↔ StripAt t 0 := by
  constructor
  · intro h z hz; simp [h z hz]
  · intro h z hz
    have := h z hz
    exact abs_nonpos_iff.mp this

theorem stripAt_zero_of_zero_free' {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    StripAt 0 (θ - 1 / 2) := fun _ hz => stripAt_zero_of_zero_free hzf hz

/-- **`H 0` is real-rooted iff RH.**  (⇐: a zero of `H 0` is a nontrivial zero `1/2 + i z`, RH puts it on `Re = 1/2`, i.e. `Im z = 0`.
⇒: the sealed `rh_of_realRooted_near_zero` with `t = 0`.) -/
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

/-- **de Bruijn's theorem, as a hypothesis (thesis normalisation of `H`: `e^{t u²} Φ(u) cos(z u)`, `Φ(u) = Φ_CNV(u/2)`).**
If the zeros of `H 0 = Ξ/4` lie in `|Im z| ≤ δ`, then `H t` is real-rooted for every `t ≥ δ²/2`.
(Hand-rescaling of the classical statement `t_cl ≥ b²/2` with `t_cl = 4t`, `b = 2δ`; with the free strip `δ = 1/2` this is the
`t ≥ 1/8` of the thesis's `deBruijnLargeTime_sharp`.)  NOT proved and NOT ported: the thesis's `NewmanGeneral` /
`DeBruijnStrip` closure carries `scaffold_*` axioms. -/
def DeBruijnTransfer (δ : ℝ) : Prop := StripAt 0 δ → ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t

/-- **Conditional ladder into the flow:** zero-free `Re s > θ` plus de Bruijn's transfer at `θ - 1/2` gives real-rootedness of
`H t` for all `t ≥ (θ - 1/2)²/2`. -/
theorem realRooted_of_zero_free_of_transfer {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
    (hT : DeBruijnTransfer (θ - 1 / 2)) :
    ∀ t : ℝ, (θ - 1 / 2) ^ 2 / 2 ≤ t → RealRooted t :=
  hT (stripAt_zero_of_zero_free' hzf)

/-- OpenAI's `7/8` into the flow: `Λ ≤ 9/128` (thesis normalisation) given the transfer at `3/8`. -/
theorem realRooted_of_sevenEighths_of_transfer (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0)
    (hT : DeBruijnTransfer (3 / 8)) : ∀ t : ℝ, 9 / 128 ≤ t → RealRooted t := by
  have := realRooted_of_zero_free_of_transfer (θ := 7 / 8) hzf (by norm_num; exact hT)
  intro t ht
  exact this t (by norm_num; linarith)

end RH.Bridge.DeBruijn

#print axioms RH.Bridge.DeBruijn.H_zero_eq_zero_iff
#print axioms RH.Bridge.DeBruijn.stripAt_zero_of_zero_free
#print axioms RH.Bridge.DeBruijn.realRooted_iff_stripAt_zero
#print axioms RH.Bridge.DeBruijn.realRooted_zero_iff_rh
#print axioms RH.Bridge.DeBruijn.realRooted_of_zero_free_of_transfer
#print axioms RH.Bridge.DeBruijn.realRooted_of_sevenEighths_of_transfer
