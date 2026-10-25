import Mathlib
import BrandtBridge.ArgumentPrinciple
import BrandtBridge.LevelExplicitEdges

/-!
# L3c: the finite-height explicit formula for the level (2026-10-24)

Port of `openai-math/lean/OAI/Bridge/BrandtProbe/LevelExplicit.lean` to the Mathlib-only tree (2026-10-25).
OpenAI's `StripLevel η` is the clean `StripLevel Tg` (`Tg : StripTarget`; the name `T` is kept for the box height). OpenAI's import of `OAI.Bridge.VisibleZeros` is dropped: no
code here uses it (`VisibleZeros.LevelZeroSum` and `vis_complete` appear only in the docstrings of this header and
of `Qlevel`, kept as written).

`Λ = L.Lam` is entire, not identically zero (`Lam_differentiable`, `Lam_not_identically_zero`), so
`ArgumentPrinciple.rectIntegral_mul_logDeriv_entire` applies on the rectangle with lower-left corner
`a − T·I` and upper-right corner `b + T·I` (`llc a T`, `urc b T`; `rectIntegral` runs counter-clockwise).

**Sign conventions (checked by Lean).** With `z = a − T·I`, `w = b + T·I`,
`rectIntegral f z w = ∫_a^b f(x − iT) dx − ∫_a^b f(x + iT) dx + i ∫_{−T}^{T} f(b + iy) dy − i ∫_{−T}^{T} f(a + iy) dy`,
that is: bottom edge `+`, top edge `−`, right edge `+ i·`, left edge `− i·` (so the edges are traversed
counter-clockwise: bottom left→right, right bottom→top, top right→left, left top→bottom). In terms of `hEdge`
(`hEdge L a b T' h = ∫_a^b h(x + iT')·(Λ'/Λ)(x + iT') dx`) this reads
`hEdge L a b (−T) h − hEdge L a b T h + i·(right) − i·(left)`.

**What the three theorems say.**
* `level_explicit_formula`: `2πi Σ_{ρ ∈ zerosIn} m_ρ h(ρ) = ∮ h·Λ'/Λ`.
* `level_explicit_formula_edges`: the same with the right edge rewritten by `logDeriv_Lam_right`
  (`Λ'/Λ = log(√q/2π) + ψ − Σ Λ_a(n)n^{−s}`, valid at `Re = b > 9/2`) and the left edge by the swap
  `logDeriv_Lam_left_swap` (`Λ'/Λ(s) = −(Λ_D)'/Λ_D(2 − s)`, valid for all `s`).
* `level_explicit_formula_edges_conductor`: the left edge in explicit conductor form via `logDeriv_Lam_left`
  under the pointwise `FreeItems` hypotheses.

**Zero-freeness of the boundary.** The right edge (`Re s = b ≥ 7/2`) is zero-free by `Lam_ne_zero_of_large_re`
(`boundary_zero_free`). The left edge is **not** automatic: `Λ(s) = −Λ_D(2 − s)` and `Λ_D = completed D coeff q`
is the dual series, whose coefficients only satisfy `|D n| ≤ 6 n^{3/2}`, so there is no analogue of
`Lam_ne_zero_of_large_re` (the bound `|LSeries − 6| < 6` is for `coeff`, not for `D`). Hence the zero-freeness
of `Λ` on the segment `Re s = a, |Im s| ≤ T` is an explicit hypothesis `hleft`. (It holds for `a` negative
enough, since `1 + R(w) → 1` as `Re w → ∞`; that estimate is not proved here.) The horizontal edges are
zero-free at heights given by `exists_rect_boundary_zero_free` (`hhor`).

**Section 3** gives the finite-height *window form* of the level, `Qlevel`, and proves that it is the zero sum
(`Qlevel_eq_zero_sum`), the finite-level analogue of `Σ_ρ |φ̂(γ)|²`; see the docstring of `Qlevel` for the
centring and for what is needed to make it a `VisibleZeros.LevelZeroSum` for the symmetric levels `Ξ_k`.
-/

namespace BrandtBridge

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace Bridge.CMStrip
open Bridge.WeilWindow Bridge.CMWindow Theta
open BrandtBridge.Bridge.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 1. The rectangle and its zeros -/

/-- Lower-left corner `a − T·I` of the rectangle `[a,b] × [−T,T]`. -/
def llc (a T : ℝ) : ℂ := (a : ℂ) - (T : ℂ) * I

/-- Upper-right corner `b + T·I`. -/
def urc (b T : ℝ) : ℂ := (b : ℂ) + (T : ℂ) * I

@[simp] lemma llc_re (a T : ℝ) : (llc a T).re = a := by simp [llc]
@[simp] lemma llc_im (a T : ℝ) : (llc a T).im = -T := by simp [llc]
@[simp] lemma urc_re (b T : ℝ) : (urc b T).re = b := by simp [urc]
@[simp] lemma urc_im (b T : ℝ) : (urc b T).im = T := by simp [urc]

/-- The finite set of zeros of `Λ` in the closed rectangle `[a,b] × [−T,T]` (`finite_zeros_rect`). -/
def zerosIn (a b T : ℝ) : Finset ℂ :=
  (finite_zeros_rect (Lam_differentiable L) (Lam_not_identically_zero L) (llc a T) (urc b T)).toFinset

lemma mem_zerosIn {a b T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosIn L a b T ↔ ρ ∈ rect (llc a T) (urc b T) ∧ L.Lam ρ = 0 := by
  simp [zerosIn]

lemma mem_zerosIn_iff {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {ρ : ℂ} :
    ρ ∈ zerosIn L a b T ↔ (a ≤ ρ.re ∧ ρ.re ≤ b ∧ |ρ.im| ≤ T) ∧ L.Lam ρ = 0 := by
  rw [mem_zerosIn]
  simp only [rect, Complex.mem_reProdIm, llc_re, llc_im, urc_re, urc_im,
    Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -T ≤ T), Set.mem_Icc, abs_le]
  tauto

/-- **The boundary of the rectangle is zero-free**, given zero-freeness on the horizontal segments and on the
left segment (the right edge `Re s = b ≥ 7/2` is automatic). -/
theorem boundary_zero_free {a b T : ℝ} (hab : a ≤ b) (hb : 7 / 2 ≤ b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0) :
    ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0 := by
  intro s ⟨hsR, hsO⟩
  have hTT : -T ≤ T := by linarith
  simp only [rect, Complex.mem_reProdIm, llc_re, llc_im, urc_re, urc_im, Set.uIcc_of_le hab,
    Set.uIcc_of_le hTT, Set.mem_Icc] at hsR
  rw [openRect_eq (by simpa using hab) (by simpa using hTT)] at hsO
  simp only [llc_re, llc_im, urc_re, urc_im, Complex.mem_reProdIm, Set.mem_Ioo, not_and_or, not_lt] at hsO
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsR
  have habs : |s.im| ≤ T := abs_le.2 ⟨h3, h4⟩
  rcases hsO with (h | h) | (h | h)
  · exact hleft s (le_antisymm h h1) habs
  · exact L.Lam_ne_zero_of_large_re (by rw [le_antisymm h2 h]; exact hb)
  · exact hhor s h1 h2 (by rw [abs_of_nonpos (by linarith)]; linarith)
  · exact hhor s h1 h2 (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- **The level's explicit formula at finite height.** For `h` differentiable on the closed rectangle
`[a,b] × [−T,T]` and `Λ ≠ 0` on its boundary,
`2πi · Σ_{ρ ∈ zerosIn} m_ρ h(ρ) = ∮_{∂R} h · Λ'/Λ` (`rectIntegral`, counter-clockwise). -/
theorem level_explicit_formula {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      rectIntegral (fun s => h s * logDeriv L.Lam s) (llc a T) (urc b T) :=
  (rectIntegral_mul_logDeriv_entire (Lam_differentiable L) (Lam_not_identically_zero L)
    (by simpa using hab) (by simpa using (by linarith : -T ≤ T)) hbd hh).symm

/-- **Simple zeros.** If all zeros in the rectangle are simple the multiplicities drop out. -/
theorem level_explicit_formula_simple {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x)
    (hsimple : ∀ ρ ∈ zerosIn L a b T, analyticOrderNatAt L.Lam ρ = 1) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, h ρ =
      rectIntegral (fun s => h s * logDeriv L.Lam s) (llc a T) (urc b T) := by
  rw [← level_explicit_formula L hab hT hbd hh]
  congr 1
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [hsimple ρ hρ]; simp

/-- **The four edges of `rectIntegral`** for `h · Λ'/Λ`, in the `hEdge` form, before any rewriting of the vertical
edges: bottom `hEdge (−T)`, minus top `hEdge T`, plus `i ·` right, minus `i ·` left. -/
theorem rectIntegral_Lam_edges (a b T : ℝ) (h : ℂ → ℂ) :
    rectIntegral (fun s => h s * logDeriv L.Lam s) (llc a T) (urc b T) =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) * logDeriv L.Lam ((b : ℂ) + y * I))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) * logDeriv L.Lam ((a : ℂ) + y * I)) := by
  simp only [rectIntegral, hEdge, llc_re, llc_im, urc_re, urc_im, smul_eq_mul]

/-- **Edge-split form of the level's explicit formula (swap form on the left).**
`2πi Σ_ρ m_ρ h(ρ) = hEdge(−T) − hEdge(T)
  + i ∫_{−T}^{T} h(b+iy)·[log(√q/2π) + ψ(b+iy) − Σ Λ_a(n)n^{−(b+iy)}] dy
  − i ∫_{−T}^{T} h(a+iy)·(−(Λ_D)'/Λ_D(2−(a+iy))) dy`. -/
theorem level_explicit_formula_edges {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I)))) := by
  rw [level_explicit_formula L hab hT (boundary_zero_free L hab (by linarith) hT hhor hleft) hh,
    rectIntegral_Lam_edges]
  have eR : (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) * logDeriv L.Lam ((b : ℂ) + y * I)) =
      ∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
        (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
          - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [logDeriv_Lam_right L (by simpa using hb)]
  have eL : (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) * logDeriv L.Lam ((a : ℂ) + y * I)) =
      ∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
        (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I))) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [logDeriv_Lam_left_swap L]
  rw [eR, eL]

/-- **Edge-split form with the left edge in explicit conductor form** (`logDeriv_Lam_left`), under the pointwise
`FreeItems` hypotheses at every point `a + iy`, `y ∈ [−T,T]` of the left edge:
`Λ'/Λ(s) = log(√q/2π) − log((q/N₀)/4π²) − ψ(2−s) − (1+R)'/(1+R)(2−s)`. -/
theorem level_explicit_formula_edges_conductor {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (ha : a < -1 / 2) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x)
    (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) (hD : ∀ n < N₀, L.D n = 0)
    (hΓ : ∀ y ∈ Set.uIcc (-T) T, Complex.Gamma ((a : ℂ) + y * I) ≠ 0)
    (hΓ2 : ∀ y ∈ Set.uIcc (-T) T, Complex.Gamma (2 - ((a : ℂ) + y * I)) ≠ 0)
    (hR : ∀ y ∈ Set.uIcc (-T) T, 1 + R L N₀ (2 - ((a : ℂ) + y * I)) ≠ 0)
    (hRd : ∀ y ∈ Set.uIcc (-T) T,
      DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - ((a : ℂ) + y * I))) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ))
              - Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)
              - logDeriv Complex.Gamma (2 - ((a : ℂ) + y * I))
              - logDeriv (fun w => 1 + R L N₀ w) (2 - ((a : ℂ) + y * I)))) := by
  rw [level_explicit_formula_edges L hab hb hT hhor hleft hh]
  congr 1
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [← logDeriv_Lam_left_swap L, logDeriv_Lam_left L N₀ hN₀ hD (by simpa using ha) (hΓ y hy) (hΓ2 y hy)
    (hR y hy) (hRd y hy)]

/-- Simple-zero version of the edge-split formula. -/
theorem level_explicit_formula_edges_simple {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x)
    (hsimple : ∀ ρ ∈ zerosIn L a b T, analyticOrderNatAt L.Lam ρ = 1) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I)))) := by
  rw [← level_explicit_formula_edges L hab hb hT hhor hleft hh]
  congr 1
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [hsimple ρ hρ]; simp

/-- **Existence of the window.** For `a ≤ b` with `9/2 < b` and every `T₀` there is `T ∈ [T₀, T₀+1]` with `Λ ≠ 0` on
both horizontal segments (`exists_rect_boundary_zero_free`); with `hleft` this is exactly the hypothesis package of
the theorems above. -/
theorem exists_window (a b T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0 :=
  exists_rect_boundary_zero_free L a b T₀

/-! ### 3. The window form of the level at finite height -/

/-- The reflected transform `Φ^*(w) = conj (Φ (conj w))`; entire if `Φ` is. -/
def reflectFn (Φ : ℂ → ℂ) : ℂ → ℂ := fun w => starRingEnd ℂ (Φ (starRingEnd ℂ w))

lemma reflectFn_differentiable {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) : Differentiable ℂ (reflectFn Φ) := by
  intro w
  have h1 := (hΦ (starRingEnd ℂ w)).conj_conj
  rw [Complex.conj_conj] at h1
  exact h1

/-- **The pairing `h_{Φ,Ψ}`**, centred at the level's line `Re s = 1`: with `γ = (s − 1)/i`,
`h_{Φ,Ψ}(s) = conj(Φ(conj γ)) · Ψ(γ)`. At a zero `ρ = 1 + iγ` with real `γ` the value is `conj(Φ γ) Ψ γ`
(`hPair_line`). Here `Φ, Ψ` are the transforms `φ̂, ψ̂` of the test functions, as entire functions of `γ`. -/
def hPair (Φ Ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  reflectFn Φ ((s - 1) / I) * Ψ ((s - 1) / I)

lemma hPair_differentiable {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Differentiable ℂ (hPair Φ Ψ) := by
  have hw : Differentiable ℂ (fun s : ℂ => (s - 1) / I) := by fun_prop
  exact ((reflectFn_differentiable hΦ).comp hw).mul (hΨ.comp hw)

lemma hPair_line (Φ Ψ : ℂ → ℂ) (γ : ℝ) :
    hPair Φ Ψ (1 + (γ : ℂ) * I) = starRingEnd ℂ (Φ γ) * Ψ γ := by
  have h1 : ((1 + (γ : ℂ) * I) - 1) / I = (γ : ℂ) := by
    field_simp; ring
  simp [hPair, reflectFn, Complex.conj_ofReal]

/-- At a point of the line `Re ρ = 1` the pairing is `conj(Φ(Im ρ)) Ψ(Im ρ)`. -/
lemma hPair_of_re_eq_one (Φ Ψ : ℂ → ℂ) {ρ : ℂ} (hρ : ρ.re = 1) :
    hPair Φ Ψ ρ = starRingEnd ℂ (Φ ρ.im) * Ψ ρ.im := by
  have : ρ = 1 + (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [hρ]
  conv_lhs => rw [this]
  exact hPair_line Φ Ψ ρ.im

/-- **The finite-height window form of the level**, on a pair of test-function transforms `Φ = φ̂`, `Ψ = ψ̂`:
`Qlevel L a b T Φ Ψ = (2πi)⁻¹ ∮_{∂([a,b]×[−T,T])} h_{Φ,Ψ}(s) · Λ'/Λ(s) ds`, with `h_{Φ,Ψ} = hPair Φ Ψ`
centred at the level's line `Re s = 1` (the level is `Λ(s) = −Λ_D(2−s)`, so its functional equation fixes `Re s = 1`
and pairs `s ↔ 2 − s`, not `s ↔ 1 − s̄`).

*Why this is not a `VisibleZeros.LevelZeroSum`.* `LevelZeroSum Ξ H V` is built for a **symmetric** level: its
explicit formula pairs the zero `s` with `1 − s̄` (`conj (ev (1 − s̄) u) * ev s v`, `hpartner : Ξ s = 0 → Ξ (1 − s̄) = 0`
from `sym` and `real_coeffs`). `L.Lam` has complex coefficients and is only `s ↔ 2 − s` self-dual, so its zeros
need not be closed under `s ↦ 2 − s̄`; here the pairing in `Qlevel` is `conj(Φ(conj γ)) · Ψ(γ)` with
`γ = (ρ − 1)/i`, which is the sesquilinear pairing for *all* zeros and reduces to `conj(Φ γ) Ψ γ` exactly on `Re ρ = 1`.

*What would make it a `LevelZeroSum` (next file, not proved here).* Redo `level_explicit_formula` and `Qlevel_eq_zero_sum`
with the symmetric photon level `Ξ_k` of `SymmetricLevels.lean` in place of `L.Lam`, the centre `½` instead of `1`
(`γ = (s − ½)/i`, `ev s φ = φ̂((s − ½)/i)`), so that `sym` and `real_coeffs` give `Ξ s = 0 → Ξ (1 − s̄) = 0` and the
term of the zero `s` is `conj(ev (1 − s̄) u) · ev s v`; `vis = zerosIn` (with `vis_complete` the `zerosIn` membership
`mem_zerosIn_iff`), `pole` the contribution of the pole of `Ξ_k'/Ξ_k`-edge data at `s = 0, 1`, and `tail` the
horizontal edges `hEdge (±T)` plus the vertical edges bounded by `ε` times the energy; `explicit` is then exactly
`Qlevel_eq_zero_sum` for `Ξ_k` plus the edge identities of `level_explicit_formula_edges`. -/
def Qlevel (a b T : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ * rectIntegral (fun s => hPair Φ Ψ s * logDeriv L.Lam s) (llc a T) (urc b T)

private lemma two_pi_I_ne : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- **The level's window form at finite height IS the zero sum.**
`Qlevel = Σ_{ρ ∈ zerosIn} m_ρ · conj(Φ(conj γ_ρ)) · Ψ(γ_ρ)`, `γ_ρ = (ρ − 1)/i`: the finite-level analogue of
`Σ_ρ conj(φ̂(γ)) ψ̂(γ)` (and of `Σ_ρ |φ̂(γ)|²` for `Φ = Ψ`). -/
theorem Qlevel_eq_zero_sum {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Qlevel L a b T Φ Ψ =
      ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (starRingEnd ℂ ((ρ - 1) / I))) * Ψ ((ρ - 1) / I)) := by
  unfold Qlevel
  rw [← level_explicit_formula L hab hT hbd
    (fun x _ => (hPair_differentiable hΦ hΨ) x), ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]
  rfl

/-- If every zero in the window lies on the level's line `Re ρ = 1`, the terms are `conj(Φ γ) Ψ γ`, `γ = Im ρ`. -/
theorem Qlevel_eq_zero_sum_online {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ)
    (hline : ∀ ρ ∈ zerosIn L a b T, ρ.re = 1) :
    Qlevel L a b T Φ Ψ =
      ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (ρ.im : ℂ)) * Ψ (ρ.im : ℂ)) := by
  rw [Qlevel_eq_zero_sum L hab hT hbd hΦ hΨ]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have h1 := hPair_of_re_eq_one Φ Ψ (hline ρ hρ)
  unfold hPair reflectFn at h1
  show _ * (_ * _) = _ * (_ * _)
  rw [h1]

/-- **Positivity on the line.** If all zeros in the window are on `Re ρ = 1`, the diagonal `Φ = Ψ` window form
is real and nonnegative: `Σ_ρ m_ρ |Φ(Im ρ)|²`. -/
theorem Qlevel_self_re_nonneg {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hline : ∀ ρ ∈ zerosIn L a b T, ρ.re = 1) :
    Qlevel L a b T Φ Φ =
      ((∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℝ) *
        Complex.normSq (Φ (ρ.im : ℂ)) : ℝ) : ℂ) ∧
    0 ≤ ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℝ) * Complex.normSq (Φ (ρ.im : ℂ)) := by
  refine ⟨?_, Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)⟩
  rw [Qlevel_eq_zero_sum_online L hab hT hbd hΦ hΦ hline]
  push_cast
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]

/-- **Edge form of the window form**: `Qlevel` as `(2πi)⁻¹ ·` (the four edges) with the vertical edges rewritten by
`logDeriv_Lam_right` and `logDeriv_Lam_left_swap`. -/
theorem Qlevel_edges {a b T : ℝ} (hab : a ≤ b) (hb : 9 / 2 < b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Qlevel L a b T Φ Ψ = (2 * π * I)⁻¹ *
      (hEdge L a b (-T) (hPair Φ Ψ) - hEdge L a b T (hPair Φ Ψ)
        + I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I))))) := by
  have hbd := boundary_zero_free L hab (by linarith) hT hhor hleft
  have key := level_explicit_formula_edges L (h := hPair Φ Ψ) hab hb hT hhor hleft
    (fun x _ => (hPair_differentiable hΦ hΨ) x)
  unfold Qlevel
  congr 1
  rw [← key]
  exact (level_explicit_formula L hab hT hbd (fun x _ => (hPair_differentiable hΦ hΨ) x)).symm

end StripLevel

end Bridge.CMStrip
end
end BrandtBridge

#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.mem_zerosIn_iff
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.boundary_zero_free
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula_simple
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.rectIntegral_Lam_edges
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula_edges
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula_edges_conductor
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula_edges_simple
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.hPair_differentiable
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.hPair_line
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.Qlevel_eq_zero_sum
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.Qlevel_eq_zero_sum_online
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.Qlevel_self_re_nonneg
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.Qlevel_edges
