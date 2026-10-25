import OAI.Bridge.BrandtProbe.LevelExplicit
import OAI.Bridge.SymmetricLevels

/-!
# L3d: the symmetric photon levels `Ξ_k` as a `LevelZeroSum` (2026-10-24)

The chain. `ArgumentPrinciple.rectIntegral_mul_logDeriv_entire` (argument principle on a rectangle for an entire
`f ≢ 0`, `f ≠ 0` on the boundary) is applied in `LevelExplicit` to the non-self-dual level `Λ_S` (`Qlevel`,
`Qlevel_eq_zero_sum`, pairing centred at `Re s = 1`). Here it is applied to the **symmetric** level `Ξ_k` of a
`SymmetricLevelTower`, with the pairing centred at `Re s = ½`:

* `hPairHalf Φ Ψ s = conj (Φ (conj γ)) · Ψ γ`, `γ = (s − ½)/i`. At `s = ½ + iγ`, `γ` real, this is `conj(Φ γ) Ψ γ`
  (`hPairHalf_line`), and for every `s` it is `conj (evAt Φ (1 − s̄)) · evAt Ψ s` with `evAt Φ s := Φ((s − ½)/i)`
  (`hPairHalf_partner`): exactly the term `conj (ev (1 − s̄) u) * ev s v` of `VisibleZeros.LevelZeroSum.explicit`.
* `QΞ T k a b T₀ Φ Ψ = (2πi)⁻¹ ∮_{∂([a,b]×[−T₀,T₀])} hPairHalf Φ Ψ · Ξ_k'/Ξ_k` and
  `QΞ_eq_zero_sum`: it is the sum over the zeros of `Ξ_k` in the rectangle of
  `m_ρ · conj(Φ(conj γ_ρ)) Ψ(γ_ρ)`.
* `levelZeroSumΞ`: for a finite family `Φ : Fin m → ℂ → ℂ` of entire transforms (coefficient space `Fin m → ℂ`,
  `ev s u = (Σ uᵢ Φᵢ)((s − ½)/i)`) a `LevelZeroSum (T.Ξ k) T₀ (Fin m → ℂ)` whose `vis` is *all* zeros of the rectangle.
* `visible_on_line_of_κ`: the per-level certificate statement: if the form has no negative plane, every zero of
  `Ξ_k` with `|Im| < T₀` is on `Re = ½` (apply `VisibleZeros.visible_on_line_of_noNegPlane`).

## Two findings that shape the statements (please read)

**(1) `Ξ_k` is taken entire (route (ii)); `hent : Differentiable ℂ (T.Ξ k)` is an explicit hypothesis.** The tower
only has `analytic : DifferentiableOn ℂ (Ξ k) U` on `U = {Re s > ½}` and `sym`; since `1 ∈ U` and
`Ξ k (1 − s) = Ξ k s`, a pole at `s = 1` is already excluded by `T.analytic` (and then also at `s = 0`). So within
the tower `Ξ_k` is differentiable on `{Re s ≠ ½}` by `analytic` and `sym`, and "entire" only adds differentiability
on the line `Re s = ½`. (The *unregularised*
`½[Λ_R(s) + Λ_R(1 − s)]` of the Sage `photon_xi_count.sage` does have simple poles at `0, 1`; the tower field `Ξ k` is
the regularised level, `converges` to `g (s − 1) L E`, analytic on `U`.) If one instead wants the unregularised level,
the argument principle for `s(s−1)Ξ` gives `Q = Σ_ρ − h(0) − h(1)` with
`h(0) + h(1) = conj(A u) B v + conj(B u) A v`, `A = Φ(i/2)`, `B = Φ(−i/2)`: a rank-2 indefinite piece, which is *not*
the single square `−|pole|²` of `LevelZeroSum`. That variant is not done here.

**(2) `LevelZeroSum` cannot encode "no pole".** The field `pole : V →ₗ ℂ` enters `resolves`, which asks the family
`(ev s)_{s ∈ vis} ∪ {pole}` to be linearly independent: `pole = 0` is impossible. A pole-free entire `Ξ_k` therefore
cannot be written as `Σ_vis − |pole|² + tail` with `pole = 0`, and with `pole ≠ 0` independent from the `ev`s the
identity `Q = Σ_vis − |pole|² + tail` with `tail_le` (`ε < 1`) forces `Q` to contain the ghost. So the honest
construction takes an auxiliary **ghost functional** `P : (Fin m → ℂ) →ₗ ℂ` as data (`pole := P`) and sets
`Q u v := QΞ(Σuᵢ Φᵢ, Σvⱼ Φⱼ) − conj(P u)·P v`, `tail := 0`, `ε := 0`. The condition `hκ` is then on this *ghosted*
form (`QΞ − P*P`). This is meaningful and checkable: if `QΞ` is positive semidefinite on the span (RH for the visible
zeros) the ghosted form has exactly one negative square, hence no negative plane; if a visible off-line quadruple
exists and `P` is independent of the `ev`s, the ghosted form has a negative plane (the Sylvester argument of
`visible_on_line_of_noNegPlane`). The ghost `P` is the "one-ghost" of the Pontryagin pencil (`PontryaginPencil`).

## Hypotheses that remain for the per-level certificate (`visible_on_line_of_κ`)

* `hent : Differentiable ℂ (T.Ξ k)`, `hne : ∃ s, T.Ξ k s ≠ 0` (the level is entire, not identically zero);
* `hab : a ≤ b`, `hT₀ : 0 ≤ T₀`, `hbd`: `Ξ_k ≠ 0` on the boundary of `[a,b] × [−T₀,T₀]` (checkable per level from the
  Sage zero list: the window `T₀` chosen between zeros, `Re = a, b` zero-free);
* `hsimple`: the zeros in the rectangle are simple (checkable: `Ξ_p'` ≠ 0 at the zeros of `PHOTON_RESULTS.md`);
* `hstrip`: every zero of `Ξ_k` with `|Im s| < T₀` lies in the strip `a ≤ Re s ≤ b` (this is `vis_complete`'s
  quantifier; checkable only up to the level's front: it is the zero-free region of `Ξ_k` outside the strip, which the
  per-level counts `12/16 → 16/16` in `[−½, 3/2] × [0.3, 20]` give for `a = −½, b = 3/2`, `T₀ = 20`);
* `hres`: linear independence of the evaluation functionals `ev ρ`, `ρ` a zero, together with the ghost `P`
  (a genuine hypothesis on the span `Φ`; it needs at least `#zeros + 1 ≤ m`);
* `hκ`: the ghosted form `QΞ − P*P` has no negative plane (a Gram-matrix signature test on the span).
-/

namespace OAI

noncomputable section
open Filter Topology Complex
open scoped Real

namespace Bridge.SymmetricLevels
open OAI.Bridge.ArgumentPrinciple OAI.Bridge.CMStrip.StripLevel OAI.Bridge.VisibleZeros
  OAI.Bridge.BrandtTower

/-! ### 1. The pairing centred at `½` -/

/-- Evaluation of a transform at the zero `s`: `evAt Φ s = Φ((s − ½)/i)` (`ev s φ = φ̂((s − ½)/i)`). -/
def evAt (Φ : ℂ → ℂ) (s : ℂ) : ℂ := Φ ((s - 1 / 2) / I)

/-- **The pairing `h_{Φ,Ψ}` centred at `Re s = ½`:** with `γ = (s − ½)/i`,
`hPairHalf Φ Ψ s = conj (Φ (conj γ)) · Ψ γ`. -/
def hPairHalf (Φ Ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  reflectFn Φ ((s - 1 / 2) / I) * Ψ ((s - 1 / 2) / I)

lemma hPairHalf_differentiable {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Differentiable ℂ (hPairHalf Φ Ψ) := by
  have hw : Differentiable ℂ (fun s : ℂ => (s - 1 / 2) / I) := by fun_prop
  exact ((reflectFn_differentiable hΦ).comp hw).mul (hΨ.comp hw)

/-- On the line `s = ½ + iγ`, `γ` real, the pairing is `conj (Φ γ) · Ψ γ`. -/
lemma hPairHalf_line (Φ Ψ : ℂ → ℂ) (γ : ℝ) :
    hPairHalf Φ Ψ (1 / 2 + (γ : ℂ) * I) = starRingEnd ℂ (Φ γ) * Ψ γ := by
  have h1 : ((1 / 2 + (γ : ℂ) * I) - 1 / 2) / I = (γ : ℂ) := by
    field_simp; ring
  simp [hPairHalf, reflectFn, Complex.conj_ofReal]

/-- At a point of the critical line the pairing is `conj (Φ (Im ρ)) Ψ (Im ρ)`. -/
lemma hPairHalf_of_re_eq_half (Φ Ψ : ℂ → ℂ) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    hPairHalf Φ Ψ ρ = starRingEnd ℂ (Φ ρ.im) * Ψ ρ.im := by
  have : ρ = 1 / 2 + (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [hρ]
  conv_lhs => rw [this]
  exact hPairHalf_line Φ Ψ ρ.im

/-- The conjugate of `γ_s = (s − ½)/i` is `γ_{1 − s̄}`. -/
lemma conj_gamma (s : ℂ) :
    starRingEnd ℂ ((s - 1 / 2) / I) = ((1 - starRingEnd ℂ s) - 1 / 2) / I := by
  simp only [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
  field_simp
  ring

/-- **The partner identity.** `hPairHalf Φ Ψ s = conj (evAt Φ (1 − s̄)) · evAt Ψ s`: the term of the zero `s` in
`VisibleZeros.LevelZeroSum.explicit` (`conj (ev (1 − s̄) u) * ev s v`). -/
lemma hPairHalf_partner (Φ Ψ : ℂ → ℂ) (s : ℂ) :
    hPairHalf Φ Ψ s = starRingEnd ℂ (evAt Φ (1 - starRingEnd ℂ s)) * evAt Ψ s := by
  simp only [hPairHalf, reflectFn, evAt, conj_gamma]

/-! ### 2. The window form of `Ξ_k` and the zero sum -/

section Level
variable (T : SymmetricLevelTower) (k : ℕ)

/-- **The finite-height window form of the symmetric level `Ξ_k`** on a pair of transforms `Φ, Ψ`:
`(2πi)⁻¹ ∮_{∂([a,b]×[−T₀,T₀])} hPairHalf Φ Ψ · Ξ_k'/Ξ_k`. -/
def QΞ (a b T₀ : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ *
    rectIntegral (fun s => hPairHalf Φ Ψ s * logDeriv (T.Ξ k) s) (llc a T₀) (urc b T₀)

/-- The (finite) set of zeros of the entire level `Ξ_k` in the closed rectangle `[a,b] × [−T₀,T₀]`. -/
def zerosΞ (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0) (a b T₀ : ℝ) : Finset ℂ :=
  (finite_zeros_rect hent hne (llc a T₀) (urc b T₀)).toFinset

lemma mem_zerosΞ {hent : Differentiable ℂ (T.Ξ k)} {hne : ∃ s, T.Ξ k s ≠ 0} {a b T₀ : ℝ} {ρ : ℂ} :
    ρ ∈ zerosΞ T k hent hne a b T₀ ↔ ρ ∈ rect (llc a T₀) (urc b T₀) ∧ T.Ξ k ρ = 0 := by
  simp [zerosΞ]

lemma mem_zerosΞ_iff {hent : Differentiable ℂ (T.Ξ k)} {hne : ∃ s, T.Ξ k s ≠ 0} {a b T₀ : ℝ}
    (hab : a ≤ b) (hT₀ : 0 ≤ T₀) {ρ : ℂ} :
    ρ ∈ zerosΞ T k hent hne a b T₀ ↔ (a ≤ ρ.re ∧ ρ.re ≤ b ∧ |ρ.im| ≤ T₀) ∧ T.Ξ k ρ = 0 := by
  rw [mem_zerosΞ]
  simp only [rect, Complex.mem_reProdIm, llc_re, llc_im, urc_re, urc_im,
    Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -T₀ ≤ T₀), Set.mem_Icc, abs_le]
  tauto

private lemma two_pi_I_ne' : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- **`QΞ` IS the zero sum (argument principle for `Ξ_k`).** For `Ξ_k` entire, not identically zero, and zero-free on
the boundary of `[a,b] × [−T₀,T₀]`:
`QΞ = Σ_{ρ ∈ zerosΞ} m_ρ · conj(Φ(conj γ_ρ)) · Ψ(γ_ρ)`, `γ_ρ = (ρ − ½)/i`. -/
theorem QΞ_eq_zero_sum (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QΞ T k a b T₀ Φ Ψ =
      ∑ ρ ∈ zerosΞ T k hent hne a b T₀, (analyticOrderNatAt (T.Ξ k) ρ : ℂ) *
        (starRingEnd ℂ (Φ (starRingEnd ℂ ((ρ - 1 / 2) / I))) * Ψ ((ρ - 1 / 2) / I)) := by
  unfold QΞ zerosΞ
  exact two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire hent hne (by simpa using hab)
    (by simpa using (by linarith : -T₀ ≤ T₀)) hbd (fun x _ => (hPairHalf_differentiable hΦ hΨ) x)

/-- The same in the partner form `conj (evAt Φ (1 − ρ̄)) · evAt Ψ ρ`. -/
theorem QΞ_eq_zero_sum_partner (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QΞ T k a b T₀ Φ Ψ =
      ∑ ρ ∈ zerosΞ T k hent hne a b T₀, (analyticOrderNatAt (T.Ξ k) ρ : ℂ) *
        (starRingEnd ℂ (evAt Φ (1 - starRingEnd ℂ ρ)) * evAt Ψ ρ) := by
  rw [QΞ_eq_zero_sum T k hent hne hab hT₀ hbd hΦ hΨ]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← hPairHalf_partner]
  rfl

/-- If every zero in the window is on the critical line the terms are `conj(Φ γ) Ψ γ`, `γ = Im ρ`. -/
theorem QΞ_eq_zero_sum_online (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ)
    (hline : ∀ ρ ∈ zerosΞ T k hent hne a b T₀, ρ.re = 1 / 2) :
    QΞ T k a b T₀ Φ Ψ =
      ∑ ρ ∈ zerosΞ T k hent hne a b T₀, (analyticOrderNatAt (T.Ξ k) ρ : ℂ) *
        (starRingEnd ℂ (Φ (ρ.im : ℂ)) * Ψ (ρ.im : ℂ)) := by
  rw [QΞ_eq_zero_sum T k hent hne hab hT₀ hbd hΦ hΨ]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have h1 := hPairHalf_of_re_eq_half Φ Ψ (hline ρ hρ)
  unfold hPairHalf reflectFn at h1
  show _ * (_ * _) = _ * (_ * _)
  rw [h1]

/-- **Positivity on the line**: if all zeros in the window are on `Re ρ = ½`, the diagonal window form is the real
nonnegative sum `Σ_ρ m_ρ |Φ(Im ρ)|²`. -/
theorem QΞ_self_re_nonneg (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0) {Φ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hline : ∀ ρ ∈ zerosΞ T k hent hne a b T₀, ρ.re = 1 / 2) :
    QΞ T k a b T₀ Φ Φ =
      ((∑ ρ ∈ zerosΞ T k hent hne a b T₀, (analyticOrderNatAt (T.Ξ k) ρ : ℝ) *
        Complex.normSq (Φ (ρ.im : ℂ)) : ℝ) : ℂ) ∧
    0 ≤ ∑ ρ ∈ zerosΞ T k hent hne a b T₀, (analyticOrderNatAt (T.Ξ k) ρ : ℝ) *
        Complex.normSq (Φ (ρ.im : ℂ)) := by
  refine ⟨?_, Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)⟩
  rw [QΞ_eq_zero_sum_online T k hent hne hab hT₀ hbd hΦ hΦ hline]
  push_cast
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]

/-! ### 3. The `LevelZeroSum` of `Ξ_k` on a span of transforms -/

section Span
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- The transform `Σ uᵢ Φᵢ` of the coefficient vector `u`. -/
def comb (u : Fin m → ℂ) : ℂ → ℂ := fun z => ∑ i, u i * Φ i z

lemma comb_differentiable (hΦ : ∀ i, Differentiable ℂ (Φ i)) (u : Fin m → ℂ) :
    Differentiable ℂ (comb Φ u) := by
  unfold comb
  exact Differentiable.fun_sum fun i _ => (differentiable_const _).mul (hΦ i)

/-- **`ev s`:** `u ↦ (Σ uᵢ Φᵢ)((s − ½)/i)`, as a linear functional on the coefficient space. -/
def evLin (s : ℂ) : (Fin m → ℂ) →ₗ[ℂ] ℂ where
  toFun u := evAt (comb Φ u) s
  map_add' u v := by
    simp only [evAt, comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [evAt, comb, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] lemma evLin_apply (s : ℂ) (u : Fin m → ℂ) : evLin Φ s u = evAt (comb Φ u) s := rfl

/-- The window form of `Ξ_k` on the coefficient space `Fin m → ℂ`. -/
def QΞV (a b T₀ : ℝ) (u v : Fin m → ℂ) : ℂ :=
  QΞ T k a b T₀ (comb Φ u) (comb Φ v)

/-- **The window form on the span is the zero sum in `LevelZeroSum` form** (simple zeros). -/
theorem QΞV_eq_zero_sum (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞ T k hent hne a b T₀, analyticOrderNatAt (T.Ξ k) ρ = 1)
    (u v : Fin m → ℂ) :
    QΞV T k Φ a b T₀ u v =
      ∑ ρ ∈ zerosΞ T k hent hne a b T₀,
        starRingEnd ℂ (evLin Φ (1 - starRingEnd ℂ ρ) u) * evLin Φ ρ v := by
  unfold QΞV
  rw [QΞ_eq_zero_sum_partner T k hent hne hab hT₀ hbd (comb_differentiable Φ hΦ u)
    (comb_differentiable Φ hΦ v)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [hsimple ρ hρ]
  simp

/-- **The `LevelZeroSum` of the symmetric level `Ξ_k` on the span of `Φ`.**

* `V = Fin m → ℂ` (coefficient vectors), `ev s u = (Σ uᵢ Φᵢ)((s − ½)/i)` (`evLin`);
* `vis = zerosΞ`: all zeros of `Ξ_k` in `[a,b] × [−T₀,T₀]`, which lie in the *open* rectangle since the boundary is
  zero-free, so `|Im| < T₀`; `vis_complete` is the hypothesis `hstrip` (every zero with `|Im| < T₀` is in the strip);
* `pole := P`, an auxiliary **ghost functional** independent of the `ev`s (`hres`), and
  `Q u v := QΞ(Σuᵢ Φᵢ, Σvⱼ Φⱼ) − conj(P u)·P v` (see the module docstring, finding (2): `LevelZeroSum` cannot encode a
  missing pole, `pole = 0` contradicts `resolves`);
* `tail := 0`, `ε := 0`. -/
def levelZeroSumΞ (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞ T k hent hne a b T₀, analyticOrderNatAt (T.Ξ k) ρ = 1)
    (hstrip : ∀ s : ℂ, |s.im| < T₀ → T.Ξ k s = 0 → a ≤ s.re ∧ s.re ≤ b)
    (P : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hres : LinearIndependent ℂ
      (Sum.elim (fun s : {x // x ∈ zerosΞ T k hent hne a b T₀} => evLin Φ s.1)
        (fun _ : Unit => P))) :
    LevelZeroSum (T.Ξ k) T₀ (Fin m → ℂ) where
  Q u v := QΞV T k Φ a b T₀ u v - starRingEnd ℂ (P u) * P v
  vis := zerosΞ T k hent hne a b T₀
  vis_zero := by
    intro s hs
    have hs' := (mem_zerosΞ T k).1 hs
    refine ⟨hs'.2, ?_⟩
    have hmem := hs'.1
    have hno : s ∉ bdry (llc a T₀) (urc b T₀) := fun hb => hbd s hb hs'.2
    have hopen : s ∈ openRect (llc a T₀) (urc b T₀) := by
      by_contra h
      exact hno ⟨hmem, h⟩
    rw [openRect_eq (by simpa using hab) (by simpa using (by linarith : -T₀ ≤ T₀))] at hopen
    simp only [llc_im, urc_im, Complex.mem_reProdIm, Set.mem_Ioo] at hopen
    exact abs_lt.2 hopen.2
  vis_complete := by
    intro s hs hz
    obtain ⟨h1, h2⟩ := hstrip s hs hz
    exact (mem_zerosΞ_iff T k hab hT₀).2 ⟨⟨h1, h2, hs.le⟩, hz⟩
  ev := evLin Φ
  pole := P
  tail := fun _ _ => 0
  ε := 0
  ε_lt := zero_lt_one
  tail_le := by
    intro v
    simp
  resolves := hres
  explicit := by
    intro u v
    rw [QΞV_eq_zero_sum T k Φ hent hne hab hT₀ hbd hΦ hsimple u v]
    simp

/-- The window form of `levelZeroSumΞ` unfolds to `QΞ` minus the ghost square. -/
lemma levelZeroSumΞ_Q (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞ T k hent hne a b T₀, analyticOrderNatAt (T.Ξ k) ρ = 1)
    (hstrip : ∀ s : ℂ, |s.im| < T₀ → T.Ξ k s = 0 → a ≤ s.re ∧ s.re ≤ b)
    (P : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hres : LinearIndependent ℂ
      (Sum.elim (fun s : {x // x ∈ zerosΞ T k hent hne a b T₀} => evLin Φ s.1)
        (fun _ : Unit => P))) (u v : Fin m → ℂ) :
    (levelZeroSumΞ T k Φ hent hne hab hT₀ hbd hΦ hsimple hstrip P hres).Q u v =
      QΞ T k a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (P u) * P v := rfl

/-- **The per-level certificate statement.** Let `Ξ_k` be an entire symmetric level, `Φᵢ` entire transforms, `P` a
ghost functional such that `(ev ρ)_ρ ∪ {P}` is linearly independent on `Fin m → ℂ`. If the ghosted window form
`QΞ − P*P` of `Ξ_k` on the span has no negative plane, then every zero of `Ξ_k` with `|Im s| < T₀` lies on
`Re s = ½`. Remaining hypotheses: `hent, hne, hab, hT₀, hbd, hsimple, hstrip, hres, hκ`. -/
theorem visible_on_line_of_κ (hent : Differentiable ℂ (T.Ξ k)) (hne : ∃ s, T.Ξ k s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞ T k hent hne a b T₀, analyticOrderNatAt (T.Ξ k) ρ = 1)
    (hstrip : ∀ s : ℂ, |s.im| < T₀ → T.Ξ k s = 0 → a ≤ s.re ∧ s.re ≤ b)
    (P : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hres : LinearIndependent ℂ
      (Sum.elim (fun s : {x // x ∈ zerosΞ T k hent hne a b T₀} => evLin Φ s.1)
        (fun _ : Unit => P)))
    (hκ : ∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞ T k a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (P u) * P v) u v) :
    ∀ s : ℂ, |s.im| < T₀ → T.Ξ k s = 0 → s.re = 1 / 2 :=
  visible_on_line_of_noNegPlane (fun _ hs => (T.zero_quadruple k hs).2.2)
    (levelZeroSumΞ T k Φ hent hne hab hT₀ hbd hΦ hsimple hstrip P hres) hκ

end Span

end Level

end Bridge.SymmetricLevels

end

end OAI

#print axioms OAI.Bridge.SymmetricLevels.hPairHalf_differentiable
#print axioms OAI.Bridge.SymmetricLevels.hPairHalf_line
#print axioms OAI.Bridge.SymmetricLevels.hPairHalf_partner
#print axioms OAI.Bridge.SymmetricLevels.mem_zerosΞ_iff
#print axioms OAI.Bridge.SymmetricLevels.QΞ_eq_zero_sum
#print axioms OAI.Bridge.SymmetricLevels.QΞ_eq_zero_sum_partner
#print axioms OAI.Bridge.SymmetricLevels.QΞ_eq_zero_sum_online
#print axioms OAI.Bridge.SymmetricLevels.QΞ_self_re_nonneg
#print axioms OAI.Bridge.SymmetricLevels.QΞV_eq_zero_sum
#print axioms OAI.Bridge.SymmetricLevels.levelZeroSumΞ
#print axioms OAI.Bridge.SymmetricLevels.levelZeroSumΞ_Q
#print axioms OAI.Bridge.SymmetricLevels.visible_on_line_of_κ
