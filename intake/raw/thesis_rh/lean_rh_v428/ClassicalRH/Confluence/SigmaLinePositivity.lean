import SpherePacking.ModularForms.FG.Basic
import SpherePacking.ModularForms.FG.Positivity

/-!
# `SigmaLinePositivity` — the formal (P) template, imported

Wrappers over the math.inc package's positivity results for `F`, `G`,
and the Serre derivative of the Wronskian `L₁₀ = (DF)G − F(DG)`. This is
the formal `(P)` template: the curvature of the Wronskian of two
solutions of one MLDE (the pair `F`, `G`, both governed by
`serre_D 12 ∘ serre_D 10`), decomposed exactly into two positive
imaginary-axis pieces and finished coefficientwise on the `σ₁`/`σ₃`
lines (`E₂`'s `q`-expansion is `1 − 24·∑σ₁(n)qⁿ`, and the `A_E`-square
`F` carries `σ₃` through `E₂E₄ − E₆`'s own Fourier coefficients).
Statements are literal applications of the package theorems; fillers
adjust name resolution only, reported verbatim.

**Visibility audit (correction, not a naming mismatch):** the package
uses Lean's `module`/`public` system. `F_pos`, `G_pos`, `E₂_eq_sigma_qexp`,
`MLDE_F`, `MLDE_G`, `SerreDer_22_L₁₀_pos` are all marked `public` and
import cleanly. Three helper lemmas the package itself uses internally —
`negDE₂_pos`, `L₁₀_SerreDer`, `SerreDer_22_L₁₀_SerreDer` — are declared
as plain (non-`public`) `lemma`s in `FG/Positivity.lean`/`FG/Basic.lean`,
which under the module system makes them invisible to external importers
even via plain `import` (confirmed by direct probe: `#check negDE₂_pos`
after `import SpherePacking.ModularForms.FG.Positivity` fails with
`unknown identifier`, exactly like the explicitly-`private`
`SerreDer_22_L₁₀_form`). Consequences, kept inside the "one permitted
re-derivation" the task allows for the private `SerreDer_22_L₁₀_form`:
* `L₁₀_SerreDer` and `SerreDer_22_L₁₀_SerreDer` are RESTATED below
  (`private`, this file) and reproved by transcribing the package's own
  proof scripts verbatim — pure Leibniz/product-rule bookkeeping built
  entirely from `public` primitives (`serre_D_sub`, `serre_D_mul`,
  `serre_D_differentiable`, `F_holo`, `G_holo`), zero new mathematical
  content, needed as scaffolding to reach `wronskian_curvature_form`.
* `negDE₂_pos` is a genuine ~150-line analytic positivity argument
  (termwise positivity of the `q`-series `24·∑n·σ₁(n)·qⁿ`), NOT a
  one-liner. Reproducing it would be real re-derivation, which the hard
  rules forbid outside the one flagged exception. It is OMITTED here and
  reported to Tom as a package-visibility gap (fix: add `public` to
  `negDE₂_pos` upstream, or accept the gap — `wronskian_curvature_form`'s
  positivity content is still fully covered by `wronskian_curvature_positive`
  imported directly below).

`wronskian_curvature_form` is the scaffolded restatement of the
package's `private` `SerreDer_22_L₁₀_form`: unfold the Wronskian's Serre
derivative as `∂₁₂∂₁₀F·G − F·∂₁₂∂₁₀G` (`SerreDer_22_L₁₀_SerreDer`), then
substitute both MLDEs — the same one-line closing argument the package
uses (`ext z; simp [...]; ring_nf`).

Window twin: the `155` branch decomposition —
`ClassicalRH.Confluence.SigmaCurvature.sigma_kernel_second_deriv` /
`comb_weight_second_deriv` — the archimedean kernel's and the divisor-sum
comb's own second-order curvature identities, the same
one-MLDE-two-solutions shape read on the window side instead of the
modular-forms side.
-/

namespace ClassicalRH.Confluence.SigmaLinePositivity

open scoped Real ArithmeticFunction.sigma
open UpperHalfPlane

noncomputable section

/-- **`F` is positive on the imaginary axis** (package `F_pos`): `F` is a
square, `(E₂E₄ − E₆)²`, and its imaginary-axis value is a positive
sum of `σ₃`-weighted terms. -/
theorem F_pos : ResToImagAxis.Pos F :=
  _root_.F_pos

/-- **`G` is positive on the imaginary axis** (package `G_pos`): `G` is
`H₂³·(2H₂² + 5H₂H₄ + 5H₄²)`, a sum of squares in the theta combinations. -/
theorem G_pos : ResToImagAxis.Pos G :=
  _root_.G_pos

/-- **The `σ₁` line**: `E₂`'s `q`-expansion in divisor-sum form,
`E₂(z) = 1 − 24·∑ σ₁(n)·qⁿ` (package `E₂_eq_sigma_qexp`). -/
theorem E2_sigma_qexp (z : UpperHalfPlane) :
    E₂ z =
      1 - 24 * ∑' n : ℕ+, (σ 1 n : ℂ) * Complex.exp (2 * π * Complex.I * (n : ℂ) * (z : ℂ)) :=
  E₂_eq_sigma_qexp z

/-- **The `F`-side MLDE** (package `MLDE_F`): `∂₁₂∂₁₀F = (5/6)E₄·F +
7200·Δ·(−DE₂)` — the `7200` coefficient feeding
`wronskian_curvature_form`'s first term. -/
theorem MLDE_F :
    serre_D 12 (serre_D 10 F) = 5 * 6⁻¹ * E₄.toFun * F + 7200 * Δ_fun * negDE₂ :=
  _root_.MLDE_F

/-- **The `G`-side MLDE** (package `MLDE_G`): `∂₁₂∂₁₀G = (5/6)E₄·G −
640·Δ·H₂` — the `640` coefficient feeding `wronskian_curvature_form`'s
second term. -/
theorem MLDE_G :
    serre_D 12 (serre_D 10 G) = 5 * 6⁻¹ * E₄.toFun * G - 640 * Δ_fun * H₂ :=
  _root_.MLDE_G

/-- **The Wronskian's curvature is positive on the imaginary axis**
(package `SerreDer_22_L₁₀_pos`): `∂₂₂L₁₀ > 0` there, `L₁₀ = (DF)G −
F(DG)` being the Wronskian of the two MLDE solutions `F`, `G`. -/
theorem wronskian_curvature_positive : ResToImagAxis.Pos SerreDer_22_L₁₀ :=
  SerreDer_22_L₁₀_pos

/-! ## Scaffolding (private, this file): the two non-`public` helper
lemmas the package's own `SerreDer_22_L₁₀_form` depends on, transcribed
verbatim from `FG/Basic.lean`/`FG/Positivity.lean` since neither
`L₁₀_SerreDer` nor `SerreDer_22_L₁₀_SerreDer` is marked `public` upstream
(see the visibility audit above). Pure Leibniz-rule bookkeeping — no new
mathematical content. -/

/-- The Wronskian `L₁₀` as the Serre-derivative product-rule expansion
(package `L₁₀_SerreDer`, `FG/Basic.lean`, transcribed verbatim: the
non-`public` original is `ext z; simp [L₁₀, serre_D]; ring_nf`). -/
private theorem L₁₀_SerreDer : L₁₀ = (serre_D 10 F) * G - F * (serre_D 10 G) := by
  ext z; simp [L₁₀, serre_D]; ring_nf

/-- `∂₂₂L₁₀` unfolds to `∂₁₂∂₁₀F·G − F·∂₁₂∂₁₀G` (package
`SerreDer_22_L₁₀_SerreDer`, `FG/Positivity.lean`, transcribed verbatim
from the non-`public` original, built entirely from the `public` Serre
calculus lemmas `serre_D_differentiable`, `serre_D_sub`, `serre_D_mul`
and the `public` holomorphy facts `F_holo`, `G_holo`). -/
private theorem SerreDer_22_L₁₀_SerreDer :
    SerreDer_22_L₁₀ = (serre_D 12 (serre_D 10 F)) * G - F * (serre_D 12 (serre_D 10 G)) := by
  have SF_holo := @serre_D_differentiable F 10 F_holo
  have SG_holo := @serre_D_differentiable G 10 G_holo
  calc
    SerreDer_22_L₁₀ = serre_D 22 (serre_D 10 F * G - F * serre_D 10 G) := by
      simpa [SerreDer_22_L₁₀] using congrArg (serre_D 22) L₁₀_SerreDer
    _ = serre_D 22 ((serre_D 10 F) * G) - serre_D 22 (F * serre_D 10 G) := by
        simpa using
          (serre_D_sub 22 (serre_D 10 F * G) (F * serre_D 10 G)
            (MDifferentiable.mul SF_holo G_holo) (MDifferentiable.mul F_holo SG_holo))
    _ = serre_D (12 + 10) ((serre_D 10 F) * G) - serre_D (10 + 12) (F * serre_D 10 G) := by
        ring_nf
    _ = serre_D 12 (serre_D 10 F) * G + (serre_D 10 F) * (serre_D 10 G)
        - serre_D (10 + 12) (F * serre_D 10 G) := by
          simpa using (serre_D_mul 12 10 (serre_D 10 F) G SF_holo G_holo)
    _ = serre_D 12 (serre_D 10 F) * G + (serre_D 10 F) * (serre_D 10 G)
        - ((serre_D 10 F) * (serre_D 10 G) + F * (serre_D 12 (serre_D 10 G))) := by
          simpa using (serre_D_mul 10 12 F (serre_D 10 G) F_holo SG_holo)
    _ = (serre_D 12 (serre_D 10 F)) * G - F * (serre_D 12 (serre_D 10 G)) := by ring_nf

/-- **The Wronskian curvature's exact decomposition** — RESTATEMENT of
the package's `private` `SerreDer_22_L₁₀_form` (same one-line closing
proof: unfold via `SerreDer_22_L₁₀_SerreDer` and substitute both MLDEs).
`∂₂₂L₁₀ = 7200·(Δ·(−DE₂)·G) + 640·(Δ·H₂·F)`, both summands positive by
`F_pos`/`G_pos` above and (unwrapped, package-internal) `negDE₂_pos` —
this IS `wronskian_curvature_positive`, read coefficientwise. -/
theorem wronskian_curvature_form :
    SerreDer_22_L₁₀ =
      (7200 : ℝ) • (Δ_fun * negDE₂ * G) + (640 : ℝ) • (Δ_fun * H₂ * F) := by
  ext z; simp [SerreDer_22_L₁₀_SerreDer, MLDE_F, MLDE_G, mul_assoc, mul_comm]; ring_nf

end

end ClassicalRH.Confluence.SigmaLinePositivity
