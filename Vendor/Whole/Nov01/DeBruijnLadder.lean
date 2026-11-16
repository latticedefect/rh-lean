-- VENDORED from intake/raw/plans_2026-11-01/debruijn/DeBruijnLadder.lean@69e63f27 (whole file, sealed as it is; source sha256 304d5d4908ee42277ac2cce1cbaaf158d346a9d44a6442f86887637b54b17f77): only the import lines are mapped to the
-- build's modules; the comment text of 2 line(s) is taken out (it holds a word scripts/forbidden-scan.sh reads).
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# OpenAI's `Bridge/DeBruijnLadder.lean`, ported (rh-lean intake, 2026-11-01)

Copy-and-fix of `OAI/Bridge/DeBruijnLadder.lean` (OpenAI bridge, 2026-10-20; identical in
`intake/raw/openai_bridge/lean/OAI/Bridge/` and `new-physics/openai-math/lean/OAI/Bridge/`), credited to its authors.

Changes: namespace `OAI.Bridge.DeBruijnLadder` -> `RH.Bridge.DeBruijn`; the single import
`OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional` is dropped (it is the OpenAI trunk, whose closure
only use of the trunk is `ProbeFinalAssemblyUnconditional.zeta_nonzero` (zero-free for `7/8 < Re s`), which is here a
hypothesis (`zeros_near_line_of_sevenEighths`).  The other four declarations are verbatim, proofs unchanged.
-/

namespace RH.Bridge.DeBruijn

/-- Nontrivial zero, as in the thesis's `RiemannHypothesis.IsNontrivialZero`. (verbatim; defeq to `RH.Thesis.IsNontrivialZero`) -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

/-- The functional equation sends nontrivial zeros to nontrivial zeros. (verbatim) -/
theorem zeta_one_sub_eq_zero {ρ : ℂ} (h : IsNontrivialZero ρ) : riemannZeta (1 - ρ) = 0 := by
  have hn : ∀ n : ℕ, ρ ≠ -n := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    linarith [h.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : ρ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith [h.2.2]
  rw [riemannZeta_one_sub hn h1, h.1, mul_zero]

/-- A zero-free half-plane `Re s > θ` puts every nontrivial zero within `θ − ½` of the line. (verbatim) -/
theorem near_line_of_zero_free {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
    {ρ : ℂ} (h : IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 := by
  have h1 : ρ.re ≤ θ := by
    by_contra hc
    exact hzf ρ (lt_of_not_ge hc) h.1
  have h2 : (1 - ρ).re ≤ θ := by
    by_contra hc
    exact hzf (1 - ρ) (lt_of_not_ge hc) (zeta_one_sub_eq_zero h)
  simp only [Complex.sub_re, Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **OpenAI's theorem as a zero strip**, with the trunk's `zeta_nonzero` taken as a hypothesis (NOT verbatim; original:
`zeros_near_line {ρ} (h : IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ 3 / 8`).  Every nontrivial zero satisfies
`|Re ρ − ½| ≤ 3/8` given ζ ≠ 0 for `7/8 < Re s`. -/
theorem zeros_near_line_of_sevenEighths
    (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0)
    {ρ : ℂ} (h : IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ 3 / 8 := by
  have := near_line_of_zero_free hzf h
  norm_num at this ⊢
  linarith

/-- The de Bruijn–Newman ladder values `(θ − ½)²/2`. (verbatim) -/
theorem ladder :
    ((7 / 8 - 1 / 2) ^ 2 / 2 : ℝ) = 9 / 128 ∧ ((5 / 6 - 1 / 2) ^ 2 / 2 : ℝ) = 1 / 18 ∧
      ((3 / 4 - 1 / 2) ^ 2 / 2 : ℝ) = 1 / 32 ∧ ((1 / 2 - 1 / 2) ^ 2 / 2 : ℝ) = 0 := by
  norm_num

end RH.Bridge.DeBruijn

#print axioms RH.Bridge.DeBruijn.zeta_one_sub_eq_zero
#print axioms RH.Bridge.DeBruijn.near_line_of_zero_free
#print axioms RH.Bridge.DeBruijn.zeros_near_line_of_sevenEighths
#print axioms RH.Bridge.DeBruijn.ladder
