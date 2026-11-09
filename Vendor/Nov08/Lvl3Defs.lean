-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/Defs.lean@9fa08b72 (whole file; commit 9fa08b72, the kernel check of the 70 x 70 block, module Defs): the module laid out at Gate A as Plans.Nov08.Lvl3Defs, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Basic

/-!
# Defs — the level-3 block in Legendre coordinates

The block `hK` (`lam‖p‖² ≤ Q(p)` on even polynomials of degree `< 140` on `[−a, a]`, `a = log(7/2)/2`, cutoff `70`) is checked in
the coordinates of the even Legendre polynomials `q_i(u) = P_{2i}(u)` on the unit interval, `u = w/a`, where the block is well
conditioned. This file fixes the objects the reduction (`Glue`) and the entry enclosures share: the Legendre coefficients
`legC`, the polynomials `legQ`, their cosine and cosh transforms `cosQ`, `coshQ`, the Gram matrix `gramQ`, the τ-part `blockX`
of the block for a multiplier `ℓ`, and the block `blockB`.
-/

namespace RH.LevelThree.KernelBlock

/-- The block size. -/
abbrev nJ : ℕ := 70

/-- `legC i j`: the coefficient of `u^{2j}` in the Legendre polynomial `P_{2i}(u)`,
`2^{−2i} (−1)^{i−j} C(2i, i−j) C(2i+2j, 2i)` for `j ≤ i`, zero above. -/
def legC (i j : ℕ) : ℚ :=
  if j ≤ i then (-1 : ℚ) ^ (i - j) * (Nat.choose (2 * i) (i - j) : ℚ) * (Nat.choose (2 * i + 2 * j) (2 * i) : ℚ) / 2 ^ (2 * i)
  else 0

/-- `q_i(u) = Σ_{j<70} legC i j · u^{2j}` (`P_{2i}` for `i < 70`). -/
noncomputable def legQ (i : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range nJ, ((legC i j : ℚ) : ℝ) * u ^ (2 * j)

/-- `Ĉ_i(σ) = ∫_{−1}^{1} q_i(u) cos(σu) du`. -/
noncomputable def cosQ (i : ℕ) (σ : ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, legQ i u * Real.cos (σ * u)

/-- `∫_{−1}^{1} q_i(u) cosh(βu) du`. -/
noncomputable def coshQ (i : ℕ) (β : ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, legQ i u * Real.cosh (β * u)

/-- The Gram matrix `G'_{ik} = ∫_{−1}^{1} q_i q_k = Σ_{j,l} legC i j legC k l · 2/(2j+2l+1)` (exact). -/
def gramQ (i k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range nJ, ∑ l ∈ Finset.range nJ, legC i j * legC k l * (2 / (2 * (j : ℚ) + 2 * l + 1))

/-- The τ-part of the block for a multiplier `ℓ`: `X_{ik} = ∫_0^{70} Ĉ_i(aτ) Ĉ_k(aτ) ℓ(τ) dτ`. -/
noncomputable def blockX (ell : ℝ → ℝ) (a : ℝ) (i k : ℕ) : ℝ :=
  ∫ τ in (0 : ℝ)..70, cosQ i (a * τ) * cosQ k (a * τ) * ell τ

/-- The block in Legendre coordinates: `B_{ik} = 2a m_i m_k + (μ_lo − lam) G'_{ik} + (a/π) X_{ik}`, `m_i = ∫ q_i(u) cosh(au/2)`. -/
noncomputable def blockB (ell : ℝ → ℝ) (a μlo lam : ℝ) (i k : ℕ) : ℝ :=
  2 * a * coshQ i (a / 2) * coshQ k (a / 2) + (μlo - lam) * ((gramQ i k : ℚ) : ℝ) + a / Real.pi * blockX ell a i k

end RH.LevelThree.KernelBlock
