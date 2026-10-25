import Framework.Bedrock.Constants
import LeanSage
import Framework.Brandt.BrandtMatrix167
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# `WalkCountsToDeterminant` — the determinant and charpoly of `B₂(167)` from the
walk counts, via Newton's identities (Faddeev–LeVerrier), with NO permutation sum

## The wall this routes around (Ch 6 §6.4, the det frontier)

Lean's `Matrix.det` is the Leibniz permutation sum `∑_{σ∈Sₙ} sign σ · ∏ᵢ Mᵢ,σ(ᵢ)`. For
`Fin 15` that is `15! ≈ 1.3·10¹²` terms — `native_decide` cannot evaluate it (just as it
could not the `8×8` `det A = −768`, `Alpha/DetAForcedMatrix.lean`). **But the framework
never needs the permutation sum.** Its spectral primitive is the sequence of closed-walk
counts `pₖ = Tr(B₂(167)ᵏ)`, and Newton's identities turn those into the whole
characteristic polynomial and the determinant.

## Why walk counts ARE the framework's primitive (the Banach/resolvent connection)

`α⁻¹` is the **fixed point of a Banach contraction**, not a determinant
(`fresh_derivation/30_dimensional_reduction/{68,44,64}`):

  `β ← 137 + Tr[B(βI − B)⁻¹] + δ`,   with   `Tr[B(βI − B)⁻¹] = ∑_{k≥1} Tr(Bᵏ)/βᵏ`.

So the resolvent's Taylor coefficients are `pₖ = Tr(Bᵏ)` (the Banach fixed point itself is
`Framework/Alpha/ResolventContraction.lean`). The same `pₖ` feed **Newton's identities**
(the Faddeev–LeVerrier coefficient recursion):

  `e₀ = 1`,  `eₖ = (1/k) ∑_{i=1}^{k} (−1)^{i−1} e_{k−i} pᵢ`  (`k = 1…n`),
  `charpoly(T) = ∑_{k=0}^{n} (−1)ᵏ eₖ Tⁿ⁻ᵏ`,  `det B = eₙ`,  `Tr B = e₁`.

`elemList` runs exactly this recursion, in computable `List ℚ` arithmetic — and
`native_decide` evaluates it in milliseconds (it is `+,−,×,÷k` on rationals).

## Why the walk counts are *hardcoded from Sage* (the matrix-power wall)

`Matrix` in Mathlib is a *function* `Fin n → Fin n → ℤ`, not an array, so `Bᵏ` is a tower
of un-memoized closures: computing `Tr(Bᵏ)` costs `≈ 15·15^{k−1}` entry evaluations, which
is feasible to `k = 6` (`BrandtMatrix167.lean` proves `p₁…p₆` directly from the matrix) but
**explodes for `k ≥ 7`** (`15¹⁴ ≈ 3·10¹⁶`). So `p₇…p₁₅` are taken as **Sage-computed
literals** — the same computation-grade status as the matrix transcription `B167` itself —
cross-checked in `experiments/sage/ch06_alpha/03_walkcounts_to_charpoly_faddeev_leverrier.sage`.
`p₁…p₆` are independently **theorem-grade** via `b167_trace … b167_six_trace`; `walkCounts_anchor`
re-ties `p₁,p₂` to the live matrix here as a cheap sanity anchor.

## What is proved here

- `elem167` : Newton's identities on the walk counts give the full elementary-symmetric
  vector `[e₀,…,e₁₅] = [1,4,−17,−78,99,578,−212,−2066,10,3778,550,−3351,−710,1113,324,−27]`
  — i.e. the **entire characteristic polynomial** of `B₂(167)` (coeffs `(−1)ᵏ eₖ`,
  factoring as `(T−3)(T²+T−1)Q_b` — photon × golden orbit-a × deg-12 orbit-b).
- `det167_from_walkCounts` : `e₁₅ = −27` — the **determinant**, no permutation sum.
- `trace167_from_walkCounts` : `e₁ = 4` (Newton's degree-1 identity); `walkCounts_anchor`
  confirms this is `Tr B₂(167)` on the live matrix.

All cross-checked against Sage's own `.det()`/`.charpoly()` (exact match) in script 03.

## Tier discipline (honest)

- `elemList`/`newtonStep` and the theorems `elem167`, `det167_from_walkCounts`,
  `trace167_from_walkCounts`, `walkCounts_anchor`: **theorem-grade** (`native_decide`, no
  axiom) — they prove the Faddeev–LeVerrier *arithmetic* exactly.
- The *input* `walkCounts167` is **computation-grade**: `p₁…p₆` theorem-grade
  (`b167_*_trace`), `p₇…p₁₅` Sage literals (matrix-power exponential in Lean).
- So `det B₂(167) = −27` here means "FL on the (Sage-verified) walk counts returns −27,
  matching Sage `.det()`" — **computation-grade**, not yet the Mathlib identity
  `Matrix.det B₂(167) = −27`. The theorem-grade bridge `elemList (walk counts) = Matrix.det`
  is Newton's identities for the charpoly (`MvPolynomial.NewtonIdentities` +
  `Matrix.det_eq_sign_charpoly_coeff` + `trace (Mᵏ) = ∑ eigᵏ`), a real formalization:
  `open:fl-equals-det-bridge`.

## Source pointers

- Walk counts / Banach resolvent: `fresh_derivation/30_dimensional_reduction/{68,44,64}`.
- All targets (dets, e-vector, charpoly coeffs, PMNS `det B(349)/det B(197) = 48/156 = 4/13`):
  `experiments/sage/ch06_alpha/03_walkcounts_to_charpoly_faddeev_leverrier.sage`.
- The matrix + `p₁…p₆`: `Framework/Brandt/BrandtMatrix167.lean`.
- The Banach fixed point: `Framework/Alpha/ResolventContraction.lean`.
-/

namespace Framework.Brandt

open Matrix

/-! ### Newton's identities (Faddeev–LeVerrier) as computable `List ℚ` arithmetic -/

/-- One Newton step: given power sums `p = [p₁,…,pₙ]` and the elementary-symmetric prefix
    `acc = [e₀,…,e_{k−1}]` (length `k`), append
    `eₖ = (1/k) ∑_{i=0}^{k−1} (−1)ⁱ · e_{k−1−i} · p_{i+1}` (Newton's `k`-th identity). -/
def newtonStep (p : List ℚ) (acc : List ℚ) (kIdx : ℕ) : List ℚ :=
  let k := kIdx + 1
  let terms := (List.range k).map (fun i => (-1 : ℚ) ^ i * acc.getD (k - 1 - i) 0 * p.getD i 0)
  acc ++ [terms.sum / (k : ℚ)]

/-- Newton's identities end-to-end: from power sums `[p₁,…,pₙ]` produce `[e₀,…,eₙ]`
    (`e₀ = 1`). This is the Faddeev–LeVerrier coefficient recursion; `eₙ = det`, and
    `(−1)ᵏ eₖ` are the characteristic-polynomial coefficients. -/
def elemList (p : List ℚ) : List ℚ :=
  (List.range p.length).foldl (newtonStep p) [1]

/-! ### The walk counts of `B₂(167)` (Sage-sourced; `p₁…p₆` matrix-proven) -/

/-- The walk counts `pₖ = Tr(B₂(167)ᵏ)`, `k = 1…15`. `p₁…p₆ = 4,50,34,278,284,1844` are
    theorem-grade (`b167_trace … b167_six_trace`); `p₇…p₁₅` are Sage-computed (the
    matrix-power evaluation is exponential in Lean, see the module docstring). -/
def walkCounts167 : List ℚ :=
  [4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726, 6551518, 15148994]

/-- **Anchor to the live matrix.** The first two hardcoded walk counts equal the actual
    matrix traces `Tr(B₂(167))` and `Tr(B₂(167)²)` — cheap to recompute (`k = 1,2`), so the
    list is tied to the real operator, not free-floating. (`p₃…p₆` are likewise pinned by
    `b167_cube_trace … b167_six_trace`; `p₇…p₁₅` are Sage.) -/
theorem walkCounts_anchor :
    walkCounts167.getD 0 0 = (B167.trace : ℚ) ∧
    walkCounts167.getD 1 0 = ((B167 ^ 2).trace : ℚ) := by native_decide

/-- **The full characteristic polynomial of `B₂(167)` from its walk counts.** Newton's
    identities on `pₖ = Tr(B₂(167)ᵏ)` yield `[e₀,…,e₁₅]`; the coefficients `(−1)ᵏ eₖ` are
    the charpoly coefficients (constant term `(−1)¹⁵ e₁₅ = 27 = charpoly(0) = −det B`), and
    the factorization is `(T−3)(T²+T−1)Q_b`. No permutation sum is evaluated. -/
theorem elem167 :
    elemList walkCounts167 =
      [1, 4, -17, -78, 99, 578, -212, -2066, 10, 3778, 550, -3351, -710, 1113, 324, -27] := by
  native_decide

/-- **`det B₂(167) = −27`, from the walk counts** (the last elementary symmetric function
    `e₁₅`), the `Fin 15` permutation sum never touched. Matches Sage `.det() = −27`.
    Computation-grade pending `open:fl-equals-det-bridge`. -/
theorem det167_from_walkCounts : (elemList walkCounts167).getLast! = (-27 : ℚ) := by
  rw [elem167]; rfl

/-- **Newton's degree-1 identity**: `e₁ = 4 = Tr B₂(167)` (`b167_trace`, and `walkCounts_anchor`).
    The first nontrivial elementary symmetric function is the trace. -/
theorem trace167_from_walkCounts : (elemList walkCounts167).getD 1 0 = (4 : ℚ) := by
  native_decide

end Framework.Brandt
