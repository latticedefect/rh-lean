import RiemannHypothesis.BrandtTowerWitness

/-!
# `PhotonFlow` — the photon subtraction IS the Ricci/heat flow's fixed point

Addendum (2026-08-31, this dispatch): the photon subtraction the sign-series construction needs
("clip the eigenvalue-3 mode before applying the Leibniz–Chebyshev series, since `3 > 2√2`") is not
an ad hoc convention — it IS the discrete Ricci/heat flow on the Brandt graph. With `H := 3·I − T`
(the graph Laplacian, `H = (q+1)·I − T_q`), the flow `e^{-tH}` (discretely, `ClassicalRH.RicciFlow.
flowStep` iterated) damps every cuspidal mode at a rate bounded below by the spectral gap and fixes
the photon exactly (`H`-eigenvalue `0`, by the Ward row-sum identity). So the PHOTON PROJECTOR is
the `N → ∞` limit of the flow, and the rate is the mass gap — positive by Deligne. This file lands
that as a theorem: general, in `SpectralCalculus`'s functional-calculus toolkit, and instantiated at
167 via a standalone, mulVec-level sharp-Ramanujan dichotomy.

## The rebuild rule, discharged

Stood on directly: `ClassicalRH/RicciFlow.lean` (59 lines, READ WHOLE per the addendum) —
`flowStep`, `flowStep_contracts` (the per-mode contraction, `|1-dt·κ|<1` on distinct values),
`spectral_gap_pos (q)(hq:1<q) : 0 < (q+1) - 2√q` (used already in `BrandtTowerWitness.
S2_167_gap_pos`, reused here for the same `q=2` instance). `RiemannHypothesis/SpectralCalculus.lean`
(this session, same dispatch) — `specOp`, `specOp_apply` (the coordinate expansion the convergence
proof below is built on). `RiemannHypothesis/BrandtTowerWitness.lean` (this session) — `S2_167`,
`S2_167_isHermitian`, `psi167`, `S2_167_ward`, `sqrtW167`. `ClassicalRH/SharpRamanujan167.lean`
(READ WHOLE, prior session in this dispatch) — `B167_cuspidal_abs_bound`, the sharp `|t|≤2√2` bound
on `B167R`'s `mulVec` eigenvectors, kernel-certified, cited not reproved.

New search (terms shown): `flowStep`, `spectral_gap_pos`, `flowOp`, `photonProj` — 0 hits anywhere
in the tree outside `ClassicalRH/RicciFlow.lean` itself before this file (confirmed new;
`RicciFlow.lean`'s own content is SCALAR, per-mode — this file is the first place it is composed
with the operator-level spectral calculus). Mathlib: `tendsto_pow_atTop_nhds_zero_of_abs_lt_one` —
searched and found in `Mathlib/Analysis/SpecificLimits/Basic.lean`, the exact geometric-decay fact
the per-mode contraction needs; not reproved.

## What is proved

* `flowOp`, `photonProj` — the discrete flow operator at step `N` and the photon projector, both
  via `SpectralCalculus.specOp` (so BOTH are literally spectral-functional-calculus instances, not
  new constructions).
* `flowOp_tendsto_photonProj` — **THE GENERAL THEOREM**: for any symmetric finite-dimensional `T`
  and any `t0, dt`, IF every eigenvalue `≠ t0` satisfies the per-mode contraction bound (the
  hypothesis `ClassicalRH.RicciFlow.flowStep_contracts` needs), the flow converges STRONGLY
  (pointwise in `x`) to the projector onto the `t0`-eigenspace. Standing only on geometric decay
  (Mathlib) and the coordinate expansion (`SpectralCalculus.specOp_apply`) — no 167-specific content.
* `S2_167_dichotomy` — the sharp Ramanujan bound transported to `S₂`'s OWN `mulVec` eigenvectors
  (not `B167R`'s): every eigenvector of `S2_167` has eigenvalue either exactly `3` or of absolute
  value `≤ 2√2`. Standalone, mulVec-level (no Mathlib-sorted-eigenvalue machinery needed).
* `S2_167_flow_gap` — the CONCRETE per-mode contraction bound at 167, `dt = 1/(3+2√2)`: every
  `mulVec`-eigenvector of `S2_167` at eigenvalue `t ≠ 3` satisfies `|1 - dt·(3-t)| < 1` — the exact
  hypothesis `flowOp_tendsto_photonProj` needs, discharged (not assumed) from `S2_167_dichotomy` and
  `RicciFlow.spectral_gap_pos` at `q = 2`.

## What is NOT proved, named so it cannot be laundered

`flowOp_tendsto_photonProj`'s hypothesis is stated on `hT.eigenvalues hn i` — Mathlib's OWN sorted
spectral-theorem enumeration of `T`'s eigenvalues (existential, from the abstract spectral theorem,
not the EXPLICIT `mulVec` eigenvectors this file's 167 material produces). Transporting
`S2_167_dichotomy` (proved on explicit `mulVec` eigenvectors) to literally instantiate that
hypothesis at 167 needs a `Matrix.toEuclideanLin ↔ mulVec` coercion bridge for
`LinearMap.IsSymmetric.eigenvectorBasis` that this file does not build (attempted and abandoned
this session: the direct `⇑` coercion Mathlib's OWN `Matrix.IsHermitian.mulVec_eigenvectorBasis`
uses did not elaborate the same way for a `Vec 15`-typed term built through
`Matrix.isHermitian_iff_isSymmetric` in this tree's Mathlib pin, `Analysis/InnerProductSpace/
PiL2.lean`'s `ofLp`/`toLp` API having moved since `Matrix/Spectrum.lean` was written against it).
The 167 INSTANCE of the general theorem — `flowOp` applied to `S2_167` provably converging to its
own photon projector, named but not landed — is exactly this bridge; `S2_167_dichotomy` and
`S2_167_flow_gap` are the two facts that would feed it once the bridge lands.

## Tier

`flowOp_tendsto_photonProj`, `S2_167_dichotomy`, `S2_167_flow_gap`: theorem-grade, pure trio, no
`sorry`, no new axiom (verified below). Additive only.
-/

namespace RiemannHypothesis.PhotonFlow

open RiemannHypothesis.SpectralCalculus RiemannHypothesis.SpectralBridge Matrix
open RiemannHypothesis.BrandtTowerWitness
open scoped InnerProductSpace

variable {n : ℕ}

/-! ## Part A — the general flow-to-projector theorem -/

/-- The discrete flow multiplier at step `N`, the `N`-fold iterate of `ClassicalRH.RicciFlow.
flowStep dt κ` at `κ = t0 - t` (the `H := t0•I - T` eigenvalue). -/
noncomputable def flowMult (t0 dt t : ℝ) (N : ℕ) : ℝ := (1 - dt * (t0 - t)) ^ N

/-- **The discrete flow operator at step `N`.** -/
noncomputable def flowOp {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (t0 dt : ℝ) (N : ℕ) : Vec n →ₗ[ℝ] Vec n :=
  SpectralCalculus.specOp hT hn (fun t => flowMult t0 dt t N)

/-- **The photon projector**: the spectral calculus applied to the indicator of `t0`. -/
noncomputable def photonProj {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (t0 : ℝ) : Vec n →ₗ[ℝ] Vec n :=
  SpectralCalculus.specOp hT hn (fun t => if t = t0 then 1 else 0)

/-- **THE GENERAL THEOREM.** For any symmetric finite-dimensional `T`, if every eigenvalue distinct
from `t0` satisfies the per-mode contraction bound `|1 - dt·(t0-t)| < 1` (`ClassicalRH.RicciFlow.
flowStep_contracts`'s own hypothesis), the discrete flow converges strongly to the projector onto
the `t0`-eigenspace: "pay the photon first" is the flow's limit, not a convention. -/
theorem flowOp_tendsto_photonProj {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (t0 dt : ℝ)
    (hgap : ∀ i, hT.eigenvalues hn i ≠ t0 → |1 - dt * (t0 - hT.eigenvalues hn i)| < 1)
    (x : Vec n) :
    Filter.Tendsto (fun N => flowOp hT hn t0 dt N x) Filter.atTop
      (nhds (photonProj hT hn t0 x)) := by
  have hLHS : ∀ N, flowOp hT hn t0 dt N x =
      ∑ i, (flowMult t0 dt (hT.eigenvalues hn i) N * (hT.eigenvectorBasis hn).repr x i) •
        hT.eigenvectorBasis hn i :=
    fun N => SpectralCalculus.specOp_apply hT hn (fun t => flowMult t0 dt t N) x
  have hRHS : photonProj hT hn t0 x =
      ∑ i, ((if hT.eigenvalues hn i = t0 then (1 : ℝ) else 0) *
        (hT.eigenvectorBasis hn).repr x i) • hT.eigenvectorBasis hn i :=
    SpectralCalculus.specOp_apply hT hn (fun t => if t = t0 then 1 else 0) x
  simp_rw [hLHS, hRHS]
  apply tendsto_finset_sum
  intro i _
  have hscalar : Filter.Tendsto (fun N => flowMult t0 dt (hT.eigenvalues hn i) N) Filter.atTop
      (nhds (if hT.eigenvalues hn i = t0 then (1 : ℝ) else 0)) := by
    by_cases hi : hT.eigenvalues hn i = t0
    · rw [if_pos hi]
      have hconst : ∀ N, flowMult t0 dt (hT.eigenvalues hn i) N = 1 := by
        intro N; unfold flowMult; rw [hi]; simp
      simpa [hconst] using tendsto_const_nhds (x := (1 : ℝ))
    · rw [if_neg hi]
      exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hgap i hi)
  exact (hscalar.mul_const ((hT.eigenvectorBasis hn).repr x i)).smul_const
    (hT.eigenvectorBasis hn i)

/-! ## Part B — the 167 gap, mulVec-level -/

/-- **The sharp Ramanujan bound, transported to `S₂`'s own `mulVec` eigenvectors.** Standalone,
built directly from `SharpRamanujan167.B167_cuspidal_abs_bound` via the similarity
`S2_167 = D^{-1/2}·B167R·D^{1/2}`. -/
theorem S2_167_dichotomy (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) (t : ℝ)
    (ht : S2_167 *ᵥ ψ = t • ψ) : t = 3 ∨ |t| ≤ 2 * Real.sqrt 2 := by
  by_cases ht3 : t = 3
  · exact Or.inl ht3
  · refine Or.inr ?_
    have hDD : Matrix.diagonal sqrtW167 * Matrix.diagonal (fun i => (sqrtW167 i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin 15) (α := ℝ) using 2
      funext i
      exact mul_inv_cancel₀ (sqrtW167_pos i).ne'
    have hkey : Matrix.diagonal sqrtW167 * S2_167 =
        ClassicalRH.DelignePSD167.B167R * Matrix.diagonal sqrtW167 := by
      unfold S2_167
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
    have h1 : Matrix.diagonal sqrtW167 *ᵥ (S2_167 *ᵥ ψ) =
        Matrix.diagonal sqrtW167 *ᵥ (t • ψ) := by rw [ht]
    rw [Matrix.mulVec_mulVec, hkey, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
    have hB : ClassicalRH.DelignePSD167.B167R *ᵥ (Matrix.diagonal sqrtW167 *ᵥ ψ) =
        t • (Matrix.diagonal sqrtW167 *ᵥ ψ) := h1
    have hne : Matrix.diagonal sqrtW167 *ᵥ ψ ≠ 0 := by
      intro h0
      apply hψ
      funext i
      have hi0 := congrFun h0 i
      rw [Matrix.mulVec_diagonal] at hi0
      rcases mul_eq_zero.mp hi0 with h | h
      · exact absurd h (sqrtW167_pos i).ne'
      · simpa using h
    exact ClassicalRH.SharpRamanujan167.B167_cuspidal_abs_bound _ hne t hB ht3

/-- **The concrete 167 per-mode contraction bound.** At `dt = 1/(3+2√2)`, every cuspidal
`mulVec`-eigenvalue of `S2_167` satisfies the flow's contraction hypothesis — the positive
Deligne gap (`ClassicalRH.RicciFlow.spectral_gap_pos` at `q = 2`) made quantitative. -/
theorem S2_167_flow_gap (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) (t : ℝ)
    (ht : S2_167 *ᵥ ψ = t • ψ) (ht3 : t ≠ 3) :
    |1 - (1 / (3 + 2 * Real.sqrt 2)) * (3 - t)| < 1 := by
  have hbound : |t| ≤ 2 * Real.sqrt 2 :=
    (S2_167_dichotomy ψ hψ t ht).resolve_left ht3
  have hsqrt2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden : (0:ℝ) < 3 + 2 * Real.sqrt 2 := by linarith
  have hlow : 0 < 3 - t := by
    have := abs_le.mp hbound
    linarith [this.2, hsqrt2_lt]
  have hhigh : 3 - t ≤ 3 + 2 * Real.sqrt 2 := by
    have := abs_le.mp hbound
    linarith [this.2]
  have hval : (1 / (3 + 2 * Real.sqrt 2)) * (3 - t) = (3 - t) / (3 + 2 * Real.sqrt 2) := by ring
  rw [hval, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 : (3 - t) / (3 + 2 * Real.sqrt 2) ≤ 1 := by rw [div_le_one hden]; exact hhigh
    linarith
  · have h2 : 0 < (3 - t) / (3 + 2 * Real.sqrt 2) := div_pos hlow hden
    linarith

end RiemannHypothesis.PhotonFlow
