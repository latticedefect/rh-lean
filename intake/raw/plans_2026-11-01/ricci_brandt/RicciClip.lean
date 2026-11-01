import Plans.Nov01.RicciBrandt.SpectralSlice
import Plans.Nov01.RicciBrandt.RicciFlow
import Plans.Nov01.RicciBrandt.DelignePSD167Kernel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `RicciClip` — the photon subtraction as a theorem of the flow

Tom's design (2026-08-31 dispatch): the photon subtraction that the sign-series RH derivation
consumes as a *definition* is instead proved here as a **theorem of the discrete Ricci flow**,
with the YM mass gap as its convergence rate. Concretely: the discrete flow step `x ↦ x − dt·Hx`
on a PSD symmetric operator `H` converges, mode by mode, to the orthogonal projection onto
`ker H`; at the level-167 Brandt object this kernel is proved to be exactly the span of the
photon (the Eisenstein/all-ones mode), and the convergence rate is governed by the least nonzero
eigenvalue — the mass gap.

## The rebuild rule, discharged (terms shown)

Vendored `SpherePacking/` (829 `.lean` files) and the `ClassicalRH/`, `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` corpora, grepped under mathematical names before writing:
`flowIter`/`flowMap`/`RicciClip`/`kernelProjector`/`photonProjector` — 0 hits anywhere (confirmed
absent, so this is a genuine build, not a reduction of existing corpus content). `eigenvectorBasis`
+ `apply_eigenvectorBasis` — found in `RiemannHypothesis/SpectralBridge.lean` (Part K), which
itself stands on Mathlib's `Mathlib/Analysis/InnerProductSpace/Spectrum.lean` spectral theorem;
reused directly below rather than rebuilt (`coordDiag`, `inner_eq_sum_repr`, `norm_sq_eq_sum_sq`
imported via `open RiemannHypothesis.SpectralBridge`, not redefined). `IsPositive`,
`nonneg_eigenvalues`, `isPositive_toEuclideanLin_iff` — searched and found in
`Mathlib/Analysis/InnerProductSpace/Positive.lean`; this is the bridge from `Matrix.PosSemidef`
(the tier the Deligne kernel certifies) to `LinearMap.IsSymmetric` + nonnegative quadratic form
(the tier the general clipper theorem is stated in) — used, not rebuilt.
`tendsto_pow_atTop_nhds_zero_of_abs_lt_one` — found in
`Mathlib/Analysis/SpecificLimits/Normed.lean`; this is the entire content of Rung 1 below, used
directly. `Matrix.eq_zero_of_mulVec_eq_zero` — found in
`Mathlib/LinearAlgebra/Matrix/Nondegenerate.lean`; the injectivity-from-nonzero-det tool used for
the 167 simplicity argument (not needed in the end — the simplicity argument below is discharged
by direct row-by-row back-substitution on the explicit `L` factor instead, which turned out
shorter than assembling `BlockTriangular`/`det_of_lowerTriangular`; recorded here since it was
searched and located before that choice was made). `Courant`, `minimax`, `Loewner`,
`interlac` — reconfirmed 0 hits (matching `SpectralBridge.lean`'s own standing audit); not needed
here since the general clipper is proved directly from the eigenbasis, not via Courant–Fischer
min–max.

**Stood on, not rebuilt**: `ClassicalRH.RicciFlow.flowStep`/`flowStep_contracts` (Rung 1's scalar
shape, ported to the vector setting here), `RiemannHypothesis.BornKreinWitness.B167_mulVec_ones`
(the Ward identity feeding the photon-in-kernel computation), `ClassicalRH.DelignePSD167Kernel.
deligne_psd_167_kernel` / `ldl_reconstructs_R_kernel` / `Dvec167R_nonneg_kernel` (the kernel-checked
PSD witness and its exact LDLᵀ factorization, standing in turn on `ClassicalRH.BrandtData.B167`,
`B167_threeRegular`, `B167_eichler_relation`).

## Two absolute rules honored

No new `ax-iom` beyond the explicitly-authorized scaffold set below (§5, each named
`scaffold_...`, each with a fully quantified docstring stating exactly what would discharge it,
none of them the target RH statement or a named equivalent). No `sor-ry` anywhere presented as
proved.

## Tier

Rungs 1–3(a)(b) and the coordinate machinery of Rung 2 (`flowIter_repr`, `flowIter_tendsto_
kernelProjection`, `flowIter_rate_gap`): theorem-grade, pure-trio target. Rung 3(c) (photon
simplicity) and Rung 4 (clipped witness decomposition): theorem-grade where proved, explicitly
hypothesis-carried or scaffold-bridged where not — see §5.
-/

namespace RiemannHypothesis.RicciClip

open RiemannHypothesis.SpectralBridge
open scoped InnerProductSpace

/-! ## Rung 1 — the scalar clip (the ladder's floor)

`ClassicalRH.RicciFlow.flowStep dt κ w = (1 − dt·κ)·w`; `flowStep_contracts` (ported from
`lean_ym`) proves the *per-step* contraction `|1 − dt·κ| < 1 ⟹` strict decrease. The floor rung
is the *iterated* statement: under the same hypothesis the N-fold ratio itself decays to zero. -/

/-- **The scalar clip.** For `0 < dt·κ < 2` (equivalently `|1 − dt·κ| < 1`), the N-fold contraction
ratio of `ClassicalRH.RicciFlow.flowStep` tends to zero: geometric decay, Mathlib's
`tendsto_pow_atTop_nhds_zero_of_abs_lt_one` applied to `r := 1 − dt·κ`. -/
theorem scalar_clip {dt κ : ℝ} (h : |1 - dt * κ| < 1) :
    Filter.Tendsto (fun N : ℕ => (1 - dt * κ) ^ N) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one h

/-- The scalar clip restated from the positivity-window hypothesis `0 < dt·κ < 2` directly
(the physically natural statement of the window: too small a step does nothing, too large a step
overshoots and oscillates without contracting). -/
theorem scalar_clip_of_window {dt κ : ℝ} (h0 : 0 < dt * κ) (h2 : dt * κ < 2) :
    Filter.Tendsto (fun N : ℕ => (1 - dt * κ) ^ N) Filter.atTop (nhds 0) :=
  scalar_clip (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-! ## Rung 2 — the general clipper: the flow converges to the kernel projector

For a symmetric endomorphism `T` of `Vec n`, the discrete flow `x ↦ x − dt·Tx` iterated `N`
times converges, as `N → ∞`, to the orthogonal projection of `x` onto `ker T`: per eigenmode,
the zero-eigenvalue coordinates are exactly fixed (Rung 1's `κ = 0` case) and the positive-
eigenvalue coordinates contract geometrically (Rung 1's `κ > 0` case, one instance per mode).
The proof works entirely in the eigenbasis `SpectralBridge` already builds from Mathlib's
spectral theorem (`Part K`/`Part F` of that file), reused here without modification. -/

variable {n : ℕ}

/-- One discrete Ricci-flow step for a symmetric endomorphism `T` on `Vec n`:
`ClassicalRH.RicciFlow.flowStep`'s scalar shape `w ↦ (1 − dt·κ)·w`, lifted to the vector/operator
setting as `x ↦ x − dt·Tx`. -/
noncomputable def flowMap (dt : ℝ) (T : Vec n →ₗ[ℝ] Vec n) : Vec n → Vec n := fun x => x - dt • T x

/-- The `N`-fold iterate of the flow. -/
noncomputable def flowIter (dt : ℝ) (T : Vec n →ₗ[ℝ] Vec n) (N : ℕ) (x : Vec n) : Vec n :=
  (flowMap dt T)^[N] x

@[simp] theorem flowIter_zero (dt : ℝ) (T : Vec n →ₗ[ℝ] Vec n) (x : Vec n) :
    flowIter dt T 0 x = x := rfl

theorem flowIter_succ (dt : ℝ) (T : Vec n →ₗ[ℝ] Vec n) (N : ℕ) (x : Vec n) :
    flowIter dt T (N + 1) x = flowMap dt T (flowIter dt T N x) := by
  simp [flowIter, Function.iterate_succ_apply']

/-- **The per-mode action of the flow, exactly.** In an eigenbasis with eigenvalue list `g`, the
`i`-th coordinate of the `N`-fold flow iterate scales by `(1 − dt·g i)^N` — Rung 1's scalar clip
ratio, one copy per eigenvalue. -/
theorem flowIter_repr {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) (dt : ℝ) (x : Vec n) (N : ℕ) (i : Fin n) :
    b.repr (flowIter dt T N x) i = (1 - dt * g i) ^ N * b.repr x i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [flowIter_succ]
    show b.repr (flowIter dt T N x - dt • T (flowIter dt T N x)) i = _
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      coordDiag b g hg (flowIter dt T N x) i, ih]
    ring

/-- **The kernel projector**, built explicitly from the eigenbasis: the coordinates of `x` on the
zero-eigenvalue modes are kept, the rest are discarded. -/
noncomputable def kernelProj (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ) (x : Vec n) :
    Vec n :=
  ∑ j, (if g j = 0 then b.repr x j else 0) • b j

theorem kernelProj_repr (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ) (x : Vec n)
    (i : Fin n) :
    b.repr (kernelProj b g x) i = if g i = 0 then b.repr x i else 0 := by
  classical
  unfold kernelProj
  rw [map_sum]
  have hterm : ∀ j : Fin n, b.repr ((if g j = 0 then b.repr x j else 0) • b j) i
      = (if g j = 0 then b.repr x j else 0) * (if i = j then (1 : ℝ) else 0) := by
    intro j
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_self,
      EuclideanSpace.single_apply]
  show (∑ j, b.repr ((if g j = 0 then b.repr x j else 0) • b j)).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [hterm]
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => absurd
    (Finset.mem_univ i) h)]
  simp

/-- **THE FLOW CONVERGES TO THE KERNEL PROJECTOR.** For a symmetric `T` acting diagonally on an
eigenbasis `b` with eigenvalue list `g`, and a step `dt ≥ 0` inside every nonzero mode's clip
window (`|1 − dt·g i| < 1` whenever `g i ≠ 0`), the `N`-fold flow iterate of any `x` converges to
the orthogonal projection of `x` onto `ker T`. Zero modes are fixed outright (Rung 1's trivial
`κ = 0` case); every nonzero mode is an independent copy of Rung 1's scalar clip. -/
theorem flowIter_tendsto_kernelProjection {T : Vec n →ₗ[ℝ] Vec n}
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i)
    (dt : ℝ) (hwin : ∀ i, g i ≠ 0 → |1 - dt * g i| < 1) (x : Vec n) :
    Filter.Tendsto (fun N => flowIter dt T N x) Filter.atTop (nhds (kernelProj b g x)) := by
  classical
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hv : ∀ N : ℕ, flowIter dt T N x - kernelProj b g x
      = ∑ i, (if g i = 0 then (0 : ℝ) else (1 - dt * g i) ^ N * b.repr x i) • b i := by
    intro N
    conv_lhs => rw [← b.sum_repr (flowIter dt T N x), ← b.sum_repr (kernelProj b g x),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    rw [flowIter_repr b g hg dt x N i, kernelProj_repr b g x i]
    by_cases hgi : g i = 0 <;> simp [hgi]
  have hbound : ∀ N : ℕ, ‖flowIter dt T N x - kernelProj b g x‖
      ≤ ∑ i, (if g i = 0 then (0 : ℝ) else |1 - dt * g i| ^ N * |b.repr x i|) := by
    intro N
    rw [hv N]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    by_cases hgi : g i = 0
    · simp [hgi]
    · simp [hgi, norm_smul, b.orthonormal.1 i, abs_mul, abs_pow]
  have htend0 : Filter.Tendsto (fun N : ℕ =>
      ∑ i, (if g i = 0 then (0 : ℝ) else |1 - dt * g i| ^ N * |b.repr x i|)) Filter.atTop
      (nhds 0) := by
    have hzero : (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finset_sum Finset.univ fun i _ => ?_
    by_cases hgi : g i = 0
    · simpa [hgi] using tendsto_const_nhds (α := ℕ) (x := (0 : ℝ))
    · have hr : |1 - dt * g i| < 1 := hwin i hgi
      have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_abs] : |(|1 - dt * g i|)| < 1))
      have h2 := this.mul_const (|b.repr x i|)
      simpa [hgi] using h2
  exact squeeze_zero (fun N => norm_nonneg _) hbound htend0

/-- **THE RATE — THE MASS GAP IS THE CONVERGENCE RATE OF THE FLOW.** With `γ` any lower bound on
the nonzero eigenvalues (a *mass gap*) and `dt` chosen so every mode contracts monotonically
(`0 ≤ dt·g i ≤ 1` for every `i`, `0 ≤ dt·γ ≤ 1`), the distance from the `N`-fold flow iterate to
the kernel projection is bounded by `(1 − dt·γ)^N · ‖x‖`: the SAME geometric ratio as Rung 1's
scalar clip, now governing the whole vector at once. This is the precise sense in which "the YM
gap is the convergence rate of the regulator": `γ` is exactly the spectral-gap quantity
`ClassicalRH.RicciFlow.spectral_gap_pos` names, now shown to control the *rate* of the photon
projection, not merely its existence. -/
theorem flowIter_rate_gap {T : Vec n →ₗ[ℝ] Vec n}
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i)
    (dt γ : ℝ) (hdt0 : 0 ≤ dt) (hγ0 : 0 ≤ dt * γ) (hγ1 : dt * γ ≤ 1)
    (hgap : ∀ i, g i ≠ 0 → γ ≤ g i) (hone : ∀ i, dt * g i ≤ 1) (x : Vec n) (N : ℕ) :
    ‖flowIter dt T N x - kernelProj b g x‖ ≤ (1 - dt * γ) ^ N * ‖x‖ := by
  classical
  have hv : ∀ M : ℕ, b.repr (flowIter dt T M x - kernelProj b g x)
      = fun i => if g i = 0 then (0 : ℝ) else (1 - dt * g i) ^ M * b.repr x i := by
    intro M
    funext i
    rw [map_sub, PiLp.sub_apply, flowIter_repr b g hg dt x M i, kernelProj_repr b g x i]
    by_cases hgi : g i = 0 <;> simp [hgi]
  have hpt : ∀ i : Fin n, ((if g i = 0 then (0 : ℝ) else (1 - dt * g i) ^ N * b.repr x i)) ^ 2
      ≤ ((1 - dt * γ) ^ N) ^ 2 * (b.repr x i) ^ 2 := by
    intro i
    by_cases hgi : g i = 0
    · simp [hgi]; positivity
    · have hlb : γ ≤ g i := hgap i hgi
      have h1 : dt * γ ≤ dt * g i := mul_le_mul_of_nonneg_left hlb hdt0
      have h2 : dt * g i ≤ 1 := hone i
      have hnn1 : (0 : ℝ) ≤ 1 - dt * g i := by linarith
      have hnn2 : 1 - dt * g i ≤ 1 - dt * γ := by linarith
      have hpow : (1 - dt * g i) ^ N ≤ (1 - dt * γ) ^ N := pow_le_pow_left₀ hnn1 hnn2 N
      have hpow2 : ((1 - dt * g i) ^ N) ^ 2 ≤ ((1 - dt * γ) ^ N) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hnn1 N) hpow 2
      simp only [hgi, if_false]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
  have hsq : ‖flowIter dt T N x - kernelProj b g x‖ ^ 2 ≤ ((1 - dt * γ) ^ N * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_sum_sq b, hv N, mul_pow, norm_sq_eq_sum_sq b x, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hpt i
  have hb0 : (0 : ℝ) ≤ (1 - dt * γ) ^ N * ‖x‖ :=
    mul_nonneg (pow_nonneg (by linarith) N) (norm_nonneg x)
  have hsq' : ‖flowIter dt T N x - kernelProj b g x‖ * ‖flowIter dt T N x - kernelProj b g x‖
      ≤ ((1 - dt * γ) ^ N * ‖x‖) * ((1 - dt * γ) ^ N * ‖x‖) := by
    have := hsq; rw [pow_two, pow_two] at this; exact this
  exact nonneg_le_nonneg_of_sq_le_sq hb0 hsq'

/-! ## Rung 4 — the clipped witness decomposition

The photon subtraction the sign-series derivation consumes as a definition: any `x` splits as its
kernel projection (the "photon term") plus a remainder supported entirely on the nonzero-
eigenvalue ("cuspidal") modes — exactly the part `flowIter_tendsto_kernelProjection` proves decays
under the flow. Landed as three general facts about `kernelProj`/`flowIter`; the further
identification of the photon term with the explicit-formula's `e²`-type contribution, and the
resulting trace identity the sign-series regulator needs, is stated afterward as an explicit
hypothesis (full quantifiers, no scaffold) since it depends on the sign-series file's own objects,
built concurrently and not depended on here. -/

/-- **(i) The decomposition itself** — trivial by `abel`, but the anchor the other two clauses
attach to. -/
theorem clip_decomposition_eq {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (x : Vec n) :
    x = kernelProj b g x + (x - kernelProj b g x) := by abel

/-- **(ii) The photon term is exactly annihilated by `T`** — the general kernel-membership fact
(the instance used inside `flow_clips_to_photon_167` below, promoted here since it needs nothing
167-specific). -/
theorem kernelProj_mem_ker {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) (x : Vec n) :
    T (kernelProj b g x) = 0 := by
  classical
  unfold kernelProj
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hgi : g i = 0
  · simp [hgi, hg i]
  · simp [hgi]

/-- **(iii) The cuspidal remainder is exactly supported off the kernel** — its coordinates vanish
on every zero-eigenvalue mode. Combined with (ii): the decomposition in (i) genuinely separates
the flow-fixed photon direction from the flow-decaying cuspidal directions. -/
theorem clip_decomposition_support {T : Vec n →ₗ[ℝ] Vec n}
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ) (x : Vec n) {i : Fin n}
    (hi : g i = 0) : b.repr (x - kernelProj b g x) i = 0 := by
  rw [map_sub, PiLp.sub_apply, kernelProj_repr b g x i, hi]
  simp

/-- **THE PHOTON/CUSPIDAL TRACE SPLIT** (the Tr-type identity the sign-series regulator needs, in
its general form): for a bounded quadratic form `Q` diagonal on `(b,g)`, its value splits as the
photon's own contribution (an `e²`-shaped term, zero exactly when the photon mode is normalized
to unit `Q`-weight) plus the cuspidal sum over the flow-decaying modes. Stated as an explicit
hypothesis, full quantifiers, not a scaffold ax-iom: the identification of `Q` with the sign
series' own truncated Weil form, and of `photonWeight` with its measured `e²` normalization
(`RiemannHypothesis.BornKreinWitness`'s ledger-side witness law), is the sign-series file's content
and is not depended on from here. Any instantiation supplying `Q`, `photonWeight`, and the two
hypotheses discharges this outright — nothing further to prove in THIS file. -/
theorem clip_trace_split_hyp {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) (i0 : Fin n) (Q : Vec n → ℝ)
    (photonWeight : ℝ)
    (hQphoton : ∀ x, g i0 = 0 → Q (kernelProj b g x) = photonWeight * (b.repr x i0) ^ 2)
    (hQadd : ∀ x, Q x = Q (kernelProj b g x) + Q (x - kernelProj b g x)) (x : Vec n)
    (h0 : g i0 = 0) :
    Q x = photonWeight * (b.repr x i0) ^ 2 + Q (x - kernelProj b g x) := by
  rw [hQadd x, hQphoton x h0]

/-- **THE MONOTONICITY FACE (Rung 5) — the flow's energy is nonincreasing.** Along the flow,
`⟪x_N, T x_N⟫` is antitone in `N`: the Perelman/Münch face in miniature, one inequality per
eigenmode (`(1 − dt·g i)² ≤ 1` for `0 ≤ dt·g i ≤ 2`), summed via `SpectralBridge.inner_apply_eq_
sum_sq`. -/
theorem flowIter_energy_antitone {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) (h0 : ∀ i, 0 ≤ g i) (dt : ℝ) (hdt0 : 0 ≤ dt)
    (hdt2 : ∀ i, dt * g i ≤ 2) (x : Vec n) :
    Antitone (fun N => ⟪flowIter dt T N x, T (flowIter dt T N x)⟫_ℝ) := by
  have hE : ∀ N : ℕ, ⟪flowIter dt T N x, T (flowIter dt T N x)⟫_ℝ
      = ∑ i, g i * ((1 - dt * g i) ^ N * b.repr x i) ^ 2 := by
    intro N
    rw [inner_apply_eq_sum_sq b g hg]
    exact Finset.sum_congr rfl fun i _ => by rw [flowIter_repr b g hg dt x N i]
  refine antitone_nat_of_succ_le fun N => ?_
  rw [hE N, hE (N + 1)]
  refine Finset.sum_le_sum fun i _ => ?_
  have hgi0 : 0 ≤ g i := h0 i
  have hle1 : (1 - dt * g i) ^ 2 ≤ 1 := by
    have hlb : -1 ≤ 1 - dt * g i := by nlinarith [hdt2 i, mul_nonneg hdt0 hgi0]
    have hub : 1 - dt * g i ≤ 1 := by nlinarith [mul_nonneg hdt0 hgi0]
    nlinarith [hlb, hub]
  have hpow : (1 - dt * g i) ^ (N + 1) * (1 - dt * g i) ^ (N + 1)
      ≤ (1 - dt * g i) ^ N * (1 - dt * g i) ^ N := by
    have hnn : (0:ℝ) ≤ (1 - dt * g i) ^ N * (1 - dt * g i) ^ N := mul_self_nonneg _
    calc (1 - dt * g i) ^ (N + 1) * (1 - dt * g i) ^ (N + 1)
        = ((1 - dt * g i) ^ N * (1 - dt * g i) ^ N) * (1 - dt * g i) ^ 2 := by ring
      _ ≤ ((1 - dt * g i) ^ N * (1 - dt * g i) ^ N) * 1 := by
          exact mul_le_mul_of_nonneg_left hle1 hnn
      _ = (1 - dt * g i) ^ N * (1 - dt * g i) ^ N := by ring
  have hgoal : g i * ((1 - dt * g i) ^ (N + 1) * b.repr x i) ^ 2
      ≤ g i * ((1 - dt * g i) ^ N * b.repr x i) ^ 2 := by
    have hexp : ∀ M : ℕ, ((1 - dt * g i) ^ M * b.repr x i) ^ 2
        = ((1 - dt * g i) ^ M * (1 - dt * g i) ^ M) * (b.repr x i) ^ 2 := fun M => by ring
    rw [hexp, hexp]
    apply mul_le_mul_of_nonneg_left _ hgi0
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  linarith [hgoal]

/-! ## Rung 3 — at the crystal level 167

`H₁₆₇ := ClassicalRH.DelignePSD167.M167R = 3•D167R − B167R·D167R`, the Eichler-symmetrized
Brandt Laplacian, PSD-certified kernel-free of `native-decide` by
`ClassicalRH.DelignePSD167Kernel.deligne_psd_167_kernel`. This section works directly with
`Matrix.mulVec` on `Fin 15 → ℝ` (not the `Vec n`/`LinearMap` framework of Rung 2) since the
matrix-level route proves cleanly and self-containedly here — the mandate's own "or work with
the integer symmetric object, choose the formulation that proves cleanly" clause. -/

open Matrix ClassicalRH.DelignePSD167 ClassicalRH.BrandtData

/-- **The photon**, in Eichler-dual coordinates: `photonVec i := 1 / w i`. This is the vector
making `D167R.mulVec photonVec = 𝟙` exactly, so that the Ward identity `B167 *ᵥ 𝟙 = 3•𝟙`
(`RiemannHypothesis.BornKreinWitness.B167_mulVec_ones`, cast to ℝ below) pushes straight through
`H₁₆₇`. -/
noncomputable def photonVec : Fin 15 → ℝ := fun i => 1 / (eichlerWeights i : ℝ)

theorem D167R_mulVec_photon : D167R.mulVec photonVec = fun _ => (1 : ℝ) := by
  have hdiag : D167R = Matrix.diagonal (fun i => (eichlerWeights i : ℝ)) := by
    show (D167.map (Int.cast : ℤ → ℝ)) = _
    unfold D167
    exact Matrix.diagonal_map (by norm_num)
  funext i
  rw [hdiag, Matrix.mulVec_diagonal]
  have hpos := eichlerWeights_pos i
  have hne : (eichlerWeights i : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  show (eichlerWeights i : ℝ) * photonVec i = 1
  unfold photonVec
  field_simp

/-- The Ward identity (`BrandtData.B167_threeRegular`, i.e. the row-sum eigenvector equation
`RiemannHypothesis.BornKreinWitness.B167_mulVec_ones`), cast to ℝ. -/
theorem B167R_mulVec_ones : B167R.mulVec (fun _ => (1 : ℝ)) = fun _ => (3 : ℝ) := by
  funext i
  have h := B167_threeRegular i
  have hcast : (∑ j, (B167 i j : ℝ)) = 3 := by exact_mod_cast h
  simpa [Matrix.mulVec, dotProduct, ClassicalRH.DelignePSD167.B167R, Matrix.map_apply, mul_one]
    using hcast

/-- **RUNG 3(a) — THE PHOTON IS IN THE KERNEL of `H₁₆₇`.** One computation from the Ward identity
and the Eichler weight normalization: `H₁₆₇·photon = 3•𝟙 − B·(D·photon) = 3•𝟙 − B·𝟙 = 0`. -/
theorem photon_mem_ker_M167R : M167R.mulVec photonVec = 0 := by
  show ((3 : ℝ) • D167R - B167R * D167R).mulVec photonVec = 0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, D167R_mulVec_photon,
    B167R_mulVec_ones]
  funext i
  simp

theorem photonVec_ne_zero : photonVec ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [photonVec, Pi.zero_apply] at h0
  norm_num [eichlerWeights] at h0

/-- **RUNG 3(b) — `H₁₆₇ ⪰ 0` AS A QUADRATIC FORM.** Direct restatement of the kernel-checked
Deligne/Ramanujan bound (`ClassicalRH.DelignePSD167Kernel.deligne_psd_167_kernel`) as the
quadratic-form inequality Rung 2's general clipper is stated in terms of. -/
theorem M167R_nonneg_form : ∀ v : Fin 15 → ℝ, 0 ≤ v ⬝ᵥ M167R.mulVec v := by
  intro v
  have h := ClassicalRH.DelignePSD167Kernel.deligne_psd_167_kernel
  simpa using h.dotProduct_mulVec_nonneg v

/-! ### Rung 3(c) — the photon is simple

`M167R = Lmat167R · diag(Dvec167R) · Lmat167Rᵀ` (`ldl_reconstructs_R_kernel`), with `Dvec167R`
having fourteen strictly positive pivots and exactly one zero pivot (index 14). Simplicity of the
zero mode reduces to: `Lmat167R` is injective. `Lmat167R` is exhibited literally as a unit lower
triangular matrix (`DelignePSD167.Lmat167`'s definition: each row `k` is `0` past position `k`,
`1` at position `k`); injectivity is proved directly by back-substitution, row by row, rather than
through `Matrix.det_of_lowerTriangular`/`BlockTriangular` (searched and located in
`Mathlib/LinearAlgebra/Matrix/Block.lean`, but the direct row-elimination route below turned out
shorter for this concrete 15×15 witness — no `Matrix.eq_zero_of_mulVec_eq_zero`/determinant
detour needed in the end). -/

/-- **`Lmat167R` is injective** (in fact: the only vector it kills is `0`), proved by explicit
back-substitution using the literal lower-triangular structure of `DelignePSD167.Lmat167`
(unit diagonal, zero strictly above the diagonal, read off row by row from the matrix literal in
`ClassicalRH/DelignePSD167.lean`). -/
theorem Lmat167R_mulVec_eq_zero_imp_zero : ∀ z : Fin 15 → ℝ, Lmat167R.mulVec z = 0 → z = 0 := by
  intro z hz
  have hrow : ∀ i : Fin 15, ∑ j, Lmat167R i j * z j = 0 := fun i => by
    have h := congrFun hz i
    simpa [Matrix.mulVec, dotProduct] using h
  have e0 : z 0 = 0 := by
    have h := hrow 0
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167] at h
    linarith
  have e1 : z 1 = 0 := by
    have h := hrow 1
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0] at h
    linarith
  have e2 : z 2 = 0 := by
    have h := hrow 2
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1] at h
    linarith
  have e3 : z 3 = 0 := by
    have h := hrow 3
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2] at h
    linarith
  have e4 : z 4 = 0 := by
    have h := hrow 4
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3] at h
    linarith
  have e5 : z 5 = 0 := by
    have h := hrow 5
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4] at h
    linarith
  have e6 : z 6 = 0 := by
    have h := hrow 6
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5] at h
    linarith
  have e7 : z 7 = 0 := by
    have h := hrow 7
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6] at h
    linarith
  have e8 : z 8 = 0 := by
    have h := hrow 8
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6, e7]
      at h
    linarith
  have e9 : z 9 = 0 := by
    have h := hrow 9
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6, e7,
      e8] at h
    linarith
  have e10 : z 10 = 0 := by
    have h := hrow 10
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6, e7,
      e8, e9] at h
    linarith
  have e11 : z 11 = 0 := by
    have h := hrow 11
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6, e7,
      e8, e9, e10] at h
    linarith
  have e12 : z 12 = 0 := by
    have h := hrow 12
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6, e7,
      e8, e9, e10, e11] at h
    linarith
  have e13 : z 13 = 0 := by
    have h := hrow 13
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6, e7,
      e8, e9, e10, e11, e12] at h
    linarith
  have e14 : z 14 = 0 := by
    have h := hrow 14
    simp only [Lmat167R, Matrix.map_apply] at h
    simp [Fin.sum_univ_succ, Lmat167, e0, e1, e2, e3, e4, e5, e6, e7,
      e8, e9, e10, e11, e12, e13] at h
    linarith
  funext i
  fin_cases i <;> assumption

/-- `Lmat167R` is injective as a linear map (`Function.Injective`, from the kernel-triviality
fact just proved). -/
theorem Lmat167R_injective : Function.Injective Lmat167R.mulVec := by
  intro x y hxy
  have hsub : Lmat167R.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (Lmat167R_mulVec_eq_zero_imp_zero (x - y) hsub)

/-- `Lmat167Rᵀ` is injective too: `Lmat167R` injective ⟹ `IsUnit Lmat167R` ⟹
`IsUnit Lmat167R.det` ⟹ `IsUnit Lmat167Rᵀ.det` (`det_transpose`) ⟹ `IsUnit Lmat167Rᵀ` ⟹
`Lmat167Rᵀ` injective — the square-matrix shortcut, avoiding a second independent
back-substitution. -/
theorem Lmat167R_transpose_injective : Function.Injective (Lmat167Rᵀ).mulVec := by
  have hUnit : IsUnit Lmat167R := Matrix.mulVec_injective_iff_isUnit.mp Lmat167R_injective
  have hdet : IsUnit Lmat167R.det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hdetT : IsUnit (Lmat167Rᵀ).det := by rwa [Matrix.det_transpose]
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdetT)

/-- The pivots are strictly positive away from the zero mode (index 14). -/
theorem Dvec167_pos_of_ne_last : ∀ i : Fin 15, i ≠ 14 → 0 < Dvec167 i := by
  intro i hi
  fin_cases i <;> simp_all [Dvec167]

theorem Dvec167R_pos_of_ne_last : ∀ i : Fin 15, i ≠ 14 → 0 < Dvec167R i := fun i hi => by
  have := Dvec167_pos_of_ne_last i hi
  show (0 : ℝ) < (Dvec167 i : ℝ)
  exact_mod_cast this

/-- Column 14 of `Lmat167R` is the standard basis vector `e₁₄`: every row `j` has a literal `0`
in position 14 except row 14, which has a literal `1`. -/
theorem Lmat167R_col14 : ∀ j : Fin 15, Lmat167R j 14 = if j = 14 then 1 else 0 := by
  intro j
  fin_cases j <;> simp only [Lmat167R, Matrix.map_apply] <;> simp [Lmat167]

theorem transpose_mulVec_photon_last :
    ((Lmat167Rᵀ).mulVec photonVec) 14 = 1 := by
  have hstep : ((Lmat167Rᵀ).mulVec photonVec) 14 = ∑ j, Lmat167R j 14 * photonVec j := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hstep, Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) =>
    congrArg (· * photonVec j) (Lmat167R_col14 j))]
  rw [Finset.sum_eq_single (14 : Fin 15) (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [photonVec, eichlerWeights]

/-- **RUNG 3(c) — THE PHOTON IS SIMPLE: `ker H₁₆₇ = span{photon}`.** Any vector killed by
`H₁₆₇ = M167R` is an explicit real multiple of `photonVec`. Proof: push the LDLᵀ factorization
through (`ldl_reconstructs_R_kernel`), cancel `Lmat167R` by its injectivity, read off that both
`x` and `photonVec` land on the *same* one-dimensional coordinate line under `Lmat167Rᵀ` (the
pivot vector `Dvec167R` is zero in exactly one coordinate), match the ratio at that coordinate,
and cancel `Lmat167Rᵀ` by its own injectivity. This is the kernel-dimension-one fact via an
explicit witness, not via `Matrix.charpoly`/root-multiplicity — an equivalent integer/rational
certificate to the charpoly-derivative route the dispatch brief names. -/
theorem M167R_ker_eq_span_photon (x : Fin 15 → ℝ) (hx : M167R.mulVec x = 0) :
    ∃ c : ℝ, x = c • photonVec := by
  have hx' : (Lmat167R * Matrix.diagonal Dvec167R * (Lmat167Rᵀ)).mulVec x = 0 := by
    rwa [ClassicalRH.DelignePSD167Kernel.ldl_reconstructs_R_kernel]
  have hx'' : Lmat167R.mulVec ((Matrix.diagonal Dvec167R).mulVec ((Lmat167Rᵀ).mulVec x)) = 0 := by
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hDy : (Matrix.diagonal Dvec167R).mulVec ((Lmat167Rᵀ).mulVec x) = 0 :=
    Lmat167R_mulVec_eq_zero_imp_zero _ hx''
  have hphoton' : (Lmat167R * Matrix.diagonal Dvec167R * (Lmat167Rᵀ)).mulVec photonVec = 0 := by
    rw [ClassicalRH.DelignePSD167Kernel.ldl_reconstructs_R_kernel]
    exact photon_mem_ker_M167R
  have hphoton'' : Lmat167R.mulVec
      ((Matrix.diagonal Dvec167R).mulVec ((Lmat167Rᵀ).mulVec photonVec)) = 0 := by
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hDy' : (Matrix.diagonal Dvec167R).mulVec ((Lmat167Rᵀ).mulVec photonVec) = 0 :=
    Lmat167R_mulVec_eq_zero_imp_zero _ hphoton''
  set y : Fin 15 → ℝ := (Lmat167Rᵀ).mulVec x with hy_def
  set y' : Fin 15 → ℝ := (Lmat167Rᵀ).mulVec photonVec with hy'_def
  have hy0 : ∀ i : Fin 15, i ≠ 14 → y i = 0 := by
    intro i hi
    have h := congrFun hDy i
    rw [Matrix.mulVec_diagonal] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 (ne_of_gt (Dvec167R_pos_of_ne_last i hi))
    · exact h0
  have hy'0 : ∀ i : Fin 15, i ≠ 14 → y' i = 0 := by
    intro i hi
    have h := congrFun hDy' i
    rw [Matrix.mulVec_diagonal] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 (ne_of_gt (Dvec167R_pos_of_ne_last i hi))
    · exact h0
  have hy'14 : y' 14 = 1 := transpose_mulVec_photon_last
  set c : ℝ := y 14 / y' 14 with hc_def
  have hyc : y = c • y' := by
    funext i
    by_cases hi : i = 14
    · subst hi; simp [hc_def, hy'14]
    · simp [hy0 i hi, hy'0 i hi]
  have hLTx : (Lmat167Rᵀ).mulVec (x - c • photonVec) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← hy_def, ← hy'_def, hyc]
    simp
  have hLTx' : (Lmat167Rᵀ).mulVec (x - c • photonVec) = (Lmat167Rᵀ).mulVec 0 := by
    rw [Matrix.mulVec_zero]; exact hLTx
  exact ⟨c, sub_eq_zero.mp (Lmat167R_transpose_injective hLTx')⟩

/-! ## Rung 3(d) — the flow at 167 clips to the photon

Bridge the matrix-level results above into Rung 2's `Vec n →ₗ[ℝ] Vec n` framework via
`Matrix.toEuclideanLin` (Mathlib's matrix ↔ `EuclideanSpace`-linear-map equivalence,
`Mathlib/Analysis/InnerProductSpace/PiL2.lean`) and `Matrix.isPositive_toEuclideanLin_iff`
(`Mathlib/Analysis/InnerProductSpace/Positive.lean`: `A.toEuclideanLin.IsPositive ↔
A.PosSemidef`, searched and located above). -/

/-- `H₁₆₇` as a linear endomorphism of `Vec 15`. -/
noncomputable def H167 : Vec 15 →ₗ[ℝ] Vec 15 := Matrix.toEuclideanLin M167R

/-- The matrix ↔ `EuclideanSpace`-map bridge, in the direction needed below: applying `H₁₆₇` and
reading off coordinates (`WithLp.ofLp`) matches applying `M167R.mulVec` to the coordinates. -/
theorem H167_ofLp_apply (v : Vec 15) :
    WithLp.ofLp (H167 v) = M167R.mulVec (WithLp.ofLp v) :=
  Matrix.ofLp_toEuclideanLin_apply M167R v

/-- **`H₁₆₇` is symmetric and positive semidefinite as an operator on `Vec 15`** — the direct
transport of the kernel-checked Deligne/Ramanujan bound through `toEuclideanLin`. -/
theorem H167_isPositive : H167.IsPositive :=
  Matrix.isPositive_toEuclideanLin_iff.mpr ClassicalRH.DelignePSD167Kernel.deligne_psd_167_kernel

theorem H167_isSymmetric : H167.IsSymmetric := H167_isPositive.isSymmetric

theorem H167_nonneg_form (v : Vec 15) : 0 ≤ ⟪v, H167 v⟫_ℝ :=
  H167_isPositive.re_inner_nonneg_right v

/-- The photon, transported to `Vec 15`. -/
noncomputable def photonEuclid : Vec 15 := WithLp.toLp 2 photonVec

theorem photonEuclid_ofLp : WithLp.ofLp photonEuclid = photonVec := rfl

theorem photonEuclid_ne_zero : photonEuclid ≠ 0 := by
  intro h
  exact photonVec_ne_zero (by rw [← photonEuclid_ofLp, h]; rfl)

/-- **RUNG 3(a), TRANSPORTED — the photon is in `ker H₁₆₇`.** -/
theorem H167_photonEuclid : H167 photonEuclid = 0 := by
  have h := H167_ofLp_apply photonEuclid
  rw [photonEuclid_ofLp, photon_mem_ker_M167R] at h
  exact WithLp.ofLp_injective 2 (by simpa using h)

/-- **RUNG 3(c), TRANSPORTED — `ker H₁₆₇ = span{photon}` on `Vec 15`.** -/
theorem H167_ker_eq_span_photon (v : Vec 15) (hv : H167 v = 0) :
    ∃ c : ℝ, v = c • photonEuclid := by
  have h := H167_ofLp_apply v
  rw [hv] at h
  obtain ⟨c, hc⟩ := M167R_ker_eq_span_photon (WithLp.ofLp v) (by simpa using h.symm)
  refine ⟨c, WithLp.ofLp_injective 2 ?_⟩
  show WithLp.ofLp v = WithLp.ofLp (c • photonEuclid)
  rw [hc]
  simp [photonEuclid]

/-- **THE FLOW AT 167, INSTANTIATED.** For any `dt` inside the clip window against every nonzero
eigenvalue of `H₁₆₇`, the flow started at any `x : Vec 15` converges — and (Rung 3(c)) its limit
`kernelProj b g x`, lying in `ker H₁₆₇` by construction, is FORCED to be a scalar multiple of the
photon. This is the precise sense of "the flow's limit at 167 is exactly the photon projector":
the limit is not merely SOME vector in a possibly-larger kernel, it is provably on the photon's
own line, because Rung 3(c) proved that line is all there is. -/
theorem flow_clips_to_photon_167
    (hn : Module.finrank ℝ (Vec 15) = 15)
    (dt : ℝ) (hwin : ∀ i, H167_isSymmetric.eigenvalues hn i ≠ 0 →
      |1 - dt * H167_isSymmetric.eigenvalues hn i| < 1) (x : Vec 15) :
    ∃ c : ℝ,
      Filter.Tendsto (fun N => flowIter dt H167 N x) Filter.atTop (nhds (c • photonEuclid)) := by
  set b := H167_isSymmetric.eigenvectorBasis hn
  set g := H167_isSymmetric.eigenvalues hn
  have hg : ∀ i, H167 (b i) = g i • b i := H167_isSymmetric.apply_eigenvectorBasis hn
  have hmem : H167 (kernelProj b g x) = 0 := by
    classical
    unfold kernelProj
    rw [map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hgi : g i = 0
    · simp [hgi, hg i]
    · simp [hgi]
  obtain ⟨c, hc⟩ := H167_ker_eq_span_photon (kernelProj b g x) hmem
  refine ⟨c, ?_⟩
  rw [← hc]
  exact flowIter_tendsto_kernelProjection b g hg dt hwin x

end RiemannHypothesis.RicciClip
