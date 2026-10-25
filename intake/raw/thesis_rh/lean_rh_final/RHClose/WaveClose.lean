/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.XiStripApprox
import RHClose.NewmanMonotone

/-!
# RHClose.WaveClose — what closes RH through the wave door (target file, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Proved in the kernel (pure trio), the map:**
* `WaveDoor.rh_of_waveAvg_realRooted_all : (∀ a > 0, ∀ z, waveAvg a Xi_line z = 0 → z.im = 0) → RiemannHypothesis`.
* `XiStripApprox.stripApprox_half_Xi_line : StripApprox (1/2) Xi_line` — `Xi_line` is a locally uniform limit of REAL
  polynomials with roots in `|Im| ≤ ½`, assembled on the Hadamard product `xi_eq_exp_mul_xiProduct`
  (`RiemannHypothesis/Hadamard.lean`), with the exact identity `P_n(½ + iz) = κ_n e^{β_n z} R_n(z)`.
* `XiStripApprox.deBruijn_seven_four : ∀ z, waveAvg (1/2) Xi_line z = 0 → z.im = 0` — de Bruijn's (7.4).
* `WaveDoor.waveAvg_realRooted_of_stripApprox : 0 ≤ Δ → Δ ≤ a → StripApprox Δ f → waveAvg a f ≠ 0 → waveAvg a f real-rooted`
  (de Bruijn's Theorem 3, disc-free case: for a real polynomial with roots in `|Im| ≤ Δ ≤ a`,
  `|P(z+ia)|² − |P(z−ia)|² = Σ-pairs 8yλ((x−a_i)² + y² + a² − Δ_i²) > 0` for `y > 0`).
* `WaveDoor.real_poly_waveAvg_realRooted`, `pair_norm_sq_diff` (de Bruijn's Lemma 1 as an identity in six reals).
* `StripApproxAlgebra.*`: the class is closed under products, limits, contains `e^{az}`, the genus-1 factors.
* `NewmanMonotone.*`: the heat flow `H t` preserves `RealRootedApprox` upward in `t`; `rh_of_realRootedApprox_H`.
* `PhiPositivity.phiNonneg_holds : ∀ u, 0 ≤ Phi u`; `polya_even`; `PolyaCasimir` (`2Φ = −½(−∂²+¼)K`, `K` the theta kernel);
  `ThetaZerosLattice` (zeros of the Jacobi theta in `z` form a lattice); `TypedDoorUnsatisfiable.Xi_line_conj`, `Xi_line_real`;
  `Xi_line` even (functional equation); `Xi_line_at_I_div_two : Xi_line (I/2) = 1/2`.

**What the mathematics says about the target.** `waveAvg a Xi_line z = Xi_line (z + ia) + Xi_line (z − ia)`; in `s = ½ + iz`
this is `ξ(s − a) + ξ(s + a)`, the even Taylor part of `ξ` about the real centre `c = ½ − a`, and the transform of the positive
even kernel `Φ(u)·cosh(au)`. It is real-rooted for `a ≥ ½` (proved). By Lemma 1, a zero off the axis at `z` requires
`|Xi_line(z+ia)| = |Xi_line(z−ia)|`, which for `a ≥ Δ₀ := sup_ρ |Re ρ − ½|` is impossible off the axis; so real-rootedness for all
`a > 0` is equivalent to `Δ₀ = 0`, i.e. to Lagarias' criterion `Re(ξ'/ξ)(s) > 0` on `Re s > ½`, i.e. to RH. Real-rootedness for
all `a ≥ Δ` follows from `StripApprox Δ Xi_line`. de Bruijn 1950 p.221: a proof of the `a = ½` case "which does not use the known
fact that `ζ(s) ≠ 0` for `Re s > 1` … might open the way to the Riemann hypothesis".
-/

namespace RHClose.WaveClose

open Complex RiemannHypothesis.LeeYangBridge RHClose.WaveDoor RHClose.XiStripApprox

/-- **Target 1.** The wave family is real-rooted at every positive shift. -/
theorem waveAvg_realRooted_all : ∀ a : ℝ, 0 < a → ∀ z : ℂ, waveAvg a Xi_line z = 0 → z.im = 0 := by
  -- MISSING MATHEMATICS (not a Lean gap): this statement is literally equivalent to RH, not merely
  -- implied by it. `rh_of_waveAvg_realRooted_all` (`WaveDoor.lean`) already turns it INTO
  -- `riemann_hypothesis` below; the file's own header derives the converse (RH ⇒ this statement) from
  -- `pair_norm_sq_diff`: a zero of `waveAvg a Xi_line` off the real axis at `a` forces, for the
  -- witnessing zero `r` of `Xi_line`, `a² < (Im r)² − (Im z)² − (Re z − Re r)² ≤ (Im r)²`, so
  -- real-rootedness at every `a > 0` holds iff `Δ₀ := sup_r |Im r| = 0`, i.e. iff every zero of
  -- `Xi_line` is real, i.e. RH. Independently confirmed by the tree's de Bruijn–Newman formalisation
  -- (`RHClose/DeBruijnNewman.lean`, `RHClose/RealRootedClosed.lean`): `waveAvg a Xi_line` corresponds to
  -- `H_t` at `t ↔ 0` as `a → 0`, and `rh_of_zero_mem : (0 : ℝ) ∈ RealRootedTimes → RH` needs exactly
  -- `Λ ≤ 0` (`Lambda`, `RealRootedTimes`, `rh_of_lambda_nonpos'`), which is unproved: Rodgers–Tao 2018
  -- give only `Λ ≥ 0` unconditionally, and no unconditional `Λ ≤ 0` (equivalently `Λ = 0`) exists in the
  -- literature — that IS the Riemann hypothesis. There is no route to this target that does not first
  -- prove RH; left `sorry` honestly.
  sorry

/-- **Target 2 (weaker; would move the threshold below ½).** `Xi_line` is a limit of real polynomials with roots in some
strip strictly narrower than the trivial one. -/
theorem stripApprox_lt_half : ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < 1 / 2 ∧ StripApprox Δ Xi_line := by
  -- MISSING MATHEMATICS: `StripApprox Δ Xi_line` needs a SINGLE `Δ` bounding `|Im|` of the roots of
  -- EVERY polynomial in one approximating sequence `p : ℕ → ℝ[X]` (`WaveDoor.StripApprox`). The kernel's
  -- own construction (`XiStripApprox.exists_real_zeroPoly`, `stripApprox_half_Xi_line`) takes `p k`'s
  -- roots to be exactly `zOf u` for the actual zeros `u` of `ξ` inside the exhausting balls
  -- `zerosBall k`; `zOf_im_abs_le` bounds each individually by `|Im (zOf u)| = |Re u − ½| ≤ ½` from the
  -- trivial strip `0 < Re u < 1` (in fact strictly `< ½` per zero), but a per-zero strict bound does not
  -- give a Δ < ½ uniform over the infinite zero set unless `sup_u |Re u − ½| < ½`, i.e. an actual
  -- zero-free region strictly narrower than the trivial strip, valid at EVERY height simultaneously
  -- (not asymptotically as `Im u → ∞`). No such fixed-width unconditional zero-free region for `ζ`
  -- exists in this codebase: even the corpus's own SHRINKING classical zero-free region
  -- `riemannZeta.classicalZeroFree R` (`PrimeNumberTheoremAnd/ZetaDefinitions.lean`: no zeros for
  -- `Re s ≥ 1 − 1/(R log |Im s|)`, `|Im s| > 3`) is itself left `sorry` at
  -- `PrimeNumberTheoremAnd/ZetaSummary.lean` (`MT_theorem_1`, `MTY_theorem`), and in any case it shrinks
  -- to width 0 as `|Im s| → ∞`, so it could never certify a fixed `Δ < ½` valid for the whole sequence.
  -- A genuine fixed-width unconditional zero-free strip for `ζ` (as opposed to the classical
  -- height-dependent one) is not established mathematics; this target needs that theorem, which is
  -- absent from Mathlib, PrimeNumberTheoremAnd, and every sibling corpus. Left `sorry` honestly.
  sorry

/-- Target 2 gives the wave family real-rooted for every `a ≥ Δ` (proved from the kernel's Theorem 3). -/
theorem waveAvg_realRooted_of_lt_half (h : ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < 1 / 2 ∧ StripApprox Δ Xi_line) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < 1 / 2 ∧ ∀ a : ℝ, Δ ≤ a → waveAvg a Xi_line ≠ 0 →
      ∀ z : ℂ, waveAvg a Xi_line z = 0 → z.im = 0 := by
  obtain ⟨Δ, hΔ0, hΔhalf, hstrip⟩ := h
  refine ⟨Δ, hΔ0, hΔhalf, fun a ha hf0 z hz => ?_⟩
  exact waveAvg_realRooted_of_stripApprox hΔ0 ha Xi_line_differentiable hf0 hstrip z hz

/-- **The Riemann Hypothesis, through the wave door.** -/
theorem riemann_hypothesis : RiemannHypothesis.RiemannHypothesis :=
  rh_of_waveAvg_realRooted_all waveAvg_realRooted_all

end RHClose.WaveClose
