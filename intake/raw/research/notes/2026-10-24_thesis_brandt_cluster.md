# The thesis's Brandt photon/cusp cluster, read in full (2026-10-24)

Reader: an Opus agent, read-only, over `thesis_final/`. Every claim below was checked against the Lean source or the
recorded verification notes; nothing was built. `R` = `thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/`.

## Summary

The exact photon/cusp split is proved in Lean using only the standard axioms. It is a rank-one identity at each
finite level. The cusp-side Ramanujan bound is proved in Lean at exactly one level and one prime, (p, q) = (167, 2),
by an exact rational certificate checked with `native_decide`. Everywhere else it is an explicit hypothesis, a
citation, or (in three older files) an axiom that is outright inconsistent. No Lean statement says the cusp part is
O(p^{1/2}) or that there is square-root cancellation. The link from the split to ζ(s) is proved only on the photon
line, as an identity of Dirichlet series for Re s > 2.

## 1. The objects and the split that is proved

**The abstract tower, `R/HeckeLOperator.lean`, `structure HeckeTower (H N)`.** Fields: `T : ℕ → Matrix (Fin H) (Fin H) ℤ`
with `T_one`; `commute`; `multiplicative` on coprime indices; `recursion` at good primes p ∤ N
(`T (p^(k+2)) = T p * T (p^(k+1)) - p • T (p^k)`); `nonneg` entries; `ward_prime`:
`T p *ᵥ (fun _ => 1) = (p+1) • (fun _ => 1)` for p ∤ N. The photon is `def photon (H) : Fin H → ℤ := fun _ => 1`
(row sums σ₁). No `HeckeTower 15 167` inhabitant is built in that file.

**The level structure, `R/InvoluteQToP.lean`.** `structure InvolutedHeckeTower (H p)` adds `level_prime`,
`level_involution : T p * T p = 1`, `level_photon : T p *ᵥ photon H = photon H`. Also
`wavePhotonEigenvalue p n := if n = p then 1 else σ₁(n)` and `wave_photon_eigen_through_level`:
`T_n 𝟙 = wavePhotonEigenvalue p n • 𝟙` for 0 < n ≤ p.

**The concrete Brandt matrices.**
- `16_riemann_hypothesis/lean_flt_base/FLTBase/SSCarrier.lean` builds the tower at each prime q ≥ 5, on Lean 4.33
  against the FLT repo (commit aa2d8b34): `T_ℓ` = transpose of FLT's `SSLevelDatum.vertexHecke ℓ` on the supersingular
  places of X₀(1) over F̄_q; `T_q` = Frobenius permutation (an involution); `T_n` via `HeckeTowerFromPrimes.lean`
  (`primePowT` by the Hecke recursion, composite n a `noncommProd`); rank `ssH q = q/12 + [q≡2 mod 3] + [q≡3 mod 4]`;
  Eichler weights `jWidth ∈ {1,2,3}`.
- In the Lean 4.28 tree that RHClose builds against these are stubs: `R/SupersingularTowerInput.lean` has
  `def tower … := sorry`, `def metric … := sorry`, `theorem ss_fixedPair_limit … := by sorry` ("EXTERNAL INPUT"; the
  4.33 compile is unfinished).

**The inner product.** `structure HeckeEichlerMetric` (InvoluteQToP): `weight > 0`,
`eichler : T n i j * weight j = T n j i * weight i`; `ip u v = ∑ i, u i * v i / weight i`
(`HeckeEichlerMetric.toHeckeInnerProduct` proves the operators self-adjoint).

**Normalized coordinates, `R/JacquetLanglandsAdelicLift.lean`.** `eichlerNormalization M = diagonal (1/√wᵢ)`;
`canonicalNormalizedHeckeLift`: `adelicHecke n = N·T_n·N⁻¹`, symmetric (`_adjoint`). Calling them automorphic needs
Jacquet–Langlands/FLT, not supplied.

**The prime-power teeth.** `R/BrandtVPacketSynthesis.lean`: `packetV S M q a` = `adelicHecke q` (a = 1) or
`adelicHecke (q^a) − adelicHecke (q^(a−2))`. `R/BrandtAllPrimePowerV.lean`: `vMassNorm (q,a) = q^(a−1) + q^a`.

**The photon vector is mass-weighted.** `R/BrandtVPhoton.lean`: `packetPhoton M = eichlerNormalization M *ᵥ 𝟙`.
Proved: `packetV_photon_eigen … (hq : q.Prime) (ha : 1 ≤ a) (hlevel : q ^ a < p) : packetV S M q a *ᵥ packetPhoton M =
vMassNorm (q, a) • packetPhoton M`. Euclidean orthogonality to `packetPhoton` = Σ xᵢ/wᵢ = 0 = Eichler orthogonality
to 𝟙; at level 167 `ClassicalRH/SharpRamanujan167.lean :: cuspidal_eichlerWeighted_sum_zero`. (The ch16 paper's
"(1,…,1)/√H" with Euclidean orthogonality is only right for equal weights; the Lean uses the weighted version.)

**The split, `R/BrandtVPhotonSplit.lean`.** `photonProjector u := vecMulVec u u`, `unitPacketPhoton M`,
`cuspPacketV M q a := packetV S M q a − vMassNorm (q,a) • photonProjector (unitPacketPhoton M)`. Proved:
```
theorem trace_mul_eq_photon_add_complement (u) (hu : u ⬝ᵥ u = 1) (A B) (α β)
    (hAu : A *ᵥ u = α • u) (hBu : B *ᵥ u = β • u) :
    Matrix.trace (A * B) = α * β +
      Matrix.trace ((A - α • photonProjector u) * (B - β • photonProjector u))
```
and its Brandt instance `vTraceProduct_eq_photon_add_complement` (q, r prime, q^a < p, r^b < p). Also
`cuspPacketV_photon_zero`, `cuspPacketV_transpose`, `packetEnergy_eq_photon_add_cusp`. The recorded check
`R/verification/September19VPhotonSplit.md`: compiles, all seven printed axiom sets standard.
Scalar level: `InvoluteQToP.cuspWaveTrace S n := waveTrace S n − wavePhotonEigenvalue p n`; its "split" is by definition.

## 2. The Deligne/Ramanujan input

**(a) Proved at 167, q = 2 only: `ClassicalRH/SharpRamanujan167.lean`.**
`B167_cuspidal_sharp_bound (ψ ≠ 0) (t) (ht : B167R *ᵥ ψ = t • ψ) (ht3 : t ≠ 3) : t ^ 2 ≤ 8`, plus
`B167_cuspidal_abs_bound` and `BrandtUnitary.S2_eigenvalue_abs_bound`. LDLᵀ certificate of
`8•D − B²D + (6/83)•J` by `native_decide`, plus orthogonality to the left eigenvector `vprime167 = 6·D⁻¹𝟙`.

**(b) Misnamed.** `ClassicalRH/DelignePSD167.lean :: deligne_psd_167 : M167R.PosSemidef`, `M167R = 3•D − B·D`:
eigenvalues ≤ 3 = q+1, the trivial bound (SharpRamanujan167's own docstring says so). Same for
`RamanujanCertificate.deligne_of_certificate` / `B167Certificate` and `GeometricDeligne.sphere_packing_ramanujan_bridge`.

**(c) As an explicit hypothesis on the cusp space at arbitrary level** (the form the split modules use; never
discharged for a general tower). `R/MovingBrandtVariance.lean`, `R/RicciPhotonProjection.lean`:
```
(hRamanujan : ∀ w : Fin H → ℝ, packetPhoton M ⬝ᵥ w = 0 →
   |w ⬝ᵥ (packetV S M q 1 *ᵥ w)| ≤ 2 * Real.sqrt (q : ℝ) * (w ⬝ᵥ w))
```
Consequences proved from it: `goodPrimeDirichlet_sub_cuspNormSq_abs_le`, `eighth_cuspNormSq_le_goodPrimeDirichlet`,
`normalizedLaplacian_kernel_eq_photon`. On a bare real: `lean/Framework/Riemann/GraphRH.lean :: ihara_discriminant_nonpos`,
`lean_clean/ClassicalRH/WeilExplicit.lean :: cuspidal_walk_bound`, `IharaRicciOperator.ramanujan_mode_contraction`,
`InvoluteQToP.q2_doubledPencil_root_on_circle`.

**(d) Vacuous or misstated axioms.** Inconsistent (each proves False):
- `14_number_theory/rh_proof/lean/RHProof/GraphRH.lean`: `axiom deligne_bound (q : ℝ) (hq : 0 < q) (lam : ℝ)
  (hcusp : True) : lam ^ 2 ≤ 4 * q` (imported by `RHProof.lean`, `RHProof/Transport.lean`; same file has
  `ihara_roots_verified : True`, `lee_yang_verified : True`).
- `lean/Framework/Riemann/RHviaGlobalTemperedness.lean`: `axiom deligne_ramanujan : ∀ ℓ (hℓ : Nat.Prime ℓ), ∀ a_ℓ : ℝ,
  True → a_ℓ ^ 2 ≤ 4 * ℓ`; its other axioms conclude `True`; not imported by `lean/Framework.lean`.
- `lean_rh_final/ClassicalRH/OnoSaad.lean`: `axiom ramanujan_from_trace … : ∀ (eigenvalues : Fin (p/12+1) → ℝ), ∀ j,
  |eigenvalues j| ≤ 2√q` ("QUARANTINE", still imported by `lean_rh_final/ClassicalRH.lean`; BrandtVPhotonSplit does
  not depend on it).
Opaque but consistent: `16_riemann_hypothesis/lean/ClassicalRH/RamanujanBound.lean` (`IsCuspidalEigenvalue : ℝ → Prop`
opaque). `lean/Framework/NumberTheory/CohnElkiesWeilBridge.lean` takes `(h_deligne : True)` and concludes `True`.

## 3. Links to ζ(s), L-functions, Fricke, Wick and Ricci

Proved identities: `HeckeLOperator.heckeL_photon_zeta` (Re s > 2, N prime):
`heckeL S s *ᵥ 𝟙 = ((1 − N^{−s})(1 − N^{1−s}) ζ(s) ζ(s−1)) • 𝟙`; `Confluence/PhotonLine.sigma_localization`:
L(σ₁, s) = ζ(s)ζ(s−1) for Re s > 2; `localSeries_mul_pencil` (formal power series only; no global matrix Euler
product); `R/PhotonLine.lean :: photonCompleted_two_sub` (ζ's functional equation applied twice, called "Fricke");
`photon_zeros_iff_rh` (reformulation); `cusp_pencil_critical_line_167`; `AutomorphicScattering.rh_iff_scattering_zero_free_wedge`
(reformulation; its docstring: nonvanishing in 3/4 < Re s < 1 is "precisely the missing global assertion").

Hecke L-functions of ℚ(√−3): no Lean file in this cluster connects the Brandt or photon objects to them. Theta series:
`ThetaDegeneracyTooth.lean` says "No coefficient map is manufactured here."

Conditional routes, each assuming the RH-strength step: `R/ClippedGlobalClose.lean ::
riemannHypothesis_of_clippedCompleteWaveLimits` (two cofinal limits as fields); `SSCarrierClose.riemannHypothesis_of_ssCarrier_limits`
(the `sorry` tower plus the two limits); `InvoluteQToP.rh_of_golden_prime_wave_closure` and `…_dirichletMatch`;
`lean_clean/ClassicalRH/KestenMcKay.lean :: axiom eichler_selberg_transfer : ∀ s, 1/2 < s.re → s.re < 1 →
riemannZeta s * riemannZeta (s−1) ≠ 0` (ch16 §11.2 says it is equivalent to RH).

Level aspect: `cuspPacketEnergy_tendsto_fullPrime` assumes `EichlerTraceTower`, which `R/BrandtEichlerTrace.lean`'s
own 2026-09-25 correction says cannot be instantiated on the genuine carrier (65/3 at p = 5, N = 19, true trace 20).
The FLTBase route swaps this for `ss_fixedPair_limit`, which is `sorry`.

Wick rotation: prose only (ch16 §5, Galois conjugation √5 → −√5). Ricci flow: `RiemannHypothesis/RicciClip.lean ::
flow_clips_to_photon_167` (projection onto the photon at 167), `IharaRicciOperator` (operator identities). ch16 §7.4
and §8 Step 6 (Ramanujan → walk-count dominance → Li positivity) are prose; the Lean bound `normalised_cuspidal_bound`
is |Σ(λⱼ/√q)^k| ≤ H·2^k with H ≈ p/12, and dominance needs ((q+1)/(2√q))^k > H. ch13 lines 89–96 correctly say
Deligne gives only the local statement. ch10 §10.1.1b and ch13 line 3713 (Witten index / Möbius,
det(I−uB)·Σhₖuᵏ = 1) use the full log det(I − B/z), not the split.

## 4. Ward centering and the orientation clip

`R/PhotonWardCentering.lean`: changes only the T₁ = I coefficient so the coherent operator's eigenvalue on 𝟙 is zero
(`wardCenteredHorizonCoefficient`, `coherentHorizonWardMoment_centered`, `centeredCoherentHorizonOperator_kills_photon`).
`WardCenteredMatch.lean` proves centering does not give the covariance invariants it was meant to supply.
`R/OrientationPhotonClip.lean`: subtracts each orientation's Ward eigenvalue times the photon projector after assembling
and before squaring (`clippedForwardOperator`, `…_kills_photon`, `orientation_trace_eq_two_ward_sq_add_clipped`,
`clipped_orientation_defect_eq_half_difference`, `half_clippedCoherentTrace_le_orientation`).
`WardOrientationResidual.lean`: coherent centering leaves a strictly positive orientation photon square.

## 5. "Cusp part is O(p^{1/2})" or square-root cancellation

No such statement exists. Nearest: per-eigenvalue Ramanujan at an inner prime (hypothesis except (167, 2));
`BrandtVEdgeTrace.abs_vClassError_le` (crude 1/p bound, assumes the non-instantiable `EichlerTraceTower`);
`BrandtVPhotonSplit.photonEnergy_tendsto_zero` (photon energy ~ 12/(p−1)·B², unconditional given a window);
`ProfileEdgeVariance.profile_coefficient_growth_collapse` (takes `eps =O (√P)⁻¹` as hypothesis, never instantiated);
`ClassTermSplit.lean` (says no bound on the twisted cuspidal half is proved); `GlobalTraceMomentObstruction.lean`
(`no_scalar_normalizes_two_three`). No WilsonPencil module exists under thesis_final.
