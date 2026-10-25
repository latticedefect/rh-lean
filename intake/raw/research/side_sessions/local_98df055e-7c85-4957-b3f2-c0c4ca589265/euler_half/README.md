# Clause 1 of PhotonSplitAt (1/2) — numerics behind Bridge/EulerHalf.lean (2026-10-23)

Run: `. research_tools/env.sh; sage motive.sage; sage common.sage` (PARI via Sage, ~1 min each).

## motive.sage — which L-function is the motive factor
OpenAI's local correction at the principal point factors (MotiveEuler.unramifiedClosed_motive) as
`(1 − Q⁻²)(1 − R)⁻¹(1 − Q⁻¹(R − D)/(1 − D))`, `R = A_𝔭 Q^{3−6s}`, `A_𝔭 = conj(α/|α|)⁶ η(α)⁶`.
For η trivial (photon target η₀, L(η₀) = ζ·L(χ₋₃) = ζ_K, K = ℚ(ω)): `R = ᾱ⁶ N𝔭^{−6s}`, and
`(1/6) Σ_{α≠0} ᾱ⁶ q^{Nα}` equals the CM newform **3.7.b.a** (weight 7, level 3, χ₋₃):
coefficients 1, −27, 64, −286, 729, −1728, 506, 4096, −10582, 7722, 15625, −19683, −18304 (n ≤ 28) match mfinit exactly.
So `M_S(s) = ∏(1 − R)⁻¹ = L_S(3.7.b.a, 6s)`; its critical line Re(6s) = 7/2 is **Re s = 7/12**.

Critical zeros of L(f, 7/2 + it), t ≤ 40: 6.5102, 10.6440, 12.4713, 15.6496, 16.9832, 19.1681, 21.1455, 22.8104, …
→ OpenAI's continued correction vanishes at s = 7/12 + iγ/6, first at **s₀ = 7/12 + 1.08503i** (inside ½ < Re s ≤ 2/3).
So the strict clause 1 (‖H − 1‖ ≤ ½ on Re s > ½) fails for the probe's own correction (Lean: `strict_clause_fails`).

## common.sage — the exact clause-1 condition for η₀ (no common zero)
At all 328 critical zeros γ of L(f) with t ≤ 300: `|L(f, 6s₀)| ≤ 2e−16` (zeros confirmed) and
`min |ζ_K(7/12 + iγ/6)| = 0.0419` (at γ = 225.808); first values 0.48, 0.49, 0.53, 0.63, …
No common zero of ζ_K(s) and L(f, 6s) on Re s = 7/12 up to Im s = 50. (Under RH this is automatic; under GRH for f
it is the whole of condition 2 for η₀. Off-line motive zeros, if any, would add more points.)

## Update (same day): clause 1 is reduced to one named condition, in Lean
- `Bridge/MotiveSpine.lean`: the spine at every θ in [½, 41999/48000]. Clause 1′ is proved for θ ≥ 2/3, so there
  `beta_le_of_threeAt` needs only the three probe clauses, on OpenAI's own F.S. Also
  `M_S = IdealEuler.series ψ_{η,S} (6s−3)`.
- `Bridge/MotiveHecke.lean`: Hecke's continuation is **proved**. It bridges OpenAI's
  `CubicFirstMoment.primitiveAngularHeckeInput_proved` (CubicMoment, standard axioms, on `Eisenstein ⊂ ℂ`) via
  `eisEquiv : O ≃+* Eisenstein`.
  - `motiveClauseAt_iff`: clause 1′ ↔ `NoCommonZeroAt θ` (primL η (6s−3) ≠ 0 at zeros of L(η,s), θ < Re s ≤ 2/3).
  - Spine: `rh_of_photonSplitZero_half` from NoCommonZeroAt(½) and the three probe clauses at ½.
- `eisEquiv` is also the O ↔ Eisenstein transport that CrossBlockPhoton says OpenAI's cubic large sieve needs (free rows).

## Update: free rows — OpenAI's cubic large sieve on O (Bridge/CubicSieveTransport.lean)
- cubicChar (π) = OpenAI's (·/eπ)₃ prime by prime (Euler criterion on both sides; eisEquiv ω = ω_E).
- cubicLargeSieveO / _dual (reciprocity): OpenAI's sieve on O's primary squarefree ball.
- CrossBlockPhoton's j≡2 row of a squarefree block = cubicSymbolO (c) u; j≡4 = conjugate.
- cross_block_cubic_rows(_four): mean-square bound for those rows over primary squarefree free rows.
- Not covered: mixed cubic rows (non-squarefree moduli), odd-j rows, non-primary free rows, pointwise cancellation.

## Exceptional Gram ≠ photon Gram (kernel_psd.py, 2026-10-23)
OpenAI's exceptional block (Detector/GramCanonicalBlock: canonicalLatticeBlock = Σ_{m1,m2} canonicalJoint(dm1,dm2)·
shellProfile(|m1|²/N,|m2|²/N)) couples the two columns through
(i) shellProfile = g(x)·conj g(y)·Û(T/(xy)), U = lowGaussMajorant (smooth plateau cutoff, not Gaussian);
(ii) jointFixed's sexticReciprocityPhase n1 n2; (iii) localExtension(P,n1,n2,k).
Kernel Û(T/(x_i x_j)), x ∈ [1,2] (OpenAI's W support), 12 points: min/max eigenvalue = −0.07, −3.7, −4.5, −1.0, −2.4,
−0.76, −0.89, −0.57 for T = 0.05, 0.2, 0.5, 1, 2, 5, 10, 30. Indefinite at every T > 0, so each exceptional
frequency's block is an indefinite form; it cannot equal a photon Gram ‖P(Σ c g)‖² (PSD). The "open lemma" in
GramPhotonSplit/LowPhotonBound docstrings (K_exc(i,j) = ⟪P row_i, P row_j⟫) is false on OpenAI's objects.
