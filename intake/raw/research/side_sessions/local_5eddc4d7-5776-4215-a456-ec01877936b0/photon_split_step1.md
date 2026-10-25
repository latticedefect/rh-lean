# Photon/cusp split at the long-dual dyads: Step 1 fails (2026-10-20)

Task: put Tom's exact photon/cusp split (`BrandtVPhotonSplit.packetEnergy_eq_photon_add_cusp`) into OpenAI's
row norm at the long-dual dyads. Step 1 asked whether the theta main term is exactly rank one in
(row, dual). It is not. Stopped there, per the brief.

## What the main term is
- The 7/8 paper has no theta main term at the reflected-energy level. The dual coefficients d(μ)
  (prop:completed-reflection, eq. reflection: three fixed cusp coefficient functions from the theta
  expansions) enter the energy only through |d(μ)| ≤ 27·3^{k/6}|b| (eq. 4.3). They become arbitrary bounded
  β(n,b) in lem:hybrid-energy. The model c_* G(n)N(n)^{-1/6}S(u) belongs to OpenAI's separate cubic
  first-moment preprint, which the 7/8 paper does not use.
- The row kernel in the energy (eq. 4.6a, lem:hybrid-energy) is χ_k(nb)³, a quadratic symbol (the cube of
  a sextic character), times the P-marks. Write b = g t², c = (n, g), n = c m, g = c h. The only part that
  does not oscillate in the row is the square class m = h = 1 (nb = □). There the kernel is the mask
  1_{(k,ct)=1} = Σ_{d|(k,ct)} μ(d): a Möbius sum of rank-one pieces, one per d, not rank one. This class is
  not the source of the long-dual loss.

## Where the loss is, and why one line can't remove it
- The long-dual loss is the dual term NG/C² of the quadratic large sieve on the squarefree kernel mh
  (eq. hybrid-after-quadratic-reduction). It gives the factor (K + NB) in lem:hybrid-energy.
- Lean (`OAI/Bridge/LongDualObstruction.lean`, standard axioms):
  - `row_test_after_line`: energy ≤ C‖c‖² on the complement of a unit v ⇒ ‖w_k‖² − |⟪v, w_k⟫|² ≤ C for every row.
  - `line_removal_floor`: rows of squared norm J and full energy of v at most D ⇒ C ≥ J − D/K.
  - With the large sieve D ≲ (K+J)Z^ε, this gives C ≥ J − (1 + J/K)Z^ε ≈ J.
- So the proposed hypothesis "remainder energy ≤ (K + J^{1−η})‖a‖²" is false as an operator bound once
  J > K. A conjugated row projected off the photon line violates it. Removing a rank-one photon, Tom's
  exact split, cannot produce the saving.

## What a real input would have to be
- It must be coefficient-specific, for the actual c(μ) = d(μ)α(μ)ϑ(λ⁴μ)ΠB_p(λ⁴μ)/√q_μ:
  Σ_k |Σ_μ c(μ)ψ_k(μ)|² ≤ (K + J^{1−η})·Σ|c(μ)|².
- That is a Lindelöf-on-average statement: the cubic theta coefficients twisted by the row's quadratic
  characters cancel beyond the generic large sieve.
- A Deligne-type pointwise bound on |d(μ)| is the size information OpenAI already uses (eq. 4.3). Pointwise
  sizes can't beat the floor, because the floor is attained by coefficient vectors of exactly those sizes.
- The boundary as a function of η was not computed, per the stop rule.

## Follow-up (Tom's 3-step plan)

**Step 1: threshold.** Long-dual dyads cost (dual length)^(1−η). Only the long-dual excess changes:
(M+ℓ−1) − η(2M+ℓ−1), valid for η ≤ ½. θ*(η) from the full system (OpenAI counts and endpoint):

| η | θ*(η) |
|---|---|
| 0 | 0.8749571 |
| 1/100 | 0.8744287 |
| 1/40 | 0.8736070 |
| 1/20 | 0.8721540 |
| 1/10 | 0.8688883 |
| ≥ 1/5 | 19/22 = 0.8636364 (other constraints bind) |

Script: theta_star_sage/eta.sage (copy pending).

**Step 2: match to the first-moment dispersion fails at the kernel.**
- `prop:dispersion` is for F_u(a) = Σ_b β_b G(b) χ̄_b(a) with a CUBIC kernel. Hence the theta main term
  c_*·Ḡ(a)N(a)^(−1/6)·S(u) (cube-frequency correction, twisted multiplicativity).
- OpenAI's long-dual kernel is χ_k(nb)³, which is QUADRATIC (paper: "the quadratic kernel",
  Goldmakher–Louvel). Residual row primes have j = 1, and reflection gives χ^(−j−2) = χ^(−3).
- Quadratic twists of the cubic theta have no pole, so there is no theta main term. The split is empty.
- Missing input: a quadratic-kernel corrected dispersion for cubic-Gauss-sum coefficients (square-frequency
  correction). Not known to me.
- The bootstrap SW input is fine: OpenAI's 7/8 theorem covers quadratic Hecke characters too.
- The homodyne/bilinear route (avoid Cauchy–Schwarz on B_m) is the one mechanism that never forms this energy.

## Bilinear (homodyne) route
- Poisson in m on Σ_m A_m B_m is OpenAI's probe Poisson identity.
- Reciprocity cancels the (s, c) interaction, giving Σ_{h ≤ Z^h} U(h)V(h). The dual length is the high-side row
  length h = 1 + ℓ − l_x.
- V(h) = Σ_c b_c G̃(χ_c, h)/q_c is a sextic-theta coefficient. This is the high side.
- With generic sextic sieves the low exponent is about 0.444 vs 3/16 (CS). Best over lengths: θ ≥ 0.918.
- Conclusion: it trades the long-dual wall for the row-count wall.

## Fricke / golden levels (fricke2.sage, weight-2 prime levels 11–199)
- Brandt Fricke sign = −(classical w_N). Matches Tom's Lean at 167: H = 15, 11 fixed, 2 swapped pairs.
- Golden levels (a_2 root of x²+x−1): 23, 67, 107, 167, 191, 199.
- At 107, 167, 191 the Fricke-odd sector is exactly the golden plane (2 swapped pairs; golden root number −1).
  At 23, 67, 199 the golden plane is Fricke-even.
- σ(n), Robin's quantity, is the photon eigenvalue and is Fricke-even, so it is invisible on the odd plane.
- Tom's 6π is the three-strand colour braid (DIPOLE_INVOLUTION_WEDGE l.742, ColorBraid.lean). The Fricke data shows
  2 pairs at the golden-odd levels: 4π at 2π per pair, 2π at π per odd line. No 6π in this reading.

## Golden phases (OAI/Bridge/GoldenPhase.lean, standard axioms; tower.sage)
- Lean:
  - `golden_block_trace_det`: a non-scalar 2×2 block with B² + B = I has trace −1 and det −1.
  - `golden_det_is_exp_pi_I`: det = e^{iπ}.
  - `golden_roots`: the eigenvalues are −φ and φ⁻¹.
  - `cos_pi_div_five_eq_half_phi`: cos(π/5) = φ/2.
- Hecke tower q = 2…P on each golden plane (P = 23, 67, 107, 167, 191, 199):
  - q = 2: det = N(a₂) = −1 = e^{iπ} at every golden level.
  - q = P: a_P = −w_P. This is e^{iπ} on both lines exactly at 107, 167, 191, the Fricke-odd golden planes.
  - In between: N(a_q) < 0 for an irregular ~half of the primes (4/8, 10/18, 15/27, 22/38, 31/42, 24/45).
    The angles θ_q/π look generic (Sato–Tate). There is no 6π/4π/2π pattern.
