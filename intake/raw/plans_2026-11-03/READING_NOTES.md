# Reading notes: LIVE_PROOF.md read in full, in order (planner, 2026-11-03 night)

Tom: "you're only reading the 9-100 lines … how do you think you're going to understand things if you don't read them".
Written as I read, so the understanding survives context compression. Line numbers are LIVE_PROOF.md's at 65709fbf.
Nothing here is a status; it is what the map says, compressed, with my reading marked **reading**.

## l.1–100 (§0 header, §0.0′ where it stands 10-31 / 11-01)
- Root ← sealed `riemann_hypothesis_of_zeta_ne_zero` ← OPEN leaf `zeta_ne_zero_of_half_lt_re` (the only sorryAx).
- Stitched route (unit 22): `photonFree_le_two` (1 < x ≤ 2, exact LDLᵀ certificate, bathtub margin +10.22); RH ⟸
  `widen_core` (∀ n ≥ 2, PFLevel n ⇒ W_n ≥ 0 on photon-free level-(n+1) windows); `widen_core_iff`: core at n ⟺ PFLevel (n+1).
- Base history: x₀−1 < e⁻³⁴⁰ (photonFree_base) → 7/5 (Connes–Consani §3 reduction g = h/4 − h'') → 17/10 (band, HS bound
  with degree-14 Taylor kernel; method reaches ≈1.75) → 2 (top eigenvalue of degree-2M Taylor kernel).
- First prime (record's own plan): needs strip Cauchy–Schwarz for A_g(log 2) + a log-uncertainty bound (edge mass in width
  δ costs ≳ log(1/δ) archimedean energy), paid from the positive margin at x = 2.

## l.101–215 (§0.0 where it stands 10-30)
- Door table: every door's hypothesis is RH-strength (Weil positivity on rectangles, HSP, Deep RH/von Koch, Euler products
  (vacuous, false), octant Var/8 < E, window lift, band step).
- The one missing statement: Weil positivity for ζ at every level (= Var/8 ≤ E = √x prime error). Finite levels (Brandt,
  Ihara, Rosati, golden ℤ[φ]) are positive at each level and don't carry it to the limit (photon_limit, deep_bridge,
  brandt_sos, flow_entropy).
- ground_state (POS, strongest hidden connection): the band pencil's ground state has Fourier zeros at ζ's zeros (γ₁ to
  2.2e−5 at x₀ = 2.99), from ψ and primes only. RH ⟺ λ_min(x) ≥ 0 ∀x. Mechanism = explicit formula W = Σ_ρ ĝ(γ)ĝ(γ').
- prime_weight / edge_scan (POS): scaling Λ(n) by λ, positivity only at λ = 1 ± 1e−10 from x ≈ 4.5: positivity is a
  measure-zero condition met exactly by the arithmetic coefficients.
- dh_window: Davenport–Heilbronn (no Euler product, off-line zero) goes negative (−0.70 at a = 2): the form detects.
- photon_index (POS): W − pole square has exactly one negative direction at every x (Π₁ + photon square); L(χ₋₄) index 0.
- jitterbug (POS): Epstein forms along x² + t xy + y² (square 90° → hexagonal 60°) positive only at class-number-one angles;
  band shrinks like e^{−2a}.
- photon_norm (POS): the photon is never the obstruction; photon-free part sits at float floor; payment saturated.
- `photonFree_iff_rh` (Lean): photon-free positivity ⟺ RH (thesis knife + pole point ¼ in the root list).
- Every door = Connes–Consani semilocal Weil positivity (arXiv 2006.13771 Thm 1): our x is their P; x = 2 is "no rational
  primes"; k(0) ≈ −5.37 is their ĝ(0) correction; RH sits in the bracket 2M₀M₀ᵀ − (1/π)∫ĝĝ(σ − Θ_S′) for |S| ≥ 2.
- Rule (Tom 10-30): pursue only a specific new mechanism for positivity uniform in the level; finishing pieces below the
  wall is not progress on the leaf.

## l.216–300 (§0.1 what stands 10-25)
- Component 2 (unit 2): forward Brandt route for L(η) (cubic character, disc −108): `brandt_rows_zeroFree_iff` (L(η)
  zero-free on Re s > θ ⟺ forward Brandt levels eventually zero-free); Deligne on the cusp space; CMStrip Hurwitz both ways.
  Does not connect to the root (ζ has a pole).
- Unit 3: argument principle, level explicit formula with edges, Brandt positivity layer (pole-paid pencil, at most one
  negative eigenvalue for pencil/orbit/kernel Grams, Eichler kernel ⪰ 0).
- Unit 6: Bessel kernel (FLT ArchBessel). Unit 7: Wilson pencil, per-prime metric positivity ⟺ Ramanujan; photon λ = 3
  the one indefinite direction (det M₃ = −1/4); finite products of squeezed Euler factors zero-free on Re s > ½.

## l.1442–1659 (§7.5 synthesis 10-24; read before the rest)
- Shape (OpenAI's): probe J with β-free low bound and β-controlled high bound. Thesis instance: level p → Brandt system →
  CM row family (pairings L(η′, s)) → Fricke duality → Ward-renormalised Grassmann product on the photon line → motive →
  throat.
- Photon = principal row = Eisenstein: ζ(s)ζ(s−1) with Ward factor; Ward counterterm turns the pole into a zero.
- Correction (Tom 10-24 "where they vanish is the zeros"): η rows' dual coefficients vanish on the window, so inside the
  front L(η)'s zeros are zeros of a forward short sum of length ≈ √p. Needed: zero-free region for 𝒮_p(s) = Σ_f w_f L(f,s)
  (Gross–Waldspurger positive combination).
- forward_zeros: θ_S^c > 0, log-concave; trivial row's zeros all on Re s = 1; η zeros pinned to ½ + iγ_η inside the front;
  Fricke pair Hermite–Biehler on Re s > 1 only; Lee–Yang fails (η coefficients supported on n ≡ 1 mod 6). HB is data, not
  a mechanism.
- **The one non-restatement (10-21, Tom's "κ = 1 is conserved as the window grows"):** Q_ζ = arch − comb on a window span
  has exactly one negative square (the pole) under RH; none for L(η). WilsonPencil gives a proved finite-level Π₁ (pencil
  metric positive on the cusp space by Deligne, negative on the photon q+1 > 2√q). If Q_ζ on a span were the pencil-Gram of
  vectors v_g in a Brandt module, κ ≤ 1 would follow from Deligne at every window: a genuine level-to-global mechanism.
  Obstacle (bit 12, W1): the level carries the comb but not the archimedean term. Tested in pontryagin_index (§7.10 K1,
  K2′; to read).
- **Reading (mine, to check against the rest):** horn_v2's ShedIsWeil sheds the photon; the κ = 1 form keeps it as the one
  negative square. These are the same statement on photon-free windows (photonFree_iff_rh), but the Π₁ form says what the
  map must be: a Gram realisation in a Π₁ space whose one negative direction IS the photon, not a map that removes it.

## l.298–315 (§0.2 spine)
- One spine: the κ route (§7.9, §7.12.14, §7.12.16), the only inherited route ending at ζ with every link proved except
  named inputs. Units: 3 = level explicit formula + Π₁ certificate (`visible_on_line_of_κ`: κ ≤ 1 of the ghosted window form
  on a resolving span ⇒ visible zeros on the line); 4 = the ζ route: photon levels → symmetric levels →
  `riemannHypothesis_of_kappaOne` on Mathlib's ζ·L(χ₋₃) (inputs: `symmetricLevelTower_exists`, ∀k KappaOne); 5 = Weil
  sectors + doors. LeeYangRepresentation is FALSE (`typed_door_unsatisfiable`).

## l.316–447 (§0.4 connections to explore, 10-26/27, with results)
1. Front law: level zeros = L(η)'s below a front; the level error E(s) = 2C(p)·K_{s−1}(4π√p/108) exactly (Bessel);
   evanescent below the turning point t = 0.116√p. Sealed `norm_F_sub_L_le` decays at 1/8 the true exponent.
2. Ward identity: NEG as stated; exact 1 − p^{1−s} = −(s−1)∂ₛK_{log p}(s); photon line ζ(s)ζ(s−1)(1 − p^{1−s}).
3. Gross–Waldspurger: w_f(P_η) = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2), root number +1 ∀f; e_D (trivial character) is the
   one zero on ε = −1; η row's mass 3/3 on the two root numbers.
4. Krein Π₇ vs pencil Π₁: the pencil's ghost (photon) ≈ 500× too light to be the pole; Fricke-parity Gram false.
5. (p, k) joint limit: untouched beyond weight aspect.
6. The 6 coincidence: untested.
7. Twisted harmonic first moment: 𝒮_p equals its main term below p/108, first error D(N₀) = 2r_K(108N₀ − p); **far_left_zeros:
   I5 holds for every n ≥ N₀ with 108n < 2p** (46/185/463 values, 0 mismatches); k ≥ 2 not pinned; link5: the error terms
   (ideal counts) ARE the dual remainder carrying the level's off-line zeros (κ = 3,2,3,1,2,0 on spans at 5003).
   → So my "ζ_K off the photon with positive weights" idea is already in the record and it is the OBSTRUCTION: the
   ideal counts of ℤ[ω] are what put the finite level's off-line far-left zeros into the window form.
8. Edge shells: edge θ of the η row = half-Poisson of the 9 Hom lattices between the three CM(−108) cells, a signature-(2,2)
   Siegel theta over ℚ(ζ₅₄); c₁₁ = 4√(p/108)cos(πb/27) etc., derived; no (1,3) shell (conductor 6); W-parity parts not
   line-zeroed; ι-fixed shells c_jj = λ(j)σ_j(c₁₁); "5 lives only on the swap's fixed locus", no √5 there.
9. **Sheet swap, 10-26:** "the two shells are one conjugation": over ℝ, Galois √5 ↦ −√5 and the null-line swap of a split
   form are one map (ℚ(√5)⊗ℝ = ℝ⊕ℝ); over ℚ they differ. Result NEG for "the same thing": the map exchanging the edge planes
   is Fricke/Poisson, not Galois; ℚ(√5) never occurs at disc −108 (5 inert in ℚ(ω)). The Wick (signature change) is W,
   not the Galois map — "the thesis attached the word to the Galois map, and the right map was W."
   → Directly relevant to tonight's sheet_swap Sonnet: the record says σ is NOT the Wick/flip; the sheet swap of the
   golden pair is a Galois action present at 167 (golden levels), not at the CM(−108) edge.
10. Far-left zeros = zeros of the ideal-count series Σ 2r_K(108n − p) n^{−w}; law per class m₀; obstruction weight 8.3e13,
    1.1e114, 4.5e113 at 5003/20021/50021: does not thin.
11. Lifted-variable positivity (OpenAI local smoothing shape): integrate the window form over imaginary shifts with a
    Gaussian weight; UNTESTED; "the remaining route in the record that does not go through the pencil identification".
12. **Link 5 NEG, structural:** pencil Gram ⇒ κ ≤ 1, but the level's own Weil form has κ = 2–4 (far-left zeros);
    the Lean hypothesis is its own conclusion by Sylvester. "What would have to change: a positive form on the Brandt side
    whose limit is Q_η but which is not the level's Weil form."
13. Reflection positivity (Bałaban/Osterwalder–Seiler): need ONE finite object both reflection-positive (W the reflection)
    and converging to Q_η — a "Wilson action" for L(η)'s Weil form. UNTESTED.
14. **Truncated forms Q^(X)** (positive chase, PARTIAL): Q^(X) = level form with zeros left of Re s = 2 − X removed (contour
    integral, prime side, full dual row): positive definite at 20 levels (all 18 classes mod 108) at X = 2.5, a ≤ (log N)/2,
    λ_min (0.82–1.20)×Q_η's; converges to Q_η on fixed spans (5% → 1% → 0.03%). Fails at X ≥ 3 (shallow band zeros at
    Re s ≈ −1 … −2.3). Brandt-free (I5) removal NEG. Lean candidates (a) `level_explicit_truncated`, (b)
    `truncated_forms_converge`, (c) Weyl stability. **Missing: positivity of Q^(X) by construction** — is it
    reflection-positive with W? Untested.
- **Reading (mine):** the record's sharpest open construction, for L(η) not ζ, is item 13/14: a finite W-reflection-positive
  form converging to the target's Weil form. That is Tom's Wick flip (W) as the reflection, and it is untested.

## l.448–475 (§0.5 hints register, §0.3 rules) — register H1–H89, M1–M6; rule: read §8 before proposing; read in full.
## l.476–519: inherited map header (OpenAI-bridge era). Terminal theorem then: `KappaRH.riemannHypothesis_of_kappaOne`.

## l.520–1057 (§1–3 the OpenAI trunk and the Bridge sockets; Tom: not our proof, read for what is ours inside it)
- Trunk: OpenAI `riemannZeta_ne_zero_of_seven_eighths_lt_re` (41999/48000 < Re s), probe contract S1, signal S2.
- ½ chain: OpenAI's chain at θ = ½ has 18 sorry leaves, **17 refuted in Lean** (MarginWalls, HalfEulerWalls), the 18th
  false by arithmetic: completing it needs a larger theta gain and per-boundary geometry. Theta-gain test: OpenAI's sextic
  floor 13/15; ½ needs gain z₀ ≥ 1 (the photon detector n = 1); the gain-1 probe's low clause at ½ is exactly
  `PhotonSignalInput` — no low bound of its own. Closed as a route.
- **The photon target η₀ = ζ·L(χ₋₃) = ζ_{ℚ(ω)}**: the Bridge's ζ route runs on the Dedekind zeta of the hexagonal/Eisenstein
  field (Tom's hexagon sheet, A₂). PhotonLightUp: L(η₀) zero-free on the strip ⟺ photon levels eventually zero-free
  (Hurwitz); measured: low zeros light up at j = 3–6 and lock to ½.
- **PhotonCollective (exact):** over all dilations j, ∫₀^∞ C_j(1+2ix) j^{y−1} dj = |Λ_b(½+y+ix)|²; RH(η₀) ⟺ no collective
  moment with 0 < y < ½ vanishes. (Integrand C_j changes sign in j: no positivity mechanism.)
- WardGrassmann/Corner: every finite Ward product zero-free on Re s > 0; WardConvergence ⟺ WardBounded (uniform bound on
  compacts of Re s > ½); collective kernel satisfies every Plücker relation identically.
- **WeilParity (exact, no sorry):** W(g ⋆ g̃) = W(g_e ⋆ g̃_e + g_o ⋆ g̃_o) (cross-parity coupling exactly zero); the thesis
  axiom `weil_is_lee_yang_partition` holds with h ≡ 0; Weil positivity ⟺ EvenSectorPositive ∧ OddSectorPositive; every
  prime term is parity-even, so no per-prime coupling to bound.
- ArchimedeanJoin: one Γ-factor Γ(¼ + it/2): modulus = throat (1/√cosh PD), phase = Riemann–Siegel θ, log-derivative =
  Weil weight; W(g) = poles − primes + (1/π)∫ Re ĝ(r) θ′(r) dr: even-sector positivity = the poles plus the smooth zero
  density θ′/π dominate the primes.
- BrandtTower: Ramanujan stated correctly on the cusp space (the thesis's `deligne_bound` with `hcusp : True` proves False);
  `cusp_bound_all` proved (Deligne at every n from the primes). Reading then: every Brandt object is a forward object.
- ThesisAxiomCheck: two thesis axioms prove False (`deligne_bound`, `gramPoint_exists_unique`).

## l.1058–1441 (§4 not constructed, §5 supporting, §6 how to work, §7.0–7.4 the slice)
- Photon levels constructed: photonLevel j at q = 3j, θ_S = 36θ_b(t/√j)θ_b(t√j) (the ℤ[ω] theta product); no tower
  satisfying an RH hypothesis is constructed (the constant RenormalizedTower is zero-free iff RH).
- BowenLanford: every function of 2^{−s} is 2πi/log 2-periodic: no tower of one-prime determinants reaches ζ.
- DualCancel: a cancelled dual means no weight on any real character, so ζ and ζ_K must come from the photon sector.
- §7.1 OpenAI's slot: probe J with β-free low bound and β-using high bound; signal = Gaussian-smoothed inverse Mellin of 1/L.
  Needs (i) rows in the Hecke family, (ii) duality probe = signal + rows, (iii) unconditional bound on short dual sums.
- §7.2 bits: 1 photon/cusp split; 2 Deligne (local; certified only at (167, 2)); 3 Deuring CM window (S(n) = c·a_η(n),
  n < p/|D|); 4 Fricke (θ_S(1/y) = −y²θ_D(y); the one exact finite-level duality; the dual also carries the archimedean
  place: the Poisson dual IS the Fricke partner at 167; W1: the scattering correction is its own conductor divergence
  −(log p)/π); 5 Ward/Grassmann (the only inverse object; full inversion ⟺ RH); 6 ch9 motive L(3.7.b.a, 6s), line 7/12;
  7 throat; 8 Lee–Yang/WeilParity; 9 constructed photon levels (level signal through S1 exists; input WindowBound = RH to
  height √log p); 10 detector sequence cubic → hexagonal → golden → quasicrystal: any symbol detector has gain 1/n;
  11 **icosian ring**: maximal order 𝕀 of (−1,−1)_{ℚ(√5)}, class number one, 120 units = 600-cell = H₄ roots, IS E₈ under
  the twisted form; B_{167,∞} ⊗ ℚ(√5) ≅ (−1,−1)_{ℚ(√5)} (167 inert); golden pair's T₂ factor is an icosian norm
  (norm-2 icosian α = (a + i − φj − 2k)/2); x² + x − 1 | charpoly B₂(167); θ_𝕀 is pure photon (Moody–Weiss: count
  120 Σ_{𝔟|a} N𝔟) = 120·ζ_{ℚ(√5)}(s)ζ_{ℚ(√5)}(s−1)-type, ζ_{ℚ(√5)} = ζ·L(χ₅): "the icosian ring is the E₈ photon, carrying ζ
  through the golden field as ℤ[ω] carries it through the hexagonal one". NOT BUILT: Brandt matrices of the level-(167)
  Eichler order in (−1,−1)_{ℚ(√5)}; PSL₂(O_{167,∞}) on H⁵ ("the object nobody has built", Turok write-up).
  12 Grassmann/charpoly: det(I − uB_q + qu²) = (1−u)(1−qu)·∏_f(1 − a_f(q)u + qu²) at every q ≠ p (photon factor =
  ζ(s)ζ(s−1)'s local factor); Witten index det(I − uB)Σh_k u^k = 1; needs product over all places + ramified + Γ_ℂ + FE.
  13 quasicrystal: E₈ = rank-4 ℤ[ω] lattice AND icosian ring, Coxeter 30 = lcm(5, 6); Elser–Sloane parallel {1,11,19,29}
  / perpendicular {7,13,17,23} swapped by √5 ↦ −√5 = the thesis's Wick on ℚ(ζ₅) (wick_zeta5: golden pair = ζ₅ periods, σ₂
  = Frobenius at 2) — so tonight's sheet swap is the 10-20 Wick; sextic-sheet prediction NEG (z = −1.15); golden certificate
  at 8741/10000 conditional on two unproved moment estimates; FifthFrequency: gcd(5, 6) = 1 means no family is blind to both.
  Two quasicrystals in the thesis never joined: (A) Elser–Sloane fold M_φ = φP∥ + φ̄P⊥ (charpoly (x² − x − 1)⁴; involution
  mirror Q of order 5 "no induced action on Brandt orbits or Heegner points"; window rule unspecified), (B) the arithmetic
  prime quasicrystal (S-unit log lags; RH ⟺ C(S) = exp(o(k)), open). Pentagonal rows in the joint Weil form: "more rows,
  not a payer"; the icosian photon line worsens the deficit (−0.450 → −0.496).
- §7.3 finding: proved bits are forward objects with Deligne control; OpenAI's slot wants a short dual inverse object;
  the forward/inverse mismatch is the obstacle.
- **Reading (mine):** tonight's E8Fold `golden_split` / `two_shells` + `goldE8` + B₂(167) golden pair + order-5 elliptic
  term are bit 13(A) and bit 11 in Lean. What the record says is missing to join them is (1) a Brandt map / window rule for
  the fold, (2) the level-(167) Eichler order over ℚ(√5). The record's own judgement: these enter the Weil form as rows,
  not as a payer; the photon over ℚ(√5) carries ζ·L(χ₅) the same way ℤ[ω] carries ζ·L(χ₋₃).

## l.1660–1848 (§7.6–7.9)
- §7.6: Ch13's "universe-internal RH" = Ramanujan–Petersson at 167 (Deligne margins max λ²/4q = 0.8708 at 167); golden
  primes {23, 67, 107, 167, 191, 199, 251, 383, 461, 499}; Ch9 "YM mass gap" = that graph's spectral gap; Tr U_p = h(ℚ(√−p))
  for p ≡ 7 mod 8 (Deuring: Frobenius-fixed cells = the level's own CM points).
- §7.7–7.8: the Bridge never read most of the thesis corpus (lean_flt_base 761 = the Lean 4.33 supersingular carrier;
  notes/Turok Correspondance 283; experiments/sage 725; 16_riemann_hypothesis/sage 464, lean_rh_final 11,318 files). Rule:
  the relevant folder is read in full before any new step. Re-examination order: icosian (done), RH Sage, Brandt Sage,
  lean_rh_final, Refs/notes (Hartnoll, Turok, packing cascade).
- **§7.9 the assembled chain (10-24 evening):** Brandt tower (T n self-adjoint, photon σ₁(n), exact split, Deligne at every
  n: PROVED) → rows P_{η'} (Deuring window, orthogonality: exact in Sage) → forward route (principal row is a StripLevel;
  F_k → L(η); Hurwitz both ways; `brandt_rows_zeroFree_iff`: PROVED) → fronts (PROVED) → HB (vacuous below 1) → Weil window
  (near band OPEN, no payer) → archimedean side ON the level via the Fricke dual (conductor q/N₀ = |D|; W1: −(log p)/π) →
  **terminal `riemannHypothesis_of_kappaOne`** (PreTower + ∀k KappaOne; PROVED, inputs named) → level explicit formula in
  Lean (argument principle; Qlevel = zero sum; `visible_on_line_of_κ`) → conserved index (κ = 1 on every span ⟺ RH; level is a
  proved Π₁ with the same ghost; **no Gram correspondence; the archimedean term is absent on the level side (W1): TESTED,
  NEG**) → THE OPEN INPUT: forward levels eventually zero-free on compacts of Re s > θ uniformly; must come from structure
  shared by all levels (θ_S^c > 0 log-concave, exact window, Fricke pair, uniform coefficient bounds), not from L(η).

## l.1849–2272 (§7.10 checklist; tracks O, C, K, L)
- O/C tracks: everything on the forward route proved (Contract, Spectral, Window (Dirichlet inversion local below N),
  Dual, ForwardZeros, StripRow, LevelFull); O7 RowSieve closed NEG (θ = 1 under Deshouillers–Iwaniec; window and dual exclude
  each other). O8 a BrandtTower term needs FLT's SSLevelDatum (the supersingular module).
- **L5/L6 the Π₁ structure in Lean** (PontryaginPencil: pen ℓ u v = 4ℓ·ip u v − ip(Tℓu, Tℓv); cusp ≥ 0 by Deligne;
  photon −(ℓ−1)²·mass; no negative plane; any pencil Gram has ≤ 1 negative eigenvalue). **Sylvester embedding: any Hermitian
  m×m matrix with ≤ 1 negative and ≤ H−1 positive eigenvalues IS a pen ℓ Gram of Brandt vectors, so "X is a pencil Gram" ⟺
  κ(X) ≤ 1 and every bare transfer restates its input.** Content must be a specific recipe v_g; none has survived.
  The pencil is Deligne at one prime read as a sign; local; blind to weight 1.
- L7/L8 Krein–Langer: a polarised Gram Q(g,h) = [v_g, v_h] is a Krein–Langer realisation v_g = ĝ(A)e₀ with [e₀, e^{itA}e₀] =
  K(t); Hilbert realisation ⟺ K PD on the window (Weil); Π₁ realisation ⟺ K has one negative square. KreinLanger.lean:
  ham ℓ = (ℓ+1) − Tℓ, mass gap at every level, flow e^{itH} commuting with T n and W, fixes the photon; any pencil-isometric
  family's kernel has ≤ 1 negative eigenvalue. The question (B) "does the fitted generator lie in the Hecke algebra" →
  hecke_generator: W neither commutes nor anticommutes; photon ghost 500× too light.
- L9 LocalWeil (exact at every level p, prime ℓ ∤ p): pole-paid positivity, Fricke-odd sector ghost-free, the pencil Gram of
  the ℓ-power Hecke orbit IS the local Weil form with weight 4ℓ − λ² = 4ℓ sin²θ (photon = pole). `FrickeParityGram` recipe
  later false (rank 15 vs ≤ 8).
- L10 VisibleZeros: `offline_pair_negPlane` (an off-line pair in a one-ghost form forces a second negative square);
  `LevelZeroSum` with a relative tail bound ε < 1.
- L11/Discharged: ArchIntegrable, TailTheta discharged; RH side needs exactly WeilCriterion + Even + Odd sector positivity.
- L12 terminal: `riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k)`; no concrete PreTower exists
  (`symmetricLevelTower_exists` is the sorry). "I cannot prove RH; this file states exactly what would."
- K2′ gram_dual: NEG — the Fricke-dual orbit is the archimedean carrier in the explicit formula (as a log-derivative) but not
  in Gram form; the pencil Π₁ and the window Π₁ "share index and ghost and nothing else measurable".
- **Reading (mine):** the record has already established that "U_weil / ShedIsWeil / pencil Gram" style statements are
  equivalent to their conclusion (Sylvester) unless a SPECIFIC recipe for v_g is given, and that every natural Brandt-side
  recipe misses the archimedean term. So the missing object is specifically the archimedean term on the level side in
  Gram form. Horn_dissolve tonight is relevant here: on the (2,3,n) side the archimedean (Γ) part and the ζ′/ζ(1+2ir) winding
  both appear in a positive compact Laplacian's eigenvalue count — the archimedean term is present there, which is what the
  Brandt side lacks. But it is a count (spectral side), not a Gram realisation of W.

## l.2273–2350 (§7.11 if RH were true)
- Under RH every open input is true at once: photon line carries ζ (ζ(s)ζ(s−1); Ward turns the pole into a zero; renormalised
  tower lands on L(η₀) = ζ·L(χ₋₃)); cusp side Deligne; CM row = L(η) on the window; Weil form on the window ≥ 0; one Γ-factor;
  collective factors. **What RH does NOT supply: a derivation from structure uniform in the level.** Two ledger theorems block
  naive routes: a finite spectrum cannot converge to Ξ; the cusp side is zero-free by construction, ζ in the photon channel
  at every level. Shape of any proof: a level-uniform inequality for the forward object inside the front, from uniform
  structure, transported by pinning + Hurwitz.
- Stitch (1) the joint Weil form over the row family: NEG — the trivial row's pole is nearly orthogonal to the η near-band
  deficit; "the full form stays positive only through the far band" = the thesis's ζ wall ("NO band split with separately-
  nonneg pieces can close ∀g").

## l.2351–2968 (§7.12 the night of 10-24)
- 7.12.5 collided pairs: finite-level off-line zeros are a global L zero colliding with a local Ward zero (E at 2, 3) above
  the front; they separate back onto the line as p grows (12/16 → 14/16 → 16/16 at 5003, 20021, 50021). Faithful test, not a
  mechanism (every off-line level zero eventually exits ⟺ L(η₀) zero-free).
- **7.12.6 κ = 1 (Tom 10-21: "Its the photon.. it perfectly colour balanced"; "like 2d navier stokes"; "You can't fold a prime
  number... but if you squeeze it's always on the 1/2"; "yep down to its fiber").** RH ⟺ κ(Q_ζ | span) = 1 on every finite span
  (Pontryagin form of Weil's criterion); GRH(L(η)) ⟺ κ(Q_η) = 0. pontryagin_index result: κ as predicted on every span; the
  negative eigenvector IS the mirror mode cosh(w/2) (overlap ≥ 0.9998); **κ = 1 holds as the window grows exactly when the comb
  keeps up with the window** (doubled windows with the level's comb n < N give κ = 2–8); pencil inertia (H−1, 0, 1) at every p;
  (F) the Gram recipe v_g = Σ A_g(log n) n^{−1/2} B(n)P: NEG; "same index, same ghost, no measured correspondence; the
  archimedean term is absent on the level side (W1)".
- 7.12.7 pentagonal rows: no pole multiple pays the η deficit.
- **7.12.10 the photon's sign:** pencil 4q − λ²; photon −(q−1)²; the Weil pole term 2∫g cosh(u/2) = 2M₀M₀ᵀ along cosh(u/2).
  "In both objects the one negative square is the counting direction: the Eisenstein eigenvalue q+1 counts neighbours (σ₁(q)),
  the pole counts the integers." Deligne = positive on the cusp space; RH = positive off the pole; "what is missing is a map
  between the two spaces that carries the archimedean term".
  - weight_aspect: the pencil IS the Eichler–Selberg elliptic weight generating function Σ p_k(t,n) x^{k−2} = 1/(1 − tx + nx²);
    **p₁ ≡ 0: weight 1 is not in the pencil; arch108 is exactly the k = 1 kernel**; the level's archimedean term is the weight-2,
    conductor-p Γ_ℂ(s + ½). Correction: the η level's OWN function has effective conductor p/N₀ = |D| = 108: the Fricke dual's
    vanishing window supplies −log N = −log(p/108). level_explicit: the level's own explicit formula equals L(η)'s term by term;
    the Γ pair differs by (1 − s) (Γ(s)Γ(2−s) vs Γ(s)Γ(1−s)); the dual remainder 1 + R(2−s) carries the second comb copy and
    the Γ-shift (not a known L-function); far-left zeros at Re s ≈ −8. DualConductor.lean: `F_eq_conductor_form` in Lean;
    ScatteringChannel.lean: W1's δ_p^± → −(log p)/π as a theorem.
  - Thesis sage named: 70 (Poisson dual = Fricke partner, exact at 167), 12, 247 (finite explicit formula on the Brandt graph:
    spectral side = integer closed-geodesic counts N₇ = 144), 198, 211, 277, 371.
- 7.12.11 total positivity: PF∞ kernels have zero-free transforms (Schoenberg), so the RH form is the Taylor side (Jensen
  hyperbolicity, Edrei/ASW Toeplitz): all 126 Jensen polynomials hyperbolic for Ξ, Λ_η, the rows; consistency, not mechanism.
- 7.12.12 the pivot: lifting OpenAI's contract onto the Brandt rows gives θ = 1 under DI; exact certificate θ ≥ (1 + s)/2 +
  r(½ − z); "the window and the dual exclude each other"; dimension wall; closed.
- **Reading (mine):** the record says precisely why the Brandt tower fails for ζ: it is weight 2 and "weight 1 is not in the
  pencil" (p₁ ≡ 0). The archimedean factor needed is weight 1 (Γ(s/2)-type for ζ, Γ_ℂ(s) with conductor 108 for L(η)); it
  reappears on the η level only through the Fricke dual's vanishing window. That is the "dimension collapse / compression"
  Tom keeps pointing at in physical words: weight 2 → weight 1 (the pencil's x^{k−2} at k = 1 is x^{−1}, outside the series).
  The (2,3,n) horn work tonight is weight 0 (Maass) and lands on ζ(1+2ir) — another weight mismatch. Weight ½ (theta of ℤ,
  Jacobi θ) is ζ's own: ζ's Mellin is ∫θ(t)t^{s/2}. **The object that carries ζ with its own archimedean factor is the weight-½
  theta / the ℤ lattice (D = 1 rung), not a weight-2 Brandt level.** Check later in the record whether this has been said.

## l.2969–3359 (§7.13 dual side by object, §7.14 the 47-row connections table, §7.12.13–16)
- §7.13: the η level's own function carries L(η)'s archimedean place through the Fricke dual (effective conductor p/N = |D|);
  the photon tower's dual is L(η₀) at the reflected argument times the conductor power; renormalisation subtracts it.
  Thesis sage 247: "the tower AVERAGE is Serre equidistribution; the POINTWISE upgrade = RH". 198: the Γ-factor's log-derivative
  has no poles on the line: the resonance structure is entirely on the prime side. H-283: the level tower's limit is
  Plancherel. **The actual open item: the dual side's contribution to the η level's explicit formula is exactly the conductor
  shift plus a remainder positive on every window, uniformly in the level.**
- §7.14 table, 47 rows (T/C/P/N). Rows to remember: 2 (Poisson dual = Fricke partner, exact at 167), 6 (F_eq_conductor_form),
  8–9 (D vanishes ⟺ η̄² ≠ 1; cancelled dual ⇒ ζ must come from the photon), 17–19 (pencil Π₁; pole = the one negative square
  along cosh(u/2); κ = 1 ⟺ RH), 20 (κ exceeds 1 iff the comb is truncated short of the test functions' reach), 21 (pencil =
  Eichler–Selberg weight generating function; weight 1 outside), 23 (no Gram correspondence), 25 (Plücker relations exclude
  nothing), 37 (golden Hecke block det = −1 = e^{iπ}), 39 (three sources of real-rootedness: Lee–Yang, heat semigroup,
  symmetry), 47 (RH ⟸ PreTower + ∀k KappaOne).
- 7.12.14 L3 in Lean in full (argument principle on a rectangle; level explicit formula with no remaining assumption; Qlevel =
  zero sum; `visible_on_line_of_κ` with hypotheses hent, hne, hbd, hsimple, hstrip, ghost P, hres, hκ).
- **7.12.15 (Tom 10-25: "that's the exact same as Turok's work, Krein and the ghost space, Born rule or Ward identity").** The
  thesis's Krein space (`notes/turok_send/email.md` §4): S = D^{−1/2}BD^{1/2} at 167, form ⟨x, Sy⟩ inertia (8, 7) = Π₇, κ = sign(S),
  flip evolution U(t) = e^{−iSt} Krein-unitary, H² = (3I − B)², [W, H²] = 0, **the golden pair straddling the sign (1/φ positive,
  −φ negative) as the root-number −1 sector**; "Ward identity, the Born rule, the Krein space, and the gravitational entropy —
  five readings of one identity"; MobiusFermion.lean: (−1)^F = μ(n) and Atkin–Lehner U_p as (−1)^F on Brandt eigenmodes.
  Correction: the pencil form has exactly ONE negative square (the photon) at every level; the golden pair is positive there
  (8 − φ² > 0, 8 − φ⁻² > 0). `pen_frickeOdd_nonneg`: **the fermionic (W = −1) sector is ghost-free**; the ghost lives in the
  bosonic (W = +1, photon) sector. Not done: the common-vector realisation, which is κ ≤ 1 itself.
- 7.12.16 the κ route uses from OpenAI only definitions of the target (η₀, LFunction η₀ = ζ·L(χ₋₃)); porting it to Mathlib's ζ·L(χ₋₃)
  is a port of the C1–C6 kind, not launched.
- **Reading (mine):** Tom's "sheet swap" in the Turok sense is the sign split of the golden pair in the thesis Krein form ⟨x, Sx⟩
  (1/φ on one sheet, −φ on the other); σ swaps the two sheets. In the RH-relevant (pencil) metric both golden vectors are on the
  positive side, so the swap σ moves nothing across the ghost; the ghost is the photon, W-even.

## l.3360–3604 (§8 register, 10-19 → 10-26 first half)
- 10-19/20/21–23: OpenAI's architecture stops at θ* ≈ 0.8749571 (exact LP); the ½ chain's 19 leaves refuted/redundant; three
  thesis axioms prove False; "Variable geometry / Ricci flow cannot beat the LP optimum (every constraint linear in four
  log-lengths, mixtures convex)" — that is Ricci flow on OpenAI's probe geometry, not Tom's Brandt Ricci; HARD_LOOK: the seven
  open tower targets are each "∃ approximants with property P" with P on the limit = RH; "the missing link is the passage
  from a proved per-level property to the global zeros".
- 10-24: joint_weil NEG; pontryagin_index; total_positivity; level_explicit; weight_aspect (golden primes do no better than
  controls).
- 10-25 dh_control (POS for the instrument): κ reports off-line zeros exactly when the span's frequency reach resolves them;
  Epstein c = 1/2 gives κ = 2; DH's off-line pairs (85.70, 114.16) out of standard reach; targeted span centred on 85.7 → one
  negative square. "κ = 0 or 1 is only consistent with RH, never a proof of it."
- 10-25 dual_remainder NEG: the η level's own pole-free window form is NOT positive (κ = 3, λ_min −1.5e13): the far-left zeros
  of Λ_S (Re s to −18.2) weigh e^{|β−½|L/2}. Audit (10-26): "No massaged form is both new and strong enough; the archimedean
  transfer has to be stated on the strip or below the front, where it is a restatement."
- 10-26 hecke_generator NEG: the window kernel's Krein–Langer generator is not in the Hecke algebra (random-operator level).
- **10-26 kappa_resonance:** the comb cancels the arch's negative crossings exactly: with the comb removed κ_ζ rises 1 → 7 in
  six crossings spaced ≈ 1.00 in L (= 2π/τ₀, τ₀ = 6.29 the root of ζ's arch kernel); the true comb cancels all six to ~1e−60;
  shuffled combs give 149 crossings. "The colour balance (the comb cancelling the arch's crossings) is RH-strength
  cancellation, not a per-prime mechanism." κ conservation = the explicit formula restated (G_line ≥ 0 + S_off).
- 10-26 ward_identity NEG; exact identity 1 − P^{1−s} = −(s − 1)∂ₛK_{log P}(s); the Brandt photon line is
  ζ(s)ζ(s−1)(1 − p^{1−s}); the finite-level photon line does NOT carry ζ's pole at s = 1 (the level factor's zero cancels it).
- **10-26 sector_split:** the η row split by W = B(p) into x^±: S = S⁺ + S⁻, D = S⁺ − S⁻; Λ⁺(1+it) = Re Λ_S, Λ⁻ = i·Im Λ_S:
  "the two colours are the real and imaginary parts of one function on the level's line"; every sector zero is ON Re s = 1 at
  the conductor-p count, none at L(η)'s zeros; **"L(η)'s zeros are produced by the balanced sum (the zeros of Re + i·Im, a
  phase phenomenon) and carried by neither colour"**; S⁺ = S⁻ = 3a_η on the window, "the dual window D(n) = 0 is the colour
  balance". At 167 the η vector puts exactly half its mass on the golden pair (ε = −1 sector), weights (3/2)(1 ± 1/√5).
  Correction: W = B(p) eigenvalue on a newform is +ε_f.
- 10-26 fricke_parity: S = s⁺ + s⁻, D = s⁺ − s⁻ exact; conductor drop −log N₀ is in the DIFFERENCE D, in neither sector;
  FrickeParityGram false by a rank count (15 vs ≤ 8); the η orbit has no ghost in either sector.
- **Reading (mine):** sector_split is the cleanest statement in the record of Tom's "colour balance": two sectors each with
  all zeros on the level's own line Re s = 1, and the target's zeros at ½ appear only in their balanced sum (a phase). That is a
  Hermite–Biehler pair (A, B) on Re s = 1 — and the record already showed HB across the level's line is generic and vacuous for
  location below 1. The ½-line zeros are produced by the phase of A + iB, which is the target's own phase.

## l.3605–3639 (§8 10-26: gross_waldspurger (read earlier), front_law, shell_lattice, w_in_strip)
- front_law: the level error is exactly a K-Bessel: E(s) = 2C(p)·K_{s−1}(4π√p/108); turning point t = 0.1164√p; |C|/√(p/108)
  depends only on p mod 27 (predicted at six unseen levels to 5 digits); C_photon = C_η (the front law doesn't see the character).
  The sealed `norm_F_sub_L_le` decays at 1/8 the true exponent. Collisions of Ξ_p are a SIGN condition (error sign against the
  hump), not monotone in p. Im E vanishes at t = πk/log 2: the second shell pair (1,4)/(4,1).
  **Addendum (Tom: "there is two shells that is known read the thesis… the two shells swap in the involution"):** ι: g(u) ↦
  u⁻²g(1/u) is s ↔ 2 − s; it swaps shells (j, m) ↔ (m, j); the swapped pair's Mellin factor is 2i·sin(t log 2). In the thesis
  "the two shells swap in the involution" has two other senses: (i) the two Elser–Sloane shells of the golden fold of E₈ (norms
  1 and τ²) under √5 ↦ −√5 ("Classical RH from Wick Rotation…" §5.2a l.432–437), (ii) script 70 at 167: Poisson u ↦ 1/u on
  the Hom lattices IS the Fricke W, fixes 11 classes and swaps {4,6}, {7,8}, and **the W = −1 sector is supported on exactly
  those four swapped cells** — "fixed elements carry the even part, the odd part lives on swapped pairs".
- shell_lattice: the edge θ_S − 6θ_η = the half-Poisson (CM plane only) of the 9 Hom lattices between the three CM(−108) cells,
  a signature-(2,2) Siegel theta; c₁₁ = 4√(p/108)cos(πb/27) etc. exact (503/503 holdout); no (1,3) shell because of the
  conductor 6 of ℤ[6ω]; **NEG for "the shells are a ℚ(√5) conjugation": ℚ(√5) never occurs at disc −108**; Galois group acting
  is Gal(ℚ(ζ₅₄)/ℚ) through p mod 108; "the golden ℚ(√5) of 167 lives in the spectral weights (3/2)(1 ± 1/√5), which cancel in
  S(n), not in the shells". H81 conjecture: the level error is a finite Weil-representation (Siegel–Weil / Kudla–Millson
  theta-lift) sum.
- w_in_strip NEG: E± (W-parity parts of the edge) have off-line zeros (0.0425 + 32.8794i at 5003); Pólya protects one shell
  (K_{s−1}(2X) zeros on the line); sums of two shells are not line-zeroed; below 2X the level's off-line zeros are the balance
  Φ + E₊ = 0 (phase opposite to π to 0.05) — H82: why Φ and E₊ are opposite in phase, UNTESTED. Lean candidate (a): Mellin of
  u⁻¹e^{−X(u+1/u)} ≠ 0 off Re s = 1 (Pólya, via the modified Bessel equation, no Bessel library needed).
- **Reading (mine):** the record's "sheet swap" exists in three exact forms: (1) golden fold √5 ↦ −√5 on E₈ shells (thesis),
  (2) Fricke W at 167 swapping CM cells {4,6}, {7,8} with the W = −1 sector (which at 167 IS the golden pair) supported on the
  swapped cells, (3) ι on the edge shells (j,m) ↔ (m,j). At 167, (1) and (2) meet: the golden pair = W = −1 sector = the
  swapped cells. That is a real, specific join to put in Lean (`decide` at 167): the golden vectors gold1 = e₄ − e₆, gold2 =
  e₇ − e₈ ARE the antisymmetric combinations on the W-swapped pairs {4,6}, {7,8}. (GoldenFive's gold1, gold2 are exactly that.)

## l.3640–3676 (§8 10-26/27: diagonal_shells, far_left_zeros, link5, positive_chase)
- diagonal_shells: c_jj = λ(j)·σ_j(c₁₁), λ(ℓ) = 2a_η(ℓ) (multiplicative); zero rule c_jm = 0 ⇔ (2|j,2|m) or (9|j,9|m) or j = 27
  or m ∈ {16,49,64,81}, each zero a class-group cancellation Q₀ = Q₁ = Q₂; **"Is 5 at where they swap?": yes — 5 lives only on
  the swap's fixed locus** (5 never an index; c_{25j,m} = c_{j,25m}; (25,25) = σ₂₅(c₁₁) ≠ 0); no √5; the swap ratio is decided by
  the cubic residue symbol of 2. `decide` candidate: 5 never divides a value of a primitive disc −108 form.
- far_left_zeros: the far-left zeros = zeros of Σ 2r_K(108n − p) n^{−w} (I5 exact on 108n < 2p); law per class m₀ in τ = w/N₀,
  limit Q_∞^{(m₀)}(e^{−τ}) = the m₀ mod 108 component of the weight-1 theta of ℤ[ω]; weights 8.3e13, 1.1e114, 4.5e113.
- link5 NEG structural; Lean candidate (b): two off-line pairs ⇒ for every a a span of support < a with two negative squares.
- positive_chase PARTIAL: Q^(2.5) positive on all 18 classes, converges to Q_η; GRH(L(η))-strength numerics; spans blind to
  the strip; shallow band zeros at Re s ≈ −1 … −2.3 (3 of 4 heights within 0.1 of an L(η) ordinate, untested).
- **Reading (mine):** for the η level everything reduces to: the level's L-function breaks GRH far left (ideal-count zeros) and
  in the strip, and the target's positivity is GRH; the finite level is the wrong object for window forms because its own
  zeros are off-line. The record has no finite object that is positive by construction AND converges to the target's form.

## l.3677–3742 (§8 10-29 → 11-01)
- flow_entropy NEG (Tom: "it's Ricci flow on the spectral graph"): along X, Q^(X) is a step function (a sum over zeros), no flow,
  no entropy; brandt_sos MIXED (the YMClosure sum-of-squares identity makes the certificate equivalent to positivity; gap is
  arithmetic, random reweightings go indefinite); phi_spiral (golden lattice: T_ℓ = aI + bT₂, T₂ = −[[1,1],[1,0]]; signs ε = −1
  at 107, 167, 191; no residue feature separates ε); photon_limit NEG (the photon row is its own Fricke dual, conductor never
  cancels); fricke_parity_v2 (free-coefficient realisations exist for any PD target: no Brandt information); Euler-product doors
  vacuous (hypothesis false).
- deep_bridge NEG; band_sweep MIXED (base at 2.99 needs ≈ 10 certified digits); cand_sos NEG; **cand_theta NEG** (E8 theta and
  Brandt vectors are not a double of W_x: "a Gram of samples or Hecke translates is a rank-limited sum of positive squares with
  no archimedean kernel, while W_x has a full-rank log τ base and a signed, bilinear prime half"); cand_connes MIXED (Sonin
  compression positive but clips the negative part of Θ_S′ and has no pole term; RH sits in the bracket).
- kerr_235 NEG (prime-by-prime: positivity all-or-nothing in the primes below the level; consistent with the coherent Kerr
  packing wave, which was not tested); golden_cx NEG (dilation alone can't carry positivity).
- **ricci_levels / ricci_sign / ricci_flip / flip_pendants (10-31), Tom's Ricci shedding:**
  - the thesis's normalised Ollivier–Ricci flow with surgery on B₂(p): at 167 dead edges (0,1),(2,11),(7,8),(9,12), shed {0,11,12};
  - golden pair on the post-surgery core at every ε = −1 golden level (10/10); trapped at some ε = +1; trapped mass sits on shed
    CM vertices; the golden pair is exactly 0 there at ε = −1 (forced: B(p) is Frobenius, CM classes F_p-rational, B(p)v = −v
    vanishes at fixed classes); by Gross, the value at the CM class of disc D ∝ L(f,1)·L(f⊗χ_D,1);
  - **every shed vertex is a fixed point of the Frobenius flip j ↦ j^p (46/46)**; shed by type: j = 0 (ℂ/ℤ[ω], hexagonal (111)),
    j = 1728 (ℂ/ℤ[i], square (100)), other F_p-rational j;
  - **flip_pendants: over all 499 primes 11 ≤ p ≤ 3600, the 758 pendants of the supersingular 2-isogeny graph are all
    class-number-one CM points** (j = 0 [D −3], 1728 [D −4], −3375 [D −7]); the two non-pendant shed vertices are j = 287496
    (D −16), also class number one. "So every vertex the flow cut is a class-number-one CM curve." (PendantDisc.lean:
    loop_disc, deg4_disc, disc_conductors; Deuring lifting not in Mathlib.)
  - remainder_split: charpoly B₂(167) = (x − 3)(x² + x − 1)P₁₂(x); B(167) = −1 exactly on the golden pair.
  - BornHeight FIX: p inert ⇒ values (Gross/Waldspurger, definite) vs p split ⇒ derivatives (Gross–Zagier heights, indefinite):
    Kudla's coherent/incoherent split; no known link to RH for ζ.
- parity_gap MIXED (even positivity ⟺ ⟨c, A₀⁻¹c⟩ ≤ −½, margin ~ even₀(A) → 0); widen_budget NEG (the step's whole content is
  μ₁(A₀) ≥ 0; widening lowers the archimedean energy; no slack in any O(1) budget piece).
- NoGoXi: Lee–Yang stages under Ramanujan cannot converge to ξ (bounded on σ ≥ 4, ξ unbounded).
- 11-01 note: RH ⟺ photon-free positivity ⟺ Lorentzian/Hodge index (photon ample) ⟺ Krein index one ⟺ h¹ ≥ 0 for Spec ℤ ⟺
  photon-free determinant never vanishes along the dilation path ⟺ Λ = 0; Bost–Connes W = D + R, R ≈ −D; Turán inequalities
  proved unconditionally.
- **Reading (mine) — a join the record has in pieces but does not state:** the points where Tom's mechanisms act are one
  set: the class-number-one CM points.
  (1) jitterbug (10-30): Epstein window forms positive only at class-number-one lattice angles (square D −4, hexagonal D −3);
  (2) jitterbug_heegner (11-03): positivity along Re τ = ½ only at Heegner points;
  (3) Ricci surgery (10-31): every vertex shed is a class-number-one CM point (D −3, −4, −7, −16), flip-fixed;
  (4) shedding them removes the golden pair's trapped mass, whose value there is ∝ L(f,1)L(f⊗χ_D,1) (Gross).
  Why, in one sentence: at class number one the lattice theta's Mellin transform is an Euler product, ζ·L(χ_D) = ζ_{ℚ(√D)}; at
  h > 1 it is a class-group average with off-line zeros. So the "arithmetic jitterbug points" = "where the Ricci flow cuts" =
  "where the lattice zeta factors through ζ". This is consistent with RH, not a proof of it: positivity of ζ_K's form is GRH
  for ζ_K, which contains RH. Worth a Lean statement: the pendant/class-number-one fact (PendantDisc) + the Euler-product
  factorisation at h = 1 — a precise statement of what Tom's shedding selects.

## l.3743–4176 (§8 11-02 → tonight)
- 11-02: Berry–Keating H = ½(xp+px) generates the throat flow; its Mellin spectrum real exactly on Re s = ½; half-line operator
  deficiency (1,0) → only a positive operator T*T is left: the norm route. Hodge route: Weil's curve proof runs from HodgeHyp
  alone; `rh_iff_nonempty_hodgeRealisation`; rank obstruction (finite rank n caps at n − 1; U ⊕ E8(−1) ≤ 9).
  W = 2M₀² + E + C_x + (k(0) − 2S_x)‖g‖² with tower energy E ≥ 0. **Archimedean kernel = Heisenberg's log uncertainty** (Tate's
  local factor; BKHeisenberg); floor k(0) = ψ(¼) − log π; semiclassically archKernel − log(τ/2π) → 0 at rate 17/τ (Berry–Keating
  density). "RH = uncertainty plus the tower never lose to the primes on any window."
- LPMargin NEG: Lax–Phillips ¼-margin indefinite for every a; strong decay false unconditionally; Weil's form is the Bohr mean of
  the explicit-formula trace, the LP energy its Abel mean.
- 11-02 evening: the lattice ladder in Lean (D = 1 BKTheta; D = 2 Z = 4ζL(χ₄); D = 8 Z_E8 = 240·2^{−s}ζ(s)ζ(s−3), RH ⟺ E8 lines;
  D = 16 Θ_E8² = E₈); CascadeBridge (photon carries ζ; open input the maps U_N; level 167 holds ≤ 14 windows); OpenAI 7/8;
  the (2,3,n) ladder (n = 5 icosahedron/A₅/E8 by McKay; 7 Klein; 8 Bolza; ∞ PSL₂(ℤ) Hartnoll's billiard; finite n curve RH by
  Rosati positivity, n = ∞ is where ζ lives and positivity is missing — "the wall, as a limit of the ladder").
- u167_wick NEG (heckeW ↔ T_p exact only on the photon).
- 11-02 night: fold v2 (E8 Lorentzian on the Weil cone, Λ₈(2) = −5/6; RH ⟺ Λ₈ zero-free on ½ < Re w ≤ 2); the 3/2 shift as U NEG
  (Λ vs Λ′/Λ); sphere packing ported (Math Inc Dim8); magic window NEG; **sphere packing is one ratio |X/Y| < 1, margin ~ e^{−2πt}
  (krein_double shape); Weil's twin 1 + 2R₊ ≤ 0 saturating 1.2e−3 → 5.3e−23 ~ e^{−11x}, log-concave in x and log x: no
  Bernstein certificate in those variables; Tom: the right variable is complex time.** Archimedean ladder k_{D+4} = k_D +
  (D/4)/((D/4)² + t²): Weil's negative low end = the first few Γ(s/2) poles, each an explicit PD piece. ES tower.
- 11-03: gap queue; jitterbug_heegner POS ("positivity only at the class-number-one points, which are the points with an Euler
  product"; positive W at Heegner points is a consequence of GRH for ζ·L(χ_D)); results landed (M3, M7, M8, M13, scanner);
  Tom's mechanism readings; tests 16–19; the horn route; horn_geodesics (its §8 text was EMPTY in 110caf90 — fixed tonight).

# What reading the whole map changes (planner, end of the read)
1. **The record is far ahead of tonight's work on almost every mechanism Tom named.** Sheet swap (10-20 Wick = Frob₂ on ℚ(ζ₅);
   10-26: σ ≠ W, the signature change is W), shells (10-26: exact (2,2) Siegel theta, ℚ(√5) never at disc −108), colour balance
   (10-26 sector_split: L(η)'s zeros are produced by the balanced sum Re + i·Im, carried by neither colour), Ricci shedding (10-31:
   the flow cuts exactly the class-number-one CM points), the Krein ghost (10-24/25: pencil Π₁ = Deligne; Sylvester makes "is a
   pencil Gram" ⟺ κ ≤ 1), κ = 1 (10-26: the comb cancels the arch's crossings; RH-strength cancellation).
2. **The one structural wall, stated by the record in many forms:** every Brandt/modular object is weight 2 (pencil = Eichler–Selberg
   weight kernel, p₁ ≡ 0), carries ζ only on the photon, and lacks the weight-1/weight-½ archimedean term; every object that has the
   archimedean term (throat, Heisenberg, triangle limit, (2,3,n) continuous spectrum) lacks the primes or carries ζ on Re = 1.
   The η level's Fricke dual is the one place the record found the archimedean term ON a level (conductor p → |D|), and there the
   level's own zeros break GRH far left (ideal-count zeros) so its window form is the wrong object.
3. **Two exact joins the record has in pieces and does not state** (candidates for Lean, both finite):
   (a) at 167 the golden pair = the W = −1 sector = the antisymmetric vectors on the W-swapped CM cells {4,6}, {7,8} (gold1 = e₄ − e₆,
       gold2 = e₇ − e₈ in GoldenFive; script 70's swap list) — Tom's "sheet swap" and the Fricke swap are the same vectors at 167;
   (b) the arithmetic jitterbug points (positive Epstein forms) = the Ricci-shed vertices (pendants) = the class-number-one CM
       points, all because at h = 1 the lattice zeta is ζ·L(χ_D).
   Neither is RH-strength; both make Tom's mechanisms precise objects in Lean.
4. **Untested items the record itself flags as the remaining non-restatement routes:** H86 (lifted-variable / imaginary-shift
   positivity, the OpenAI local-smoothing shape), H88/item 13 (a finite W-reflection-positive form converging to the target's Weil
   form — "a Wilson action"; Q^(X) has half of it), H82 (why Φ and E₊ are opposite in phase), the coherent Kerr packing wave (kerr_235
   scope note), complex time as the variable for the margin (11-02 night).
