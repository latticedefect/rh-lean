VERDICT: negative

what is refuted: 'the same subtraction in three coats'; what is found: the identity 1 − p^{1−s} = −(s−1)∂ₛK_{log p}(s) and the photon line ζ(s)ζ(s−1)(1 − p^{1−s})

## Reconciliation (2026-10-26)

An independent read-only reconciliation of this receipt against the Lean statements and the map is in `RECONCILE.md` (this folder; full text, sections (a)-(e) the Lean facts, (A)-(E) the findings). In brief:

- (A) Finding (1), the Brandt photon line zeta(s)zeta(s-1)(1 - p^{1-s}) with no pole at s = 1, is consistent with the Lean. The `BrandtTower` fields (`T_level_pow_mul`, `photon_eigen`, `photon_level`) force lambda(n) = sigma_1(p-free part of n); this is a derivation from the fields, not a Lean theorem. `heckeL_photon_zeta` is the same line over (n, N) = 1, with factor `photonPoly N`, on Re s > 2 only; Lean says nothing about s = 1 for either series.
- (B) No Lean statement puts E on the photon line. E = `heckePoly 0 2 * heckePoly 1 3` is a factor of `Lstar = L(eta_0) * E` only. The map does not assert it either: "zeta(s)zeta(s-1)*E is the photon line" was the brief's hypothesis (candidate (gamma) here, failing at n = 3), and the map cites `heckeL_photon_zeta` and `E_eq_photon_div_ward` for separate objects (LP section 7.2 bit 9 correct, no change). The first FIX item's reading of the map on this point is withdrawn.
- (C) Identity (I), 1 - P^{1-s} = -(s-1) d_s K_{log P}(s), is correct with the Lean K, sign included, for all s. It follows from `hasDerivAt_wardIntegrand`; elementary, not formalised.
- (D) The map's sentences: each Lean citation is correct about its own object; the wording runs together two meanings of "photon" (the Brandt all-ones line: weight 2, centre 1, regular at s = 1, pole at s = 2; the lattice target L(eta_0) = zeta * L(chi_{-3}): weight 1, centre 1/2, pole at s = 1). Two clauses are overreach, both prose: the finite-level Brandt line carrying zeta's pole at s = 1 (cancelled by `photonPoly p 1 = 0`, the `ward_one` mechanism), and `PhotonWardCentering` "subtracting" it (it subtracts a finite real Ward moment at the T_1 coefficient: no s, no pole).
- (E) The record: the FIX item in LIVE_PROOF.md section 8 keeps only those two clauses as superseded, withdraws the E claim, and adds the section 7.11 wording note (the series over primes != N is (1 - N^{-s})(1 - N^{1-s})zeta(s)zeta(s-1), `heckeL_photon_zeta`; without the level factor, `photon_LSeries`). The proposed replacement texts for sections 7.5, 7.9 and 7.11 are in RECONCILE.md (E); the inherited map text is not rewritten. The commit subject was changed accordingly.

The Sage numbers of this receipt are unchanged by the reconciliation.

Verdict as reported by the agent (Opus, 2026-10-26), quoted verbatim:

> Ward centering (`PhotonWardCentering`: additive, global, deletes the whole photon eigenvalue, the centred series is not an Euler product: C(1) = 0, C(6) ≠ C(2)C(3)), the Grassmann counterterm (multiplicative, acts only on the ζ(s) half (1 − ℓ^{−s}) of the photon polynomial) and the photon renormalisation (`PhotonRenorm`: subtracts the functional-equation dual on the CM(−108) row; its E is the photon polynomial shifted by +3X at ℓ = 2, 3) are three different operations on different objects, local factors 0 / 1 − X / 1 at every ℓ ∤ 6p; the one exact identity joining bit 1 and bit 5: with K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du (`WardGrassmann.wardCounter`) and Z = (s−1)ζ, 1 − P^{1−s} = −(s−1)·∂ₛK_{log P}(s), hence Σₙ σ₁^{(p)}(n) n^{−s} = ζ(s)ζ(s−1)(1 − p^{1−s}) = −Z(s)·ζ(s−1)·∂ₛK_{log p}(s), per prime photonPoly_ℓ(s) = (1 − ℓ^{−s})·(−(s−1)·∂ₛK_{log ℓ}(s)); symbolically exact in Sage and to 8e−60 at p = 167, 1013, 5003 over six s; findings contradicting the map: the Brandt photon line has no pole at s = 1 (the level factor 1 − p^{1−s} cancels ζ's pole, z(1) = −(log p)/2; the only pole is at s = 2, residue ζ(2)(1 − 1/p); additive centering moves that pole onto every cusp line), so §7.5's "the pole at s = 1 … which PhotonWardCentering subtracts" is wrong as written; E is not on the photon line (ζ(s)ζ(s−1)·E disagrees with the data at n = 3 at all three levels; ζ(s)ζ(s−1)(1 − p^{1−s}) matches all n ≤ 10⁴ at 167, ≤ 2000 at 1013, 819 smooth n at 5003, every Euler factor (1−X)(1−qX) checked); E lives on the CM(−108) row (= 6·coeff(L(η₀)E) on the window: n ≤ 9 at 1013, n ≤ 46 at 5003), its photon component is 216σ₁(n)/(p−1) exactly; H23's μ = −3 shift is exactly E at 2 and 3, Ward centering's (ℓ+1) matches only at ℓ = 2; the li counterterm continued analytically converges to −1/ζ off the real axis (the +1/ζ of grassmann_ward holds only for real s > 1; the Lean wardProduct unaffected); caveats: H23's "det M" not reconstructible (no file defines M); at 5003 the p-factor not reached, 43-smooth n only; ~75 min.

Packaging note (not part of the agent's text): the machine-readable numbers are `partA_<p>.json` (keys `first failing n (None = all tested n agree)`, `C(1) == 0`, `C(6) == C(2)C(3) ?`, `table n, lambda, alpha, gamma, delta`, `Euler factor checks`), `partB_<p>.json` (the local tables of the centerings on the cusp eigenform, the CM(−108) row at 167 and 1013), `partE_5003.json` (the CM row at 5003: `G0(n) == 6 b(n)`, `w_ph`, the Ward-centred row), `partD.json` (`worst relative errors`, the poles, the Grassmann convergence rows). Scope: p = 167 has N = 1 (the CM window is p/108 ≈ 1.5, so its photon-line checks used all n ≤ 10⁴ and its row comparison has no window), 1013 has a short window (n ≤ 9) (photon line checked for all n ≤ 2000 from Sage's brandt_series), 5003 is the honest window (n ≤ 46) with the p-factor not reached. The identity (I) is a tautology of the definitions once ∂ₛK is computed (the agent says so in its caveats); it is recorded because it is the only exact formula found containing both the Brandt photon line and the Grassmann counterterm with every normalisation fixed, and it is not evidence that the counterterm is "the same subtraction". `identity.lean.txt` is uncompiled.

## The agent's RESULTS.md (verbatim; written by the Opus agent in scratch on 2026-10-26, not edited when packaged)

# exp_ward_identity: results

2026-10-26. Hint: register §C2 / H22 (LP §7.5, §0.4 #2): "Ward centering on the Brandt tower and the Grassmann counterterm are
the same subtraction; the identity is not written down." Proposal written first: `proposal.md`. Scripts `partA.sage` (photon
line, Euler factors, candidates), `partB.sage` (centerings on a cusp eigenform; CM(−108) row), `partE.sage` (row only),
`partD.sage` (Grassmann counterterm, identity (I), poles). Logs `*.log`, receipts `*.json`. Not-compiled Lean: `identity.lean.txt`.

## Verdict: NEG (the "one subtraction" claim), plus one exact identity, elementary (PROVED-NUMERICALLY, exact symbolically)

The three operations are three different objects, not one identity in three normalisations:
(a) Ward centering (`PhotonWardCentering`) is **additive and global**: `Z(s) − z(s)·I`. It deletes the whole photon eigenvalue,
not a pole. It has no constant term, so it is not an Euler product and has no local factor at any prime.
(b) The Grassmann counterterm is **multiplicative** and acts on **the ζ(s) half** `1 − ℓ^{−s}` of the photon polynomial only.
Its counterterm `e^{K}` is not an Euler factor.
(c) The photon renormalisation subtracts the **functional-equation dual** on the **CM(−108) row**. Its Ward factors `E_ℓ` are a
fixed shift (+3X) of the photon polynomial at ℓ = 2, 3, a property of the target `L_* = L(η₀)·E`. E is not on the photon line.
At every prime ℓ ∤ 6p the three local factors differ in exact arithmetic: (a) none (the series is 0 on the photon),
(b) `1 − X`, (c) `1`. That is the refuter written in the proposal and the register.
The pole is also not shared: **the Brandt photon line has no pole at s = 1.** The level's own Euler factor `1 − p^{1−s}` cancels
ζ's pole there (`z(1) = −(log p)/2`). The line's only pole is at s = 2, residue `ζ(2)(1 − 1/p)`. (b) and (c) handle ζ(s)'s pole at
s = 1 (on 1/ζ and on `L_*`), so "Ward centering subtracts the pole at s = 1 as the T₁ coefficient" (LP §7.5) is wrong as written.

**The one exact identity joining bit 1 and bit 5** comes from the level's photon factor, not from Ward centering:

  (I)  1 − P^{1−s} = −(s − 1)·∂ₛK_{log P}(s),   hence   Σₙ σ₁^{(p)}(n) n^{−s} = ζ(s)ζ(s−1)(1 − p^{1−s}) = −Z(s)·ζ(s−1)·∂ₛK_{log p}(s),

where `K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du` (`WardGrassmann.wardCounter`) and `Z = (s−1)ζ`. Per prime it reads
`photonPoly_ℓ(s) = (1 − ℓ^{−s})·(−(s−1)∂ₛK_{log ℓ}(s))`. In words: the photon polynomial equals the Grassmann factor times
(s − 1) times minus the counterterm's derivative at cutoff ℓ. `ward_one` is that factor's (s − 1) vanishing at s = 1.
It is elementary: (I) is differentiation under the integral sign. It relates the level factor to the **derivative** of the
counterterm, not to the counterterm itself. As P → ∞ on Re s > 1, `−∂ₛK → 1/(s−1)` (Frullani) while `1 − P^{1−s} → 1`. So the
level factor is a finite-cutoff regularisation of the same pole, in log-derivative form. It is not the Grassmann product.

## Tables

### A. The photon line, Euler factor by Euler factor (exact integers)

| p | B(n) source | n tested | λ(n) = σ₁^{(p)}(n) | Euler factor checks | runtime |
|---|---|---|---|---|---|
| 167 | `brandt_series`, = stored B_q and W | all n ≤ 10000 | all | 1229 primes q ≤ 10⁴: (1−X)(1−qX) [q ≠ 167], (1−X) [q = 167]; degree 13 at 2, 8 at 3 | 13 s |
| 1013 | `brandt_series`, = stored B_q and W | all n ≤ 2000 | all | 303 primes; degree 10 at 2, 6 at 3 | 59 s |
| 5003 | recursion from stored B_q (q ≤ 43) | 819 43-smooth n ≤ 2000 | all | 14 primes; degree 10 at 2, 6 at 3 (p-factor not reached) | 149 s |

Candidates, first n where the coefficient disagrees with the data (None = all tested n agree), identical at all three levels:
(α) ζ(s)ζ(s−1)(1 − p^{1−s}): **None**. (β) thesis restricted series vs (1 − p^{−s})(1 − p^{1−s})ζ(s)ζ(s−1): **None**.
(γ) ζ(s)ζ(s−1)·E: **n = 3**. (δ) ζ(s)ζ(s−1)·E·(1 − p^{1−s}): **n = 3**.

| n | λ(n) at 167 | (α) | (γ) = σ₁ ⋆ E | n | λ(n) | (α) | (γ) |
|---|---|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 9 | 13 | 13 | 12 |
| 2 | 3 | 3 | 3 | 10 | 18 | 18 | 18 |
| 3 | 4 | 4 | **3** | 12 | 28 | 28 | **27** |
| 4 | 7 | 7 | **9** | 15 | 24 | 24 | **18** |
| 6 | 12 | 12 | **9** | 16 | 31 | 31 | **45** |
| 8 | 15 | 15 | **21** | | | | |

### B. Ward centering as an operation (exact; control = cusp eigenforms)

C(n) := B(n) − λ(n)I. At 167 and 1013: C(1) = 0, C(n)𝟙 = 0 (n ≤ 12), C(6) ≠ C(2)C(3), C(4) ≠ C(2)² − 2I. The centered series
is not multiplicative and has no constant term, so it is not an Euler product.
Controls: 167, the golden pair (x² + x − 1, a = a_f(2), W f = −f); 1013, a degree-36 eigenform (W f = −f); 5003, the cubic
eigenform x³ + x² − 2x − 1. All are Eichler-orthogonal to 𝟙. The local coefficients [n = 1, ℓ, ℓ², ℓ³] at 167:

| ℓ | a_f(ℓ) | (a1) additive a_f(n) − σ₁(n) | (a2) mass shift μ = −(ℓ+1) | (a2′) μ = −3 | (a3) multiplicative L(f)/ζζ(s−1) |
|---|---|---|---|---|---|
| 2 | a | 0, a−3, −a−8, −2a−16 | 1, a−3, −7a+8, 34a−25 | = (a2) | 1, a−3, −4a+1, 3a+2 |
| 3 | −a−1 | 0, −a−5, a−14, 4a−37 | 1, −a−5, 9a+23, −56a−109 | 1, −a−4, 7a+14, −32a−51 | 1, −a−5, 5a+6, −3a+4 |
| 5 | −1 | 0, −7, −35, −147 | 1, −7, 44, −273 | 1, −4, 11, −24 | 1, −7, 7, 28 |

The pattern is the same at all three levels for every ℓ ≤ 13 tested. (a1), (a2) and (a3) agree only at n = ℓ, where each gives
a − ℓ − 1. They all differ at ℓ² and ℓ³, and (a1) differs at n = 1. Multiplicativity defect of (a1): c(6) − c(2)c(3) = a − 27
(167), 3a² + a − 33 (5003), nonzero. The register's "per prime, the pencil mass shift μ = −3" equals the Ward subtraction only
at ℓ = 2 (ℓ + 1 = 3), and only in the coefficient of ℓ. On the photon itself, (a1) gives 0 identically, (a2) gives 1 + ℓX²,
and (a3) gives 1. Additive centering also moves the photon's pole onto every cusp line: L(f, s) − z(s) has residue
−ζ(2)(1 − 1/p) at s = 2.

### C. Pole bookkeeping (60-digit mpmath; values agree to all 20 printed digits)

| object | s = 1 | s = 2 | removed by |
|---|---|---|---|
| Brandt photon line z(s) = ζζ(s−1)(1−p^{1−s}) | **regular**, z(1) = −(log p)/2: −2.5589969…, −3.4603357…, −4.2588965… (p = 167, 1013, 5003) | pole, residue ζ(2)(1−1/p) = 1.6350841…, 1.6433102…, 1.6446052… | the level factor 1 − p^{1−s} (at s = 1); nothing at s = 2 |
| ζ(s) (Grassmann) | pole | — | R_n = ∏(1−p^{−s})e^{K} → 1/((s−1)ζ) (Lean) or R_P^{li} → ±1/ζ |
| L_* = L(η₀)E (PhotonRenorm) | pole, residue L(1,χ₋₃)E(1) = (π/3√3)(3/2) = 3π/√108 (to 8e−62; E(1) = 3/2 exact) | F's pole cancelled by S(0)/6 = −L_*(0) | not removed: R keeps L_*'s pole; the two spurious res·X^{1−s} terms cancel (ε = −1) |

### D. The Grassmann counterterm, exactly

* Symbolic (Sage): ∂ₛK_L(s) = −(1 − e^{(1−s)L})/(s−1) (True). Also K_L(s) = Ein(L) − Ein((s−1)L) coefficientwise in (s−1), for
  t¹…t⁸ (True).
* 60-digit numerics at p = 167, 1013, 5003 and s ∈ {3, 2.5+i, 1.5+2i, 0.7+3i, 1.25, ½+14.134725i}. Worst relative errors:
  K (quadrature vs Ein) 4e−61; K′ vs closed form 8e−60; **identity (I) 8e−60**; e^{K} = −e^{E₁(L)}·exp(Ei_entire((1−s)L))/(s−1) 9e−61.
* Normalisation found: the docstring identity `e^{K_{log P}} = exp(li(P^{1−s}))e^{E₁(log P)}/(s−1)` holds only for real s > 1 with
  the real-Ei convention (relative error 0). Continued analytically (Ei_entire(z) := γ + log z − Ein(−z), e^{Ei} = e^γ z e^{−Ein(−z)}),
  its sign flips (relative error exactly 2.0 at every non-real s). So the entire li-version R_P^{li} tends to **−1/ζ(s)**:
  |R_P^{li,entire} + 1/ζ| = 3.7e−7 at s = 1.5+2i, P = 10⁵. The +1/ζ of `grassmann_ward` holds only on real s > 1. It is
  invisible in |R_P|² means. The Lean `wardProduct` is unaffected: |R^{Lean} − 1/((s−1)ζ)| = 4.9e−7 at s = 2, 4.9e−7 at s = 1.5+2i.
* log R_P = Σ_{ℓ≤P} log(1−ℓ^{−s}) + li(P^{1−s}). At s = 2, P = 10⁵: −0.4976995 + (−8.04e−7). The li term is the
  prime-number-theorem mean ∫₁^P t^{−s}/log t dt of the prime sum. Its s-derivative is −∫₁^P t^{−s} dt = (1 − P^{1−s})/(1−s), which
  is identity (I) again.

### E. (c) against (a) on the CM(−108) row (exact)

* E_ℓ − photonPoly_ℓ = 3X at ℓ = 2, 3 (`heckePoly_two/three`). So E is the photon pencil with λ shifted by −3, i.e. H23's μ = −3,
  at both 2 and 3. Ward centering's per-prime shift is λ − (ℓ + 1), which gives 1 + ℓX². That equals E₂ at ℓ = 2 but not E₃ at
  ℓ = 3: 1 + 3X² ≠ 1 − X + 3X².
* G₀(n) = Σ_{i,j∈CM} B(n)_{ij}u_j (trivial row). b = coefficients of L(η₀)·E. b is checked against ½Σ_c r_c(n) for the three forms
  of discriminant −108 (n < 60, True).
  G₀(n) = 6b(n) on the whole window: 1013 for n ≤ 9 (first failure n = 10); 5003 for n ≤ 46 (first failure n = 48).
  Photon component: w_ph·σ₁(n) with w_ph = 9/mass = 216/(p−1) exactly (108/83, 54/253, 108/2501).
  **The Ward-centered row G₀ − w_ph σ₁ equals 6b at no tested n** (5003: n = 1 gives 14898/2501, n = 2 gives −324/2501, …).
  The row carries E through its whole content on the window, not through its photon component, which is O(1/p) and goes to 0.
* Control: no cusp eigenvector has a_f(2) = 0 and a_f(3) = 1 (joint eigenspace dimension 0 at 167, 1013, 5003). E₂E₃ is not a cusp
  local factor of the level either.

## Where the three differ, precisely

| | (a) PhotonWardCentering | (b) WardGrassmann | (c) PhotonRenorm |
|---|---|---|---|
| operation | Z(s) − z(s)·I (additive, T₁ coefficient) | ∏(1−ℓ^{−s}) · e^{K_{log P}(s)} (multiplicative) | F + X^{2−2s}Γ(2−s)/Γ(s)L_*(2−s) (additive, dual term) |
| object | whole photon eigenvalue z(s) | ζ(s) only (ζ(s−1) half absent) | CM(−108) row, target L_* = L(η₀)E |
| local factor at ℓ ∤ 6p | none (series ≡ 0 on 𝟙; constant term 0) | 1 − ℓ^{−s} | 1 |
| at ℓ = 2 / 3 | prime coefficient shift −3 / −4 | 1 − 2^{−s} / 1 − 3^{−s} | E₂ = photon₂ + 3X / E₃ = photon₃ + 3X |
| pole at s = 1 | none on the line (z(1) = −(log p)/2) | removed (→ 1/((s−1)ζ) or ∓1/ζ) | kept (residue 3π/√108); spurious polar terms cancel |
| pole at s = 2 | photon's, ζ(2)(1−1/p); moved onto every cusp line | — | F's, cancelled by S(0)/6 |
Normalisation differences that are not the obstruction: restricted vs full series (factor 1 − p^{−s}); li vs Lean counterterm
(factor −(s−1)e^{−E₁(log P)}, sign included). The obstruction is a different object (additive vs multiplicative; ζ(s) vs
ζ(s)ζ(s−1); photon line vs CM row), not a normalisation.

## Caveats

* "Every prime up to the window at 167": the CM window at 167 is p/108 ≈ 1.5, so the photon-line checks there used all n ≤ 10⁴
  instead. At 5003 the p-factor (n ≥ 5003) is not reached, and only 43-smooth n are tested.
* H23's "det M: −¼ → 2" could not be reconstructed: no file defines M (TR l.758 says it was never written). Only the
  λ-shift part of H23 was tested.
* The thesis's `PhotonWardCentering` uses horizon-weighted coefficients on `Ico 1 p`. Here c(n) = n^{−s} is the specialisation.
  The structural facts used (T₁-only change, zero constant term, rank-one photon kill) hold for any coefficient.
* (I) is a tautology of the definitions once ∂ₛK is computed. It is recorded because it is the only exact formula found that
  contains both the Brandt photon line and the Grassmann counterterm, with every normalisation fixed. It is not evidence that
  the counterterm is "the same subtraction".
* Runtimes: A 13 s / 59 s / 149 s; B 0.5 s / 28 s / 414 s; E (5003) 47 s; D 31 s. Total wall time for the experiment ≈ 75 min.

## For the hint, in Tom's words

"Ward centering on the Brandt tower and the Grassmann counterterm are the same subtraction" does not hold as an identity of
Dirichlet series. Ward centering removes the whole photon line, additively, at T₁. The Grassmann counterterm removes ζ(s)'s
pole, multiplicatively, on the ζ half only. The photon renormalisation matches L_*'s pole on the CM row. "We had the pole stuff
done already" is right in a sharper sense: on the Brandt photon line the pole at s = 1 is already cancelled by the level's own
factor (1 − p^{1−s}) ("belongs to ζ(s−1)", H23). That factor is exactly (s − 1) times minus the derivative of the Grassmann
counterterm at cutoff p, identity (I). That is the one written identity joining bits 1 and 5. It is elementary, a log-derivative
relation, and it does not make the Grassmann product a level object. The H23 mass shift μ = −3 is exactly PhotonRenorm's E at
2 and 3 (E_ℓ = photon_ℓ + 3X), and equals Ward centering only at ℓ = 2. Recommendation for §0.4 #2 / §7.5: replace "same
subtraction in three coats" with (I), and record NEG for prime-by-prime agreement (every ℓ ∤ 6p differs: none / 1 − X / 1).
