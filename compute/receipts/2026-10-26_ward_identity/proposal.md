# exp_ward_identity: are the three photon-line subtractions one identity? (proposal, written before any run)

Date 2026-10-26. Scratch only (this folder). Read-only elsewhere. Sage 10.9.

## The hint (quoted)

Hints register §C2 (H22, H23, with H21, H27, H30): LP §7.5 l.~1145: "**Hint:** Ward centering on the Brandt tower and the
Grassmann counterterm are the same subtraction; the identity is not written down. It would be the first identity joining
bits 1 and 5." §0.4 #2: "the same subtraction in three coats, identity not yet written". H23 (session 10-22): "(1 − p^{1−s})
belongs to ζ(s−1), not ζ itself; the Ward step is the mass shift μ = −3 from det M = −¼ to det M = 2". Tom: "we had the pole
stuff done already"; "chapter 9 we have the pole calcelaiton"; "the grassmann peice solves it".
Register's hypothesis: "the local factors of (a), (b), (c) agree prime by prime for every ℓ ∤ 6p, up to the counterterm's
archimedean piece". Refuter: "a prime ℓ ∤ 6p where the three local factors differ in exact arithmetic, or agreement only after
a non-multiplicative correction".

## The objects, as the Lean defines them (read in full before writing this)

* **Brandt photon line** (bit 1). `BrandtTower` (brandt_bridge): `T n 𝟙 = σ₁(n) 𝟙` for (n,p)=1, `T p 𝟙 = 𝟙`, `T (p m) = T p T m`.
  So the photon eigenvalue of `Z(s) = Σ_n T(n) n^{-s}` is `z_full(s) = Σ σ₁^{(p)}(n) n^{-s}`, σ₁^{(p)}(n) = σ₁(p-free part of n).
  Thesis `HeckeLOperator.heckeL` sums over (n,p)=1 only: `heckeL_photon_zeta`: eigenvalue
  `z_res(s) = (1 − p^{-s})(1 − p^{1−s}) ζ(s)ζ(s−1)` on Re s > 2. Per prime, `localSeries_mul_pencil`:
  `(Σ_k T(q^k) X^k)(1 − T_q X + q X²) = 1`; photon factor `(1 − X)(1 − qX)`.
* **(a) Ward centering** (`RHClose.PhotonWardCentering`): for a finite support and coefficient c, the complete operator
  `Σ c(n) T_n` acts on 𝟙 by the Ward moment `M = Σ c(n) σ₁(n)`; centering changes only the T₁ coefficient, `c(1) ↦ c(1) − M`,
  so the centered operator is `Σ c(n) T_n − M·I` and kills 𝟙. With c(n) = n^{-s} this is, as a formal Dirichlet series,
  `Z^c(s) = Σ_n (T(n) − σ₁^{(p)}(n) I) n^{-s} = Z(s) − z(s)·I` (the register's "photon eigenvalue subtracted from the T_n coefficient").
* **(b) Grassmann counterterm** (`OAI.Bridge.WardGrassmann`): `K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du`,
  `R_n(s) = ∏_{p<n}(1 − p^{-s}) e^{K_{log n}(s)} → 1/((s−1)ζ(s))` on Re s > 1 (`tendsto_wardProduct`; `frullani`: K_∞ = −log(s−1)).
  Numerics version `R_P(s) = ∏_{p≤P}(1 − p^{-s}) exp(li(P^{1−s}))`; docstring: `e^{K_{log P}} = exp(li(P^{1−s})) e^{E₁(log P)}/(s−1)`.
* **(c) Photon renormalisation** (`PhotonRenorm`, brandt_bridge copy): `heckePoly a ℓ s = 1 − a ℓ^{-s} + ℓ ℓ^{-2s}`,
  `photonPoly ℓ = heckePoly (ℓ+1) ℓ = (1 − ℓ^{-s})(1 − ℓ^{1−s})`, `E = heckePoly 0 2 · heckePoly 1 3`, `heckePoly_two/three`:
  `E_ℓ = photonPoly_ℓ + 3ℓ^{-s}` at ℓ = 2, 3; `ward a ℓ = photonPoly_ℓ / heckePoly a ℓ`, `ward_one`; `L_* = L(η₀)·E` is the CM(−108)
  trivial row's target (`P₁` = all-ones on the CM orbit), `R = F + X^{2−2s}Γ(2−s)/Γ(s) L_*(2−s)`, polar terms cancel at ε = −1.
  Note before running: E lives on the CM(−108) row, not on the Brandt photon line; the brief's "photon line = ζ(s)ζ(s−1)·E" is
  one of the candidates tested, not assumed.

## What is computed (exact unless stated)

Data: `exp_hecke_generator/level_<p>.npz` (B_q for primes q ≤ 47 (≤ 43 at 5003), W, u, CM cells), converted to exact integer
matrices and re-checked (integrality, rows sum q+1). At 167 additionally B_q for every prime q < 500 recomputed with Sage
`BrandtModule(167).hecke_matrix(q)` (exact), so every n < 500 is covered ("every prime up to the window": at 167 the CM window
p/108 is 1, so the thesis support `Ico 1 p` and beyond is used instead). Bounds: 167: n ≤ 499; 1013: 47-smooth n ≤ 2000;
5003: the window n < 46 (all n ≤ 46 are 43-smooth except 47) and 43-smooth n ≤ 2000.

A. **Photon line, Euler factor by Euler factor.** λ(n) := (B(n)𝟙)_i for all i (B(n) from B_q, W by multiplicativity and the
   pencil recursion). Checks: λ(n) constant in i; λ(n) = σ₁^{(p)}(n); per prime q: Σ_k λ(q^k)X^k · (1 − X)(1 − qX) = 1 in ℚ[[X]]
   (q ≠ p, to degree 12), and · (1 − X) = 1 at q = p. Coefficient table n ≤ 60 of the candidates
   (α) ζ(s)ζ(s−1)(1 − p^{1−s}), (β) the thesis restricted series vs (1 − p^{-s})(1 − p^{1−s})ζζ(s−1), (γ) ζ(s)ζ(s−1)·E,
   (δ) ζ(s)ζ(s−1)·E·(1 − p^{1−s}); first n where each fails.
B. **(a) as an operation.** C(n) = B(n) − λ(n)I. Check C(n)𝟙 = 0; C(1) = 0 (so Z^c has no constant term and cannot be an Euler
   product); multiplicativity defect. On the golden pair f at 167 (exact over ℚ(√5), the x² + x − 1 factor of charpoly B₂)
   and on a cusp eigenvector at 1013/5003 if a rational one exists: compare at n = ℓ, ℓ², ℓm the coefficients of
   (a1) additive centering a_f(n) − σ₁(n); (a2) the per-prime mass shift (pencil 1 − (a_f(ℓ) + μ_ℓ)X + ℓX², μ_ℓ = −(ℓ+1) and μ = −3);
   (a3) multiplicative centering L(f, s)/z(s) (local factor (1 − X)(1 − ℓX)/(1 − a_f(ℓ)X + ℓX²)).
C. **Pole bookkeeping, exact where possible, 50 digits otherwise (mpmath).** Location and residue/value of the poles of
   z_full, z_res at s = 1, 2; of R_P and e^{K}; of L_*, F in (c). Value z_full(1) = ζ(0)·log p·Res ζ predicted −(log p)/2.
D. **(b) exactly.** As formal identities in ℚ[L][[s−1]] (Sage): K_L(s) = Ein(L) − Ein((s−1)L), Ein(z) = Σ_{k≥1}(−1)^{k+1}z^k/(k·k!);
   ∂_s K_L(s) = −(1 − e^{−(s−1)L})/(s−1). Numerically (50 digits): e^{K} = e^{E₁(L)} e^{li(P^{1−s})}/(s−1); log R_P split into the prime
   sum and li; the candidate identity joining (b) and bit 1:
   **(I)  1 − P^{1−s} = −(s−1)·∂_s K_{log P}(s), hence z_full(s) = −Z(s)·ζ(s−1)·∂_s K_{log p}(s), Z = (s−1)ζ,**
   checked at s ∈ {3, 2.5+i, 1.5+2i, 0.7+3i, 1} (s = 1 as a limit) for p = 167, 1013, 5003, and against the truncated Dirichlet
   series of λ(n) at s = 3, 4 (convergent there).
E. **(c) against (a).** E_ℓ − photonPoly_ℓ = 3X at ℓ = 2, 3 (exact); the per-prime Ward shift of the photon pencil by ℓ + 1
   gives 1 + ℓX²: equal to E_2 at ℓ = 2, compare at ℓ = 3. CM(−108) trivial row G₀(n) = P̃ᵀ... (= Σ_{i,j∈CM} B(n)_{ij} u_j) at
   p = 1013, 5003 on the window n < p/108 against 6·b(n), b = coefficients of L(η₀)·E = (ζ·L(χ₋₃))·E (exact integers); its photon
   component w_ph σ₁(n), w_ph = (Σ_CM 1)²/Σ_i u_i^{-1} = 216/(p−1) predicted; whether Ward centering of the row (removing that
   component) produces or removes E (prediction: neither; E is carried by the whole row on the window).
Controls: the golden pair (167) and a cusp vector (5003: P₁ minus its photon component, and a random integer vector made
Eichler-orthogonal to 𝟙) through (a), (b), (c): no identity of the (I) type (no pole to remove; the centered series gains
the photon's pole at s = 2).

## Expected shape and what refutes it

Expected (from reading, before running): (i) photon line = (α) exactly, (β) exactly for the thesis series; (γ), (δ) fail at
n = 2 (σ₁(2) = 3 vs 3 + 0 … at n = 3: σ₁(3) = 4 vs 3); E is not a photon-line object. (ii) Ward centering is additive and kills
the whole photon line (not only its pole); it is not an Euler-product operation (C(1) = 0); the three versions (a1)–(a3) agree
at n = ℓ only and differ at ℓ². (iii) On the Brandt photon line there is no pole at s = 1: the level's factor (1 − p^{1−s})
cancels ζ's pole, z_full(1) = −(log p)/2; the pole at s = 1 that (b) and (c) cancel is ζ(s)'s pole on the ζ-half (b) and on the
CM row L_* (c). The only exact link expected is (I): the level's ζ(s−1) Ward factor is (s−1) times minus the derivative of the
Grassmann counterterm at cutoff P = p; it is a derivative (log-derivative) relation, not a multiplicative one.
(iv) Refutation of the register's hypothesis: any ℓ ∤ 6p where the local factors of (a), (b), (c) differ in exact arithmetic.
Refutation of (I): any mismatch beyond 1e−40 at the listed s. PROVED-NUMERICALLY only for identities checked to exact or 50
digits; TEST if the identity holds but is a tautology of definitions (to be said plainly); NEG if the "one subtraction" claim
fails as stated.
