# NOTES (door_debruijn): Keiper–Li amplification (coordinator priority) and the de Bruijn–Newman door

## 1. What is proved (DoorDeBruijn.lean, lean_verify: propext, Classical.choice, Quot.sound only)
`RH.Plans.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower`:
  (∃ C K, ∀ n, -C * (n+1)^K ≤ liCoeff n) → _root_.RiemannHypothesis   (Mathlib's RH)
`LiXi.thesisRH_iff_li_poly_lower`: RH ⇔ polynomial lower bound on the Li coefficients ⇔ (via `liCoeff_nonneg_of_thesisRH`) all λ_n ≥ 0 is implied.
Definition: liCoeff n = Σ_{u ∈ XiZeros} m_u · Re(1 - (1 - 1/u)^n), m = xiDivisor.toNat. Real parts termwise = the usual Σ_ρ[1-(1-1/ρ)^n]
(the zero set is conjugation-closed); it converges absolutely, which is what the repo's `xiZeros_summable_divisor_inv_sq` buys.
The Lean tsum is the true Li sum, not a junk value: `tail_estimate` proves summability for every n.
Mechanism = Weil/Deligne amplification: off-line zero ⇒ dominant r = max|w| > 1 attained on a finite set S (|w|²-1 = (1-2β)/|ρ|² → 0, and the
repo's square-summability makes balls finite) ⇒ simultaneous recurrence (pigeonhole on the torus) gives infinitely many n with Re w^n ≥ r^n/2 on all of S
⇒ λ_n ≤ M - r^n/2 + O(n² q^n), q < r ⇒ not bounded below polynomially.
The abstract lemma `re_ge_half_of_poly_lower` is for any zero data (ρ_i, m_i) with ρ ≠ 0, |Re ρ| ≤ 1, m ≥ 1, Σ m/‖ρ‖² < ∞ (so it applies to Dirichlet L-functions, H_t zeros under ρ = 1/2 + i z, etc.).

## 2. Why this is not a proof of RH: the input is RH-strength
`thesisRH_iff_li_poly_lower` shows the "crude bound" (even any polynomial one, even with huge C and K) is equivalent to RH. For curves the crude bound
|N_k - q^k - 1| ≤ C q^{k/2} comes from a SECOND, independent structure: N_k is a non-negative integer counting points, and Stepanov's auxiliary-polynomial
argument bounds it for every k with no reference to the Frobenius eigenvalues. For ζ:
 * λ_n is not a count. By Bombieri–Lagarias λ_n = (arch term ~ (n/2) log n + c n) - Σ_{j=1}^n C(n,j)(-1)^{j+1} η_{j-1}-type sums over Stieltjes-type constants (ζ's Laurent
   coefficients at 1 = prime-power sums Σ Λ(m)(log m)^j/m^s); the alternating binomial sum has 2^n-size terms cancelling to polynomial size. A crude polynomial bound is a statement about
   this cancellation, i.e. about the zeros; no soft counting gives it.
 * The repo's Riemann–Roch layer (intake/raw/plans_2026-11-01/riemannroch: `arakelov_rr`, `euler_effectivity`, `eventually_h0_pos`) lives on Weil windows: h0 = (∫ g e^{-w/2})², h1 = weilForm x g,
   h2 = h0, χ = h0 - h1 + h2. `euler_effectivity` / `eventually_h0_pos` produce a section (a window with h0 > 0) from χ > 0 and h1 ≥ 0 — and h1 ≥ 0 IS Weil positivity (`h1_nonneg_iff_rh`). The curve proof uses
   RR only to get the auxiliary function, h1 ≥ 0 being automatic for curves (it is a dimension). So there RR is not the bottleneck; here h1 ≥ 0 is the whole statement.
 * Adams ψ^n (stepanov_chase: `adams_lifts_frobenius`, `adams_comp`) lifts Frobenius to char 0 and ψ^n acts on K-theory/Spec Z data as "Li index n"; but the object whose Adams-trace is λ_n would have to be a
   Lefschetz number of an integral structure with a priori bounded Betti-type numbers; no such object (nor the Stepanov vanishing argument on it) is in the repo (CHASE.md: the char-p engine lemma is false in char 0).
 What input WOULD give the bound: a (positive-integer-valued, or otherwise a-priori-controlled) quantity N_n = A(n) - λ_n with A explicit and an independent upper bound N_n ≤ A(n) + C n^K for all n. Any such N_n
 would itself be equivalent to RH by item 2.

## 3. λ_n as Weil-form values (attempt 9)
1 - (1-1/s)^n = ∫_0^∞ e^{-su} L^{(1)}_{n-1}(u) du, Re s > 0 (generalised Laguerre, from 1/s^j = ∫ e^{-su} u^{j-1}/(j-1)! du). So λ_n = Σ_ρ ĥ_n(ρ) with h_n(u) = e^{-|u|/2} L^{(1)}_{n-1}(|u|) (symmetrised).
Fit to the repo: `weilForm x g` (Def_RH_Thesis_WeilForm) is the quadratic form of windows (support in [-½log x, ½log x]); ConnesRZ `weilDistribution` is the linear functional on test functions. λ_n is the
linear functional at h_n, so it belongs to `weilDistribution`, not to `weilForm`. Mismatches: (i) h_n has an exponential tail e^{-|u|/2} L(|u|): not compactly supported, so no level x contains it;
(ii) h_n is not g ⋆ g̃ (Li positivity ≠ Weil positivity termwise; Bombieri–Lagarias prove equivalence through the Hardy-space/Hermite–Biehler cone, not by substitution);
(iii) truncating h_n to a window of level x destroys the sign mechanism (its tail is where the large-n oscillation lives: the support needed grows like n in the Laguerre variable, matching the exact
statement that the dominant off-line contribution is r^n with r-1 ~ (1-2β)/(2|ρ|²), i.e. n ~ |ρ|²/(1-2β)).

## 4. de Bruijn–Newman door (first assignment): what was and was not attempted
Read in full. State: Λ ≤ 1/8 (thesis normalisation; Λ_CNV ≤ 1/2) proved at t0 = 0 in fill/FillDeBruijn.lean. For t0 > 0, DeBruijnContraction needs `HadamardStripApprox` (Hadamard factorisation of H t0): the repo's Hadamard layer is
a 3141-line, ξ-specific development (Vendor/Nov01/Hadamard.lean: zero count by Jensen, dyadic shells, Borel–Carathéodory, Liouville); a port to H t0 is the first thing to do for that door and was not attempted
(cost, and every consequence — Newman monotonicity, DeBruijnStrip — is not RH). Observation recorded: with the contraction at t0 = 0 and the zero-free half-plane Re s > 1 the bound 1/8 is exact for that method
(strip radius = sup |Im z| over zeros = 1/2 asymptotically, de la Vallée Poussin only gives 1/2 - c/log T), so Λ < 1/8 needs a variable-width strip (Ki–Kim–Lee) i.e. asymptotics of H_t(x+iy) (the P2M Dobner Mellin/saddle layer is for t < 0 only).
Every bootstrap form StripAt t δ ⇒ StripAt t δ' (δ' < δ) is RH-equivalent (D(0) = lim_{t→0+} D(t) by Hurwitz).

## 5. Addenda
* Sub-exponential form (attempt 11): RH ⇔ ∀ b > 1 ∃ C ∀ n, λ_n ≥ -C b^n. The threshold is sharp for this method because an off-line zero ρ gives r = |w_ρ| with r² - 1 = (1-2β)/|ρ|² < 1/|ρ|²,
  so the violation r^n only becomes visible for n ≳ |ρ|²/(1-2β); a zero above the verified height 3·10^12 first shows in λ_n at n ~ 10^25. Numerical positivity of λ_n for n ≤ 10^4 therefore says nothing beyond |γ| ~ 10²;
  the amplification lemma is an exact asymptotic statement, not a finite check.
* `ZeroData` is abstract (ρ ≠ 0, |Re ρ| ≤ 1, m ≥ 1, Σ m/‖ρ‖² < ∞), so the same theorem gives "RealRooted t ⇐ Li-type sub-exponential bound for the zeros of H t" (ρ = 1/2 + i z) as soon as the zero data of H t
  exists, which needs the Hadamard/zero-count layer for H t (HadamardStripApprox's input). It would not be a new route to Λ ≤ 0: Newman monotonicity is not what is missing, the bound is.
* Single most promising next attempt (Li side): the Bombieri–Lagarias arithmetic formula for λ_n in Lean (Laguerre identity 1-(1-1/s)^n = ∫_0^∞ e^{-su} L^{(1)}_{n-1}(u) du + the repo's `logDeriv_xi_eq_add_tsum`
  at s = 1 gives λ_1 = ξ'(1)/ξ(1) = 1 + γ/2 - ½ log 4π, and λ_n = Taylor coefficients of log ξ(1/(1-z))), to turn `liCoeff n` into an explicit expression in Stieltjes constants; then the question
  "is there ANY a-priori sub-exponential lower bound on that expression" becomes a question about an explicit arithmetic sequence. Expect it to be RH-hard, but it is the only place a crude bound could come from.
