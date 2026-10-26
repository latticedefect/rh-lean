# exp_sector_split — proposal (written before any run, 2026-10-26)

Scratch folder: `scratchpad/exp_sector_split/`. Read-only inputs: `exp_hecke_generator/level_<p>.npz` (B_q, q ≤ 47, W,
CM cells at 167, 1013, 5003), `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz` (η row S, D at
5003, 20021, 50021; the repo copy of `brandt_rows/` has no npz), `forward_zeros/fz_common.py` (copied here after reading,
so no `__pycache__` is written into the repo). Sage 10.9, nothing installed.

## 1. The identity to verify (the orchestrator's derivation, checked, not assumed)

Brandt module of level p (prime, p ≡ 2 mod 3), Sage convention B(n) = M(n)U⁻¹, M(n) symmetric, U = diag(|O_a^×|);
inner product ⟨x, y⟩ = x* U⁻¹ y (B(n) self-adjoint); η row vector x_η = U P_η, P_η = Σ_k ω^k e_{x_k} on the three CM
cells of disc −108; W = B(p) (Fricke, a permutation of classes). Claims:

1. S(n) = ⟨x_η, B(n) x_η⟩ = Σ_f w_f λ_f(n), f over the cuspidal Hecke eigenvectors, w_f = |⟨x_η, f⟩|²/⟨f, f⟩ ≥ 0,
   Eisenstein weight 0 (photon-free: ⟨𝟙, x_η⟩ = 1 + ω + ω² = 0), Σ w_f = S(1) = 6.
2. D(n) = ⟨x_η, B(n) W x_η⟩ = Σ_f w_f a_f^W λ_f(n), a_f^W = ±1 the eigenvalue of W on f.
3. Orchestrator: "for weight 2 the root number is ε_f = −a_f^W". **To be checked.** My prior from the literature
   (stated before the run, to be confirmed or refuted by the run): Jacquet–Langlands sends the Brandt operator B(p) to
   U_p = T_p on S_2(Γ₀(p)); on a newform a_p = −w_p (w_p the Atkin–Lehner eigenvalue) and ε_f = −w_p, so the eigenvalue
   of W = B(p) is a_p = **+ε_f**, and the sign in claim 3 holds only if a_f^W means the Atkin–Lehner eigenvalue w_p
   (= −eigenvalue of B(p)). Equivalently: with D as Sage stores it, the Fricke relation should come out
   Λ_S(s) = **+**Λ_D(2 − s) (as `forward_zeros` and `level_explicit` (i) measured), and the Lean/orchestrator "−" is the
   convention D_Lean = −D. Independent cross-check built in: Gross's vector e_D (the trivial row P₀) is W-fixed,
   so it lives entirely in one W-sector; Gross's formula (L(f,1)L(f⊗χ_D,1)) says that sector is ε = +1.
4. Sectors S^±(n) := Σ_{a_f^W = ±1} w_f λ_f(n) = ⟨x^±, B(n) x^±⟩, x^± = ½(1 ± W)x_η. S = S⁺ + S⁻, D = S⁺ − S⁻.
5. Completed functions Λ^±(s) = ∫₀^∞ θ^±(t) t^{s−1} dt = Γ(s)(√p/2π)^s Σ S^±(n) n^{−s}, θ^±(t) = Σ S^±(n)e^{−2πnt/√p};
   functional equations Λ^±(2 − s) = ε^± Λ^±(s) exact (no window), with ε^± to be measured (prior: ε⁺ = +1, ε⁻ = −1
   for the W = ±1 sectors); Λ_S = Λ⁺ + Λ⁻, Λ_D = Λ⁺ − Λ⁻, and the Fricke relation of the row is their sum.
6. Window: D(n) = 0 for n < N ⟺ S⁺(n) = S⁻(n) = 3a_η(n) for n < N (N = p/108); in particular Σ_{W=+1} w_f =
   Σ_{W=−1} w_f = 3 (equal mass in the two root-number sectors).

Verification: exact (ℚ, ℚ(ω)) at 167 and 1013 — W² = 1, W B(q) = B(q) W, W self-adjoint, the Q-irreducible Hecke
factors of the Brandt module (Sage `decomposition()`), W = ±I on each, exact orbit weights w_A = ⟨Π_A x, Π_A x⟩ ≥ 0, Σ
per sign, Eisenstein weight; the factors matched to `ModularSymbols(p,2,1)` new factors by the T₂ polynomial, their
Atkin–Lehner eigenvalue read from Sage, so the sign a_f^W vs w_p vs ε is settled from Sage's own data. Numerically at
5003 (cache floats: eigenbasis from q ≤ 43, W from the left-order pairing) and at 5003/20021/50021 the FE sign of each
sector by A-independence of the split Mellin integral (exactly one ε per sector should pass, by ~10 orders).

## 2. Hints, quoted (register `dag/plans/2026-10-26_hints_register.md`)

* H14, Tom 10-21 00:41: "Its the photon.. it perfectly colour balanced".
* H10, Tom (LP l.2146) "zeros moving to ½"; 10-20 19:57: "yeah we've exablished alrieady at the limit it moves across off
  al them" — the collided pairs (LP §7.12.5: L(χ₋₃) 11.25 / E₂ 11.33 off the line at 5003, 15.70 / 15.86 at 20021,
  both of the symmetric photon level Ξ_p).
* H6, Tom 10-24: "where they vanish is the zeros" (D = 0 on the window; effective conductor p/N = 108).
* H31, Tom 10-24: "the 1/L L work in OpenAI showed the identity" / "with the L and the 1/L(n)" (`inverse_window`;
  `rows_inverse.py`: the Möbius-inverted η row is OpenAI's c = 0 signal of 1/L(η)).
* H7, Tom 10-20: "its working your are missing the hidden the zero's are hidden"; "shouldn't we be using comlpex time"
  (TIGHTEN: the un-hidden exponent climbs 0.26 → 0.34 → 0.41 → 0.47 at N = 9, 46, 185, 463).
* H42 / §0.4 #3: the Gross weights are central values, ≥ 0, "a positive combination with a common Γ-factor and sign";
  "the Davenport–Heilbronn shape that the collided pairs show".
* H35 (W1): "The ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel".
* H2, stitch (2): "Hermite–Biehler across the level's line … combined with the pinning of the zeros to ½ + iγ".

## 3. Normalisation (stated once)

Level line Re s = 1 (FE s ↔ 2 − s), conductor p, Γ-factor Γ_ℂ-type Γ(s)(√p/2π)^s. L(η, s) (conductor 108, Γ(s),
weight 1) is centred at ½; its zeros are at ½ + iγ_η in **the same s** (the window identity S/6 = a_η is a coefficient
identity, no shift). So "pinned to L(η)" means a zero at ½ + iγ_η, half a unit left of the level's line; the point
1 + iγ_η has no a priori meaning. Before the run, the exact consequence of the definitions: on Re s = 1,
Λ_D(1 + it) = Λ_S(1 − it) = conj Λ_S(1 + it), so **Λ⁺(1 + it) = Re Λ_S(1 + it) and Λ⁻(1 + it) = i·Im Λ_S(1 + it)**
(with the prior signs): the two sectors on the level's line are the real and imaginary parts of the η row's own
completed function. The pair (A, B) of `forward_zeros` §3 is therefore exactly (Λ⁺, Λ⁻/i) — that run measured the
sectors on Re s = 1 without naming them (65/74/80 real zeros each, interlacing, at 5003/20021/50021).

## 4. The test, expected outcomes, refutations

**(A) The sectors' zeros.** At 1013 and 5003 (167 for completeness; 20021 and 50021 added since the rows are cached and
the cost is small): grid argument principle on [−1, 3] × (0, 40.3] (step 0.02), boundary windings of [0.001, 1.999] ×
[0.001, 40] (step 0.004), Newton; line zeros by sign changes of Λ⁺(1+it), Λ⁻(1+it)/i (step 0.002) + bisection; central
zero; each sector zero compared with (i) ½ + iγ_η and 1 + iγ_η and (ii) the zeros on Re s = 1 of Re/Im of
6Γ(s)(√p/2π)^s L(η, s) (L(η) by PARI), one-to-one; "sector front" = first height where (ii) fails at 1e−6 / 1e−3.
* Expected under the definitions (not a hint, a derivation): each sector has the conductor-p zero count (~66 at 5003),
  not L(η)'s 41; its zeros are on Re s = 1, at the points where arg[Γ(1+it)(√p/2π)^{1+it}L(η,1+it)] crosses (π/2)ℤ —
  pinned to L(η)'s **phase on the 1-line**, not to its zeros; the ε = −1 sector carries the forced zero at s = 1; the
  sector front equals the η row's front on σ = 1 (5.0 at 20021, 12.5 at 50021; empty at 5003 at 1e−6).
* Under "colour balance" (H14) + "zeros moving to ½" (H10), read literally ("each sector's low zeros are L(η)'s"):
  sector zeros near ½ + iγ_η. **Refuted** if the sectors' zeros are on Re s = 1 at conductor-p density (expected).
  The hint survives in the other reading: the balance S⁺ = S⁻ on the window is what makes Λ_S = Λ⁺ + Λ⁻ have
  L(η)'s zeros; refuted if Λ_S's pinning held without it (control D).
* Refutation of the derivation itself: a sector zero off Re s = 1 inside 0 < Re s < 2, or a count off the
  conductor-p count by more than the S(T) scale.

**(B) Interlacing.** Zeros of A(t) = Λ⁺(1+it) and B(t) = Λ⁻(1+it)/i on (0, 40]: strict alternation, first failure
height, minimal normalised gap; Λ_S zeros with Re ≥ 1; d/dt arg Λ_S(1+it) > 0. Interlacing ⟺ the phase of Λ_S(1+it) is
monotone ⟸ Λ_S zero-free on Re s ≥ 1 (Hermite–Biehler). Expected: interlacing everywhere at 5003, 20021, 50021
(reproducing `forward_zeros` T5); at 1013 (window 9) open — fails iff a Λ_S zero lies right of Re s = 1. The collided
pairs belong to Ξ_p (a different function); expected: no failure at 11.25–11.33 (5003) or 15.70–15.86 (20021). The hint
"failure exactly at the collided pairs" is refuted if interlacing holds there.

**(C) Squeeze and Möbius twist.** μ^± = Dirichlet inverse of S^±/3 (= 1/L(η)'s coefficients for n < N by
`inverse_window`, since S^±/3 = a_η there); c = 0 signal s^±(x; T) = Σ μ^±(n) n^{−iT} K(x/n),
K(y) = y^{5/6}e^{−(log y)²/4}/(2√π), x ∈ [2, N] (30 points), T ∈ [0, 30] step 0.25; exponent = slope of log|s| in
log x; median over T ≥ 3, as `tighten.sage`; also the full row, 1/L(η) itself, and the control. Expected from
`inverse_window`: the two sector signals equal the row's and L(η)'s up to the n ≥ N terms (largest near x = N), so the
exponents climb at the same rate for both sectors (≈ 0.26 → 0.47), and the squeezed signal shows L(η)'s zeros, not the
sector zeros (those are at Re s = 1 and enter only for x ≳ N). Extension at 1013/167 (NMAX large enough): x up to
~10N, where the sector zeros on Re s = 1 should make the exponent rise toward 1. Refutation of "same rate": sector
exponents differing by more than the T-median scatter (±0.03) at N ≥ 46.

**(D) Controls.** (i) A random photon-free vector v (Σ v_b = 0) on random classes, at 1013 (and 5003 if time allows):
no window identity, its sectors (W-split) are again positive combinations with a common root number; expected: sector
FE exact, sector zeros on Re s = 1 at conductor-p density as for η (if "a positive combination with one root number
has its low zeros on its line" is generic), but **Λ_S has zeros on both sides of Re s = 1 and interlacing fails**
(no pinning, no HB). (ii) The trivial row P₀ (cusp part): W P₀ = P₀, so S⁻ ≡ 0, D = S: one sector only; expected:
Λ⁻ ≡ 0, all zeros of Λ⁺ = Λ_S on Re s = 1 (`forward_zeros`: 65/74/80), nothing to interlace.

## 5. What is new relative to forward_zeros / hb_region / level_explicit

`forward_zeros` measured, on Re s = 1, the transforms A, B of the even and odd parts of φ(u) = θ_S(e^u)e^u (real zeros,
interlacing, 65/74/80) and the zeros of Λ_S; `hb_region` measured the ratio |Λ_D/Λ_S| (= 1 on the line; > 1 left);
`level_explicit` the explicit formula with the dual's conductor shift. None of them split the row by the Hecke
spectrum: here A and B are identified as the W = ±1 Hecke sectors — positive Gross-weighted combinations of weight-2
L-functions with one root number each — with the identity checked in exact arithmetic against Sage's Atkin–Lehner
data; the sectors' zeros are located off the line Re s = 1 too (grid AP on the whole strip, not only sign changes),
compared with L(η)'s phase on the 1-line; the colour balance S⁺ = S⁻ = 3a_η and the 3/3 mass split are measured; the
squeezed signal is run per sector; and a random photon-free vector is the first control for the interlacing/HB
structure (forward_zeros had only the trivial row, whose odd part vanishes). Levels 167 and 1013 are new for the η row.

## 6. Budget and order

Exact identity (167, 1013) ~15 min; rows at 167/1013 by theta series to n = 16000 ~10 min; zeros per level ≤ 10 min
(50021 last, dropped first); signals ~5 min; control at 1013 ~10 min, at 5003 if ≤ 30 min remain. Total ≤ 2 h; scale
down (drop 50021 zeros, then the 5003 control) rather than overrun.
