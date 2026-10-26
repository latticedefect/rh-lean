# exp_w_in_strip — proposal (written 2026-10-26 before any computation of this experiment)

Only reading has happened so far (receipts, register §A0/H79/H80, LIVE_PROOF §0.4 items 8–9, the sealed Lean and the
three Gate-A stubs, the front_law and sector_split scripts, an inspection of the row files' keys and integrality).
Nothing has been evaluated yet.

## Tom's words and the orchestrator's prediction (verbatim, quoted from the brief)
Tom: "w in the strip should be obvious is the connextion holds".

Prediction (orchestrator, written before the run): the Fricke involution W acts on the η row's edge theta as
ι: g(u) ↦ u⁻²g(1/u), which is s ↦ 2 − s on the Mellin side. Split the level error E(s) = Λ_S(s) − 6Γ(s)(√p/2π)^s L(η, s)
into E±(s) = (E(s) ± E(2 − s))/2. If the shell picture holds, E₊(s) = 2C·K_{s−1}(2X) + 2(c₁₄ + c₄₁)·cosh((s−1) log 2)·K_{s−1}(4X) + …
and E₋(s) = 2(c₁₄ − c₄₁)·sinh((s−1) log 2)·K_{s−1}(4X) + …, X = 2π√p/108. sinh vanishes only at s − 1 = iπk/log 2, and K_ν(x),
x > 0, vanishes only at purely imaginary ν (Pólya 1926; de Bruijn 1950). So: EVERY zero of E₊ and of E₋ in 0 < Re s < 2 lies
on Re s = 1, while Λ_S has off-line zeros (5003: 0.534 + 7.201i, 0.557 + 8.648i, 0.560 + 9.825i, 0.470 + 10.725i).
"W in the strip": the two W-parity parts of the edge are line-zeroed; the off-line zeros of the level come only from the
sum 6Φ_target + E₊ + E₋.

## My reading before the run (priors, recorded so they can be wrong)
* Pólya covers ONE shell (2C·K_{s−1}(2X)) and the product sinh·K_{s−1}(4X). It does not cover a SUM of K's with different
  arguments: a real-on-the-line even function can lose zeros off the line where two of its line zeros collide. So beyond the
  leading-shell regime the claim is not a theorem, and the test is real.
* Above the turning points (2X for E₊, 4X for E₋) the receipt's T2 shows E is no longer Bessel (|E − 2CK|/|2CK| ≈ 1 at
  t ≥ 15 at 5003): there E is the arithmetic difference Λ_S − Φ, and E₊ = Λ⁺ − Φ⁺, E₋ = Λ⁻ − Φ⁻ with Φ± = (Φ(s) ± Φ(2−s))/2.
  Λ± are line-zeroed (sector_split, t ≤ 40). Whether E± are line-zeroed above the turning point is then a question about
  Λ± − Φ±, not about K-Bessel functions. My prior: E± line-zeroed below the turning points (Pólya regime, 0.9); above them
  unclear (0.5).
* The controls (random photon-free vectors of sector_split, no CM window) have no target, so their "edge" is the whole theta,
  E_ctrl = Λ_S and E±_ctrl = Λ±_ctrl, which sector_split already found line-zeroed. So the control can only say whether
  line-zeroing of W-parity parts is generic for real Brandt thetas at these heights (prior: yes, as sector_split found);
  it cannot isolate a Bessel/Pólya mechanism. Recorded as such.

## Exact definitions
Rows (read-only): `new-physics/.../brandt_rows/rows_<p>.npz`, η row S = G[1][1], D = D_f<c>_r1 (c = 0 at 5003, 2 at 20021),
a = aeta; all three are integer-valued (checked: max |v − round v| = 0). λ = 2π/√p, Nr = p/108, μ = λ·Nr, X = λ·Nr = 2π√p/108,
θ_c(u) = Σ c(n) e^{−λnu}. D is Sage's (D_Sage = −D_Lean); the sealed `StripLevel.fricke` θ_S(1/y) = −y²θ_{D_Lean}(y) reads
θ_S(1/y) = y²θ_{D_Sage}(y).
* Edge theta g = θ_S − 6θ_a, with θ_a(u) = √Nr u⁻¹ Σ a(m) e^{−μm/u} for the target's Fricke side (weight 1, root number +1).
  E(s) = ∫₀^∞ g(u)u^{s−1}du = Λ_S(s) − Φ(s), Φ(s) = 6Γ(s)(√p/2π)^s L(η, s) = 6(p/108)^{s/2}Λ_η(s): this is the sealed
  `RH.CMStrip.F_sub_L_eq` multiplied by 6·scale^s·Γ(s) (the three-piece form, I1 of front_law).
* ι g(u) = u⁻²g(1/u); Mellin(ιg)(s) = E(2 − s) (the Gate-A stub `RH.Mellin.inv_eq`). g± = (g ± ιg)/2, E± = Mellin(g±).
  Closed forms for |u| ≥ 1 (derived from the fricke field, no continuation): with S± = (S ± D)/2,
    g₊(u) = θ_{S⁺ − 3a}(u) − 3√Nr u⁻¹ θ_a(Nr·u),   g₋(u) = θ_{S⁻ − 3a}(u) + 3√Nr u⁻¹ θ_a(Nr·u),
  (both coefficient vectors vanish for n ≤ N: S⁺ = S⁻ = 3a on the window), and g±(u) = ±u⁻²g±(1/u) for |u| < 1.
  Hence E±(s) = ∫₁^∞ g±(u)(u^{s−1} ± u^{1−s}) du, i.e. in incomplete Gammas
    E±(s) = Σ_n (S^± − 3a)(n)[(λn)^{−s}Γ(s,λn) ± (λn)^{s−2}Γ(2−s,λn)] ∓ 3√Nr Σ_m a(m)[(μm)^{1−s}Γ(s−1,μm) ± (μm)^{s−1}Γ(1−s,μm)].
* How E(2 − s) is obtained, and checked:
  (i) main route: E± directly from g± (the D row enters through S± = (S ± D)/2, i.e. through the fricke relation);
  (ii) the Lean three-piece form (fl_common.lean_E_mp, mpmath incomplete Gammas) evaluated at s and at 2 − s, then
       (E(s) ± E(2 − s))/2 — must agree with (i) at sample points in the strip;
  (iii) the incomplete-Gamma closed form of E± above (mpmath) — a third evaluation at sample points;
  (iv) on the line: E₊(1+it) = Re E(1+it), E₋(1+it) = i·Im E(1+it), with E from the receipt's float EdgeMellin (independent
       float code path) — the decomposition test the brief asks for.
* Numerics of route (i): contour rotated, u = e^{v+iα} (α per t-band, near the saddle angle arcsin(t/2X), capped at
  π/2 − 8/t_top as in fz_common), Gauss–Legendre panels in v; the node values g±(u_k) are computed in ball arithmetic
  (Sage CBF, 256 bits) from the integer coefficients, because g₋ is up to e^{−4X} smaller than the individual theta terms
  (≈ 1e−14 at 20021: beyond float64), then rounded to complex128; E±(s) = e^{iαs}Σ w_k g±(u_k)e^{s v_k} in float64.
  Verification: mpmath (ii)/(iii) at ≥ 6 points per level incl. off-line points; pass line 1e−8 relative.

## Pre-registered readings
* (P1) All zeros of E₊ and of E₋ in 0 < Re s < 2, 0 < Im s ≤ 40 lie on Re s = 1 to 1e−6, at 5003 and 20021.
  Method: winding number on a grid (σ ∈ [0.01, 1.99] step 0.02, t step 0.02 from 0.02), every cell with non-zero winding
  Newton-refined; the total compared with the on-line count (sign changes of E₊(1+it) and of E₋(1+it)/i). PASS if every zero
  has |Re s − 1| ≤ 1e−6. FAIL if any zero has |Re s − 1| > 1e−3, confirmed by the argument principle on a small rectangle
  around it. In between: unresolved, reported as such.
* (P2) Off the line, E₋(σ + it) matches 2Δ·sinh((σ−1) log 2)·K_{σ−1+it}(4X), Δ = c₁₄ − c₄₁ read as in the receipt from
  g₋(2) (Δ = 4g₋(2)e^{4X}/(1 − e^{−4.5X}); −55.9 at 5003), at σ ∈ {0.5, 0.75, 1.25, 1.5}, 0.1 ≤ t < 4X (the E₋ turning
  point), to relative 1e−2 (max over the grid; the 90th percentile reported as well). Also cross-check Δ read from E₋ at one
  point of the line (t = 2).
* (P3) E₊(σ + it) matches 2C·K_{σ−1+it}(2X), C = g(1)e^{2X}, at the same σ, 0.1 ≤ t < 2X, to relative 1e−3.
* (P4) Pólya check: K_ν(x), x = 2X and 4X at 5003 and 20021, has no zeros with Re ν ≠ 0 in |ν| ≤ 40: argument principle
  (mpmath) on the rectangle 0.05 ≤ Re ν ≤ 40, |Im ν| ≤ 40 (contains the right half-disc; K_{−ν} = K_ν covers the left).
  PASS if the winding is 0. Also report the count of zeros on Re ν = 0, |Im ν| ≤ 40.
* (P5) At each off-line zero of Λ_S at 5003 (the 39 of sector_split's zeros_5003.json, incl. the four named), report
  |Φ|, |E₊|, |E₋| and their phases, with Φ computed INDEPENDENTLY of E (Λ_η from a(n) by the mpmath incomplete-Gamma
  split, weight 1, conductor 108, ε = +1; cross-checked with PARI at one point), and check Φ + E₊ + E₋ ≈ Λ_S ≈ 0 there.
  PASS (for the prediction's wording) if none of Φ, E₊, E₋ vanishes at those points (each |·| > 1e−3 of the largest);
  report which two cancel.
* Line test: E₊(1+it) = Re E(1+it) and E₋(1+it) = i·Im E(1+it) to 1e−8 relative (to |E|).
* Control: the three random photon-free vectors of sector_split at 5003 (ss_control.sage, seed 20261026 + p, raw and bal),
  E := Λ_S (no window, no target), E± = their W-parts; same grid, same reading as P1.
* Verdict word: positive if P1 passes at both levels; negative if P1 fails at either; P2–P5 reported each with its own word.

## Budget and hygiene
About 1.5 h of compute on a shared machine (load 7–8 at start, 15 cores): ≤ 4 processes. Grids scaled down before
overrunning (first cut: t step 0.04 if a band costs more than 5 min). Everything is written in this folder only; nothing
under rh-lean/ or new-physics/ is modified; nothing from new-physics is copied (rows are read in place).
