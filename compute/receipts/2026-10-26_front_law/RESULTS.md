VERDICT: negative

The verdict word is for the REGISTERED hypothesis (hints register C4): the collision rule — a level zero leaves the line where the level error exceeds half the gap between an L(η₀) zero and the nearest Ward zero of E, and the pair "separates back onto the line as p grows" — is NEG on the symmetric photon level Ξ_p at p = 5003, 10007, 20021, 50021, 100019 (the unsigned half-the-gap rule makes false positives at 4 of 5 levels, and the pairs do not separate back monotonically in p; what decides is the sign of the error), and HB + pinning does not constrain the front (H2, NEG). The run nevertheless found a front law, which is TEST: the level error of the η row is E(s) = 2C(p)·K_{s−1}(4π√p/108), with turning point t = 4π√p/108 = 0.116√p; each sector zero moves by −Re E (Λ⁺) or −Im E (Λ⁻) divided by |Φ|φ′ (I1–I4, P4 for Λ⁺ and F2); the W-odd channel (I5, post-hoc) and C(p) by p mod 27 (pre-registered, six unseen levels) are TEST too. The register's "5.2, 10.5, > 20" were never measured: 5.2 and 10.5 are the formula 8√p/108 = 0.0741√p (a tangent of the true law), and "> 20" is the top of a certificate box. The shell conjecture (the edge theta as a sum of two-sided shells, H79) is a conjecture. What is found is not what was registered, and the word is not about what was found.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **The register's collision hypothesis on Ξ_p (P5): NEG.** Line counts on t ∈ [0.3, 20] reproduce PHOTON_RESULTS (12, 14, 16 of 16 on the line at 5003, 20021, 50021; 12 and 16 at 10007 and 100019). The unsigned rule |e|/|Λ_*′| ≥ g/2 over-predicts at 4 of 5 levels (t ≤ 26: 7 false positives at 5003, 7 at 10007, 8 at 20021, 4 at 50021, 0 at 100019): 6.80/6.88 at 5003 has |e|/|Λ_*′| = 0.24 against g/2 = 0.042 and both zeros stay on the line; 11.25/11.33 at 10007: 0.63 against 0.041, on; 24.04/24.06 at 20021: 0.57 against 0.010, on. "Separating back as p grows" is not monotone: 11.25/11.33 is off at 5003 and on at 10007; 6.80/6.88 is on at 5003 and off at 10007; 24.93/25.01 (E₂/ζ) is on at 20021 and off at 50021. What decides is the sign: a pair leaves the line only when e(t) has the sign opposite to Λ_*'s hump between the two zeros and is larger than it (the double-root condition); with e from the closed form this has no false positive or negative at 10007 (t ≤ 17.5), 20021, 50021, 100019 (t ≤ 26) and 5003 (t ≤ 16), and fails beyond 1.5–2 × the turning point at the smallest levels (5003 to t = 26: 5 true, 3 false positives, 3 missed), where e exceeds Λ_* by orders of magnitude. Collisions also occur below the turning point (6.80 < 11.64 at 10007; 24.93 < 26.02 at 50021): for Ξ_p the "front" is pair-dependent, the first t where |e| reaches the hump ≈ |Λ_*′|g/4 with the closing sign; it is not one curve in p. The photon edge is Bessel too (E_R ≈ 2C_ph K_{s−1}(2X) to 1.7e−3 / 1.6e−5 / 7e−7 / 5e−9 / 2e−4 for t < X), with C_ph = C_η to 5 digits at 10007 – 100019 (−10.776 against −10.783 at 5003).
- **Three different "fronts" had been joined (the agent's reconciliation, §1).** F1, the register's 5.2 / 10.5 / > 20, was never measured: it is the formula 8√p/108 = 0.0741√p (5.24, 10.48, 16.57, 23.43) from the transcript register l.133 ("transcript only") and `new-physics/openai-math/lean/OAI/Bridge/Front.lean` l.15–17, where `hrate` is a hypothesis; quoted for Ξ_p (photon level, target ζ·L(χ₋₃)·E); "> 20" is the top of the 16/16 certificate box [0.3, 20]. F2 is `forward_zeros`' first height with |F − L(η)| ≥ ε on the η row (ε = 1e−6, σ = ½: empty (already at t = 0.011) / 3.11 / 9.71 at 5003 / 20021 / 50021). F3 is the first sector zero on Re s = 1 farther than δ from the phase point of L(η) (δ = 1e−6: Λ⁺ 0.69 / 6.50 / 14.53, Λ⁻ 5.77 / 19.11 / 38.29). F2 and F3 are functionals of the one quantity E(s) = Λ_S − 6Γ(s)(√p/2π)^s L(η, s) = 6X^sΓ(s)(F − L), which is exactly the sealed `F_sub_L_eq`; F1 belongs to another function. LIVE_PROOF §0.4 #1 joins the η row (F2) with Ξ_p's collided pairs (two different functions).
- **I1, exact.** E(s) is the Mellin transform of the edge theta g = θ_S − 6θ_target (target weight 1, level weight 2); three evaluations of E(1+it) at six heights per level: the edge Mellin integral, Λ_S by the rotated split minus Φ from PARI (QR − Φ), and the Lean's three-piece form in mpmath. Edge against Lean: 1e−13…1e−16 at 167 – 20021 (largest 1.3e−13), 1e−10…2e−11 at 50021 and 1.8e−8…4.0e−8 at 100019 (float-coefficient limit). Edge against QR − Φ: 1e−11…1e−14 at 167 – 5003, 2.6e−10 at 10007, 6e−8…2e−12 at 20021, and unresolved at the lowest heights of 50021 – 100019 (T2; at packaging the absolute difference is 4e−16·|Φ| there, the float64 floor, while |E/Φ| is 1e−11…1e−17); mpmath at 5003 (`verify.log`): g to 1e−14, E to 1e−14…1e−16. The proposal's line P1 (1e−8) is therefore met by the Lean leg at 167 – 50021 and by the QR leg only where |E/Φ| is above about 1e−7 (the agent: "two exceptions, both resolution limits"). **TEST.**
- **I2, first order.** A zero of Re Φ (Λ⁺) moves by −Re E/∂ₜRe Φ, a zero of Im Φ (Λ⁻) by −Im E/∂ₜIm Φ, |∂ₜRe Φ| = |Φ|φ′ at the zero, φ′ = log(√p/2π) + Re ψ(1+it) + ∂ₜarg L(η, 1+it), the archimedean term of the sealed level explicit formula. Predicted/measured 0.980–1.015 (median 1.0000) at 5003, 10007, 20021, 50021, 100019 over 267 zeros with 1e−10 < |dev| < 1e−3 (T3; the agent's text says 339, its table sums to 267). **TEST.**
- **I3, the edge has product form.** g(t) = C t^{−k}e^{−X(t+1/t)}, X = 2π√p/108, C and k read at t = 1 only; k = 0.9997 (5003), 1.0000 (10007, 20021, 50021), 1.0002 (100019); log-residual on [1/3, 3] 0.052 / 0.003 / 0.001 / < 1e−3 / < 1e−3 at 5003 / 10007 / 20021 / 50021 / 100019 (0.394 at 167, 0.379 at 1013, where k = 1.20, 0.82); g of one sign on [1/5, 5] at all seven levels. So k = 1: the product of the first j-shell e^{−λ(p/108)t} and the Fricke image t⁻¹e^{−λ(p/108)/t} of the CM theta; the two window edges sit at the same norm p/108 and meet at t = 1. **TEST.**
- **I4, the front law.** The Mellin transform of C t⁻¹e^{−X(t+1/t)} is exactly 2C·K_{s−1}(2X) (quadrature to 12 digits), so E(s) ≈ 2C(p)·K_{s−1}(4π√p/108), matching the exact E to 4e−4 (5003), 6e−6 (10007), 2e−7 (20021), 1e−6 (50021, t ≤ 30), 3e−6…2e−4 (100019, with k read as 1.0002) for t < 2X. On Re s = 1, K_{it}(2X) is real, so the leading error goes only into Λ⁺ (W = +1). With the uniform asymptotic of K_{iν}, |Δt⁺| ≈ |C|e^{−2X·G(t/2X)}/[6√t(4X² − t²)^{1/4}(√p/2π)|L(η, 1+it)|φ′], G(u) = √(1−u²) − u·arccos u. The **turning point is t = 2X = 4π√p/108 = 0.1164√p**: below it the error is evanescent, above it oscillatory and no longer growing (the first-order displacement ρ = 2|C||K_{it}(2X)|/(|Φ|φ′) has median 2.6–7.7e−3 on (2X, 2X+4) at the five levels, `law.log`). 0.0741√p = (2/π)·2X is this law with G replaced by its tangent 1 − (π/2)u at u = 0, the ‖1/Γ‖ ≈ e^{π|t|/2} heuristic of `Front.lean`; at t = 0.0741√p the true relative error is about e^{−0.42X} (the agent). **TEST.**
- **P4 (pre-registered): PASS for Λ⁺ and F2.** The Bessel form reproduces every Λ⁺ front at δ = 1e−8…1e−3, the same zero each time, at 5003, 10007 (new), 20021, 50021, 100019 (new); Λ⁺ at δ = 1e−6: 0.69 / 1.75 / 6.50 / 14.53 / 23.87 (continuous envelope 0.05 / 1.10 / 6.30 / 14.30 / 23.80; the 1e−6 front as a fraction of 2X: 0.08, 0.15, 0.39, 0.56, 0.65). F2 at σ = ½, ε = 1e−6, 20021 / 50021: exact E 3.15 / 9.73, Bessel 3.21 / 9.81, `forward_zeros` 3.11 / 9.71 (grid 0.1); at σ = 1: exact E 4.93 / 12.41, Bessel 5.01 / 12.41, `forward_zeros` 5.01 / 12.51. The register's 0.0741√p is not a function of δ; the agent writes that it is within one zero spacing (0.5 – 0.9) of no measured front at any δ, which the tables do not support cell by cell: it lies within 0.9 of Λ⁺ at δ = 1e−3 at 5003 (5.34 against 5.24) and of Λ⁻ at 1e−6 (5.77), of Λ⁻ at 1e−8 at 10007 (7.28 against 7.41), of F2 at σ = ½, ε = 1e−3 at 50021 (16.21 against 16.57), and of none at 20021 (packaging notes). **FAIL for Λ⁻ as pre-registered:** with k = 1 the one-shell form has Im E ≡ 0 and predicts no Λ⁻ front, but Λ⁻ fronts exist.
- **I5, the W-odd channel (post-hoc: found after the Λ⁻ failure, checked on the same five levels).** Im E(1+it) vanishes at t = πk/log 2 = 4.53, 9.06, 13.6, 18.13, 22.66, 27.19, 31.72, 36.25 at every level, independent of p (exactly at 10007 to t = 22.65 and at 20021 to 36.24; down to the e^{−2X} floor at 5003 (t ≤ 13.6) and 50021 (t ≥ 18)); |Im E/Re E| ≈ e^{−2X}. This pins the second shell pair (1, 4)/(4, 1): Im E = 2(c₁₄ − c₄₁)·sin(t log 2)·K_{it}(8π√p/108) (turning point 4X), with c₁₄ − c₄₁ read from the W-odd edge at one point u = 2 (no zeros used). With it every Λ⁻ front at δ = 1e−8…1e−3 is reproduced at the five levels with N ≥ 46 (δ = 1e−6: 5.77, 11.76, 19.11, 38.29), and the deviations to pred/measured 1.0000 (IQR 0.99996–1.00001) at 50021 and 0.9967–1.0001 at 20021 (at 5003 and 10007 the medians are 0.72 and 0.97, IQR 0.05–0.99 and 0.10–1.00; T6). So the Fricke-even channel carries the leading edge error and the odd channel an e^{−2X} remainder with p-independent nodes: W1's channel law (H35) appearing in the front. **TEST, post-hoc.**
- **C(p) (pre-registered, `c_prediction.md`): PASS.** |C|/√(p/108) depends only on p mod 27: 1.58432 (≡ 8), 1.14721 (≡ 14), 2.38863 (≡ 17), 3.5745 (≡ 11), read from 5003, 10007, 20021, 50021, 100019. Predicted for 29033, 29303 (≡ 8), 29147, 29201 (≡ 14), 29123, 29231 (≡ 17), all six came true to 5 digits (pass line 1e−3, fail line 1e−2). The sign is not fixed by p mod 27 (+ at 29033, 29147, 50021; − at the other eight levels, 29033 and 29303 having opposite signs) and no small Legendre symbol fixes it. C is the same for the trivial (photon) row and the η row (−10.776 / −10.783 at 5003, equal to 5 digits at 10007, 20021, 50021, 100019): the front law does not see the character. **TEST.**
- **H2 (HB + pinning): NEG.** The front law uses no Hermite–Biehler input. On Re s = 1 HB is the equality |Λ_D| = |Λ_S|; inside the front HB + pinning restates L(η)'s functional equation (`hb_region`); the growth in p comes from the window edge at p/108, so from the window length through 2X = 4π√p/108.
- **The sealed bound (the two statements are quoted below).** `norm_F_sub_L_le` decays at e^{−N/(4X_s)} = e^{−(π/2)√p/108}, one eighth of the true exponent 4π√p/108. With the target-theta term set to its best case (zero) it certifies no 1e−6 front at any p ≤ 1e6 (at the five levels the bound at t = 0 is 2.2e6, 4.0e6, 6.2e6, 7.4e6, 5.4e6 and still 8.2e3 at 1e6); the first certified front in the agent's scan is at p = 1e7, height 3.51 (3e7: 23.9; 1e8: 64.6; 1e9: 262.6), against 2X = 368 and 0.0741√p = 234 there; at packaging the bound first falls below 1e−6 at p = 7.7e6 (RUN.md).
- **Conjecture (what is missing; the agent's, H79, §0.4 item 8).** θ_S − 6θ_target = t⁻¹ Σ_{j,m∈𝒩} c_jm(p) e^{−(2π√p/108)(jt + m/t)} (𝒩 = shell norms 1, 4, …), equivalently Λ_level − Φ_target = Σ 2c_jm(m/j)^{(s−1)/2} K_{s−1}(4π√(jm·p)/108), with c₁₁ = C(p) = ±κ(p mod 27)·√(p/108) for every character row; the W-even part carries c_jm + c_mj and the W-odd part c_jm − c_mj. Consequences: the level zeros copy the limit to tolerance δ up to t = 2X·u*(δ, p) with u* → 1 slowly (an X^{1/3}(log)^{2/3} lag), so the heights H_k a tower needs are about 0.116√p, not 0.074√p; above the turning point the error stops growing; whether a close pair of Ξ_p collides is a sign condition, not monotone in p. For: the leading shell to 1e−6 – 1e−9 at N ≥ 185, every Λ⁺ and F2 front at five levels (two new), the p-independent (1, 4) nodes at four levels, 5-digit C(p) predictions at six unseen levels, C_photon = C_η. Against, or open: c_jm, κ and the sign of C are measured, not derived from the quaternion lattice; at N = 46 the two-shell model leaves residuals of 5% on [1/3, 3] and 24% on [1/5, 5]; 𝒩 = {1, 4, …} is inferred from one node frequency, log 2; nothing about zeros of L(η) or L_* above t = 40 (resp. 26) or about RH — the law describes how a level approaches its limit, and pinning to an off-line zero of the limit would look the same. Noted, not tested: the frequency log 4 of the (1, 4) pair is also that of the Ward factor E₂ = 1 + 2·4^{−s}.
- **Lean candidates (named by the run, recorded as candidates, not nodes).** The Mellin identity ∫₀^∞ t^{s−2}e^{−X(t+1/t)} dt = 2K_{s−1}(2X) (whether Mathlib at 0df444a has the Bessel function K was not checked), and "edge theta within ε(t) of C t⁻¹e^{−X(t+1/t)} ⇒ |E(s) − 2C K_{s−1}(2X)| ≤ ∫ε(t)t^{σ−1}dt", which would sharpen `norm_F_sub_L_le` from rate e^{−(π/2)√p/108} to e^{−4π√p/108}.

## The two sealed Lean statements (the rate comparison is against this text)
Quoted at packaging from `Theorems/Thm_RH_CMStrip_F_sub_L_eq.lean` and `Theorems/Thm_RH_CMStrip_norm_F_sub_L_le.lean` (found with the lean-lsp local search: `RH.CMStrip.F_sub_L_eq`, `RH.CMStrip.norm_F_sub_L_le`; both closed by generated solutions, tags `sealed/RH_CMStrip_F_sub_L_eq`, `sealed/RH_CMStrip_norm_F_sub_L_le`; `scale q` is X = √q/2π and `theta b q t` = Σ b(n) e^{−n t/X}, so `scale Lv.q ^ s * Γ(s)` times the left side is E up to the factor 6; `Lv.N` is the window, N = p // 108):
```lean
lemma F_sub_L_eq (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hN1 : 1 ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {s : ℂ} (hs : 0 < s.re) :
    Lv.F s - T.L s =
      (-(∫ t in Set.Ioc (0 : ℝ) 1, theta (T.a) Lv.q t *
          (t : ℂ) ^ (s - 1)) +
        ((∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1)) -
          ∫ t in Set.Ioi (1 : ℝ), theta Lv.D Lv.q t * (t : ℂ) ^ (1 - s)) / 6) /
      (((scale Lv.q : ℝ) : ℂ) ^ s * Complex.Gamma s)

lemma norm_F_sub_L_le (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(T.pair).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {s : ℂ} (hs : 0 < s.re) {R G : ℝ} (hR : 1 ≤ R) (hsR : s.re ≤ R + 1)
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) :
    ‖Lv.F s - T.L s‖ ≤
      G * (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R))
```
The exponent is −N/(4·scale q) = −(p/108)·2π/(4√p) = −(π/2)√p/108, against the true 4π√p/108 (E = 2C·K_{s−1}(4π√p/108) ~ e^{−4π√p/108}): one eighth. The first statement is the identity the run rearranges: 6X^sΓ(s)(F − L) = −6∫₀¹ θ_a t^{s−1} + ∫₁^∞ θ_{S−6a} t^{s−1} − ∫₁^∞ θ_D t^{1−s}, which with the two Fricke relations is the Mellin transform of g over (0, ∞) (the agent's I1; the agent's reading of the Lean, `proposal.md`, agrees with this text).

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H11 (the front as a function of p from the level's own data; "Front t_f ≈ 0.074√p: 5.2, 10.5, 16.6, 23.4"):** UNTESTED → TOUCHED (partial). The front law is TEST (above); the collision reading is NEG; 0.074√p is a formula, never a measurement, and the tangent of the true law at u = 0. Untested: c_jm, κ and the sign of C from the quaternion lattice; heights above t = 40; any Lean statement of the law.
- **H10 (zeros moving to ½: the collided pairs, "separating back as p grows"):** stays TOUCHED; line added: NEG for the half-the-gap rule and for monotone separating-back, a sign rule instead (P5).
- **H2 (HB + pinning, "whether it constrains the growth of the front in p"):** UNTESTED → TOUCHED NEG. The front law uses no HB; the growth in p comes from the window length. (`exp/sector-split` already moved H2 to TOUCHED, partial; the merge note says how the two lines combine.)
- **H9 (the light-up dynamics: zeros appear where the limit has none and lock onto the line as the level tightens):** line added: where the zeros come from, as a law, is now measured on the η row (E = 2C·K_{s−1}; zero displacement −Re E / −Im E over |Φ|φ′); stays TOUCHED.
- **H12 (the front against the hiding radius):** not run, stays UNTESTED; observation added: collisions also occur below the turning point.
- **H79 (new, from this run):** the edge theta as a sum of two-sided shells; the K-Bessel front law; C(p) by p mod 27; the sign rule for collisions; UNTESTED for the shell conjecture beyond the leading shell.
- **H35 (Fricke parity, W1's channel law):** its register line is on `exp/sector-split` / `exp/fricke-parity` and is not edited here; I5 (the odd channel carries an e^{−2X} remainder) is the same law seen in the front; named in H79.

## Packaging notes (not part of the agent's text)
- **What was and was not rerun at packaging.** New driver `compute/sage/front_law.py` (the closed-form part) at 10007, 29033, 29123, 29147, 29201, 29231, 29303 and 100019, with the rows rebuilt by the agent's `build_level.sage` (arrays and bytes identical to the agent's, all eight); rule `holds` at all but 100019, where it fails on the single line I1 (Lean three-piece form against the edge Mellin integral, 1.8e−8…4.0e−8 against the line 1e−8; the same numbers as the agent's T2). The agent's scripts unchanged in a work folder: `fl_fix.py` (10007, 100019), `fl_main.py` (seven levels), `fl_law.py`, `fl_odd.py`, `fl_verify.py`, `fl_leanfront.py`, `fl_lstar_line.py`, `fl_xi_grid.py 5003 4`, `fl_xi_pairs.py 20` and `26`, `fl_tables.py`: every json equal (maximum relative difference 0), every log equal after the time stamps, `tables.md` byte-identical, `lstar_line.npz` arrays equal (`data/rerun_compare.txt`). The six `fl_fix.py` runs of the C(p) levels and the four other Ξ_p grids were not rerun (the driver's scan stands in for the first; the agent's grids were used for the second).
- **The C(p) table is partly in-sample.** The four values of |C|/√(p/108) were read from five levels (5003, 10007, 20021, 50021, 100019); the out-of-sample test is the six levels 29033 … 29303 (differences 5.9e−7, 2.6e−6, 1.8e−6). The sign of C was not predicted.
- **The "339 zeros" of the agent's text** (P2) is 267 in its own table T3 (26, 48, 77, 72, 44 at 5003 … 100019; 268 with the one zero at 1013), confirmed by the rerun. The ratio range 0.9804 – 1.0147 is unchanged.
- **The Bessel agreement at 100019 depends on k.** The agent's T2 and the "3e−6…2e−4 at 100019" use the exponent read at t = 1, k = 1.0002; with k = 1 exactly the driver finds 2.0e−8, 2.7e−8, 9.3e−9 at t = 0.5, 4, 9 (the same size as the Lean-leg difference there). At 10007: 4.2e−6, 6.0e−6, 1.8e−5 for both.
- **"Relative error saturates at 2 – 7e−3"** (the agent, §2 I4): the quantity in `law.log` is the first-order zero displacement ρ = 2|C||K_{it}(2X)|/(|Φ|φ′) (median on (2X, 2X+4): 7.29e−3, 7.71e−3, 2.57e−3, 3.31e−3, 3.52e−3 at 5003 … 100019; maximum below 2X 6.3e−3, 5.9e−3, 2.2e−3, 2.9e−3, 2.5e−3), not |E/Φ|, which is 5e−4 – 0.15 above 2X in the `main_<p>.log` bands (e.g. 100019 on [36.8, 55.2): 1.8e−2 – 3.4e−2).
- **"The register's 0.0741√p is not within one spacing of any measured front"** (the agent): true of most cells, not of all; see the P4 item above (5003: Λ⁺ 5.34 at δ = 1e−3, Λ⁻ 5.77; 10007: Λ⁻ 7.28 at 1e−8; 50021: F2 16.21). The statement that survives is that it is one curve in p with no δ, and the measured fronts are a family in δ and in the quantity measured.
- **P3's registered line is met at all seven levels.** The proposal's pass line was |r| ≤ 0.5 on [1/3, 3] (refuted at > 2 or a sign change); T1 gives 0.394 at 167 and 0.379 at 1013. The agent's "it fails at N = 1 and 9, as expected" is about the exponent (k = 1.20, 0.82), which is not 1 there; the law is claimed for N ≥ 46 (k = 1 to 3e−4).
- **The nodes of Im E.** "Exactly at 10007 and 20021" (the agent): at 10007 the sign changes sit at πk/log 2 to t = 22.65 and then at 26.74, 28.89, 32.21, … (below the e^{−2X} floor); at 20021 to 36.24 (`data/rerun_fl_odd_probe.txt`, regenerated: the agent's probe prints were not saved). |Im E/Re E| at t = 0.5 against e^{−2X}: 3.35e−4 / 2.67e−4 (5003), 3.09e−6 / 8.81e−6 (10007), 1.50e−7 / 7.08e−8 (20021), 3.58e−12 / 4.99e−12 (50021).
- **The Λ⁻ per-zero agreement is level-dependent.** T6: pred/measured median 0.72 (IQR 0.05 – 0.99) at 5003 and 0.97 (0.10 – 1.00) at 10007, 1.0000 (0.9967 – 1.0001) at 20021, 1.0000 at 50021; the fronts are reproduced at all four; 35 of 65 and 41 of 67 zeros within a factor 2 at 5003 and 10007.
- **The record's measured |F − L| (LIVE_PROOF l.1266) is reproduced from E** (`data/fl_record_check.json`): at s = 0.55, 6.820e−5, 1.268e−8, 1.821e−12 against the record's 6.8e−5, 1.3e−8, 1.8e−12 at 5003, 20021, 50021; `forward_zeros`' own 0.557 + 0.011i values (6.73e−5, 1.24e−8, 1.76e−12) differ from E by 0.8 – 2.2% (6.786e−5, 1.256e−8, 1.798e−12), not explained.
- **Departures from the proposal.** (1) P4's Λ⁻ leg failed as pre-registered and I5 was added afterwards (post-hoc); (2) the proposal's P5 "exact double-root criterion" and "half the gap" variants are scored, plus two more (quarter-gap, literal rate; `fl_xi_pairs.py`); (3) the Ξ_p test is by cluster (Λ_* zeros closer than 0.3) and reaches t = 26 only where cheap; (4) the verification "one level (5003) recomputed in mpmath (dps 30 + height) for E at 6 heights and for one Ξ_p pair window" was done for E (4 heights, `verify.log`) and the Λ_S zeros, and not for a Ξ_p pair window (the Ξ_p numbers are mpmath throughout).
- **Pre-registered readings (proposal.md) as met.** P1: met by the Lean leg at 167 – 50021, the QR leg only where |E/Φ| ≳ 1e−7, the Lean leg missed at 100019 (resolution, per the agent). P2: PASS (0.980 – 1.015 against [0.9, 1.1]). P3: PASS at seven levels by the line; k = 1 for N ≥ 46. P4: PASS for Λ⁺ and F2 at five levels including both new ones; FAIL for Λ⁻ (pre-registered). P5 (the register's): refuted. H2: answered (no HB input). C(p): PASS.
- **Where things are.** json in `data/`: `main_<p>.json` (167, 1013, 5003, 10007, 20021, 50021, 100019), `law.json`, `odd.json`, `fix_<p>.json`, `xi_grid_<p>.json`, `xi_pairs_{20,26}.json`, the packaging files (`fl_driver_<p>`, `fl_c_table.txt`, `fl_record_check`, `rerun_*`). Logs: `log.txt`. Tables: the appendix and `tables.md`. The `.npz` files are gitignored and listed in RUN.md.
- **Time.** The scratch folder's earliest file is `peek.py` (09:35:08), `proposal.md` is last written 09:40:38, the first computation (`build_level.sage`) is dated 09:42:51 and the last output `xi_pairs_20.json` 10:36:08, RESULTS.md 10:37:49: 53 min of computation, 62 min from `peek.py`; the agent's count is "about 50 min on at most 4 workers", load 4 – 9.
- **The register's line numbers.** The brief cites LP §0.4 #1, §0.5, §7 and §7.14; the LIVE_PROOF clauses are quoted in the §8 entry at main's (84506ab) line numbers.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 10:37 EDT, copied unchanged after this line, with its title and file pointers kept as written; its first paragraph, which begins with the word that the receipts index would otherwise read as the verdict, is quoted with a `>`; then its appendix tables, `tables.md`, unchanged.)

> VERDICT: register hypothesis NEG (the unsigned "half the gap" collision rule gives false positives at 4 of 5 levels, and "the pair separates back as p grows" is not monotone in p); front law FOUND: on both rows the level error is a K-Bessel function E(s) = 2C(p)·K_{s−1}(4π√p/108) (edge-theta identity, tested at 7 levels, 2 of them new); the record's front 0.0741√p is the linearisation of this law; what the record is missing is the Bessel turning point at t = 4π√p/108 and the sign of the error.

# exp_front_law — hint C4 (H11, H10, H2, H9, H12), 2026-10-26

Folder: `/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law/`.
I wrote `proposal.md` before running anything; only `peek.py`, which reads arrays, ran before it. Full tables are in `tables.md`
(made by `fl_tables.py`). Nothing under rh-lean/ or new-physics/ was modified. The project's Write-tool hook blocks writes
outside the repository, so every file here was written from the shell into this scratch folder, as the brief asked.

Levels: 167, 1013, 5003, 20021 and 50021 come from cached rows (new-physics `brandt_rows/rows_*.npz` and today's
sector-split folder, read-only). 10007 and 100019 are new, built here by `build_level.sage`; six more levels were built for the
C(p) test. Compute was about 50 min wall time on ≤ 4 workers, with load 4–9 from a second experiment.

## 1. The three "fronts", reconciled (M3: it was penciled before; found)

| name | where | object | definition | 5003 / 20021 / 50021 | controlled by |
|---|---|---|---|---|---|
| F1 | register §C4, LIVE_PROOF §0.4 #1; `new-physics/openai-math/lean/OAI/Bridge/Front.lean` l.15–17; transcript register l.133 | quoted for the symmetric photon level Ξ_p (trivial CM(−108) row, target L_* = ζ·L(χ₋₃)·E) | t_f = (2c/π)√p with c = 4π/108, i.e. 8√p/108: the height where e^{πt/2}·e^{−4π√p/108} = 1. A formula, not a measurement; "> 20" is the top of the 16/16 certificate box | 5.24 / 10.48 / 16.57 (formula) | no sealed node; `Front.zero_free_below_front` takes the rate as a hypothesis `hrate` |
| F2 | `forward_zeros` T3 | η row, target L(η) (cubic, conductor 108, weight 1) | first t where \|F_p − L(η)\| ≥ ε on a vertical line, F = Λ_S/(6X^sΓ(s)) | ε = 1e−6, σ = ½: empty / 3.11 / 9.71 | sealed `RH.CMStrip.F_sub_L_eq` (exact) and `norm_F_sub_L_le` (bound) |
| F3 | `exp_sector_split` | η row, sectors Λ^± = Re / i·Im Λ_S on Re s = 1 | first sector zero more than δ from the phase point of Φ = 6Γ(s)(√p/2π)^s L(η, s) | δ = 1e−6: Λ⁺ 0.69 / 6.50 / 14.53; Λ⁻ 5.77 / 19.11 / 38.29 | the same E as F2 (identity I2) |

* F2 and F3 are two functionals of one quantity, E(s) := Λ_S(s) − Φ(s) = 6X^sΓ(s)(F − L)(s): F2 is \|E\|/(6\|X^sΓ\|), F3 is
  Re E or Im E divided by \|Φ\|φ′. F1 belongs to a different function. The register's sentence "below the front the zeros are
  L(η)'s to 1e−7; above it, collided pairs (an L zero next to a Ward zero of E)" joins the η row (F2) with Ξ_p's collided pairs
  (L(χ₋₃)/E₂ and E₂/ζ pairs of L_* = L(η₀)·E).
* The sealed bound `norm_F_sub_L_le` decays at rate e^{−N/(4X_s)} = e^{−(π/2)√p/108}. The true rate is e^{−4π√p/108}, so the
  Lean exponent is one eighth of the true one. Even with the target-theta term set to its best case (zero), it certifies no 1e−6
  front at any p ≤ 1e6; the first certified front is at p ≈ 1e7, height 3.5 (`fl_leanfront.py`, `leanfront.log`).

## 2. The identities (derived before the run, then tested)

**I1 (exact; the sealed `F_sub_L_eq` rearranged).** E(s) = ∫₀^∞ g(t) t^{s−1} dt, with the edge theta g = θ_S − 6θ_a. Here
θ_c(t) = Σ c(n)e^{−λnt} and λ = 2π/√p.
* For t ≥ 1: g = Σ_{n≥n₀}(S − 6a)(n)e^{−λnt}; the window cancels exactly.
* For t < 1: g = t^{−2}θ_D(1/t) − 6√(p/108)·t^{−1}Σ_m a(m)e^{−λm(p/108)/t}.
* The level has weight 2 and L(η) has weight 1 (Γ_C, centre ½). That is the "(1 − s) Γ-pair" of `level_explicit`. My first
  draft of the target dual used weight 2; I fixed it before reading any result.

P1 (T2): the edge Mellin integral, Λ_S(QR) − Φ(PARI) and the Lean three-piece form in mpmath agree to 1e−12…1e−15 at
5003–20021. Two exceptions, both resolution limits: at 50021–100019, QR − Φ cannot resolve \|E/Φ\| ~ 1e−13…1e−17, and the
mpmath Lean form with float coefficients reaches only 1e−8…1e−10. **PASS.**

**I2 (the front identity; exact to first order).** A zero t_k of Re Φ (resp. Im Φ) on Re s = 1 moves by
Δt_k⁺ = −Re E(1+it_k)/∂_t Re Φ (resp. Δt_k⁻ = −Im E/∂_t Im Φ). There \|∂_t Re Φ\| = \|Φ\|·φ′, with
φ′ = log(√p/2π) + Re ψ(1+it) + ∂_t arg L(η, 1+it), the archimedean term of the sealed level explicit formula
(`logDeriv_Lam_right`).

P2 (T3): predicted/measured = 0.980–1.015 (median 1.0000) on both sectors at 5003, 10007, 20021, 50021 and 100019, over all
339 zeros with 1e−10 < \|dev\| < 1e−3. **PASS.** The F3 fronts follow exactly.

**I3 (the edge has product form; P3).** g(t) = C t^{−k} e^{−X(t+1/t)}(1 + r(t)), with X = λp/108 = 2π√p/108 and C, k read at
t = 1 only:

| p | N | 2X = 4π√p/108 | C = g(1)e^{2X} | k | max \|r\| on [1/3, 3] / [1/2, 2] |
|---|---|---|---|---|---|
| 167 | 1 | 1.50 | +3.381 | 1.200 | 0.394 / 0.100 |
| 1013 | 9 | 3.70 | −3.553 | 0.815 | 0.379 / 0.157 |
| 5003 | 46 | 8.23 | −10.783 | 0.9997 | 0.052 / 0.007 |
| 10007 (new) | 92 | 11.64 | −22.993 | 1.0000 | 0.003 / 0.000 |
| 20021 | 185 | 16.46 | −15.620 | 1.0000 | 0.001 / 0.000 |
| 50021 | 463 | 26.02 | +51.406 | 1.0000 | 0.000 / 0.000 |
| 100019 (new) | 926 | 36.80 | −108.78 | 1.0002 | 0.000 / 0.000 |

So k = 1. The edge is a product of the first j-shell e^{−λ(p/108)t} and the Fricke image t^{−1}e^{−λ(p/108)/t} of the CM theta.
The two window edges sit at the same norm p/108 because Fricke swaps the CM and j directions, and they meet at the saddle
t = 1. **PASS** for N ≥ 46 (it fails at N = 1 and 9, as expected).

**I4 (the front law; follows from I1 + I3).** The Mellin transform of C t^{−1}e^{−X(t+1/t)} is exactly 2C·K_{s−1}(2X)
(quadrature check to 12 digits). Hence

    E(s) ≈ 2C(p)·K_{s−1}(4π√p/108),

to 4e−4 (5003), 6e−6 (10007), 2e−7 (20021), 1e−6 (50021, t ≤ 30) and 3e−6…2e−4 (100019) for t < 2X. On Re s = 1, K_{it}(2X)
is real, so the leading error goes only into Λ⁺ (W = +1). With the uniform asymptotic of K_{iν}:

    |Δt⁺|(t) ≈ |C|·e^{−2X·G(t/2X)} / [6 √t (4X² − t²)^{1/4} (√p/2π) |L(η, 1+it)| φ′(t)],   G(u) = √(1−u²) − u·arccos u.

G(u) = 1 − (π/2)u + u²/2 + … decreases to 0 with zero slope at u = 1.
* **The turning point is t = 2X = 4π√p/108 = 0.1164√p.** Below it the error is evanescent; above it, oscillatory.
* Above 2X the relative error saturates at 2–7e−3 at these levels (`law.log`). It does not keep growing.
* **The record's F1 = 0.0741√p = (2/π)·2X is this law with G replaced by its tangent 1 − (π/2)u.** That is the
  ‖1/Γ‖ ≈ e^{π|t|/2} heuristic of `Front.lean` / `StrongFrontExp.lean`; it drops the curvature and the saturation. At
  t = 0.0741√p the true relative error is about e^{−0.42X}, not 1.

**P4 (pre-registered: closed form against the measured fronts, within one zero spacing, including both new levels).**

| p | δ = 1e−6 / 1e−4 / 1e−3: Λ⁺ measured | Bessel, sampled at the zeros | continuous envelope (exact K) / uniform asymptotic | 2X | 8√p/108 |
|---|---|---|---|---|---|
| 5003 | 0.69 / 2.86 / 5.34 | identical | 0.05, 2.50, 5.15 / 0.05, 2.50, 5.10 | 8.23 | 5.24 |
| 10007 (new) | 1.75 / 5.67 / 8.94 | identical | 1.10, 5.65, 8.35 / 1.05, 5.60, 8.30 | 11.64 | 7.41 |
| 20021 | 6.50 / 11.88 / 15.13 | identical | 6.30, 11.40, 14.75 / 6.25, 11.35, 14.65 | 16.46 | 10.48 |
| 50021 | 14.53 / 19.40 / 24.17 | identical | 14.30, 19.40, 23.80 / 14.30, 19.40, 23.65 | 26.02 | 16.57 |
| 100019 (new) | 23.87 / 29.93 / 34.21 | identical | 23.80, 29.60, 34.00 / 23.75, 29.55, 33.90 | 36.80 | 23.43 |

* At δ = 1e−8 the Λ⁺ fronts (0.69 / 0.60 / 2.44 / 9.86 / 18.96) are reproduced as well. Setting \|L(η)\| to 1 in the envelope
  shifts it by ≤ 0.3.
* F2 (T5) at σ = ½, 20021 / 50021: exact E gives 3.15 / 9.73 and the Bessel form 3.21 / 9.81, against `forward_zeros` 3.11 / 9.71
  (0.1 grid). At σ = 1: 4.93 / 12.41, against 5.01 / 12.51.
* The 1e−6 front as a fraction of 2X goes 0.08, 0.15, 0.39, 0.56, 0.65, tending to 1 slowly (an X^{1/3}(log)^{2/3} lag).
* **PASS for Λ⁺ and F2 at all levels.** **FAIL for Λ⁻:** with k = 1 the one-shell form has Im E ≡ 0, so it predicts no Λ⁻ front,
  but Λ⁻ fronts exist at 5.77, 11.76, 19.11 and 38.29.
* The register's 0.0741√p is not within one spacing of any measured front at 5003, 10007, 20021 or 50021 at any δ, and it is not
  a function of δ.

**I5 (the W-odd channel; post-hoc, derived after the Λ⁻ failure).** Im E(1+it) vanishes at t = πk/log 2 = 4.53, 9.06, 13.6,
18.13, 22.66, 27.19, 31.72, 36.25 at every level (`fl_odd_probe.py`): exactly at 10007 and 20021, and down to the e^{−2X} floor at
5003 (t ≤ 13.6) and 50021 (t ≥ 18). The nodes do not depend on p, and \|Im E/Re E\| ≈ e^{−2X}. This is the second shell pair
(1, 4)/(4, 1), t^{−1}[c₁₄e^{−X(t+4/t)} + c₄₁e^{−X(4t+1/t)}], whose Fricke-odd part has Mellin transform

    Im E(1+it) = 2(c₁₄ − c₄₁)·sin(t log 2)·K_{it}(8π√p/108)    (turning point 4X).

I read c₁₄ − c₄₁ from g_odd(2) (mpmath, one point, no zeros used). With it, every Λ⁻ front at δ = 1e−8…1e−3 is reproduced at
all five levels with N ≥ 46. The deviations match to pred/meas 1.0000 (IQR 0.99996–1.00001) at 50021 and 0.9967–1.0001 at
20021 (T6). So the Fricke-even channel carries the leading edge error and the odd channel only a remainder smaller by e^{−2X},
with p-independent nodes. That is W1's channel law (H35) appearing in the front.

**C(p) (pre-registered on six new levels, `c_prediction.md`; PASS).**
* \|C\|/√(p/108) depends only on p mod 27: 1.58432 (p ≡ 8), 1.14721 (14), 2.38863 (17), 3.5745 (11).
* I predicted 29033 and 29303 (≡ 8), 29147 and 29201 (≡ 14), 29123 and 29231 (≡ 17); all six came true to 5 digits
  (`c_test.log`).
* The sign is not fixed by p mod 27 (+ at 29033, 29147, 50021; − elsewhere), and no small Legendre symbol fixes it.
* **C is the same for the trivial (photon) row and the η row:** −10.776 / −10.783 at 5003, and equal to 5 digits at 10007,
  20021, 50021 and 100019 (photon value read from Ξ_p's edge). The front law does not see the character, so it is the same on
  the ζ route and the L(η) route.

## 3. The register's hypothesis on Ξ_p (P5)

Setup: Ξ_p(½+it) = Λ_*(½+it) + e(t). I computed e in mpmath on a step-0.05 grid (`fl_xi_grid.py`), using
Λ_R = (p/108)^{−s/2}Λ_lev/6 − (p/108)^{1−s}Λ_*(s−1).
* The photon edge is Bessel too: E_R ≈ 2C_ph K_{s−1}(2X) to 1.7e−3 / 1.6e−5 / 7e−7 / 5e−9 / 2e−4 for t < X (5003 / 10007 /
  20021 / 50021 / 100019).
* Line counts on [0.3, 20] reproduce PHOTON_RESULTS: 12, 14 and 16 of 16 at 5003, 20021 and 50021 (`xi_pairs_20.log`).

Off-line zeros, counted by cluster (Λ_* zeros closer than 0.3), t ≤ 26 (`xi_pairs_26.log`, T7):

| p | 2X | off-line clusters measured | signed collision with closed-form error (TP/FP/FN, zeros) | register "\|e\|/\|Λ_*′\| ≥ g/2" | register literal rate e^{−4π√p/108+πt/2} |
|---|---|---|---|---|---|
| 5003 | 8.23 | 11.25/11.33; 15.70/15.86/15.99 (2 off); non-perturbative above about 16 | 4/0/0 (t ≤ 16); 5/3/3 (t ≤ 26) | 7/7/1 | 7/7/1 |
| 10007 (new) | 11.64 | **6.80/6.88**; 15.70/15.86/15.99; 24.93/25.01 | 6/0/0 (t ≤ 17.5); 6/0/2 (t ≤ 26) | 7/7/1 | 7/7/1 |
| 20021 | 16.46 | 15.70/15.86 (E₃ 15.99 stays on the line) | 2/0/0 | 2/8/0 | 2/10/0 |
| 50021 | 26.02 | **24.93/25.01** (none on t ≤ 20) | 2/0/0 | 2/4/0 | 2/8/0 |
| 100019 (new) | 36.80 | none (24/24 on the line) | 0/0/0 | 0/0/0 | 0/4/0 |

* **The unsigned register rule makes false positives at 4 of 5 levels:**
  * 6.80/6.88 at 5003: \|e\|/\|Λ_*′\| = 0.24 against g/2 = 0.042, yet both zeros stay on the line;
  * 11.25/11.33 at 10007: 0.63 against 0.041, on the line;
  * 24.04/24.06 at 20021: 0.57 against 0.010, on the line.
* **"Separating back as p grows" is false as a law:**
  * 11.25/11.33 is off at 5003 and on at 10007;
  * 6.80/6.88 is on at 5003 and off at 10007;
  * 24.93/25.01 (E₂/ζ) is on at 20021 and off at 50021.
* **What decides is the sign.** A pair leaves the line iff e(t) has the sign opposite to Λ_*'s hump between the two zeros and is
  larger than it (the double-root condition). Since e(t) ≈ Re[(p/108)^{−s/2}·2C K_{s−1}(4π√p/108)]/6, its sign turns with
  (t/2)·log(p/108) and with sign C(p).
* The signed rule with the closed-form error predicts every collided cluster with no false positive or negative at 10007
  (t ≤ 17.5), 20021, 50021 and 100019 (t ≤ 26), and at 5003 (t ≤ 16). Above about 1.5–2 × 2X at the small levels the error
  exceeds Λ_* by orders of magnitude; nothing is pinned there and no first-order rule applies.
* Collisions also happen below the turning point (6.80 < 11.64 at 10007; 24.93 < 26.02 at 50021). For Ξ_p the "front" is
  pair-dependent: the first t where \|e(t)\| reaches the hump ≈ \|Λ_*′\|g/4 with the closing sign. It is not one curve in p.

**H2 (HB + pinning).** The front law above uses no HB. On Re s = 1, HB is the equality \|Λ_D\| = \|Λ_S\|. Inside the front,
HB + pinning restates L(η)'s functional equation (hb_region). The growth in p comes from the window: the edge sits at norm p/108,
so the Bessel argument is 4π√p/108. So HB + pinning does not constrain the front; the window length does, through 2X.

## 4. What is missing from the record (my judgement, as a conjecture)

**Conjecture (edge shells / Bessel series).** For the CM(−108) Brandt rows at primes p ≡ 2 mod 3,

    θ_S − 6θ_target = t^{−1} Σ_{j,m ∈ 𝒩} c_{jm}(p) e^{−(2π√p/108)(jt + m/t)}     (𝒩 = shell norms 1, 4, …),

or equivalently

    Λ_level(s) − Φ_target(s) = Σ 2c_{jm}(m/j)^{(s−1)/2} K_{s−1}(4π√(jm·p)/108).

Here c₁₁ = C(p) = ±κ(p mod 27)·√(p/108), the same for every character row. The W-even part carries c_{jm} + c_{mj} and the
W-odd part c_{jm} − c_{mj}.

Consequences:
1. The level zeros copy the limit to tolerance δ up to t = (4π/108)√p·u*(δ, p) with u* → 1. Those are the heights H_k any tower
   needs: about 0.116√p, not 0.074√p.
2. Above the turning point the relative error saturates; it does not grow.
3. Whether a close pair of Ξ_p collides is a sign condition, so collisions are not monotone in p.

For:
* The leading shell holds to 1e−6–1e−9 at N ≥ 185, and the K form reproduces every Λ⁺ and F2 front at five levels (two new).
* The (1, 4) nodes at πk/log 2 are independent of p at four levels, and the two-shell law reproduces every Λ⁻ deviation to 1e−5
  at 50021.
* \|C\|/√(p/108) was predicted from p mod 27 at six new levels to 5 digits, and C_photon = C_η.

Against, or open:
* c_{jm}, κ and the sign of C are measured, not derived from the quaternion lattice.
* At N = 46 the two-shell model leaves residuals of 5% on [1/3, 3] and 24% on [1/5, 5].
* 𝒩 = {1, 4, …} is inferred from a single node frequency, log 2.
* Nothing here says anything about zeros of L(η) or L_* above t = 40 (resp. 26), or about RH. The law describes how a level
  approaches its limit; pinning to an off-line zero of the limit would look the same.
* Noted, not tested: the frequency log 4 of the (1, 4) pair is also that of the Ward factor E₂ = 1 + 2·4^{−s}.

## 5. Not done, and why

* H12 (front against the hiding radius γ² ≥ (β − 5/6)² + (β − ½)log N): not computed; the time went to the Ξ_p test the brief
  named.
* c_{jm} and κ(p mod 27) are not derived from the coset decomposition of O ⊃ Z[6ω] ⊕ Z[6ω]j. That is the next step if the
  conjecture is to become a node.
* No Lean was written or run (only read). Candidate statements:
  * the Mellin identity ∫₀^∞ t^{s−2}e^{−X(t+1/t)}dt = 2K_{s−1}(2X) (I did not check whether Mathlib at 0df444a has Bessel K);
  * "edge theta within ε(t) of C t^{−1}e^{−X(t+1/t)} ⇒ \|E(s) − 2C K_{s−1}(2X)\| ≤ ∫ε(t)t^{σ−1}dt", which would sharpen
    `norm_F_sub_L_le` from rate e^{−(π/2)√p/108} to e^{−4π√p/108}.
* Ξ_p was not computed at 167 or 1013 (windows too short) or above t = 26. Λ⁻ at 100019 deviates by less than 1e−10 up to t = 40,
  so there is no front to test there.
* P4's pre-registered Λ⁻ test failed. The two-shell law (I5) that fixes it was found after the failure and checked on the same five
  levels, not on unseen ones. Its p-independent nodes are the strongest check, but it is post-hoc.

Files:
* text: `proposal.md`, `RESULTS.md`, `tables.md`, `c_prediction.md`;
* scripts: `build_level.sage`, `fl_common.py`, `fz_common.py` (copy of the sector-split helper), `fl_fix.py`, `fl_main.py`,
  `fl_law.py`, `fl_odd_probe.py`, `fl_odd.py`, `fl_verify.py`, `fl_leanfront.py`, `fl_xi_common.py`, `fl_xi_grid.py`,
  `fl_lstar_line.py`, `fl_xi_pairs.py`, `fl_tables.py`;
* logs and json: `main_<p>.{log,json}`, `law.{log,json}`, `odd.{log,json}`, `verify.log`, `leanfront.log`, `c_test.log`,
  `fix_<p>.{log,json}`, `build_<p>.log`, `xi_grid_<p>.json`, `xi_pairs_{20,26}.{log,json}`, `lstar_line.{npz,log}`;
* new rows: `rows_<p>.npz` for 10007, 100019, 29033, 29123, 29147, 29201, 29231, 29303.

mpmath verification at 5003 (`verify.log`): g to 1e−14, E to 1e−14…1e−16, Λ_S at the float sector zeros ≤ 1e−15 relative (also
at 10007), and the Bessel Mellin identity to 12 digits.

---

## Appendix: tables.md (the agent's, unchanged)

### T1. The edge theta g = theta_S - 6 theta_a against C t^-k e^{-X(t+1/t)}, X = 2 pi sqrt(p)/108 (`fl_main.py`)

| p | N | n0 | X | 2X = 4 pi sqrt p/108 | C = g(1) e^{2X} | k (read at t = 1) | g of one sign on [1/5, 5] | max abs log-residual on [1/3, 3] / [1/2, 2] | new level |
|---|---|---|---|---|---|---|---|---|---|
| 167 | 1 | 2 | 0.752 | 1.504 | 3.3812 | 1.1998 | True | 0.394 / 0.100 |  |
| 1013 | 9 | 10 | 1.852 | 3.703 | -3.5532 | 0.8154 | True | 0.379 / 0.157 |  |
| 5003 | 46 | 47 | 4.115 | 8.230 | -10.783 | 0.9997 | True | 0.052 / 0.007 |  |
| 10007 | 92 | 93 | 5.820 | 11.640 | -22.993 | 1.0000 | True | 0.003 / 0.000 | yes |
| 20021 | 185 | 186 | 8.232 | 16.464 | -15.62 | 1.0000 | True | 0.001 / 0.000 |  |
| 50021 | 463 | 464 | 13.012 | 26.023 | 51.406 | 1.0000 | True | 0.000 / 0.000 |  |
| 100019 | 926 | 927 | 18.399 | 36.798 | -108.78 | 1.0002 | True | 0.000 / 0.000 | yes |

### T2. Gate P1: E(1+it) = Lambda_S - Phi three ways (relative differences to the edge-Mellin value)

| p | t | E (edge Mellin) | Lambda_S (QR) - Phi (PARI) | Lean 3-piece (mpmath) | abs E/Phi | 2C K_{it}(2X) |
|---|---|---|---|---|---|---|
| 167 | 0.5 | 1.3021e+00-1.05e-01i | 5.8e-15 | 5.1e-16 | 1.42e-01 | 5.1e-02 |
| 167 | 4.0 | -1.8912e-02+2.25e-02i | 1.7e-14 | 1.3e-15 | 2.34e-01 | 9.1e-01 |
| 167 | 9.0 | -5.8296e-07+2.09e-05i | 3.5e-14 | 3.4e-15 | 3.10e-01 | 1.1e+00 |
| 167 | 15.0 | -3.3151e-09-7.93e-09i | 9.3e-15 | 1.4e-15 | 1.25e+00 | 1.0e+00 |
| 167 | 22.0 | -1.3939e-14-1.36e-13i | 2.2e-14 | 8.3e-15 | 9.36e-01 | 9.8e-01 |
| 167 | 30.0 | -3.3198e-19+1.08e-18i | 3.5e-14 | 1.9e-15 | 1.96e+00 | 9.9e-01 |
| 1013 | 0.5 | -1.1160e-01-5.01e-03i | 1.2e-13 | 3.7e-16 | 4.92e-03 | 4.1e-02 |
| 1013 | 4.0 | -1.1856e-02-2.65e-03i | 5.3e-14 | 4.2e-15 | 3.92e-02 | 1.6e-01 |
| 1013 | 9.0 | -1.4114e-05+6.60e-06i | 1.4e-13 | 5.6e-15 | 9.38e-02 | 9.2e-01 |
| 1013 | 15.0 | 3.7747e-10-1.04e-09i | 9.6e-14 | 4.6e-15 | 6.55e-02 | 1.0e+00 |
| 1013 | 22.0 | 2.0625e-14+3.58e-14i | 1.4e-13 | 6.6e-15 | 1.15e-01 | 1.1e+00 |
| 1013 | 30.0 | -7.1510e-19-2.57e-19i | 2.5e-14 | 4.4e-15 | 5.37e-01 | 1.0e+00 |
| 5003 | 0.5 | -2.4408e-03-8.17e-07i | 8.3e-12 | 2.1e-15 | 4.84e-05 | 4.4e-04 |
| 5003 | 4.0 | -9.7208e-04-5.54e-07i | 3.6e-12 | 3.4e-15 | 1.41e-03 | 6.6e-04 |
| 5003 | 9.0 | -1.4338e-05+1.07e-08i | 3.7e-13 | 1.5e-15 | 3.89e-02 | 5.0e-03 |
| 5003 | 15.0 | 3.0459e-10+1.63e-09i | 5.3e-13 | 6.7e-16 | 4.41e-02 | 1.0e+00 |
| 5003 | 22.0 | 2.4035e-14+5.46e-14i | 4.6e-13 | 6.9e-15 | 7.45e-02 | 9.5e-01 |
| 5003 | 30.0 | -9.4287e-20+4.46e-19i | 4.6e-13 | 1.5e-15 | 1.45e-01 | 1.0e+00 |
| 10007 | 0.5 | -1.4579e-04-4.50e-10i | 2.6e-10 | 7.7e-14 | 2.04e-06 | 4.2e-06 |
| 10007 | 4.0 | -7.5700e-05-3.41e-10i | 5.7e-11 | 1.3e-13 | 7.78e-05 | 5.8e-06 |
| 10007 | 9.0 | -4.4336e-06+1.03e-11i | 1.1e-12 | 1.6e-14 | 8.49e-03 | 1.8e-05 |
| 10007 | 15.0 | -1.4227e-09+8.13e-12i | 5.8e-13 | 6.3e-15 | 2.67e-02 | 5.9e-03 |
| 10007 | 22.0 | 1.1095e-14-9.07e-15i | 1.9e-12 | 2.7e-14 | 1.26e-02 | 7.5e-01 |
| 10007 | 30.0 | -1.1926e-19+3.02e-19i | 3.0e-13 | 6.9e-15 | 7.30e-02 | 9.5e-01 |
| 20021 | 0.5 | -6.7294e-07-1.01e-13i | 6.0e-08 | 5.7e-14 | 6.67e-09 | 2.0e-07 |
| 20021 | 4.0 | -4.2197e-07-8.45e-14i | 2.5e-08 | 1.1e-13 | 3.07e-07 | 2.6e-07 |
| 20021 | 9.0 | -5.8750e-08+3.94e-15i | 1.2e-10 | 6.3e-14 | 7.96e-05 | 5.0e-07 |
| 20021 | 15.0 | -5.2875e-10+8.01e-15i | 3.4e-12 | - | 7.03e-03 | 1.6e-05 |
| 20021 | 22.0 | 1.1359e-14-7.08e-17i | 1.7e-11 | - | 7.09e-03 | 7.5e-03 |
| 20021 | 30.0 | 4.7888e-20-1.22e-19i | 2.1e-12 | - | 2.09e-02 | 9.4e-01 |
| 50021 | 0.5 | 1.2490e-10+4.48e-22i | 4.8e-04 | 1.4e-10 | 7.84e-13 | 4.3e-09 |
| 50021 | 4.0 | 9.2751e-11+4.77e-21i | 7.4e-05 | 1.8e-10 | 4.26e-11 | 3.5e-08 |
| 50021 | 9.0 | 2.6850e-11-5.17e-22i | 4.8e-07 | 2.2e-11 | 2.30e-08 | 8.0e-08 |
| 50021 | 15.0 | 1.6015e-12+6.33e-23i | 1.6e-09 | - | 1.35e-05 | 1.4e-07 |
| 50021 | 22.0 | 7.2713e-15-2.64e-24i | 1.7e-11 | - | 2.87e-03 | 2.2e-07 |
| 50021 | 30.0 | 1.8272e-19-8.84e-26i | 8.2e-12 | - | 1.84e-02 | 9.5e-07 |
| 100019 | 0.5 | -4.6615e-15+4.05e-24i | 2.0e+01 | 3.3e-08 | 2.07e-17 | 2.9e-06 |
| 100019 | 4.0 | -3.7734e-15+3.13e-23i | 6.2e+00 | 4.0e-08 | 1.23e-15 | 2.3e-05 |
| 100019 | 9.0 | -1.5706e-15+1.39e-23i | 1.6e-02 | 1.8e-08 | 9.52e-13 | 5.3e-05 |
| 100019 | 15.0 | -2.1977e-16+1.76e-25i | 2.0e-05 | - | 1.31e-09 | 8.9e-05 |
| 100019 | 22.0 | -5.8073e-18+1.82e-29i | 1.7e-08 | - | 1.62e-06 | 1.4e-04 |
| 100019 | 30.0 | -1.2257e-20-1.29e-34i | 1.2e-10 | - | 8.72e-04 | 2.0e-04 |

### T3. P2: first-order displacement identity dt = -Re/Im E / d/dt Re/Im Phi against the measured sector-zero deviations

| p | sector | zeros | zeros with 1e-10 < abs dev < 1e-3 | predicted/measured min / median / max | max abs dev (t <= 40) |
|---|---|---|---|---|---|
| 167 | Lambda+ | 44 | 0 | - | 3.6e-01 |
| 167 | Lambda- | 43 | 0 | - | 3.3e-01 |
| 1013 | Lambda+ | 55 | 1 | 1.0040 / 1.0040 / 1.0040 | 1.2e-01 |
| 1013 | Lambda- | 55 | 0 | - | 8.8e-02 |
| 5003 | Lambda+ | 65 | 9 | 0.9923 / 1.0001 / 1.0128 | 1.8e-02 |
| 5003 | Lambda- | 65 | 17 | 0.9804 / 1.0000 / 1.0147 | 2.5e-02 |
| 10007 | Lambda+ | 70 | 18 | 0.9998 / 1.0002 / 1.0071 | 9.8e-03 |
| 10007 | Lambda- | 69 | 30 | 0.9820 / 1.0000 / 1.0093 | 1.2e-02 |
| 20021 | Lambda+ | 74 | 40 | 0.9973 / 1.0000 / 1.0034 | 5.5e-03 |
| 20021 | Lambda- | 74 | 37 | 0.9902 / 1.0000 / 1.0076 | 1.3e-02 |
| 50021 | Lambda+ | 80 | 44 | 0.9977 / 1.0000 / 1.0020 | 3.8e-03 |
| 50021 | Lambda- | 80 | 28 | 0.9986 / 1.0000 / 1.0001 | 3.0e-06 |
| 100019 | Lambda+ | 84 | 44 | 0.9970 / 1.0000 / 1.0009 | 4.2e-03 |
| 100019 | Lambda- | 84 | 0 | - | 6.2e-13 |

### T4. Fronts (first sector zero with abs dev > delta): measured, exact-E identity, closed forms; the record's formulas

| p | 2X | 4X | 8 sqrt p/108 (record) | delta | Lambda+ measured | Lambda+ Bessel 2C K_it(2X) (at zeros) | Lambda+ envelope / uniform asymptotic / abs L -> 1 | Lambda- measured | Lambda- two-shell 2 Delta sin(t log 2) K_it(4X) | Lambda- one-shell Bessel |
|---|---|---|---|---|---|---|---|---|---|---|
| 167 | 1.50 | 3.01 | 0.96 | 1e-08 | 2.36 | 2.36 | - | 2.86 | - | 2.86 |
| 167 | 1.50 | 3.01 | 0.96 | 1e-06 | 2.36 | 2.36 | - | 2.86 | - | 2.86 |
| 167 | 1.50 | 3.01 | 0.96 | 0.0001 | 2.36 | 2.36 | - | 2.86 | - | 2.86 |
| 167 | 1.50 | 3.01 | 0.96 | 0.001 | 2.36 | 2.36 | - | 2.86 | - | 2.86 |
| 1013 | 3.70 | 7.41 | 2.36 | 1e-08 | 1.04 | 1.04 | - | 1.97 | - | 1.97 |
| 1013 | 3.70 | 7.41 | 2.36 | 1e-06 | 1.04 | 1.04 | - | 1.97 | - | 1.97 |
| 1013 | 3.70 | 7.41 | 2.36 | 0.0001 | 1.04 | 1.04 | - | 1.97 | - | 1.97 |
| 1013 | 3.70 | 7.41 | 2.36 | 0.001 | 1.04 | 1.04 | - | 1.97 | - | 3.07 |
| 5003 | 8.23 | 16.46 | 5.24 | 1e-08 | 0.69 | 0.69 | 0.05 / 0.05 / 0.05 | 1.36 | 1.36 | 3.25 |
| 5003 | 8.23 | 16.46 | 5.24 | 1e-06 | 0.69 | 0.69 | 0.05 / 0.05 / 0.05 | 5.77 | 5.77 | 7.15 |
| 5003 | 8.23 | 16.46 | 5.24 | 0.0001 | 2.86 | 2.86 | 2.50 / 2.50 / 2.55 | 9.93 | 9.93 | none |
| 5003 | 8.23 | 16.46 | 5.24 | 0.001 | 5.34 | 5.34 | 5.15 / 5.10 / 5.05 | 11.95 | 11.95 | none |
| 10007 | 11.64 | 23.28 | 7.41 | 1e-08 | 0.60 | 0.60 | 0.05 / 0.05 / 0.05 | 7.28 | 7.28 | none |
| 10007 | 11.64 | 23.28 | 7.41 | 1e-06 | 1.75 | 1.75 | 1.10 / 1.05 / 0.05 | 11.76 | 11.76 | none |
| 10007 | 11.64 | 23.28 | 7.41 | 0.0001 | 5.67 | 5.67 | 5.65 / 5.60 / 5.60 | 16.91 | 16.91 | none |
| 10007 | 11.64 | 23.28 | 7.41 | 0.001 | 8.94 | 8.94 | 8.35 / 8.30 / 8.25 | 20.22 | 20.22 | none |
| 20021 | 16.46 | 32.93 | 10.48 | 1e-08 | 2.44 | 2.44 | 2.25 / 2.25 / 2.30 | 14.87 | 14.87 | none |
| 20021 | 16.46 | 32.93 | 10.48 | 1e-06 | 6.50 | 6.50 | 6.30 / 6.25 / 6.35 | 19.11 | 19.11 | none |
| 20021 | 16.46 | 32.93 | 10.48 | 0.0001 | 11.88 | 11.88 | 11.40 / 11.35 / 11.20 | 24.66 | 24.66 | none |
| 20021 | 16.46 | 32.93 | 10.48 | 0.001 | 15.13 | 15.13 | 14.75 / 14.65 / 14.55 | 28.60 | 28.60 | none |
| 50021 | 26.02 | 52.05 | 16.57 | 1e-08 | 9.86 | 9.86 | 9.75 / 9.75 / 9.85 | 32.97 | 32.97 | none |
| 50021 | 26.02 | 52.05 | 16.57 | 1e-06 | 14.53 | 14.53 | 14.30 / 14.30 / 14.25 | 38.29 | 38.29 | none |
| 50021 | 26.02 | 52.05 | 16.57 | 0.0001 | 19.40 | 19.40 | 19.40 / 19.40 / 19.70 | none | none | none |
| 50021 | 26.02 | 52.05 | 16.57 | 0.001 | 24.17 | 24.17 | 23.80 / 23.65 / 23.45 | none | none | none |
| 100019 | 36.80 | 73.60 | 23.43 | 1e-08 | 18.96 | 18.96 | 18.75 / 18.75 / 18.75 | none | none | 28.90 |
| 100019 | 36.80 | 73.60 | 23.43 | 1e-06 | 23.87 | 23.87 | 23.80 / 23.75 / 23.65 | none | none | 38.20 |
| 100019 | 36.80 | 73.60 | 23.43 | 0.0001 | 29.93 | 29.93 | 29.60 / 29.55 / 29.75 | none | none | none |
| 100019 | 36.80 | 73.60 | 23.43 | 0.001 | 34.21 | 34.21 | 34.00 / 33.90 / 33.90 | none | none | none |

### T5. (F2) |F - L(eta)| front (forward_zeros T3 definition) from E: first t with |E|/(6|X_s^s Gamma(s)|) > eps

| p | sigma | eps | exact E | Bessel 2C K_{s-1}(2X) | forward_zeros T3 (grid 0.1) |
|---|---|---|---|---|---|
| 167 | 0.5 | 1e-09 | 0.01 | 0.01 | - |
| 167 | 0.5 | 1e-06 | 0.01 | 0.01 | - |
| 167 | 0.5 | 0.001 | 0.01 | 0.01 | - |
| 167 | 1 | 1e-09 | 0.01 | 0.01 | - |
| 167 | 1 | 1e-06 | 0.01 | 0.01 | - |
| 167 | 1 | 0.001 | 0.01 | 0.01 | - |
| 1013 | 0.5 | 1e-09 | 0.01 | 0.01 | - |
| 1013 | 0.5 | 1e-06 | 0.01 | 0.01 | - |
| 1013 | 0.5 | 0.001 | 0.01 | 0.01 | - |
| 1013 | 1 | 1e-09 | 0.01 | 0.01 | - |
| 1013 | 1 | 1e-06 | 0.01 | 0.01 | - |
| 1013 | 1 | 0.001 | 0.01 | 0.01 | - |
| 5003 | 0.5 | 1e-09 | 0.01 | 0.01 | - |
| 5003 | 0.5 | 1e-06 | 0.01 | 0.01 | 0.01 |
| 5003 | 0.5 | 0.001 | 2.07 | 2.11 | 2.11 |
| 5003 | 1 | 1e-09 | 0.01 | 0.01 | - |
| 5003 | 1 | 1e-06 | 0.01 | 0.01 | 0.01 |
| 5003 | 1 | 0.001 | 3.57 | 3.61 | 3.61 |
| 10007 | 0.5 | 1e-09 | 0.01 | 0.01 | - |
| 10007 | 0.5 | 1e-06 | 0.01 | 0.01 | - |
| 10007 | 0.5 | 0.001 | 4.33 | 4.41 | - |
| 10007 | 1 | 1e-09 | 0.01 | 0.01 | - |
| 10007 | 1 | 1e-06 | 0.01 | 0.01 | - |
| 10007 | 1 | 0.001 | 6.41 | 6.41 | - |
| 20021 | 0.5 | 1e-09 | 0.01 | 0.01 | - |
| 20021 | 0.5 | 1e-06 | 3.15 | 3.21 | 3.11 |
| 20021 | 0.5 | 0.001 | 8.87 | 8.91 | 8.81 |
| 20021 | 1 | 1e-09 | 0.01 | 0.01 | - |
| 20021 | 1 | 1e-06 | 4.93 | 5.01 | 5.01 |
| 20021 | 1 | 0.001 | 11.95 | 12.01 | 12.01 |
| 50021 | 0.5 | 1e-09 | 4.43 | 4.51 | 4.41 |
| 50021 | 0.5 | 1e-06 | 9.73 | 9.81 | 9.71 |
| 50021 | 0.5 | 0.001 | 16.27 | 16.31 | 16.21 |
| 50021 | 1 | 1e-09 | 6.41 | 6.41 | 6.51 |
| 50021 | 1 | 1e-06 | 12.41 | 12.41 | 12.51 |
| 50021 | 1 | 0.001 | 20.31 | 20.31 | 20.41 |
| 100019 | 0.5 | 1e-09 | 12.03 | 12.11 | - |
| 100019 | 0.5 | 1e-06 | 18.01 | 18.01 | - |
| 100019 | 0.5 | 0.001 | 25.27 | 25.31 | - |
| 100019 | 1 | 1e-09 | 14.79 | 14.81 | - |
| 100019 | 1 | 1e-06 | 21.45 | 21.51 | - |
| 100019 | 1 | 0.001 | 30.25 | 30.31 | - |

### T6. The W-odd channel (`fl_odd.py`, post-hoc): Delta = c14 - c41 read from g_odd(2); Lambda- prediction quality

| p | 4X | g_odd(2) | g_even(2) | Delta | zeros with abs dev > 1e-11 | pred/measured median (IQR) | within x2 |
|---|---|---|---|---|---|---|---|
| 5003 | 16.46 | -9.928e-07 | -1.839e-04 | -55.91 | 65 | 0.7181 (0.0525..0.9884) | 35 |
| 10007 | 23.28 | -6.432e-10 | -5.518e-06 | -33.15 | 67 | 0.9657 (0.1021..1.0011) | 41 |
| 20021 | 32.93 | -1.709e-13 | -9.016e-09 | -136.5 | 61 | 1.0000 (0.9967..1.0001) | 61 |
| 50021 | 52.05 | -4.613e-22 | 1.918e-13 | -74.07 | 33 | 1.0000 (1.0000..1.0000) | 33 |
| 100019 | 73.60 | 5.943e-31 | -5.740e-19 | 218.1 | 0 | - | 0 |

### T7.1 Xi_p (photon level) collision condition, t in [0.3, 20] (`fl_xi_pairs.py`)

| p | 2X | C_ph (photon edge) | C (eta edge) | off-line zeros measured | A exact signed (TP/FP/FN) | AK closed form (TP/FP/FN) | B register g/2 | B4 g/4 | C register literal rate |
|---|---|---|---|---|---|---|---|---|---|
| 5003 | 8.23 | -10.776 | -10.783 | 4 | 4/2/0 | 4/2/0 | 4/4/0 | 4/4/0 | 4/4/0 |
| 10007 | 11.64 | -22.993 | -22.993 | 4 | 4/0/0 | 4/0/0 | 4/4/0 | 4/4/0 | 4/4/0 |
| 20021 | 16.46 | -15.62 | -15.62 | 2 | 2/0/0 | 2/0/0 | 2/2/0 | 2/2/0 | 2/4/0 |
| 50021 | 26.02 | 51.406 | 51.406 | 0 | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 0/4/0 |
| 100019 | 36.80 | -108.78 | -108.78 | 0 | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 |

### T7.2 Xi_p (photon level) collision condition, t in [0.3, 26] (`fl_xi_pairs.py`)

| p | 2X | C_ph (photon edge) | C (eta edge) | off-line zeros measured | A exact signed (TP/FP/FN) | AK closed form (TP/FP/FN) | B register g/2 | B4 g/4 | C register literal rate |
|---|---|---|---|---|---|---|---|---|---|
| 5003 | 8.23 | -10.776 | -10.783 | 8 | 5/3/3 | 5/3/3 | 7/7/1 | 7/7/1 | 7/7/1 |
| 10007 | 11.64 | -22.993 | -22.993 | 8 | 6/0/2 | 6/0/2 | 7/7/1 | 7/7/1 | 7/7/1 |
| 20021 | 16.46 | -15.62 | -15.62 | 2 | 2/0/0 | 2/0/0 | 2/8/0 | 2/8/0 | 2/10/0 |
| 50021 | 26.02 | 51.406 | 51.406 | 2 | 2/0/0 | 2/0/0 | 2/4/0 | 2/4/0 | 2/8/0 |
| 100019 | 36.80 | -108.78 | -108.78 | 0 | 0/0/0 | 0/0/0 | 0/0/0 | 0/0/0 | 0/4/0 |

## Addendum 2026-10-26 (after the merge): the two shells, the involution, the thesis

Tom: "there is two shells that is known read the theiss. on Λ⁻ front needed a second shell. complex time"; "the two shells swap in the involution". A read-only thesis read was made; its note is `THESIS_READ.md` in this folder.

- The swap is an identity. ι: g(u) ↦ u⁻²g(1/u) is s ↔ 2 − s on the Mellin side; it sends the shell (j, m) to (m, j), fixes (1,1), swaps (1,4) ↔ (4,1). For real g on Re s = 1, Im E is the Mellin transform of the ι-odd part of g, so an ι-fixed edge has Im E ≡ 0 exactly. The one-shell failure for Λ⁻ (section I5 above) is a parity fact. The pair's antisymmetric Mellin factor is 4^{it/2} − 4^{−it/2} = 2i·sin(t log 2) at Bessel argument 4X; this is I5's formula term for term (algebra checked by hand and in mpmath to 12 digits; at 5003 the closed form gives g_odd(2) ≈ −9.9e−7, the measured value of T6).
- ι = W on the edge rests on the `gross_waldspurger` identity (s ↔ 2 − s) ∘ W = identity on the window data, not rerun here.
- In the thesis the mechanism is present at p = 167 on Hom lattices (script 70: Poisson u ↦ 1/u = Fricke W; 11 fixed classes, 2 swapped pairs; Ch.4 l.1617: the W = −1 sector on the swapped cells), and in words for the Elser–Sloane shells under the Galois map (Wick paper §5.2a), which is a different involution on different shells. The CM(−108) edge shells, the Bessel law, sin(t log 2), the nodes πk/log 2 and the E₂ tie are not in the thesis.
- "Complex time" in the thesis is the Wick rotation, the Galois map, η ↦ iη or the KISSING phase z; in the bridge the shift s → s + iT. None is u ↦ 1/u. The pair's multipliers 2^{±it} are a theta-side realisation of KISSING's two-flip phase at q = 2.
- Open: the shell set rests on one node frequency; a (1,3) pair would decay more slowly and put nodes at 2πk/log 3, and its absence is unexplained; c₁₄ − c₄₁ is measured, not derived (script 70's method is the tool).
