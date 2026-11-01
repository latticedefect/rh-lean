# widen_budget — proposal (registered 2026-11-01 10:35 EST, before any computation)

Tom: "go" (attack the last hole). The stitched RH proof has one hole, `RH.Stitch.TransferStep.widen_core`: for an integer
`n ≥ 2`, `PFLevel n` ⇒ `0 ≤ weilForm n g` for every pole-free window `g` of level `n + 1`. It is equivalent to
`PFLevel (n + 1)` (`widen_core_iff`), so RH-strength. Question: map the energy budget of one widening step `n → n + 1`
exactly, numerically, with controls, and look for a uniform checkable inequality that would imply `widen_core`.

## Disclosure
Nothing of this run has been computed. Seen before: the `parity_gap` receipt (plain Legendre basis converges to 3 digits
only for x ≤ 2.01 at J = 40; photon-free minimum ≈ A₀'s μ₁: 0.547 at 2, 9.5e−4 at 3, 1e−7 at 4, 3e−12 at 5, J-unconverged
beyond; R₊ → −½). The expectation that convergence will stop at small n comes from there.

## Correction to the brief's item (b), stated before computing
The brief says that if `n + 1 = p^k` a new prime-power term `−2Λ(p^k)p^{−k/2}(g⋆g)(log p^k)` enters. On a window of level
`n + 1` that term is **identically zero**: the autocorrelation of a function supported in `[−½ log(n+1), ½ log(n+1)]`
vanishes at `log(n+1)` (`B2.autocorr_endpoint_zero`; this is exactly `weilForm_succ_eq`). The term that the widening
**activates** is the one at `m = n`: on level-`n` windows `A_g(log n) = 0` (endpoint), on level-`(n+1)` windows
`log n < log(n+1)` lies inside the autocorrelation's support. So in this run:
- `E_new` := the `m = n` term at the level-(n+1) ground state, nonzero iff `n` is a prime power;
- `E_lit` := the brief's literal `m = n + 1` term, recorded as a **control** (must be 0 to working precision).

## Objects (all on even windows, plain Legendre basis, as in `parity_gap` P5)
Level `x`, `a_x = ½ log x`, basis `B_x = {P_{2k}(w/a_x)·1[|w| ≤ a_x]}_{k<J}`. Matrices (exact w-space archimedean term of
`parity_gap`, autocorrelation polynomials exact over ℚ, converted exactly to a Legendre series in `s = v − 1` so no
monomial cancellation): `G_x` (L² Gram), `Arch_x`, `Pr_{x,m}` (`−2Λ(m)m^{−½}A_g(log m)`), `c_x` (`∫ basis·cosh(w/2)` =
`poleMoment` on even g). `A₀_x = Arch_x + Σ_{m<x} Pr_{x,m}` (the `m = x` term is 0). `V_x = {v : c_xᵀv = 0}` (pole-free).

1. `λ(x) = min_{v∈V_x} vᵀA₀_x v / vᵀG_x v` for `x = n, n + 1` (= the numerical `PFLevel x` margin).
2. `g₀` = the minimiser at level `n + 1`, `‖g₀‖_{L²} = 1`. Energy split `λ(n+1) = E_arch + E_old + E_new` with
   `E_arch = g₀ᵀArch g₀`, `E_old = Σ_{m<n} g₀ᵀPr_m g₀`, `E_new` as above (0 unless n is a prime power).
   **Best level-n approximant**: `h = Π_n g₀` := the L²(ℝ)-orthogonal projection of g₀ onto `span(B_n) ∩ V_n` (level-n,
   pole-free; computed with the exact cross Gram `X_{ik} = ∫_{−a_n}^{a_n} P_{2i}(w/a_n)P_{2k}(w/a_{n+1}) dw`).
   **Widening gain** `Δ_arch := Arch(g₀) − Arch(h)` (same archimedean functional at both levels); likewise
   `Δ_old := E_old(g₀) − Old_n(h)`. Exact identity (checked): `λ(n+1) = W_n(h) + Δ_arch + Δ_old + E_new`, where
   `W_n(h) = hᵀA₀_n h ≥ λ(n)‖h‖²`. Recorded: `‖h‖²`, `W_n(h)`, all terms.
   **ρ_n := −E_new / Δ_arch** (cost of the activated prime term over the archimedean gain; ρ < 1 means the gain pays).
3. Photon resolvent `R(x) = c_xᵀA₀_x⁻¹c_x`, margin `1 + 2R(x)`, A₀'s `μ₀, μ₁` and inertia, at every level x = 2 … 41.

## Registered candidate inequalities and their refuting outcomes
- **K1 (ratio):** at every converged prime-power n, `Δ_arch > 0` and `ρ_n ≤ c` with one `c < 1`; "clean" if
  `max ρ_n ≤ 0.95`. Refuted by `Δ_arch ≤ 0` or `ρ_n ≥ 1` at a converged prime-power n; not clean if `max ρ_n > 0.95`.
  Stated limitation: K1 is about one vector and omits `Δ_old`, so even if it holds it does **not** imply `widen_core`.
- **K2 (projection monotonicity):** `D_n := A₀_{n+1} − PᵀA₀_nP ⪰ 0` on `V_{n+1}` (P = the matrix of Π_n), i.e.
  `W(g) ≥ W_n(Π_n g)` for every level-(n+1) pole-free g. K2 + `PFLevel n` ⇒ `widen_core` (elementary).
  Refuted by `λ_min(D_n) < 0` (against G_{n+1}, on V_{n+1}) at a converged n.
- **K3 (gap absorption, the brief's "cost ≤ κ·gap"):** `A₀_{n+1} − Pᵀ(A₀_n − λ(n)G_n)P ⪰ 0` on `V_{n+1}`, i.e. the
  widening deficit is absorbed by level n's spectral gap: `W(g) ≥ W_n(Πg) − λ(n)‖Πg‖²`. K3 ⇒ `λ(n+1) ≥ 0` (the right side
  is ≥ 0 on V_n). Refuted by its λ_min < 0 at a converged n. Also recorded: `κ_n := max(0, −E_new)/λ(n)`.
- **K4 (resolvent half, descriptive):** `R(x) ≤ −0.4` and A₀ has exactly one negative eigenvalue at every converged x;
  by Weinstein–Aronszajn these two give PFLevel x. Recorded with `μ₁(A₀)/λ(x)`, to see where the difficulty sits.

## Predictions (registered expectations, not candidates)
- E1: `λ(n) ≥ λ(n+1) > 0` at every converged n (V_n ⊂ V_{n+1} in the continuum; the finite bases are not nested).
- E2: K2 and K3 are refuted: the cross term `2B(Πg, g − Πg)` is linear in the annulus part and the form is nonlocal, so
  `D_n` is indefinite, with a negative part far larger than `λ(n)`.
- E3 (cancellation): at converged n ≥ 3, `λ(n+1) < 10⁻² · max(|Δ_arch|, |Δ_old|, |E_new|)`: the step closes by
  cancellation of O(1) terms, not by a slack.
- E4: `R(x)` → −½, `1 + 2R(x) < 0` tiny; `μ₁(A₀)/λ(x) ∈ [1, 1.1]` (all difficulty in μ₁).
- Control E_lit = 0 to working precision; identity in item 2 to working precision.

## Control
**C (comb ×1.01):** every prime term multiplied by 1.01 (Λ → 1.01Λ), same pipeline, J = 60/80 at dps 150. Expected
`λ < 0` from some level on (ζ sits at the edge of positivity: `edge_scan`). Purpose: K1 is descriptive, so it is only
informative if it distinguishes ζ from the control at levels where the control's `λ(n+1) < 0`.

## Convergence criterion (as `parity_gap`)
Basis sizes J ∈ {40, 60, 80} even functions per level; precisions dps ∈ {100, 150}. A quantity counts at n only where
J = 60 vs 80 (dps 150) and dps 100 vs 150 (J = 80) agree to 3 significant digits (rel < 5e−4); a sign decision counts only
where |value| > 10× the larger of the two disagreements. A candidate is tested at n only where all of its inputs count.
Gauss–Legendre N = 300 (quadrature check N = 400 at four n). J = 40 is run for the trend only. If the exact polynomial
stage for J = 80 does not finish in 40 min, J_hi = 70 (stated in RUN.md).

## Verdict rule
- POS: K2 or K3 holds at every converged n over a converged range of ≥ 3 consecutive n (then WidenCandidate.lean).
- NEG: K2 and K3 are refuted at a converged n, and K1 is refuted or not clean (or indistinguishable from the control).
- MIXED: anything else (including: no n converged; K1 clean but K2/K3 refuted).
Grid n = 2 … 40 (levels 2 … 41). Cap ≈ 2 h wall. `sage -python`, mpmath. NODES: RH_Stitch_riemannHypothesis_of_widen_core, RH_Stitch_TransferStep_widen_core_iff (context only);
no statement edited.
