# widen_budget — RESULTS

VERDICT: NEG — no candidate inequality that implies `widen_core` survives, and the descriptive one (K1) is refuted and
does not separate ζ from the control. K2 (projection monotonicity) and K3 (gap absorption) are refuted at every n where
their sign is decided (n = 2 … 17, 19, 20, 37): the widening deficit `min_g [W(g) − W_n(Π_n g)]` is −0.23 … −1.13, of
order one, against level gaps λ(n) = 0.547 (n = 2), 9.5e−4 (n = 3), and far smaller beyond. K1 is refuted at n = 2 and 3
(converged): the archimedean "gain" of widening is **negative** (Δ_arch = −0.250, −0.0316), so there is no gain for the
new prime to be paid from. The convergence criterion holds for a whole step (λ(n) and λ(n+1) both to 3 digits) **only at
n = 2**; λ(4) moves 2.3e−3 from J = 60 to 80, and for n ≥ 8 J = 40/60/80 disagree by orders of magnitude.

Registered rule (`data/tables.md`, computed by the report stage): `VERDICT-RULE: negative`.

## The step n = 2 → 3 (converged; J = 80, dps 150; J = 60 and dps 100 agree to rel ≤ 2.4e−4)
| quantity | value |
|---|---|
| λ(2), λ(3) | 0.5470, 9.451e−4 |
| g₀ (level-3 ground state) split: E_arch, E_old, E_new (m = 2 term) | +0.1493, 0, −0.1484 |
| best level-2 approximant h = Π₂g₀: ‖h‖², W₂(h) | 0.6061, 0.3991 (≥ λ(2)‖h‖² = 0.3316) |
| Δ_arch = Arch(g₀) − Arch(h), Δ_old | −0.2498, 0 |
| budget λ(3) = W₂(h) + Δ_arch + Δ_old + E_new | 0.3991 − 0.2498 + 0 − 0.1484 = 9.45e−4 |
| ρ₂ = −E_new/Δ_arch | −0.594 |
| κ₂ = max(0, −E_new)/λ(2) | 0.271 |
| λ_min of K2's D₂, of K3's matrix (on V₃) | −0.622, −0.231 |
| R(3), 1 + 2R(3), μ₁(A₀)/λ(3), #neg A₀ | −0.5000001, −4.24e−8, 1.0003, 1 |

At n = 3 (λ(3), E_new, Δ_arch converged; λ(4) not): E_new = −0.01502, Δ_arch = −0.0316, ρ₃ = −0.475, and the brief's
"new-prime cost vs level gap" is κ₃ = |E_new|/λ(3) = **15.9**, so the activated prime term alone costs 16 times level 3's
whole spectral gap; the step survives only because W₃(Πg₀) and Δ_old (+0.0387) cancel it.

## Per candidate and prediction
- **K1** (ρ ≤ c < 1 with Δ_arch > 0): **refuted** at n = 2, 3. Widening lowers the archimedean energy (ζ: Δ_arch < 0
  at every n on the grid). Control C (comb × 1.01), whose λ(3) = −5.44e−4 < 0 (converged, rel 3.7e−4), gives ρ₂ = −0.605
  against ζ's −0.594: the ratio cannot tell a step that holds from one that fails.
- **K2** (`W(g) ≥ W_n(Π_n g)`): **refuted**, λ_min(D_n) = −0.59 … −1.13 at every n where its sign is decided; the
  magnitude is not J-converged (−0.610 → −0.622 at n = 2, J 60 → 80) but the sign is decided by the 10× rule. Same signs and
  sizes in the control: the negative part is the nonlocal cross term `2B(Πg, g − Πg)`, not arithmetic (prediction E2).
- **K3** (`W(g) ≥ W_n(Πg) − λ(n)‖Πg‖²`): **refuted** at the same n (−0.231 at n = 2, where λ(2) = 0.547 still helps;
  equal to K2's value to 4 digits from n = 3 on, because λ(n) is negligible there).
- **K4** (descriptive): holds at n = 2, the only converged level pair: R = −½ to 7 digits, A₀ has one negative
  eigenvalue, and μ₁(A₀) = λ(3)·1.0003. Every level on the grid shows R(n+1) = −0.5 to the printed digits and μ₁/λ = 1.000:
  by Weinstein–Aronszajn the resolvent half is free and the whole content of the step is μ₁(A₀) ≥ 0, which is λ itself.
- **E1** holds at n = 2. **E3** (cancellation) untestable at a converged n ≥ 3; at n = 2, λ(3)/max|Δ| = 3.8e−3, and on the
  unconverged grid it falls to 1e−46 (the step closes by cancellation of terms each far larger than the margin).
- Controls: |E_lit| (the brief's m = n + 1 term), split and identity residuals, pole moments of g₀ and h, |‖g₀‖² − 1|:
  max 3.9e−100 over all 156 ζ rows; N = 400 equals N = 300 in all 30 stored digits (n = 2, 3, 5, 10).

## Reading (not registered)
- The widening is not "archimedean gain versus prime cost". Both the support growth (Δ_arch < 0) and the activated prime
  (E_new < 0) **lower** the energy. What pays is W_n(Π_n g₀), the level-n energy of the restriction, and for n ≥ 4
  ‖Π_n g₀‖² = 1.000 and Δ_arch = −Δ_old to the printed digits: the ground state barely changes, and the arch and old-prime
  changes cancel each other far below their size.
- So the step has no slack visible to any inequality built from these O(1) pieces: every margin is λ(n+1) itself.
  Relative inequalities (K2, K3) fail because the form is nonlocal; ratio inequalities (K1) fail because the signs are not
  those of a budget. This is the integer-step form of `golden_cx` / `kernel_ineq_not_eventually`: whatever maps
  level-(n+1) windows into level-n ones, plain restriction included, does not carry positivity with a constant.

## Table
J = 80, dps 150 (all 39 steps, with J/dps disagreements, the J = 40/60/80 trend and the control): `data/tables.md`.
Only n = 2 is converged as a step; n = 3 partially (λ(3), E_new, Δ_arch, ρ, κ converged; λ(4) not).

| n | λ(n) | λ(n+1) | E_new | Δ_arch | ρ_n | κ_n | λmin K2 | 1 + 2R(n+1) | converged |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 0.5470 | 9.451e−4 | −0.1484 | −0.2498 | −0.594 | 0.271 | −0.622 | −4.24e−8 | yes |
| 3 | 9.451e−4 | 9.855e−8 | −0.01502 | −0.03162 | −0.475 | 15.9 | −0.776 | −5.48e−13 | λ(4) no (2.3e−3) |
| 4 | 9.855e−8 | 3.126e−12 | −1.98e−5 | −5.17e−4 | −0.038 | 201 | −0.645 | −6.5e−18 | no |
| 5 | 3.126e−12 | 8.182e−17 | −2.83e−8 | −6.01e−6 | −0.0047 | 9.1e3 | −0.903 | −5.0e−23 | no |
| 7 | 1.05e−21 | 1.37e−26 | −1.56e−15 | −5.19e−10 | −3.0e−6 | 1.5e6 | −0.990 | −2.8e−33 | no |
| 8 | 1.37e−26 | 1.28e−31 | −6.0e−20 | −4.0e−12 | −1.5e−8 | 4.4e6 | −0.804 | −1.8e−38 | no (J-change 8 %) |
| 9 … 40 | | | | | | | −0.63 … −1.13 | | no (J-change 54 % … ×10¹⁶) |
