# additive_overdraft — proposal (registered 2026-11-17, before the registered run)

Hint H105 (`dag/plans/2026-10-26_hints_register.md`), from the orchestrator's brief on Tom's words "see if there is any
number theory and stuff I had worked out for RH that could be useful that got flattened or disproved in thesis final",
"putting stuff in hints is a good idea", "yeah make tasks for all of these and get them in": re-measure the thesis's receipt
033 ("the supercharge residual map", `new-physics/thesis_final/experiments/sage/ch14_number_theory/033_supercharge_residual_map.sage`,
read end to end with its output; `thesis_final/14_number_theory/README.md` "Receipt 033", the Connes-1999 section after it and
the 032 audit before it; `proof_classical_rh.md` §9–§13) on rh-lean's own exact pipeline, and repeat it with each prime
entering as its whole Euler factor (the sections kernel `Ex`).

## The thesis's claims under test
* T1 (identity): `A = B − T_P − A_∞` and `A = R + Σ_n d_n†d_n` with `d_n g(y) = √Λ(n)[a g(y) − b g(y + log n)]`, `ab = n^{−1/2}`,
  on `y ∈ [−a, a − log n]`; `R = B − A_∞ − D`, `D` the squares' occupancy.
* T2 (one prime): at `λ² = 2.5` (only `n = 2`) `R` is positive semidefinite off the pole plane `span{e^{−y/2}, e^{y/2}}`, and the
  whole deficit is the `2 × 2` pole block (thesis: `+0.126` off the plane, block `(−0.356, +0.040)`, in a 25-mode bump class).
* T3 (overdraft): from two primes on, `R` overdraws by `≈ 1.8·e^L` (`e^L = √x`), "the Mertens diagonal against the boundary's
  single budget".
* T4 (inference): so the prime part has to enter multiplicatively (Euler product), paying the diagonal once.

## Earlier runs of the idea (searched: `compute/INDEX.md`, `LIVE_PROOF.md`, `dag/STATE.md`, the hints register)
`2026-10-30_cand_sos` (NEG: the window form is not in the cone of pole square, Lévy atoms, prime atoms `1 ∓ cos(τ log n)`, mixed
translate atoms; the archimedean piece alone cannot supply a negative multiple of the Gram, `k(0) = −5.37`); `2026-10-30_cand_connes`
(MIXED: the Sonin compression clips the negative part of the phase derivative `Θ_S'`, `Θ_S'(0) = −8.7` at `x = 2.99`, which is
`Ex(0)`); `2026-10-31_kerr_235` (NEG: adding primes one at a time does not transfer); `2026-11-01_widen_budget` (K4: the resolvent
`R = c^T A₀^{−1} c = −½` to seven digits); `2026-11-15_photon_lock`; `2026-11-14_ward_sections`; `2026-11-14_step_domination(_v2)`.
None measured per-prime squares, their occupancy, or the photon weight a completion of `Ex` can carry.

## Seen before this registration (disclosed)
A scratch run, `intake/raw/plans_2026-11-17/additive_overdraft/scratch/` (`residual_map.py`, `krein.py`, `control.py`; `J = 20, 30, 40`,
40 digits, eigenvalues in double precision), with every quantity below at those sizes: one-prime off-pole residual `+0.042`
(even), `+0.391` (odd) at `x = 5/2`, sign change at `x* = 2.599` (even), `2.956` (odd); pole entries `+0.082` (even), `−0.456`
(odd) at `5/2`; off-pole overdraft `−bottom(R⊥)/√x = 0.47 … 1.55` (even) over `x = 4 … 100`, `≈ 0.83 … 0.93 · ψ½(x)`; per-prime
free-tail diagonals `Σ δ_p ≈ ψ½(x)` (slightly above from `x = 9/2`); joint `δ_P/ψ½ = 0.80 … 0.66` at `x = 10 … 100`; photon
weight interval `[2 − 1.7·10⁻⁵, 2.180]` at `5/2`, `[2 − 8.5·10⁻⁸, 2 + 1.3·10⁻³]` at 3, `[2 − 1.1·10⁻¹², 2 + 3.6·10⁻⁸]` at 4,
`[2 − 1.3·10⁻¹⁷, 2 + 6.8·10⁻¹³]` at 5. The expectations below are those numbers. Not yet computed: `J = 60`, 60/80 digits, the
`κ` interval at levels 6 and 7 resolved in `J`, the registered verdict.

## Objects (fixed before the run)
* rh-lean's form, `compute/sage/widen_budget/widen_budget.py`'s method extended to both parities: windows on `[−a, a]`,
  `a = log(x)/2`, basis `P_k(w/a)` with `k` even (the sealed `weilForm`; pole term `+2c²`, `c = ∫ g cosh(w/2)`) or odd (rh-lean's
  `weilS` on odd windows, `RH.LevinsonStep.weilS`: `2M₊M₋ = −2s²`, `s = ∫ g sinh(w/2)`); exact autocorrelation and occupancy
  polynomials over `ℚ` (Sage), the archimedean term and prime matrices by `widen_budget.level`'s formulas, 300 Gauss–Legendre
  nodes; `J = 40, 60` at 60 digits; the photon weights at 80 digits.
* The square at split `s = ½` (optimal for every vector in each sector: the occupancy scales by `(n^{−s} + n^{s−1})/(2n^{−1/2}) ≥ 1`):
  `d_n†d_n = D_n + Pr_n`, `D_n = 2Λ(n)n^{−1/2} ∫_{−a}^{a−log n} g_i g_j`. `R = Ar − Σ_n D_n + pole`.
* Per level and sector: `bottom(A)`; `bottom(R)`; `R⊥ := bottom of R` on the pole complement (`c = 0`, resp. `s = 0`); the pole
  entry `R(p̂)` on the representer `p̂ = G⁻¹p` (the thesis's `2 × 2` block is the pair (even entry, odd entry): the operators
  commute with `w ↦ −w`); the bottom vector's pole fraction, edge fraction (`∫_{|y|>a/2} g²`) and occupancy; `ψ½(x) = Σ_{n<x}Λ(n)n^{−1/2}`
  (the occupancy at the window edge); `√x`.
* Whole Euler factor. Natural tail: the window cannot see `p^m ≥ x` and their windowed squares are empty, so the residual is
  `R`; on the line one prime's factor bottoms at `−2 log p/(√p − 1)` (sealed `poissonK_le`, `Ex_zero`). Free far tail: the least
  constant diagonal with `δ‖g‖² ≥ T(g)` on the window, `T = −Σ Pr`, is `δ = λ_max(T)`; per prime `δ_p`, jointly `δ_P` (by
  Carathéodory–Toeplitz / Krein the least constant of any far completion, cited, not checked). `R_E = Ar + pole − Σ_p δ_p`,
  `R_J = Ar + pole − δ_P`, with their off-pole bottoms and pole entries.
* Photon weight of a completion of `Ex` (intake `RH.Sections.pfLevel_of_grass_completion`): it forces `A₀ + κ(c² − s²) ≥ 0` on
  every level-`x` window (even half in Lean: `intake/raw/plans_2026-11-17/additive_overdraft/PoleWeight.lean`), so
  `κ_min = −1/(cᵀA₀ₑ⁻¹c) ≤ κ ≤ κ_max = 1/(sᵀA₀ₒ⁻¹s)`; at levels `2, 5/2, 3, 4, 5, 6, 7`.
* Levels: `5/2, 3, 4, 9/2, 5, 6, 7, 8, 9, 19/2, 10, 16, 36, 100`. A quantity is *resolved* if `|v₆₀ − v₄₀| ≤ 10⁻³` (O(1)
  quantities) or relative `≤ 0.1` (`2 − κ_min`, `κ_max − 2`).

## Hypotheses and decision rules
* **H1 (T2, one prime):** at `x = 5/2`, `R⊥ ≥ 0` in both sectors (resolved, `> 10⁻³`). Expectation: holds. Reported: the sign
  changes `x*` on `(5/2, 3)` by bisection (`J = 60`).
* **H2 (T3, the law):** `ρ(x) = −R⊥/√x ∈ [1.6, 2.0]` at every resolved level `x ≥ 4`, both sectors. Expectation: fails
  (`ρ` rises with `x`). **H2′ (the description):** `−R⊥/ψ½(x) ∈ [0.8, 1.0]` at every resolved level `x ≥ 4`, both sectors.
  Expectation: holds.
* **H3 (T4, the refund):** the per-prime whole-factor diagonal refunds less than 10% of the additive edge occupancy,
  `Σ_p δ_p ≥ 0.9 ψ½(x)`, at every level `x ≥ 4`, and every constant-diagonal residual (`R_E`, `R_J`) is negative off the pole
  (`< −10⁻³`) at every level `x ≥ 3`, both sectors. Expectation: holds (no refund per prime; the joint one is partial).
* **H4 (the pole block):** the odd pole entry of `R` and of `R_J` is `< −10⁻³` at every level; reported: the even entries.
  Expectation: odd negative everywhere; even within `0.2` of `0`.
* **H5 (the photon weight is pinned):** `κ_min ≤ 2 ≤ κ_max` at every resolved level, with `2 − κ_min < 10⁻⁶` and
  `κ_max − 2 < 10⁻⁶` at `x ≥ 4`. Expectation: holds.
* VERDICT: **NEG** (for T4, the multiplicative refund) if H3 holds and H2 fails, the controls passing; **POS** if H2 holds and H3
  fails; **MIXED** otherwise. H1, H2′, H4, H5 are reported with their own outcome.

## Controls
* **C1:** even-sector `G`, `Ar`, `Pr_m`, `c` equal `widen_budget.level`'s at levels 3, 5, 10 (`J = 20`, 60 digits) to `10⁻⁵⁰`.
* **C2:** photon-free minima at levels 3, 4 (`J = 60`, 60 digits) within a relative `10⁻³` of `widen_budget.jsonl`'s `lam_m` at
  `n = 2, 3` (`J = 80`, 150 digits).
* **C3:** the odd full form's bottom at levels 2, 3 is at least the sealed bounds `15267/312500` (`RH.OddSectorTwo.oddSector_two_ge`)
  and `1/200000` (`RH.OddThree.oddSector_three_ge`).
* **C4:** every square `D_n + Pr_n` has bottom `≥ −10⁻⁴⁵` relative to `G` (mpmath), levels 10 and 36, both sectors.
* **C5:** 40 against 60 digits at `J = 40`: every O(1) quantity agrees to `10⁻¹²`.

## Amendment (registered 2026-11-17 while the registered run was going, before computing these quantities at `J = 60`)
After the registration, a scratch quick test (`intake/raw/plans_2026-11-17/additive_overdraft/scratch/overlap.py`, `offpole.py`,
`J = 40`, disclosed here with its numbers) found: the top eigenvector of the windowed joint prime operator `T = −ΣPr` is the
cosh representer to overlap² `0.86, 0.96, 0.98, 0.99, 0.995` at `x = 6, 10, 16, 36, 100` (`0.33` at 4, `0` at 3), and `T`'s top
on the pole complement is `0.90, 1.20, 1.46, 1.68, 1.90, 2.08, 1.92, 1.86` (even) at `x = 4, 5, 6, 8, 10, 16, 36, 100` while
`ψ½(x)` grows from `1.12` to `16.9`; the off-pole residual with that diagonal, `bottom(Ar⊥) − top(T⊥)`, is
`−1.06 … −3.44` (even), `−0.75 … −2.99` (odd).
* Added objects: per level and sector, `top(T)`, `top(T⊥)` (on the pole complement), `bottom(Ar⊥) − top(T⊥)`, the overlap² of
  `T`'s top eigenvector with the pole representer, and `T` on the representer; `J = 40, 60`, 60 digits, the same levels.
* **H6 (the growth is the photon's):** `top(T⊥) ≤ 2.5` at every resolved level `x ≥ 10` in both sectors, while `top(T) ≥ 2.5`
  there in the even sector, and the overlap² is `≥ 0.95` at every resolved level `x ≥ 10`. Expectation: holds.
* **H7 (it still does not close):** `bottom(Ar⊥) − top(T⊥) < −0.5` at every resolved level `x ≥ 4`, both sectors.
  Expectation: holds.
* H6 and H7 are reported with their own outcome and do not enter the registered verdict.
