# level_three_block — proposal (registered 2026-11-08, before any computation)

Tom: "so chase it" (after "Compute, then Lean"). The live node `RH.Stitch.TransferStep.widen_core` at `n = 2` is `PFLevel 3`
(sealed `widen_core_iff`): Weil's form `≥ 0` on even smooth windows on `[−a, a]`, `2a = log 3`, with zero pole moment. On these
windows `weilForm 2 g = A(g)`, the archimedean part minus `√2 log 2 · A_g(log 2)` (sealed `weilForm_two_fourier`; the prime-3
term reads nothing). This run tests whether a **two-block certificate** for `A ≥ 0` is numerically feasible at a size Lean
can check, before any Lean is written.

## The certificate shape
Orthonormal even Legendre modes `φ_j(w) = √((4j+1)/(2a)) P_{2j}(w/a)`. `V_N` = span of `φ_0 … φ_{N−1}`, `H = V_N^⊥` (even
`L²[−a, a]`). Penalised form `Q_κ = A + κ c cᵀ`, `c` the pole functional `g ↦ ∫ g cosh(w/2)` (so `Q_κ = A` on pole-free `g`).
If `Q_κ|V ≻ 0`, `A ≥ μ` on `H`, and `γ := ‖Q_κ|V^{−1/2} B_{VH}‖² ≤ μ` (`B_{VH}` the `V`–`H` block of `Q_κ`), then
`Q_κ(v + h) ≥ (√Q_κ(v) − √γ ‖h‖)² + (μ − γ)‖h‖² ≥ 0`, so `PFLevel 3`. In Lean: `Q_κ|V ≻ 0` by an exact rational `LDLᵀ`, `μ` from the
sealed kernel bounds, `γ` from enclosed entries.

## Disclosure
Nothing of this run has been computed. Seen before: `widen_budget` (2026-11-01): constrained level-3 minimum `λ(3) = 9.451e−4`
(`J = 80`, dps 150), `−5.4e−4` with the prime weight × 1.01; `A₀` has exactly one negative eigenvalue, near `cosh(w/2)`.
`parity_gap`: `A₀`'s ground state does not vanish at the window edge. `rung_two_magic` (NEG): pointwise certificates capped
below 0. No coupling `γ` or complement bound has been computed in this repository.

## QUESTION
For which `N` (Lean-checkable sizes, `N ≤ 40`) is `γ(N) ≤ μ_F(N)/2`, with `μ_F` the Fourier complement bound below?

## Quantities (method fixed before the run)
* Matrices: `widen_budget.py`'s `level(mp, data, nodes, 3, J', comb)` unchanged (exact autocorrelation cache `polys 80`, regenerated,
  sha256 compared with `2026-11-01_widen_budget/RUN.md`; Gauss–Legendre `N_GL = 300`; dps 100, and dps 150 at `J' = 80` as the
  precision check). `A = Ar + Pr[2]`, `c` the pole vector; orthonormal coordinates by the diagonal Gram matrix. Linear algebra in
  float64 (numpy) after the entries are computed in mpmath.
* For `N ∈ {6, 8, 10, 12, 16, 20, 24, 30, 40}`, `J' ∈ {60, 80}`, `κ ∈ {10², 10³, 10⁴, 10⁵}`: `λ₀, λ₁` of `Q_κ|V_N`; the constrained
  minimum on `V_N` (reference); `γ(N, J', κ)` with `H` replaced by `V_{J'} ⊖ V_N`; `β₀ = ‖B_{HV} φ₀‖` (ground direction);
  `μ_fin(N, J') = λ_min(A|_{V_{J'} ⊖ V_N})`.
* Fourier complement bound (valid on all of `H`): for `h ⊥ V_N`, `|ĥ(τ)| ≤ ‖h‖ · t_N(τ)^{1/2}`, `t_N(τ) = Σ_{j ≥ N} φ̂_j(τ)²`,
  `φ̂_j(τ)² = 2a(4j+1) j_{2j}(aτ)²`; with `k` increasing (sealed `archKernel_mono`) and `K₂ ≥ k − √2 log 2`,
  `A(h) ≥ [k(T) − √2 log 2 − (k(T) − k(0)) ε_N(T)] ‖h‖²`, `ε_N(T) = (1/π)∫₀^T t_N`. `μ_F(N)` = the max of the bracket over
  integer `T ∈ [5, 400]`. `k` by mpmath digamma; `t_N` by scipy `spherical_jn`, summed to `2j ≥ aτ + 80`; `ε_N` by 8-point
  Gauss–Legendre on unit intervals; 20 points rechecked with mpmath (dps 30), max relative difference reported.
* Consistency checks reported: `λ_min` of `A` on pole-free `V_80` against `widen_budget`'s `9.451e−4`; `Σ_j φ̂_j(τ)² = a + sin(2aτ)/(2τ)`
  at 20 points.
* Control: the same with the prime weight × 1.01 (`comb = 101/100`).

## HYPOTHESIS
H: some `N ≤ 40` has, for its best registered `κ`, `Q_κ|V_N ≻ 0`, `γ(N, 80, κ) ≤ μ_F(N)/2`, and `γ` converged
(`|γ(N, 80, κ) − γ(N, 60, κ)| ≤ 0.1 γ(N, 80, κ)`); the control meets the criterion at no `N`.

## WHAT WOULD REFUTE IT
* `γ(N, 80, κ) > μ_F(N)` for every `N ≤ 40` and every registered `κ`: the two-block shape is infeasible at Lean-checkable sizes
  (a numerical negative about this shape, not about `PFLevel 3`).
* The control meets the criterion at some `N`: the computation is wrong (the control's form is not `≥ 0`).

## Verdict rule
* positive: H holds.
* negative: the first refutation holds and the control fails everywhere.
* inconclusive: anything else (including `γ` meeting the bound but not converged in `J'`).
A positive is a numerical candidate only. The Lean certificate (rational `LDLᵀ`, enclosed entries, the complement bound from sealed
kernel bounds, no `native_decide`) is the next step.

## NODES
RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff, RH_Hammer_WidenTwo_weilForm_two_fourier,
RH_ArchEnclosure_archKernel_mono (context only; no statement edited).
