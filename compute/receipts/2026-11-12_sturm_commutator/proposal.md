# sturm_commutator — proposal (registered 2026-11-12, before any computation)

Context (`intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md`, "Shells and harmonics" and "Measured … prolate_harmonics"): the
lowest states of the door's Weil form order like Sturm–Liouville eigenfunctions (even, odd alternating; `n` nodes in the gap) and
their transforms correlate with prolate spheroidal functions, but the band that fits best drifts with the level. A form that
commutes with a second-order operator shares its eigenfunctions; this run asks whether the door's form nearly commutes with a
prolate operator `P_c`, `c` fitted per level, against controls. It proves nothing.

## Objects (fixed before the run)
* The form: `door_ground_states`' `F_even = M + 2ccᵀ`, `F_odd = M − 2ssᵀ` (its proposal, 4d5e9ed4), rebuilt with that script's
  functions unchanged (`level_par`, `form_M`, `eig_low`; the caches `.lake/breathing/cache64.json`, `.lake/door/cache_odd64.json`),
  `J = 64`, `dps = 70`, `N = 360`, on rung 1 (`ζ`) and rung 2 (`ℚ(i)`).
* Levels: every fifth level of `door_ground_states`' grids: rung 1 `x = 1.5 + 0.0625 k`, `k = 0 … 40` (41 levels); rung 2
  `x = 2 + 0.25 k`, `k = 0 … 72` (73 levels). `L`: the levels with `aγ₁ ≥ 4` (rung 1 `x ≥ 1.8125`, 36 levels; rung 2 `x ≥ 4`, 65
  levels), as in `prolate_harmonics`; `a = ½ log x`, `γ₁ = 14.134725…` (rung 1), `6.020948…` (rung 2).
* The basis, orthonormal in `L²[−a, a]`: `e_n(w) = √((2n + 1)/(2a)) P_n(w/a)`, `n = 2i + p`, `i < J`, `p` the parity. The Gram
  matrix of the stored basis is `diag(2a/(2n + 1))`, so `F̃ = D F D`, `D = diag(√((2n + 1)/(2a)))`, and a `G`-normalised eigenvector
  `v` has orthonormal coordinates `y_i = √(2a/(2n + 1)) v_i`.
* The prolate operator on the window: `P_c = −d/dw((a² − w²) d/dw) + (c/a)² w²` on `[−a, a]`; with `u = w/a` it is
  `−d/du((1 − u²) d/du) + c² u²`, which commutes with time-limiting to `[−a, a]` and band-limiting to `|τ| ≤ c/a` (`ĝ(τ) = ∫ g(w)
  e^{iτw} dw`). The sealed `RH.Thesis.CC.Prolate.prolateOp l` (`(x² − l²) f'' + 2x f' + (2πlx)² f`) is `P_c` at `l = a`, `c = 2πa²`.
  In the basis above `P̃_c = diag(n(n + 1)) + c² U`, `U` the exact compression of `u²`: `U_nn = (2n² + 2n − 1)/((2n − 1)(2n + 3))`,
  `U_{n,n+2} = (n + 1)(n + 2)/((2n + 3)√((2n + 1)(2n + 5)))` (tridiagonal in each parity sub-basis). The band of a fitted `c` is
  `Ω = c/a`, reported in units of `γ₁`.
* The relative commutator on the leading block of size `B` (the polynomials of degree `< 2B` of the sector):
  `ρ_B(X, c) = ‖[X̃, P̃_c]_{<B}‖_F / (‖(X̃_{<B})°‖_F ‖(P̃_c,<B)°‖_F)`, where `[X̃, P̃_c]` is the `J × J` commutator, `_{<B}` its leading
  `B × B` block, `°` the traceless part (`Y − (tr Y/B) I`). Since `P̃_c` is tridiagonal in the sector, the block is exact for every
  `B ≤ J − 1` (it never uses the truncation corner). Measured at `B = 16` (registered), and `B = 8`, `B = J − 1 = 63` (reported).
* The fit: `c*(X)` minimises `ρ₁₆(X_even, c)² + ρ₁₆(X_odd, c)²` over `c ∈ [0, 40]` (grid step 0.05, then a bounded refinement);
  one `c` for both sectors, since `P_c` preserves parity. The per-sector minimisers are reported.
* Overlaps: `φ_k` the `k`-th lowest eigenvector of `F̃` in a sector (`k = 0 … 3`, from `eig_low` at `dps = 70`), `ψ_k(c)` the `k`-th
  lowest eigenvector of `P̃_c` in that sector; `o_k(c) = |⟨φ_k, ψ_k(c)⟩|`. `c_o*` maximises `o_0² + o_1²` summed over both sectors (the
  four lowest states) over the same range. Reported beside it: `o_k` at `c*` and at `aγ₁`; the subspace overlap `σ_min(Φ₂ᵀ Ψ₂)`.
* Controls for the comparison (each with its own fitted `c`):
  * `R` (spectrum kept, structure destroyed): `Q diag(eig F̃) Qᵀ`, `Q` Haar-random orthogonal (numpy `default_rng`, seeds 0–3 per
    sector and level); the median of the four `ρ₁₆`.
  * `S` (the prime comb scrambled): the same form with each comb term's position `log m` replaced by `U · log x`, `U` uniform on
    `(0, 1)` (seeded by rung, level and draw), its weight (`Λ(m)/√m`; rung 2 `(1 + χ₋₄(m)) Λ(m)/√m`) kept; three draws, the median.
  * `A` (reported): the archimedean part and the pole term, no comb.

## Disclosure (searched: `git grep` for prolate / commutator / Sturm in `LIVE_PROOF.md`, `compute/`, `intake/raw/`)
Seen before: `door_ground_states` (the eigenvalues and eigenvectors of `F` at every level of both grids; the parity order of the
low states; their transform zeros); `prolate_harmonics` (the transforms of the four lowest states correlate `≥ 0.98` with
`S_n(aΩ, τ/Ω)` inside `|τ| < 0.98γ₁` at `Ω = γ₁`; the best band `Ω*₀` rises with the level, `ζ` 0.85 → 1.26 `γ₁`, `ℚ(i)` 0.80 →
1.35 `γ₁`); `2026-10-30_ground_state` (the band pencil's ground state; the Connes–Consani–Moscovici prolate observation, named
there); the sealed `RH.Thesis.CC.Prolate` lemmas (`prolateOp_sym_interval`: `P_c` commutes with time-limiting; `fourier_prolateOp`:
with the Fourier transform), from `intake/raw/plans_2026-10-31/connes_consani/`. Not seen: any commutator of `F` with a differential
operator; the `L²[−a, a]` overlaps of `F`'s eigenvectors with prolate functions (`prolate_harmonics` compared transforms inside the
gap only); the scrambled-comb form; any `c` fit.
Expected before the run (reasoning, not data): at high Legendre degree any convolution form on the window is close to diagonal, so
`ρ₆₃` is expected to be small for `F`, `S` and `A` alike; that is why the registered measure is the block `B = 16`, where the low
states live (prolate functions with `c ≤ 10` need degree `≲ 30`).

## HYPOTHESIS
* **HC** (near commutation): on each rung, at no fewer than 90% of the levels of `L`, in both sectors, `ρ₁₆(F, c*) ≤ 0.1` and
  `ρ₁₆(F, c*) ≤ ¼ ρ₁₆(R)`.
* **HS** (special to the primes): on each rung, at no fewer than 90% of the levels of `L`, in both sectors,
  `ρ₁₆(F, c*) ≤ ½ ρ₁₆(S)`.
* **HO** (shared eigenvectors, one `c`): on each rung, at no fewer than 90% of the levels of `L`, `o_0(c_o*) ≥ 0.99` and
  `o_1(c_o*) ≥ 0.99` in both sectors.

## WHAT WOULD REFUTE IT
* **RC**: on some rung, in some sector, at 50% or more of the levels of `L`, `ρ₁₆(F, c*) > 0.3` or `ρ₁₆(F, c*) ≥ ½ ρ₁₆(R)`.
* **RS**: on some rung, in some sector, at 50% or more of the levels of `L`, `ρ₁₆(F, c*) ≥ ρ₁₆(S)`.
* **RO**: on some rung, at 10% or more of the levels of `L`, `o_0(c_o*) < 0.9` or `o_1(c_o*) < 0.9` in some sector.

## Verdict rule (three parts; any failed control makes every part inconclusive)
* Part C: positive if HC; negative if RC; inconclusive otherwise.
* Part S: positive if HS; negative if RS; inconclusive otherwise.
* Part O: positive if HO; negative if RO; inconclusive otherwise.
* Reported with no verdict: `ρ₈`, `ρ₆₃` for `F`, `R`, `S`, `A`; `ρ₁₆(F, 0)` (the Legendre operator alone) and `ρ₁₆(F, aγ₁)`;
  `ρ₁₆(A)`; the bands `c*/(aγ₁)`, `c_o*/(aγ₁)`, the per-sector minimisers, beside `prolate_harmonics`' `Ω*₀/γ₁` at the same levels;
  `o_2`, `o_3`; the levels outside `L`.

## Controls
* C1 (reproduction): the four lowest eigenvalues of each sector equal `door_ground_states`' stored values (40 digits) to relative
  `10⁻³⁰` at every computed level, and the eigenvectors its stored ones to `10⁻¹⁰` (up to sign).
* C2 (`J = 64` against `J = 80`, caches `.lake/breathing/cache80.json`, `.lake/door/cache_odd80.json`) at rung 1 `x ∈ {2, 3, 4}`,
  rung 2 `x ∈ {5, 10, 15, 20}`: `ρ₁₆(F, c)` at the `J = 64` `c*` to relative `10⁻⁸` (the block does not depend on `J`); `o_0, o_1`
  at `c_o*` to `10⁻³`; `c_o*` to relative `2·10⁻²`.
* C3 (an exactly commuting pair through the same code): the time–band-limiting operator `B_Ω` (`(B_Ω)_{nm} = (1/2π) ∫_{−Ω}^{Ω}
  ê_n(τ) ê_m(τ)* dτ`, `ê_n(τ) = √((2n + 1)/(2a)) · 2a iⁿ j_n(aτ)`, Gauss–Legendre in `τ`, 300 nodes) at `Ω = γ₁`, rung 1 `x = 3` and
  rung 2 `x = 10`, both sectors: `ρ₁₆(B_Ω, aγ₁) ≤ 10⁻⁸` and `ρ₆₃ ≤ 10⁻⁸`, and the fit returns `c* = aγ₁` to relative `10⁻⁴`.
* C4: `P̃_c`'s eigenvalues against `scipy.special.pro_cv(0, n, c)` at `c = 3, 6, 9`, `n ≤ 5`, to relative `10⁻⁸`.
* C5: the scramble code with the true positions reproduces the true comb matrix to relative `10⁻⁵⁰` (one level per rung).

## NODES
None in the DAG. Context: intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states` (its H2, H3); sealed
`RH.Thesis.CC.Prolate.prolateOp`, `prolateOp_sym_interval`, `fourier_prolateOp`; open `RH.Thesis.CC.Skel.sonin_trace_identity`.
No statement edited.

## Amendment (2026-11-12, committed before any computation of `F`, `R`, `S` or `A`; after a smoke test of control C3 alone)
The smoke test of the `checks` stage (C3, C4 only; the band-limiting operator, not the door's form) passed: `ρ₁₆(B_γ₁, aγ₁) ≤ 3.2·10⁻¹⁰`,
`ρ₆₃ ≤ 8·10⁻¹²`, the fit `c* = aγ₁` to `8·10⁻¹⁰`, C4 `4·10⁻¹⁵`. It also gave `ρ₁₆(B_γ₁, c = 0) = 0.0093` (rung 1, `x = 3`) and `0.0072`
(rung 2, `x = 10`): with this normalisation an operator that does not commute with the Legendre operator scores below `0.01`, so
the absolute threshold `0.1` of HC does not by itself separate commuting from non-commuting. Added here (HC, HS, HO and their
refutations unchanged):
* The gain `η(X) = ρ₁₆(X, c*)/ρ₁₆(X, 0)`: the share of `[X, L]` (`L` the Legendre operator, `c = 0`) left after the prolate term;
  `η(B_Ω) = 0`.
* **HG**: on each rung, at no fewer than 90% of the levels of `L`, in both sectors, `η(F) ≤ 0.1`.
* **RG**: on some rung, in some sector, at 50% or more of the levels of `L`, `η(F) ≥ 0.5`.
* Part G: positive if HG; negative if RG; inconclusive otherwise; any failed control makes it inconclusive. Reported beside it:
  `η` for `R`, `S`, `A`.
