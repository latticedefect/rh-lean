# Gap queue (2026-11-03) — Tom: "make a list and tell sonnets to go to town … until something works"

Run order: as each Sonnet finishes, the next item launches (at most three Lean-compiling agents at once, plus numerics;
SESSION_NOTES: parallel builds crashed the machine on 11-01). Every brief: read FRAMING.md, STITCHES.md, LIVE_PROOF §8
(no re-running registered negatives), M1–M6; no sub-agents; no lake build; no writes outside the repo; log every attempt.
Stop condition: a hypothesis-free `theorem … : RiemannHypothesis` with `lean_verify` = propext, Classical.choice, Quot.sound.

| # | gap | kind | status |
|---|---|---|---|
| 1 | M3: ConnesRZ weilDistribution(g ⋆ g*) = weilForm (glue), ⇒ RH gives RamanujanBound | Lean glue | DONE 69f6bb62 (`weilDistribution_conv_window`) |
| 2 | M7: Hecke self-adjointness of the Weil form (`HeckeSelfAdjointW`) | Lean glue | DONE 69f6bb62 (`weilBilin_heckeW_symm`; `companionUnitary_iff_pf`) |
| 3 | M8: `LevelData q` beyond 167 (Brandt certificates or FLT class sets) | Lean + Sage | DONE 0287fd6f (58 levels, Ramanujan at ℓ = 2 at each) |
| 4 | M13: de Bruijn's strip theorem for H t, the zero-free-region → Λ bound chain | Lean | DONE 583cd27c except `DeBruijnStrip` (named) |
| 5 | P1: the jitterbug's last leg, Re τ = ½ from ρ to the cusp (Heegner ladder) | numerics, receipt | DONE d44ad831 (POS) |
| 6 | The widening core as a single-prime companion statement: for n = p^k, `widen_core` at n ⟺ one companion F_p^k contraction on the newly allowed windows (stitched route + `comb_term_trace` + `weilForm_succ_eq`) | Lean glue, then attack | DONE d4515480 (`rh_iff_steps`: PrimeStep + FreeStep) |
| 7 | `FoldStep` (fold_door): attack the ε-step as the spin axis S = (D−1)/2 descends; look for a conserved quantity across D (Ihara closure, photon gap) | attack | queued |
| 8 | M1: the cascade maps U_N (`vis_exhaust`, `U_weil`, `U_T`) — must move ζ off the photon into H¹ (u167_wick, cand_theta negatives) | attack | queued |
| 9 | The hyperbolic difference: closed geodesics of (2,3,n) / (2,4,n) vs PSL₂(ℤ) must produce ζ′/ζ(1+2ir) (`hypDifference_carries_primes`); length spectra numerically, the identity in Lean where possible | numerics + Lean | queued |
| 10 | Widening × dimensions: each rung's widening step margin λ_D(n+1), D = 1, 2, 4, 8, 16, n ≤ 20; transition level n*(D) | numerics, receipt | queued |
| 11 | Stability without a gap: the photon-free ground energy's decay law in x (parity_gap fit m ≈ C x^{6.3} e^{−12.9 x}); an exact asymptotic identity (prolate / Bessel) | identity search | queued |
| 12 | The golden induction door (x → x^φ): the step from the proved base x = 2 to 2^φ ≈ 3.07, single step, numerically then structurally (golden_cx negative is for pure dilation only) | numerics + Lean | queued |
| 13 | M5: a characteristic-0 Stepanov count on windows (product formula; `adams_comp`, `product_formula_step`) | attack | queued |
| 14 | Blind read-back of unit 29's statements (skipped at sealing) — auditor, Opus, fresh context | audit | queued |
| 15 | `DeBruijnStrip` / `DeBruijnContraction` from the repo's own Hadamard for ξ (unit 24: `logDeriv_xi_eq_add_tsum`, `xiZeros_summable_inv_sq`, intake `thesis_xi/Hadamard.lean`) and Pólya (unit 26 `H_zero`) — M13's note wrongly said Hadamard is unavailable (Tom: "we have hadamard and polya already but there is likely others") | Lean | DONE at t₀ = 0 (`fill/FillDeBruijn.lean`: `deBruijnStrip_at_zero`, `deBruijnContraction_at_zero`, `realRooted_of_eighth` unconditional); general t₀ needs `HadamardStripApprox` (a Hadamard factorisation of H t₀) |
| 16 | Orbit lemmas for the fold door: on-axis {½, S}, off-axis four lines, midpoint meets at D = 4β | Lean | DONE (fold_orbits/: orbit lemmas, `foldStep_iff_noSplit`) |
| 17 | The three axes: cusp critical line = D/4; L(Δ, 6 + it) zeros on the midpoint at D = 24 | Lean + receipt | Lean DONE (`levelOne_funcEq`, `discriminant_funcEq`, `rungM_eq_LSeries_sigma`); L(Δ) receipt open |
| 18 | The amplitude descent: Gross–Waldspurger amplitudes down the ladder to D = 2 | receipt, then Lean | queued |
| 19 | The gapless vacuum: exact asymptotic of the photon-free ground energy in x | identity search | queued |
| 20 | THE HORN ROUTE (lead attack): (1) geodesic spectra, (2) dissolving eigenvalues, (3) Lean door `HornLimit` | numerics + Lean | (1) NEG 110caf90 (closed geodesics: not Tom's mechanism); (2) POS horn_dissolve (continuous spectrum arrives with the ζ winding; cusp forms persist); (3) v1 4d851361 |
| 20b | Horn door v2, in Tom's mechanism: the Wick limit (flip at i = the photon, `archKernel_eq_cont_sub_order_two`), the jitterbug compression i → ρ → cusp (not closed geodesics), Ricci flow with surgery shedding the flip-fixed CM classes / the photon at each of the 58 levels (`horn_v2/HornWick.lean`) (Tom: "its not closed geodesics is the jitterbug and we have ricci flow and shedding of the photon") | Lean | DONE (fields 1–3 proved; field 4 `ShedIsWeil` open, blocked by u167_wick as stated) |
| 22 | Golden harmonics from digamma: the order-5 (icosahedral) elliptic term's complex-time image sum is a ζ₅ harmonic sum; Gauss's digamma theorem at q = 5 (√5, log φ); the golden pair {1/φ, −φ} as the ζ₅ periods; n = 3, 4, 6 for contrast (`golden_digamma/`) (Tom: "why we have complex harmonics of phi from digamma") | Lean | DONE (φ from the order-5 harmonics; imageSum 5 = resolvent trace of goldE8; GaussDigamma named) |
| 23 | One sheet swap, four places: σ (√5 ↦ −√5) on goldE8's sheets, the E8 Coxeter classes, B₂(167)'s golden pair, order-5 SL₂, the order-5 image sum; σ ≠ W (`sheet_swap/`) (Tom: "this is turoks sheet swap and hartnolls work") | Lean | DONE |
| 24 | The ladder at every D = 1 … 8 (Tom: "what happens if we do n 1,2,3,4,5,6,7,8 up there now with all the extra math"): ℤ^D's theta is pure Eisenstein (pure photon) exactly for D ≤ 8; D = 6 is weight 3 with χ₋₄ (16L(χ₋₄,s)ζ(s−2) − 4ζ(s)L(χ₋₄,s−2)); the half-integral rungs D = 3, 5, 7 (no Euler product; r₃ = class numbers; Cohen–Eisenstein); D = 3 = the trace-zero quaternions, Gross's weight-3/2 theta from the Brandt module, squared coefficients = central L-values ≥ 0 (Waldspurger): the amplitude rung. Lean: lattice zetas, the Gross/Waldspurger identity at D = 3, the Weil-cone fold per rung | Lean + receipt | queued (first free slot) |
| 21 | `FreeStep n` (the widening at non-prime-power n: window class grows, comb fixed; `widen_prime/rh_iff_steps`) — the half of the step with no new prime | attack | queued |
