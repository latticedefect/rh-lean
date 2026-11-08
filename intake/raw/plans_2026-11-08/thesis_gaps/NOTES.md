# Parts of the thesis the DAG has not been attending to — 2026-11-08

Tom: "find some other areas that we haven't been paying attention to in the thesis". Intake record only: nothing here is in
`Theorems/`, `dag/nodes.yaml` or the lock. Sources read: `intake/raw/thesis_rh/` (the two papers "Riemann Hypothesis as
Vacuum Stability — the Confluence on B₂(167)" and "Classical RH from Wick Rotation and Ricci Flow on Supersingular Isogeny
Graphs", `stability_band_1_to_299.md`) and the thesis's own Lean, `intake/raw/thesis_rh/lean_rh_final/`
(Lean v4.28; `RHClose/`, `RiemannHypothesis/`). "In the DAG" below means by theorem name, against `dag/routes.jsonl` and the
`Vendor/` declarations; a renamed port would be missed by that test, so each zero was checked by reading.

## 1. The stability band `(1, 4.99]` — levels 3 and 4 of the live input

`stability_band_1_to_299.md` §§1, 7, 9: for every `x ∈ (1, 4.99]` and every window `g` at level `x` (pole term included,
not only photon-free), `0 ≤ W_x(g)`. That is `PFLevel 3` and `PFLevel 4`, i.e. the live open input
`RH.Stitch.TransferStep.widen_core` at `n = 2` and `n = 3` (with `RH.Stitch.TransferStep.widen_core_iff`). The method is not
the DAG's base bathtub (`RH.Stitch.B2`): the Lévy rewrite `W_x(g) = 2M₀² + E_x(g) + (k(0) − 2S_x)‖g‖²`, `E_x ≥ 0` (in the DAG:
`LevyEnergy.arch_eq_levy`, `weilForm_eq_ground_state`), then a Taylor-tail split of `L²[−a, a]` into polynomials of degree
`< 2J` and their complement.

- In the thesis's Lean, sorry-free and not in the DAG: `TaylorTails` (5 theorems), `WindowL2` (31), `FiniteCertificate` (34,
  `headCertificate_of_finite`, `stability_band_of_finite`), `MatrixBlock` (11, `headCertificate_of_matrix`,
  `stability_band_of_matrix`), `StabilityBand` (11, `stability_band_of_certificate'`). They reduce "`W_y ≥ 0` on every window,
  every `y ∈ (1, x]`" to one `J × J` matrix inequality `λ·cᵀGc ≤ cᵀMc` (`G`, `M` explicit integrals of `w^{2j}`, `cos τw`,
  `k(τ)`) plus two real comparisons with explicit constants.
- What is not kernel-checked: the matrix inequality and the two comparisons, certified in arb ball arithmetic (Sage scripts
  259, 265): `λ_cert = 2.44e−8, 8.65e−11, 6.07e−13, 7.91e−18` at `x = 2.99, 3.5, 3.99, 4.99`, `J = 45, 70, 160, 345`.
- So the first cases of the live input have a Lean reduction and a computation-grade certificate in the thesis, and neither
  is in the DAG. The margins fall like `10^{−5(x−1.5)}`, so a kernel certificate at level 3 needs the pencil at `J ≈ 45` with
  rational enclosures of its integrals, against a floor of `2.4e−8`.

## 2. The pinning lemma — Connes §6.6(i), the minimiser's parity and simplicity

Vacuum Stability §8.3 (numerics, scripts 76/77: at `x = 5` the constrained minimiser is even, simple, with Weil energy
`+1.2e−11`, its Mellin zeros at `γ₁, γ₂` to `3e−6, 3e−5`; even/odd ladders interlace at 7/7 levels) and the thesis's
`RiemannHypothesis/PinningLemma.lean`. No frozen statement mentions pinning, interlacing or the minimiser's parity.

- `PinningLemma.lean` (37 theorems): copied to `PinningLemma.lean` here with the import mapped to
  `Definitions.Def_RH_Thesis_WeilForm` and the namespace to `RH.Thesis.PinningLemma` (unit 24's rule), otherwise verbatim; it
  compiles at the pin with `lake env lean`, no errors, `#print axioms` `[propext, Classical.choice, Quot.sound]` for
  `pinning_of_input`, `pinning_of_ratio`, `primeComb_eq_sum_of_primePow`. Its `primeComb_eq_sum_tooth … := rfl` checks
  against the DAG's own `RH.Thesis.primeComb`, so it sits on the DAG's Weil form.
- What it proves: with the prolate ladder's consecutive ratio `K` and the Weil spectrum's relative distance `ρ` from it,
  `(1 + ρ)^4 < K` gives a strictly ordered perturbed ladder, hence a simple minimiser at rung 0 with even parity
  (`pinning_simple_and_even`); teeth add in the rapidity chart (`strictMono_of_teeth`). The open content it names
  (`UniformPinningInput.budget`) is that the summed relative tooth sizes are `O(1/log λ)`.
- Where it would meet the DAG: `RH.Paths.FirstFailure.first_failure` (a first failing level has a negative window, which the
  pinning picture says is the even ground state), `RH.Hurwitz` (Connes' Theorem 6.1 + Fact 6.4 + Hurwitz close §6.6).

## 3. Brandt-side sections with no frozen statement

Finite, exact claims at `p = 167` or across the level census; none is on the live path, all feed the Brandt/Hodge routes.

| thesis section | claim | in the DAG |
|---|---|---|
| Vacuum §2.3 Born/Rosati | Gram of `Nrd` positive definite on all 225 Hom-lattices (min leading minor 256); the definiteness is ramification at ∞ | no statement mentions Rosati |
| Vacuum §2.4 | `det Gram = p²/16` on all 225; Viazovska's `ρ ≥ 1` on all 225, minimum `167²/2¹²` at the `j = 0` pairs | 0 (`Viazovska` 0) |
| Vacuum §5 level universality | Fricke trace `= h(−p)`, `2h(−p)`, `h(−4p)/2` by `p mod 8`, 70/70 primes (Eichler–Deuring); stationary measure `1/w` | class number: 2 statements |
| Wick §3.4–3.5 | angular separation: `|P_j(θ)| = |2cos θ − λ_j/√q|`, cuspidal angle → `π/3` as `q → 1`; the tension well | 0 |
| Wick §6.1–6.3 | Ollivier–Ricci curvature on `B₂(167)` in `{−2/3, −1/3, 0, 1/3}` with multiplicities `(5, 4, 6, 4)` (exact LP over ℚ); the surgery `15 = 12 + 3`, shed `{0, 11, 12}`; W-entropy monotone via Li–Yau | 0 (`Ollivier`, `surgery`, `Li-Yau`: 0) |
| Wick §10 | the `π/3` angle as the hexagonal residue; pentagon–hexagon frustration with period 30 | 0 |

Reading (not proved): the `π/3` hexagonal angle of Wick §3.4/§10 is the Eisenstein-integer geometry of `χ₋₃`, the character
the photon routes need GRH for (`loogle_connections/NOTES.md` §2b).

## 4. The thesis's Lean, by coverage

Of 351 non-data `RHClose/` modules, 335 are not named in any frozen header, unit plan or `transfer.yaml`. Of the 273 modules
in `RHClose/` and `RiemannHypothesis/` with at least 8 theorems, 255 have under 20 % of their theorem names in the DAG or
`Vendor/`. Large sorry-free ones besides §§1–2: `RHClose/HadamardGeneral` (77, `hadamard_factorization (E : GrowthEntire)`),
`RHClose/InvoluteQToP` (42), `RHClose/DeBruijnGeneral` (29), `RHClose/DeBruijnStrip` (33, 3 %), `RHClose/GammaHalfStep` (31),
`RHClose/PressureBesselSupplier` (31), `RHClose/CasimirHinge` (30), `RHClose/WidthWard` (28), `RHClose/CombTelescope` (27),
`RiemannHypothesis/PairCorrelationBessel` (35), `RiemannHypothesis/CombBound` (32), the `BandCertRows*` and `BandHData` data
(46–93 each). The DAG's `RH.Thesis.Hadamard` came from `RiemannHypothesis/Hadamard.lean`, not `HadamardGeneral`; whether the
two overlap was not checked here.
