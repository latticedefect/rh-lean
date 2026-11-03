# Framing: the proof, what we have, what is open, and the candidate solutions (2026-11-03)

Tom: "review the proof and the open section … carefully … understand the proof, everything we have and the potential
solutions … frame them then carefully hand off to sonnet". Written by the planner (Opus) after reading, in full:
`docs/ARCHITECTURE.md`, `docs/SWARM.md`, `LIVE_PROOF.md` §0–0.5, §4, §8 (2026-10-30 → 2026-11-03), the hints register
(`dag/plans/2026-10-26_hints_register.md` A0, B, C), the blueprint chapters c00, c12, c20, c21, c30, the regenerated
`dag/graphs/dag.dot`, and the Lean files cited below. Every claim points at a file; nothing here is a status (Lean is
the only status).

## 1. The proof as it stands

* **Root.** `RH.riemann_hypothesis : RiemannHypothesis` (Mathlib's). Sealed reduction to the **one open leaf**
  `RH.zeta_ne_zero_of_half_lt_re` (ζ(s) ≠ 0 for Re s > ½). `lake build FinalCheck` lists `sorryAx` = that leaf.
* **Hub** (unit 14, sealed): leaf ⟺ Mathlib RH ⟺ thesis RH ⟺ Stability (W_x ≥ 0 on all windows) ⟺ photon-free
  positivity at every level (`PFLevel`) ⟺ the self-adjoint face.
* **The object.** Windows at level x: even g supported in [−½ log x, ½ log x]. Weil form
  `W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ ĝ(τ)² k(τ) dτ − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`,
  k(τ) = Re ψ(¼ + iτ/2) − log π, M₀ the pole moment (the photon), A_g the autocorrelation (`Def_RH_Thesis_WeilForm`).
* **The stitched route** (units 16, 22, sealed): photon-free positivity is **proved on 1 < x ≤ 2**
  (`photonFree_le_two`, certified margin +10.22; at x ≤ 2 the prime comb vanishes). RH ⟸ the **integer widening core**
  (`riemannHypothesis_of_widen_core`): for n ≥ 2, `PFLevel n` ⇒ W_n ≥ 0 on photon-free windows of level n + 1. By
  `widen_core_iff` the core at n is exactly `PFLevel (n+1)`: RH-strength, nothing weaker.
* **Six open statements** (dag.dot): the leaf; `goldenRH` (adds GRH χ₅); `riemannHypothesis_of_renormalized`,
  `riemannHypothesis_of_symmetricLevels` (conditional); Connes–Consani's `sonin_trace_identity`, `eps_form_bound`
  (their published Theorems 7, 11; not on the route).

## 2. Everything we have, grouped

* **Doors** (each proves the leaf / RH from one RH-strength hypothesis): representations (`definite_double` W = ‖Vg‖²,
  `square_plus_nonneg`, `krein_double` W = ‖Ag‖² − ‖K Ag‖² with ‖K‖ ≤ 1, `photon_double` one negative square ‖u‖ ≤ 1,
  `golden_fold` ‖K‖ ≤ φ⁻¹, the Hodge doors W = −B(Ug,Ug): `rh_iff_nonempty_hodgeRealisation`, `rh_of_natural(_even)`,
  `rh_of_cascadeBridge`); inductions (`base_and_transfer` / widening core, `golden_induction`); spectral (`HSP`,
  `transport`, `tower`); ConnesRZ `weilPositive_iff_mathlib_RH`; Pólya `rh_of_realRooted_near_zero`; Lee–Yang stages.
  **Common shape:** a contraction (ratio ≤ 1) that must hold uniformly while it saturates.
* **Finite positivity (proved):** level-167 Hodge model (`L167.BH_hodge`, by the Laplacian M ⪰ 0 only); Ramanujan /
  Ihara at 41, 83, 167 by certificate; Hodge index at every level by Perron–Frobenius and Ramanujan at every level
  conditional on `EichlerCorrespondence` (`es_tower/`); E8 Hodge index U ⊕ E8(−1) (signature (1,9)); Weil RH for curves
  (`weil_conjectures_curves`, Bombieri–Stepanov, P2M); Bolza / Klein point counts with |α| = √p checked (`rh_curves/`).
* **The arithmetic Frobenius, on the doubled space** (unit 10, sealed, `FrobeniusTrace`): companion F_p = [[T_p, −p],[1, 0]]
  on H ⊕ H; `frobenius_sq` F_p² = T_p F_p − p (Eichler–Shimura as Cayley–Hamilton); `trace_frobenius_pow`
  Tr F_p^k = α^k + ᾱ^k; `frobSeries_eq` the trace series is the log-derivative of the Euler product; the photon
  companion has charpoly (X − 1)(X − p) (`photon_frobenius_charpoly`): ζ(s)ζ(s−1) on the photon, non-unitary by √p.
* **The lattice ladder** (unit 29, sealed): D = 1, 2, 4, 8, 16, each "RH ⟺ the lattice's spectrum lies on its lines"
  (normalised 1/D, 1 − 1/D; E8 at 1/8, 7/8; Tom's Myers–Perry (D−1)/2 spin axes, 7/2 at D = 8; merged at D = 2).
* **The archimedean side** (units 25–30): throat 1/√cosh (in every dimension); Heisenberg ln|x| + ln|p| via Tate
  (`BKHeisenberg`); Lévy/Turok tower; k(0) = ψ(¼) − log π; even + odd Heisenberg kernels (`LPMargin.arch_split`).
* **Tonight's theorems (intake, pure trio):** `ellipticKernel_limit` and `ellipticKernel_imageSum_sinh`
  (`triangle_trace/EllipticLimit.lean`: the order-n elliptic term of the (2,3,n) ladder → −(1/π)Re Γ_ℂ′/Γ_ℂ(½ + ir), and at
  finite n it is the thermal correlator at the complex times x + 2πik/n on the β = 2π circle); `StepanovChase.lean`
  (the curves proof's char-p engine lemma is false in char 0; Adams ψ^p lifts Frobenius and keeps the collapse mod p).
* **Measured structure (receipts):** `photon_index` (ζ's form = Pontryagin Π₁ + photon square: one Wick-rotated
  direction), `ground_state` (ground state's Fourier zeros sit on ζ's zeros), `edge_scan` / `jitterbug` (positivity
  only at the arithmetic prime weights / lattice angles), `parity_gap` (even positivity ⟺ ⟨c, A₀⁻¹c⟩ ≤ −½, margin
  1 + 2R₊ = 1.2e−3 at x = 2 → 5.3e−23 at x = 6), `widen_budget` (the step's whole content is μ₁(A₀) ≥ 0).
* **Negatives that bound the search** (§8): the lattice/theta side gives Λ, Weil needs Λ′/Λ (fold, shift, magic window);
  ζ lives on the photon / Eisenstein part at every level (Eichler; `u167_wick`); Lax–Phillips is von Koch; positive
  doubles from Brandt vectors (`cand_theta`); single finite levels cap the rank (≤ 9 at E8, ≤ 14 at 167); widening
  energy budgets have no slack (`widen_budget`).

## 3. What is open, exactly

One inequality, in any of its sealed forms: photon-free positivity at every level, equivalently the widening core,
equivalently a natural Hodge realisation. Every finite positive object we have either lacks ζ's primes or carries ζ only
on the photon; every object carrying ζ's primes is not positive by construction; limits do not help because the margin
→ 0 and the level forms do not converge to W (`link5`).

## 4. Candidate solutions (framed)

Each: the precise target · what we already have · what blocks · the first concrete step. Hints that bear on each are
from the register (H-numbers).

**A. The widening core in complex time (the stitched route's one hole).** Target: a sign certificate for the step
n → n+1, i.e. for μ₁(A₀) ≥ 0 / 1 + 2R₊ ≤ 0 at level n + 1, the way Viazovska's `FG_inequality_1` certifies 1 + X/Y > 0
at the cusp. Have: the margin data (`parity_gap`), Viazovska's ratio structure |X/Y| < 1 (ported Lean, `Defs.lean`),
the thermal image sum. Blocks: the margin is log-concave in x and log x (no Bernstein certificate there); the right
variable is complex time (Tom, H7) — unidentified. First step: express 1 + 2R₊(x) through the image-sum kernel on the
β = 2π circle and test sign-definiteness of its expansion coefficients. Bears on H7, H59, H86.

**B. A `krein_double` for W from the thermal circle (Viazovska's shape).** Target: W = ‖Ag‖² − ‖K Ag‖² with A from the
β = 2π image sum (archimedean, positive) and K carrying the primes, ‖K‖ ≤ 1 with a sign-definite expansion in
q = e^{−2πt}. Have: `ellipticKernel_imageSum_sinh`, the door, Viazovska's certificate pattern. Blocks: the primes have
never fit a positive q-series. First step: write the prime comb as an operator on the image-sum space and compute ‖K‖ on
small window spans. Bears on H88 (reflection positivity, the "Wilson action").

**C. The global companion Frobenius on doubled windows (Tom: "we have charpoly … figure out f").** Target: one operator f
on windows ⊕ windows with (1) f² = T f − (scaling) for every prime at once (the companion relation over the dilation
flow), (2) its trace series = ζ's prime comb, so W is its Lefschetz trace, (3) f/√scaling unitary on the photon-free
part (the RH statement). Have: `frobenius_sq`, `trace_frobenius_pow`, `frobSeries_eq` per level and prime;
`heckeW p g = √p (g(w + log p) + g(w − log p))` with photon eigenvalue p + 1 (NaturalHodge). Blocks: the sealed companion
is per (level, prime); nobody has assembled it over the flow on windows. First step (Lean): define f on windows ⊕ windows
from heckeW and prove (1) and (2); state (3) as one named proposition, and prove (3) ⟺ PhotonFreePositivity.

**D. A characteristic-0 Stepanov (the curves proof transferred).** Target: replace the one false lemma
(`hasseDeriv_X_pow_card_eq_zero`) by the product formula: an auxiliary object whose values at prime scales are integers
divisible by p^ℓ (from the Adams collapse) and archimedean-small (Arakelov Riemann–Roch, `riemannroch/arakelov_rr`), hence
zero (Siegel's lemma / Bombieri–Pila determinant method). Have: `StepanovChase.lean`, Riemann–Roch for Spec ℤ, the
Stepanov proof in Lean. Blocks: no auxiliary object for windows with integrality at prime scales is known. First step:
read `riemannroch/` and the Stepanov count (`stepanov_locus_card_le`, `stepanov_dimension_count`) and write the Spec ℤ
statement of the count with its integrality hypothesis.

**E. The cascade bridge U_N (Tom's theory).** Target: `CascadeBridge` (U_weil: W = −B∘U on photon-free windows, into a
growing tower of natural Hodge levels). Have: every field but U; levels at every prime via `LevelData.toCascadeLevel`
given Brandt data. Blocks: by Eichler ζ is the Eisenstein (photon) part of every level; U must move ζ's data into the
cusp / H¹ part (`u167_wick`: Hecke intertwining exact only on the photon). First step: only after C — the companion f
would supply the Hecke compatibility U must carry.

**F. The (2,3,n) ladder's spectral side (Gabriel's horn).** Target: how the (2,3,n) eigenvalue counts (compact, Laplacian
≥ 0) approach PSL₂(ℤ)'s continuous spectrum and the scattering phase φ′/φ as n → ∞. Have: the elliptic limit theorem
(exact), the order-2 and order-3 corners (where E₆ and Θ_E8 = E₄ vanish), BKModular. Blocks: (2,3,n) is arithmetic
(has Hecke operators) only for Takeuchi's finitely many n, so the primes may never appear on the finite rungs. First step
(identity, Lean): the full geometric side of the trace formula for (2,3,n) (identity term with area 2π(1/6 − 1/n), the
order-2, order-3 and order-n elliptic terms) minus PSL₂(ℤ)'s geometric side, as n → ∞: the exact remainder the spectral
accumulation must produce.

## 5. Hand-off (this round)

C and F are identity/Lean tasks (M1, M2) with a definite first step; they go to Sonnets now. A, B, D need the planner's
next pass (A and B share the image-sum machinery; D needs `riemannroch/` read in full). E waits on C.
