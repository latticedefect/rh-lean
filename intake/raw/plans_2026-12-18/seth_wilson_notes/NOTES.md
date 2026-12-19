# seth_wilson_notes (2026-12-18)

Tom, 2026-12-18: "read these notes from seth.. is it already proved or what can we learn", "we have his repo anything
worth useing?", "so just look at recent branches".

- `paper/wilson_loops_2026-12-19.md` (repository root): the full write-up of what was proved from these notes, from
  the open half of the chain to the tensor geometry, with every statement's Lean name and what is not proved.
- `READING.md`: the reading. It has the verdict, every equation of the eight notes accounted for, his proof of the open
  Wilson-Hecke half mapped onto `RH.WilsonBessel` (with two Lean link tests that compile), and what his two live
  branches hold for us.
- `pdf/`: the eight notes (Seth Schultz, 15 December 2026). `Wilson-Hecke.pdf` is the one about rh-lean.
- `check_seth_notes.py` and `check_seth_notes.out`: a quick test of every checkable formula, 41 checks, all pass.
  Run with `sage -python check_seth_notes.py > check_seth_notes.out`.
- `ym_branch_a85548f47b/`: files read from his `yang-mills` branch at `a85548f47b` (fetched through the GitHub API, not
  cloned). They are not built and not in the tree.

**The Lean is in the tree** (Tom, 2026-12-19: "prove WilsonBelowEdgeFromThree with Seth's route or find useful
intergraion"): `Vendor/Whole/Dec18/SethWilsonNotes/WilsonEdgeODE.lean`, module
`Vendor.Whole.Dec18.SethWilsonNotes.WilsonEdgeODE`, namespace `RH.WilsonEdgeODE`, 35 theorems and 8 definitions.
`Axioms.lean` here prints the axioms of every theorem into `axioms.out`: each is `[propext, Classical.choice, Quot.sound]`.

- `wilsonBelowEdgeFromThree` proves `RH.WilsonBessel.WilsonBelowEdgeFromThree`. `wilsonBelowEdge` proves
  `RH.WilsonHecke.WilsonBelowEdge`, through the door `wilsonBelowEdge_of_fromThree`.
- `wilson_sandwich` is the full chain `0 < W_k < H_k < W₁ᵏ` for `k ≥ 2`, through the door
  `sandwich_of_wilsonBelowEdge`.
- `wilson_lt_edge_couplingStar`: at `β*(q)`, `decayRatio k β* < a_k(2√q)/a_k(q + 1) < r1(β*)ᵏ`. This makes receipt
  `2026-12-14_hecke_angle_law`'s negative beyond spin ½ a theorem.

How Seth's route was built, and where it departs from his page 2:

- **Chebyshev bounds without roots.** Seth proves `m ≤ cU_m'/U_m ≤ m(m+2)/3` from the roots of `U_m`. Here `U_n`
  and `U_n'` are defined by their recursion (`cu`, `cv`). Both bounds follow by two-step inductions (`cu_L`, `cu_U`)
  from the identity `(n+1)U_{n+1} = (n+2)cU_n + (c²−1)U_n'` (`cu_K`) and `U_n ≥ 1` on `c ≥ 1`.
- **`r' ≥ 0` without a variance integral.** `m(x) = r1(x/2)`, `r1` is increasing (`r1_strictMono`), and Mathlib's
  `HasDerivAt.nonneg_of_monotone` gives `m' ≥ 0` (`pX_nonneg`).
- **No `arcosh`.** The edge is written along `x` as `(k+1)/U_k(1/m(x))` (`hX`). `U_k(cosh η) = boostChar k η`
  (`cu_cosh`) converts back at the end.
- **The comparison.** `Φ_k = x^{k+1}(J₁H_k − J_{k+1})` has derivative `Φ_{n+1}' = x^{n+2}J₁G_n + xΦ_n`
  (`hasDerivAt_phiX`), and `G_n ≥ 0` (`gX_nonneg`). `Φ₂ > 0` is `gW_pos` (`phiX_two_pos`). `Φ_k → 0` at `0⁺`
  (`tendsto_phiX`), so a positive derivative makes `Φ_k > 0` (`pos_of_deriv_pos`, `phiX_pos`). Only `m' ≥ 0` is
  needed, because strictness comes from `Φ₂ > 0`.

**Wilson loops** (Tom, 2026-12-19: "okay there is something here if we pull and connect wilson loops to the physics adn
the math"): `Vendor/Whole/Dec18/SethWilsonNotes/WilsonLoops.lean`, `RH.WilsonLoops`, 19 theorems, 7 definitions and
1 structure. Axioms are in the same `axioms.out`.

His 2D pieces were rebuilt on our objects; his tree was not imported. Everything goes through the SU(2) character
product formula on the class angle, `½∫₋₁¹ U_k(cos α cos β − t sin α sin β) dt = U_k(cos α)U_k(cos β)/(k+1)`
(`conjAvg_cu`). Its proof substitutes `t ↦ γ`, uses `U_k(cos γ) sin γ = sin((k+1)γ)`, and integrates the sine. It
makes the spin ratio of a composed class law multiplicative, hence the area law.

- **Wilson.** The `(n+1)`-fold composition of the one-link law has ratio `W_k(β)^{n+1}`, with tension `σ_k = −log W_k`.
- **At `β*(q)`.** `σ₁ = log((q+1)/(2√q))`, the trivial eigenvalue over the Ramanujan bound.
- **At every matched coupling.** `kσ₁ < −log H_k < σ_k`.
- **The Hecke angle law.** Its fundamental loops vanish (it is centre-blind), and its adjoint loops decay at `log(3q)`
  per plaquette, which is `RH.HeckeGauge.strip_gap`'s tension.

Not done:

- The conjugation average is the definition of composition here. That it is the angle law of `x·u y u⁻¹` (Archimedes
  on S²) and that a planar 2D Wilson loop in axial gauge is such a product (his `Toy2D` with a concrete SU(2) Haar
  measure) are not proved.

**The Brandt-graph join** (Tom, 2026-12-19: "Brandt-graph join"): `Vendor/Whole/Dec18/SethWilsonNotes/BrandtLoops.lean`,
`RH.BrandtLoops`, 23 theorems and 1 definition, on `RH.GapSurvival` (`heckeMat`, `heckeSeq`) and `RH.EsTower` (167).

- **The Hecke operators are Wilson-loop characters.** `heckeMat q T k` is `T_{q^k}`. Its recursion is the Chebyshev
  recursion scaled by `√q`, so on a Satake eigenvector (`λ = 2√q cos θ`) it acts by `q^{k/2} U_k(cos θ)`, the spin-`k/2`
  character. It acts on the vacuum by `q^{k/2} B_k(η)` and at the edge by `q^{k/2}(k+1)`.
- **Cusp modes against the 2D Wilson loops.** Every Ramanujan cusp mode is suppressed against the vacuum by at least
  `H_k`, since `|U_k| ≤ k+1`. That is strictly below the 2D Wilson fundamental area law `W₁(β*)ᵏ`, and the spin-`k/2`
  Wilson loop `W_k(β*)` is strictly below the edge.
- **Ihara's cycle weights, per mode.** `(1−αu)(1−βu)` has weight `p_m = αᵐ + βᵐ = a_m − q a_{m−2}`: `qᵐ + 1` on the
  vacuum and `2q^{m/2} cos mθ` on a Satake mode. So every cusp weight is at most `sech(mη) ≤ W₁(β*)ᵐ` of the vacuum's.
- **At 167.** Every cusp eigenvector of `B₂(167)` obeys both bounds, by `L167_ramanujan_abs_vendored`. The vacuum rows of
  `T_{2^k}` sum to `a_k(3)`.

Not done: `RH.IharaKM.trace_W_pow` (the sum of Wilson loops over closed reduced paths) on the Brandt multigraph itself.
`B₂(167)` carries Eichler weights and is never an `IharaKM.Graph`, so the join is made per mode through Ihara–Bass's
factor, not through the graph's own `W`.

**On the tensor geometry** (Tom, 2026-12-19: "brantdt isn't as general with have the tensor geometry"):
`Vendor/Whole/Dec18/SethWilsonNotes/TensorLoops.lean`, `RH.TensorLoops`, 12 theorems, on `RH.TensorPhysics` and OpenAI's
`Primes.Band`, `Primes.Scale` and the Kerr rungs.

`RH.BrandtLoops` needs of a Hecke matrix only `|λ| ≤ 2√q`, so `B₂(167)` was one instance, not the setting. Here the
same join is stated with no graph:

- **Horizons.** The bridge ratio `W₁(β*(q)) = sech η` is `2√(r₊r₋)/(r₊ + r₋)`, the geometric over the arithmetic mean
  of the Kerr horizons of rung `q + 1`.
- **Band.** A fundamental band sets the tension, `σ₁ = log cosh(logLength/2)`.
- **Up the ladder.** At the scale `qᵐ` the ratio is `sech(mη) ≤ W₁(β*(q))ᵐ`, so the tension is superadditive in rungs.
- **Cycles are plaquettes.** For every Ramanujan mode at `q`, a length-`m` Ihara cycle weighs at most one plaquette at
  the bridge coupling of `qᵐ`. On OpenAI's regular scale `m = q^u`, a length-`u` cycle is at most one plaquette at
  `β*(m)`, with tension `log cosh(uη)`.

The Ramanujan input at every prime level is `RH.FLTRamanujan.Levels.ramanujan_every_level`
(`intake/raw/plans_2026-11-19/flt_ramanujan/`, intake build). It is not imported here: the theorems take
`|λ| ≤ 2√q` as a hypothesis.

**The 2D torus** (Tom, 2026-12-19: "2d is in"). ym_gap's `YMGap/TorusTwoD.lean` @ `8fa5111551` was fetched through the
API, read end to end and moved unchanged to `Vendor/Whole/Dec18/SethWilsonNotes/TorusTwoD.lean`. It compiles at our pin
with no edits. `Vendor/Whole/Dec18/SethWilsonNotes/WilsonTorus.lean`, `RH.WilsonTorus`, 14 theorems, runs it on the record's
class laws:

- **The Wilson torus.** Its weights are `a_j = W_j(β)`. The `Weights` axioms come from Seth's chain at every `β > 0`:
  every positive coupling is matched at spin ½.
- **Loops.** `Z(n+1)` is the sum over spins of the `(n+1)`-fold Wilson loops, and `k` compressions are the `4ᵏ`-fold
  composition.
- **Confinement.** The time defect is at most `2e^{−σ₁(L²−1)} s(1)`, which is `2 sech(η)^{L²−1} s(1)` at `β*(q)`.
- **The Hecke torus.** The Hecke law gives an SO(3) torus at rate `log 3q`.

Still cited, in ym_gap and here alike: the passage from the lattice measure to Migdal's expansion. The full write-up's
§8 covers this (`paper/wilson_loops_2026-12-19.md`).
