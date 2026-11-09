# level_three — `widen_core` at `n = 2` (`PFLevel 3`), intake (2026-11-08)

## Status (read first)
Tom: "lets get the route updated and get this into intake please". Intake only: nothing here is in `Theorems/`, `dag/nodes.yaml`
or the lock; `FinalCheck` and `dag/ROUTES.md` are unchanged. The live route's entry is `LIVE_PROOF.md` §0, under the one hole.
* **Where level 3 stands.** The DAG's `RH.Thesis.Transfer.PFLevel 3` is proved in Lean with **no hypothesis**, standard axioms
  (`kernel_block/KernelBlock/LevelThree.lean`, `pfLevel_three_kernel`): the thesis band reduction (`band_port/`) with its five scalar
  hypotheses kernel-checked (`band_port/Scalars.lean`, `kernel_block/LevelSmall.lean`) and the `70 × 70` block proved by a kernel
  certificate (`kernel_block/`, its `NOTES.md`). The arb receipts (`compute/receipts/2026-11-08_thesis_band_rerun`,
  `2026-11-08_kernel_block_entries`) sized the certificate; the proof does not use them.
* **Files, in the order they matter.**
  * `band_port/` — the thesis band reduction at the pin: `RiemannHypothesis/` (13 sliced files, 193 declarations, 3,400 lines),
    `slice.py` (the slicer, with the 13 recorded Mathlib-drift fixes in `PORTS`), `build.sh` (compiles them in order into the
    gitignored `.lake/band_port_scratch`), `Bridge.lean` (`PFLevel 3` from the six hypotheses), `Scalars.lean` (five of them
    kernel-checked; level 3 from the block).
  * `closure/` — the exact declaration closure of the band theorems (`band_decl_graph.jsonl`, `band_closure.txt`, the extractor).
  * `kernel_block/` — the block in the kernel: `LevelThree.pfLevel_three_kernel`, the modules and the rebuild in its `NOTES.md`.
  * The full-line exact route, same day, not used by the band port: `Cutoff.lean` (48), `Complement.lean` (12), `Arch.lean` (8),
    `MatrixForm.lean` (10), `Cross.lean` (6), `ZeroSquares.lean` (2); all standard axioms. It stopped at the coupling bound
    (the window edge; see "Coupling" below).
  * Receipts: `compute/receipts/2026-11-08_level_three_block` (two-block feasibility, positive),
    `compute/receipts/2026-11-08_thesis_band_rerun` (the thesis's arb certificate reproduced, positive).
* **Rebuild.** From the repository root: `sh intake/raw/plans_2026-11-08/level_three/band_port/build.sh`, then
  `lake env sh -c 'LEAN_PATH=$LEAN_PATH:.lake/band_port_scratch lean -R intake/raw/plans_2026-11-08/level_three/band_port
  intake/raw/plans_2026-11-08/level_three/band_port/Scalars.lean'`. The full-line files compile against the scratch modules
  named in their own headers.

## The design notes (written first)
Tom: "you can take shit from it ideas and methods", "okay explore" (after the 7/8 port was scoped and dropped).
Design notes only: no Lean, no computation, no number below that is not already in a receipt or a sealed statement.

## The target
The live node `RH.Stitch.TransferStep.widen_core` at `n` is `PFLevel (n + 1)` (sealed `widen_core_iff`, `LIVE_PROOF.md` §1).
Level 2 is sealed (`photonFree_le_two`). The first open instance is `n = 2`: **`PFLevel 3`**, Weil's form `≥ 0` on every
even smooth window supported in `[−a, a]`, `2a = log 3`, with zero pole moment. On these windows the prime-3 term reads nothing
(`autocorr_endpoint_zero`) and the one active prime is `2`. Measured (receipt `2026-11-01_widen_budget`, plain Legendre `J = 80`,
dps 150, `J = 60` agreeing to rel 2.4e−4): the ground value is `λ(3) = 9.451e−4`; with the prime weight × 1.01 it is `−5.4e−4`.
So `PFLevel 3` is a true-looking inequality with a margin of about `10⁻³` of the prime-2 term. It is one level, not RH:
the same receipt has `λ(4)` unconverged at `J = 80` and the bases disagreeing by orders of magnitude for `n ≥ 8`.

## What OpenAI's proof contributes (read: `openai/math` @ 1581d4cbd, `lean/OAI/NumberTheory/DirichletL/Endpoint.lean`)
Not its method: its probe gives zero-free half-planes, the FoldStep side (`fold_step/NOTES.md`), capped near `13/15`
(`new-physics/.../OPENAI_QUASI_RH_GAP_2026-10-19.md` §3). Its way of closing: the last inequality is an exact identity
`10368·w·d·(−E) = (3 + 5y)((4wδ − 79)² + 49) + …` proved by `ring`, positivity read off the squares; the whole 7/8 closure uses
`nlinarith` 1,436 times and `norm_num` 3,569 times. For a quadratic form the same move is an exact rational `LDLᵀ` with
positive `D`: a sum of squares checked by the kernel. The repo already certifies this way: `RH.ArchEnclosure.Exact.table_check`
(rational tables for `k(τ) − k(45)` on `[0, 45]`, width `≤ 2.5·10⁻¹³`, sealed).

## Route 1, the dual certificate (pointwise; `RungMagic 2`, `WeilMagicD 3`)
* Sealed doors: `widen_core_of_rungMagic` (finite cosines at frequencies `≥ log 3` plus `c·photonK (log 3)`), `pfLevel_of_magicD`
  (a density `ρ` on `t > log 3`, kernel weighted by `(τ² + ¼)²`; its kernel `Kx 3` carries the prime-3 cosine as well).
* Weak duality caps any certificate's margin at `λ(3)`. Reading, not checked: the cap is not attained, since equality would
  force `K₂ + ρ̂ + cΠ ≡ ε`, and `K₂` has the frequency `log 2 < log 3` that no admissible term carries. So a certificate is
  strictly below a `10⁻³` cap and must track the extremal closely at every `τ`.
* The finite-cosine search (`2026-11-07_rung_two_magic`, NEG) was capped by its ℓ¹ tail bound and did not see the arithmetic:
  the × 1.01 control came within 1.3 % of ζ at every size.
* A decaying family removes the ℓ¹ cap: `ρ(t) = e^{−α(t − s)}` on `t > s ≥ log 3` has
  `∫_s^∞ ρ(t) cos(τt) dt = (α cos τs − τ sin τs)/(α² + τ²)`, elementary and `O(1/τ)`. It needs a density form of `RungMagic`
  (a new theorem; `WeilMagicD` is the density form of the other shape). Not searched.

## Route 2, the primal certificate (exact `LDLᵀ`; recommended)
* Sealed w-space form (`RH.Thesis.LevyEnergy.weilForm_eq_ground_state`, `arch_eq_levy`):
  `W_x(g) = 2M₀² + E(g) + C_x(g) + (k(0) − 2S_x)‖g‖²`, with the Lévy energy `E(g) = Σₙ ∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`,
  `k(0) = −γ − π/2 − 3 log 2 − log π` (sealed `archKernel_zero_closed`).
* For a polynomial basis on `[−a, a]`, `A_g` is a polynomial on `[0, 2a]` and `0` beyond, and `e^{−(2n+½)·2a} = 3^{−(2n+½)}`, so every
  matrix entry is a series of closed forms in `log 2`, `√3`, `3^{−n}` with explicit tails: exact rational enclosures.
* This is the formulation that saw the arithmetic: `widen_budget` separated ζ (`+9.451e−4`) from the control (`−5.4e−4`).
* Certificate shape (three-block Schur; the abstract lemma is `intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean`): split windows into the computed ground
  direction `φ₀`, the rest of the degree-`≤ J` space `V'`, and the complement `V_J^⊥`. Needed:
  1. exact `LDLᵀ` on `V_J`: `λ₀ ≈ 9.45e−4` on `φ₀`, `λ₁` (next eigenvalue) on `V'`;
  2. coercivity `μ` on `V_J^⊥`: a function orthogonal to degree `≤ J` has Fourier mass below `T` bounded by the Legendre tail of
     `e^{iτw}` (super-exponentially small for `aT ≪ J`), and above `T` the sealed `archKernel_ge_log_sharp`
     (`k(τ) ≥ log(τ/2π) − 17/τ`, `τ ≥ 3`) beats the prime-2 weight `√2 log 2 ≈ 0.98` once `τ ≳ 17`;
  3. cross terms `β₀ = ‖(I − P_J) M φ₀‖` and `β₁` (operator norm on `V'`), with `β₀² < λ₀ μ` and `β₁² < λ₁ μ` (and the
     pole constraint `M₀ = 0` carried through).
* The deciding unknown is `β₀`. The Lévy operator gives a polynomial a `log` singularity at `±a` in proportion to its edge value,
  and `parity_gap` (2026-11-01) found that the ground state of the pole-free part `A₀` does not vanish at the edge. If `β₀ ~ J^{−1/2}`, the bound needs far more
  than `J = 80`; the fast eigenvalue convergence in `widen_budget` suggests it is smaller. Not measured.

## Next (needs Tom's yes; registered before any run)
A measurement, receipt folder under `compute/receipts/`, proposal and verdict rule committed first: `λ₀(J)`, `λ₁(J)`, `μ(J, T)`,
`β₀(J)`, `β₁(J)` for `J = 20 … 120`. Verdict: feasible if some `J` has `β₀² < λ₀ μ` and `β₁² < λ₁ μ` with room for the enclosure
errors; negative otherwise (then §8). Only on a positive: the Lean side, the matrix entries as rational enclosures, the `LDLᵀ`
identity by `ring`/`norm_num`, the complement bound from the sealed kernel bounds.

## Status of the Lean certificate (2026-11-08, later)
Measured first: `compute/receipts/2026-11-08_level_three_block` (VERDICT positive: the two-block shape works from N = 10 modes).
The Nov 7 `intake/raw/plans_2026-11-07/rung_two/RungTwo.lean` had already reduced rung two to a band inequality and a matrix
certificate, and stopped at band integrals with no validated quadrature; the route here keeps the full line instead.
Kernel-checked here (`[propext, Classical.choice, Quot.sound]`, no `sorry`; `RungTwo.lean`, `Cutoff.lean`, `Complement.lean` are
compiled as scratch modules under `.lake/level3_scratch`, commands in each file's header):
* `Cutoff.lean` (48): smooth cutoff windows, the uniform `1/τ` majorant, the cutoff limit; Plancherel for polynomial pieces,
  bilinear Plancherel for windows, a window against a piece, and for `h = g − piece`.
* `Complement.lean` (12): `μ(n, T) ‖h‖² ≤ (1/π) ∫₀^∞ ĥ² K₂` for `h` with vanishing moments below `n`.
* `Arch.lean` (8): the window-space identities re-run under five spectral facts, which pieces have; the level-3 form of a piece
  is `k(0) ∫ q² + E(q) − √2 log 2 · A_q(log 2)`.
* `MatrixForm.lean` (10): `(1/π) ∫₀^∞ (Σ cᵢ qᵢ)^² K₂ = Σᵢ Σⱼ cᵢ cⱼ Mᵢⱼ` with `Mᵢⱼ = (W(pᵢ + pⱼ) − W(pᵢ − pⱼ))/4`, `W` the
  window-space value of a piece (polarisation; no bilinear `E` needed).
Open, in order: the entries of `M` as rational enclosures
(series in `3^{−n}`, `log 2`, `log 3`); the coupling `γ` over the infinite complement; enclosures of `μ(n, T)` (sealed
`ArchEnclosure` tables, a bound on `expTail`); the exact `LDLᵀ`; the assembly into `PFLevel 3`.

## Coupling (where the full-line route stopped)
Tom: "Coupling bound", "no margin exact indentities". A polynomial piece has a jump at the window edge, so its transform decays
like `2 p(a) sin(aτ)/τ`, and Cauchy–Schwarz on the high band gives a coupling of order `|p(a)| log T/√T` (about `0.33 |p(a)|` at
`T ≈ 50`, by hand), against about `0.03` that the ground direction can afford (`λ₀ ≈ 10⁻³`). The measured coupling of the ground
direction is small (`level_three_block`: `β₀²/λ₀ = 0.07` at `N = 10`, `J′ = 80`), so the cancellation is real but only an exact
computation sees it: the cross term as `⟨(I − P) A p, h⟩` with `A p` in window space and the norms of `(I − P) A φᵢ` computed
exactly. `Cross.lean` gives the exact cross term between a window and a piece, `(W(g + q) − W(g − q))/4`; the operator form and
the norms are not done. The band route (flattening above `T`) avoids the problem: its form is band-limited, so its coupling to the
complement is the Taylor leakage, which the thesis's `FiniteCertificate` already bounds (`crossConst`, checked in `Scalars.lean`).

## The thesis band reduction against the DAG (2026-11-08; Tom: "run it", "Yes, compare them")
* Rerun: `compute/receipts/2026-11-08_thesis_band_rerun` (VERDICT positive): the thesis's arb certificate (scripts 259 + 265) at
  `x₁ = 7/2, T = 70, J = 70` discharges the five hypotheses of the thesis Lean's `FiniteCertificate.stability_band_of_finite`,
  `λ_cert = 8.649281669301568e−11` (equal to the thesis's receipt), 14.8 s; the N = 64 falsifier fails.
* Definitions: the thesis Lean's `RiemannHypothesis.{IsWindow, poleMoment, cosTransform, autocorr, archKernel, primeComb, weilForm}`
  (`intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/WeilForm.lean`) are token for token the DAG's `RH.Thesis.*`
  (`Definitions/Def_RH_Thesis_WeilForm.lean`), docstrings included. Underneath: Lean v4.28 and its Mathlib against v4.33.1 / 0df444a.
* The conclusion of `stability_band_of_finite` at `x = 7/2`: `∀ y ∈ (1, 7/2], ∀ g, IsWindow y g → 0 ≤ weilForm y g`, no pole
  condition. At `y = 3` this contains the DAG's `PFLevel 3`, i.e. `widen_core` at `n = 2` (sealed `widen_core_iff`).
* The two margins measure different forms: the thesis certifies the whole form (pole term kept), on the scale of `widen_budget`'s
  `1 + 2R(3) = −4.24e−8`; `λ(3) = 9.451e−4` is the photon-free minimum.
* What stands between this and the DAG: (1) the reduction compiled at the pin: its import closure is 179 thesis modules, 57,759 lines,
  most of it the vendored Sphere-Packing corpus pulled in transitively; a trimmed closure is not measured; (2) the five numeric
  hypotheses, which rest on arb, not the kernel (as a frozen statement they would be one named hypothesis; kernel-checked they need
  the J = 70 block as rational enclosures).
* **The exact closure** (Tom: "Download, exact closure"; `closure/`): the thesis project built at its own pin (Lean v4.28, Mathlib
  v4.28.0; packages and Mathlib cache under its gitignored `.lake/`, nothing outside the repository; `lake build
  RiemannHypothesis.FiniteCertificate RiemannHypothesis.MatrixBlock`, 8,304 jobs, 6.5 min, no errors). The repository's
  `scripts/extract_decl_graph.lean`, copied to `closure/extract_band_graph.lean` with its imports, project prefixes and output path
  edited, wrote `closure/band_decl_graph.jsonl` (5,273 declarations). From `stability_band_of_finite` and `stability_band_of_matrix`
  (both `[propext, Classical.choice, Quot.sound]` in that build): the proof closure is **193 declarations in 13 modules, about 3,224
  source lines** (`closure/band_closure.txt`), against 179 modules and 57,759 lines by imports; no Sphere-Packing module is used.
  The statement closure is 14 declarations in 5 modules (about 70 lines): `IsWindow` and `weilForm` are the DAG's (compared above);
  `gram` and `farFloor` match DAG names (`Def_RH_ConnectWeil`, `Def_RH_BandHM`) but were not compared; `crossConst`, `polySpace`,
  `tailLoss`, `blockMat`, `L2Box`, `boxMeasure`, `halfWidth`, `quadForm` have no DAG counterpart.
* **The port** (Tom: "copy what you needed over and ran it and fixed it where it broke"; `band_port/`): the 193 declarations
  sliced from the 13 thesis modules by `band_port/slice.py` (source spans from `closure/band_decl_graph.jsonl`, structural lines,
  imports cut to the 13 and Mathlib, the thesis lakefile's `autoImplicit false`), 3,400 lines, compiled at the pin in dependency
  order by `band_port/build.sh` into `.lake/band_port_scratch` (gitignored): all 13 compile, no `sorry`. Mathlib drift, 13 fixes in
  `slice.py`'s `PORTS`, proofs only, each marked `-- PORT`: `convert … using 1` now leaves instance goals (→ `congr_deriv`),
  `integral_mul_deriv_eq_deriv_mul` takes its derivatives on supports, `fourier_mul_convolution_eq` lost its continuity hypotheses,
  three `simp only at` on already beta-reduced lemmas, one import reached before through dropped modules. Both band theorems are
  `[propext, Classical.choice, Quot.sound]` at the pin. `band_port/Bridge.lean`: `pfLevel_three_of_band`, the DAG's
  `RH.Thesis.Transfer.PFLevel 3` from the five hypotheses at `x = 7/2` (standard axioms; `weilForm` agrees definitionally).
  The downloaded thesis Mathlib (the thesis project's `.lake/`, 7 GB) was deleted after the closure was recorded.
  Left: the five hypotheses rest on arb (`2026-11-08_thesis_band_rerun`), not the kernel.
* **The scalar hypotheses, kernel-checked** (Tom: "Kernel-check them"; `band_port/Scalars.lean`, 33 theorems, standard axioms): at
  `x = 7/2, T = 70, J = 70, λ = 8·10⁻¹¹` (below the certified `8.649·10⁻¹¹`) the five scalar hypotheses of
  `stability_band_of_finite` hold in the kernel: `hJ`, `hJh`, `hlam`, `hδ` (`tailLoss ≤ 10⁻¹⁷ ≤ 0.0338 ≤ farFloor`), `hS`
  (`crossConst² ≤ 10⁻¹⁴ ≤ λ(farFloor − tailLoss)`). The kernel bound `k(70) ≥ 2.283` is the sealed `archKernel_sub_log_le` with the
  sealed `tailB_le` (the sharp `17/τ` bound gives only `2.168`, below `2 combMass(7/2) ≈ 2.249`); `log 2`, `π`, `e` from Mathlib;
  `log 3`, `log 3.5`, `exp 0.4`, `exp 2.5` from the exponential series; the Taylor tails `(70a)^{140}/140!` by `norm_num` on exact
  rationals. `pfLevel_three_of_block`: the DAG's `PFLevel 3` from the one remaining hypothesis, the block
  `8·10⁻¹¹ ‖p‖² ≤ Q(p)` on the even polynomials of degree `< 140` on `[−a, a]`.
* **The block, scoped (not started).** `hK` is one inequality on a 70-dimensional space; `MatrixBlock` states it in the monomial
  basis (`gram`, `blockMat`), the arb run certified it in the Legendre basis (same space). A kernel check needs: the entries (the
  pole row, `farFloor · gram`, and about 2,485 integrals over `τ ∈ (0, 70]` of products of cosine transforms of `w^{2j}` against
  `k(τ) − 2Σ_{n≤3} Λ(n)n^{−½} cos(τ log n) − μ`) enclosed to about `10⁻²⁰`, with `k` enclosed on `[0, 70]` (the sealed `ArchEnclosure`
  covers `[0, 45]`); a validated quadrature; the Legendre change of basis as exact polynomial algebra; and an exact positivity check
  of the `70 × 70` matrix minus `λ·G` (Gershgorin after a rational congruence, as the arb run did) by a kernel-evaluated checker.
