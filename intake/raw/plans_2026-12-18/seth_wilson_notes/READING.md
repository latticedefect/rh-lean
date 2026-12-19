# Seth Schultz's eight SU(2) Wilson notes (15 December 2026): reading, 2026-12-18

Tom, 2026-12-18: "read these notes from seth.. is it already proved or what can we learn", then "we have his repo anything
worth useing?", "so just look at recent branches".

Source: nine PDFs from Tom's Downloads. `Wilson-Hecke.pdf` and `Wilson-Hecke (1).pdf` are byte-identical (md5
`d4f2d3af64c8f245a447ba2a1f9ab32e`), so there are eight notes. Copies are in `pdf/`. Every page is marked "Paper proof ·
Awaiting formal verification and independent review". Quick test: `check_seth_notes.py` (run with `sage -python`, 40
digits), output in `check_seth_notes.out`. All 41 checks pass.

## Verdict

**Wilson-Hecke** is the one note about rh-lean. It answers our receipt `2026-12-14_hecke_angle_law` and proves the whole
chain `0 < W_k < H_k < r^k` for `k ≥ 2`, where `r1 β = sech η`. What the tree already has:

| piece | in the tree |
|---|---|
| `H_k < W₁^k` | `RH.WilsonHecke.edge_lt_decayRatio_one_pow`, `edge_lt_wilson_one_pow` |
| `0 < W_k` | `RH.WilsonBessel.decayRatio_pos` |
| `W₂ < H₂` | `RH.WilsonBessel.wilson_two_lt_edge`, `sandwich_two` |
| `W_k < H_k`, `k ≥ 3` | **open**: `RH.WilsonBessel.WilsonBelowEdgeFromThree` (gives `RH.WilsonHecke.WilsonBelowEdge` by `wilsonBelowEdge_of_fromThree`) |

His page 2 proves the open row. It does not use our barrier, whose last inequality (eleven `sinh` terms vanishing to
order `η⁹`, `wilson_bessel/NOTES.md`) is unproved. It uses an ODE comparison with an integrating factor instead. Every
step checks numerically, and steps 1 and 2 compile in Lean on our `bJ` (below). The `η⁴` coefficient
`−k(k+2)(k−1)(k+3)/180` is the one our receipt `2026-12-16_wilson_hecke` derived. The four rows of his page-1 table
reproduce. His "matched beta" is `x/2`, our `β` in `decayRatio k β = J_{k+1}(2β)/J₁(2β)`.

**The other seven** concern his own programme. Its target is 4D SU(2) lattice Yang–Mills on a pinned slab: a bound
`Var X ≤ K D` on plaquette sums, as one direction of an interface inequality toward a mass gap. Each note proves its
small-coupling statement (`|β| < π/16`), shows an obstruction for a method at large `β`, or reduces the large-`β` tail
to an open input. By the notes' own statements, the large-`β` tail and the mass gap stay open. None of them touches an
open statement or a door hypothesis of ours.

## How the open half closes (Wilson-Hecke p. 2), on our objects

| Seth | tree |
|---|---|
| `x = 2β` | `β` of `decayRatio k β` |
| `W_k(x) = E_x U_k(z)/(k+1) = I_{k+1}(x)/I₁(x)` | `decayRatio k (x/2) = bJ (k+1) x / bJ 1 x` (`RH.WilsonBessel.decayRatio_eq`) |
| `r = E_x z`, `r' = 1 − r² − 3r/x` | `mR x` (`r1_eq_mR`), `hasDerivAt_mR` |
| `cosh η = 1/r`, `H_k = (k+1)/U_k(1/r)` | `heckeEdge k η`, `U_k(cosh η) = boostChar k η` (`boostChar_mul_sinh`) |
| `D_m(c) = c U_m'(c)/U_m(c)` | not in the tree. In `η`: `coth η · ((m+1) coth((m+1)η) − coth η)` |

1. **Recurrence** (his eq. 1): `W_k' = W_{k−1} − a_k W_k`, `a_k = (k+2)/x + r`. It follows from `bJ_rec` and
   `hasDerivAt_bJ`; Lean test below.
2. **Integrating factor**: `M_k = x^{k+2} exp ∫₀ˣ r`. Since `exp ∫₀ˣ r = 2I₁(x)/x` (checked), `M_k ∝ x^{k+1} J₁(x)`, so
   no integral is needed. Lean test below.
3. **Chebyshev bounds** (his eq. 2): `m ≤ D_m(c) ≤ m(m+2)/3` on `c ≥ 1`, with the lower bound strict for `m ≥ 2`,
   `c > 1`. He proves it from the roots `cos(jπ/(m+1))`: each pair `±b` contributes `2c²/(c² − b²)`, and the upper value
   is attained at `c = 1`. **This is the real content, and the tree does not have it.**
4. **Edge identities**: `H_k'/H_k = D_k(c) r'/r`, and `H_{k−1}/H_k = c + (c² − 1) D_{k−1}(c)/((k+1)c)` (from
   `(c² − 1)U'_{k−1} = kU_k − (k+1)cU_{k−1}`). With step 3 and `r' ≥ 0` they give
   `(H_k' + a_k H_k − H_{k−1})/H_k ≥ 2(k−1) r'/(3r)`.
5. **Comparison**: put `F_k = H_k − W_k`. Then `(M_k F_k)' = M_k (H_k' + a_k H_k − H_{k−1}) + M_k F_{k−1}`. For `k ≥ 3`,
   `F_{k−1} > 0` by induction from `F₂ > 0` (`wilson_two_lt_edge`), so only `r' ≥ 0` is needed, not `r' > 0`. Hence
   `M_k F_k` strictly increases on `(0, ∞)`. It tends to `0` at `0⁺`, because `F_k` is bounded. So `F_k > 0`.

What a Lean close still needs, beyond the tree:

- (a) step 3;
- (b) `r' ≥ 0`, i.e. `x(1 − r²) ≥ 3r`. This is the variance of `z`, a Cauchy–Schwarz on the weights
  `e^{x cos θ} sin²θ`. It is not in the tree: `gW_pos` is the other direction, an upper bound on `x(1 − r²)`;
- (c) `η` as a differentiable function of `x` (`η = arcosh(1/mR x)`) and the chain rule for `heckeEdge k (η x)`;
- (d) a bound on `W_k` near `x = 0`. The tree has `r1_lt_one` only for `k = 1`;
- (e) the limit-at-`0⁺` step.

Lean link tests (via `lean_run_code` against the built `Vendor.Whole.Dec16.WilsonBessel.WilsonBessel`; both compile, no
`sorry`):

```lean
example (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => bJ (k + 2) y / bJ 1 y)
      (bJ (k + 1) x / bJ 1 x - (((k : ℝ) + 3) / x + bJ 2 x / bJ 1 x) * (bJ (k + 2) x / bJ 1 x)) x := by
  have h1 := bJ_pos 1 hx
  have hr : x * (bJ (k + 1) x - bJ (k + 3) x) = 2 * ((k : ℝ) + 2) * bJ (k + 2) x := by
    have h := bJ_rec (k + 1) x
    rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at h
    push_cast at h; linarith
  have d := (hasDerivAt_bJ (k + 2) hx.ne').div (hasDerivAt_bJ 1 hx.ne') h1.ne'
  rw [show k + 2 + 1 = k + 3 by ring] at d
  refine d.congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  have h1' : bJ 1 x ≠ 0 := h1.ne'
  push_cast
  rw [div_eq_iff (pow_ne_zero 2 h1')]
  field_simp
  linear_combination (-(bJ 1 x)) * hr

example (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y ^ (k + 2) * bJ 1 y)
      ((((k : ℝ) + 3) / x + bJ 2 x / bJ 1 x) * (x ^ (k + 2) * bJ 1 x)) x := by
  have h1 := bJ_pos 1 hx
  have d := (hasDerivAt_pow (k + 2) x).mul (hasDerivAt_bJ 1 hx.ne')
  refine d.congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  have h1' : bJ 1 x ≠ 0 := h1.ne'
  push_cast
  field_simp
  ring
```

## His page-3 variance chain is our spin-1 theorem

Seth's page-3 chain is `0 < Var_x z < (1 − r²)²/(4 − r²) < (1 − r²)/(4 − r²) < Var_x v_i = r/x`. With `Var_x z = r'`,
its first and last strict inequalities are each equivalent to `r(4 − r²) > x(1 − r²)`. That is
`RH.WilsonBessel.gW_pos`, and it is equivalent to `W₂ < H₂`. The check confirms the equivalence at every grid point. So
that paragraph adds nothing to the tree, but it does say what `gW` is: the transverse variance `r/x` exceeds
`(1 − r²)/(4 − r²)`.

## Equation list

Key: **checked** means a line of `check_seth_notes.out`; **tree** gives the Lean name; **read** means the argument was
read and not tested.

**Wilson-Hecke**

- p.1 law `e^{x cos θ} sin²θ`, `W_k`, `H_k`: checked (class integral = Bessel ratio, error 6e−42); tree `decayRatio`,
  `heckeEdge`.
- p.1 claim `0 < W_k < H_k < r^k`: checked (`k ≤ 30`, `x = 1e−3..1e4`, 0 failures); tree: the halves above.
- p.1 `η⁴` term: checked at `x = 1e6`; tree: receipt `2026-12-16_wilson_hecke`.
- p.1 table: checked.
- p.2 Chebyshev ODE and `(1 − z²)U_k'` identity: classical; checked through step 4.
- eq. (1): checked, plus the Lean test.
- `M_k`: checked, plus the Lean test.
- eq. (2): checked (`m ≤ 30`, `c − 1 = 1e−5..1e3`); not in the tree.
- `H_k'/H_k`, the `H_{k−1}/H_k` identity, the step-3 inequality: checked.
- p.3 Gamma asymptotics and the `δ²` expansions: read; consistent with the `η⁴` check.
- `Var X` formula and chain: checked.

**Wilson-Dobrushin**

- `ρ(C) ≥ D r(β)`: read.
- `r(β) > β/(4+β)`: checked.
- The table: checked; every entry matches.
- `3r = β(1 − m₂)`, `4m₂ − 1 < 3r`: checked.
- Thresholds `4/11`, `4/17`: checked.
- `C_ef ≥ β/4` (Haar coordinate variance `1/4`): read.
- `ρ ≥ 3 r(6β)` at the identity configuration: read.

**Signed-Wilson**

- eq. (1) colour decomposition: read.
- p.2 integration-by-parts moments and eq. (2) `B_β ≤ 1 + 24β²`: checked.
- XOR four-colouring: checked at `L = 4`; the odd-`L` nine-colouring is not checked.
- eqs. (3), (4): read.
- eq. (5) counts `189 = 27·8 − 27`, `81 = 27·3`: arithmetic.
- eq. (6): follows.
- `γ_β`: checked.
- eq. (7): its constant `8/(9π)` and `E₀[Tⁿ(1−T)]/E₀Tⁿ = 3/(2n+6)` checked; Wu's theorem cited, not checked.

**Wilson-Screening**

- Direct subtraction, the residual `L_e`, eqs. (1)–(4): read. `V − H` in (1) is algebra.
- `r₀' ≤ 15/(4t²)` and `4[r₀(6β) − r₀(βs)] ≤ 5(6 − s)/(6β)`: checked.
- `sup_p` optimisation: checked.
- p.6 Hellinger bound, p.7 fluctuation bound and `η_i ≤ 36|β||C|q^{d−1}`: read.

**Coherent-Wilson**

- `K = (81 + 189Σb_k²)/16`: read.
- `Σb_k² ≤ 219 + …`: `219 = 3(1 + 8 + 64)` is arithmetic; the integral constant is not checked.
- eqs. (1)–(3) (cold slice, frames, `b_k²` bound): read.
- p.6 Track-A test `α, ρ, g²`: read.
- The "blind direction" (TWIST.md, EXCircle.lean): his repository; not read.

**Weighted-Tail**

- (A), (B), (1)–(6): read.
- `E|X|⁻² = 1/2` for a 4D Gaussian: true.
- (6) at `u = 4096`: checked.
- (7) constants, `e²` bound and Haar moments `E Π U_i^{2d_i}`: checked against Dirichlet(½,½,½,½).
- (B)'s hypothesis is defeated by Mixed-Obstruction.

**Angular-Obstruction**

- `H/V → 2` and (2): read; the ratio is algebra.
- (1) `f(u) − f(t) − d sin t ≥ d²/10`: checked (minimum ratio 0.178).
- Thermal `‖G‖₂ ≤ C|A|/β`, (3), (4): read.
- `1 − r₀(t) ≤ 3/(2t)` and `16 − F² ≤ 8(4 − F)`: checked.

**Mixed-Obstruction**

- `δ_β(r) ≥ cβ` and (5): read.
- Period-ten `w`, `|d_n| ≤ 1`, `|h_n| ≤ 2/√3`, the two zero-loss paths: checked.
- The identity `(4 − d·u)/f − F(u) = (|d − u|² + (f − F)²)/(2f)`: exact algebra.
- (1)–(4): read.
- The strip geometry table (cube removals `C₁₀ … C₀`): not checked.
- The grid condition at `u = 8192`: checked.

## His repository

Access: the active `gh` account (tufftom) gets HTTP 404. The latticedefect account can read the repository; its token
was passed per command, and the active account was not switched. Nothing was cloned. Listings and single files came
through the GitHub API.

| branch | last commit | head |
|---|---|---|
| `yang-mills` | 2026-12-15, "Preserve Wilson block, continuum pair and rectangular purity checkpoints" | `a85548f47b` |
| `seth-gh-2026-10-31` | 2026-11-21, "Prove the V320 layer and pair kernel building blocks (model world)" | `52a8527966` |
| `main`, `security/gitleaks-sha256-allowlist` | 2026-11-03, secret-scanning allowlist | `bba3bef65b` |
| `seth-files`, `lattice-files`, `security/credential-controls` | 2026-10-18, credential prevention | `78dbe5339b` … |

- **`seth-gh-2026-10-31`**: one commit past our copy (`intake/raw/lattice_collab`, `0d9c598d`). V320 adds 4 Lean files in
  `research/candidates/v320-layer-kernels/` (Lean 4.28, Mathlib `8f9d9cff`, not our pin). Its own Codex review says:
  "No theorem on zeta, zeros, a height range, complete signed Q, uniform transfer, the signed one-height bound, or an
  RH implication follows." Nothing for us.
- **`yang-mills`**: 38,890 files, 37,525 of them under `scratch/`. The GitHub tree listing came back truncated at
  50,591 entries, so a few of the paths below may be incomplete. Project Lean is `lean/src`, 149 files, on **our pin**
  (Lean v4.33.1, Mathlib `0df444a`). Its README: "The mass gap and the full continuum construction are open." Its
  catalogue `CONTENTS.md` never mentions Hecke, Brandt, zeta, Riemann or Ramanujan. Mixed-Obstruction p.8 compares
  against this exact commit.

Copied to `ym_branch_a85548f47b/`:

- **Read in full:** `README.md`, `lean/lean-toolchain`, `lean/lakefile.toml`, `Toy2D/AngleMoments.lean`,
  `Toy2D/AngleSeries.lean`, `Toy2D/BesselAngle.lean`, `Dobrushin/TiltedCovariance.lean`,
  `Dobrushin/TiltedOscillation.lean`.
- **Header and statement list only:** `Toy2D/Gap.lean`, `Toy2D/CharExpansion.lean`, `Toy2D/CentreDecay.lean`,
  `YMIRBasin/ConcreteHaarSU2Moments.lean`, `Compactified/HopfHaar.lean`, `SU2Basic.lean`,
  `StrongCoupling/SU2QuaternionLinear.lean`, `DobrushinShlosman.lean`.

What is worth using:

1. **For `WilsonBelowEdgeFromThree`, the PDF is enough.** His `cHat β k = J_{k+1}(β)/J₁(β)` is our
   `decayRatio k (β/2)`. `BesselAngle`/`AngleSeries` repeat what `RH.WilsonBessel` already has: the recursion, the
   ratio, positivity. Three of his facts are new to us and cover need (d):
   - `J_succ_le`: `I_{ν+1} ≤ I_ν`, sign-only, from the power series, so `W_k ≤ 1`;
   - `CharExpansion.cHat_succ_le`: `ĉ_{k+1} ≤ ĉ_k β/(2(k+2))`;
   - `cHat_le_factorial`: `ĉ_k ≤ (β/2)^k/(k+1)!`.
   They are short enough to re-prove on `bJ`.
2. **A join, if wanted (not done).** `Toy2D/Gap.lean` proves a vacuum gap for the 2D SU(2) Wilson cylinder. Its
   transfer eigenvalues are `ĉ_{2j}^L` and its mass is `m L = −L log ĉ₂`; `toy2D_mass_lower` gives
   `m ≥ (4/β)(1 − 2/β)`. `Toy2D/CentreDecay.lean` proves that the 't Hooft twist ratio decays at the rate
   `σ = −log ĉ₁`, with two-sided bounds. On our bridge `r1 β*(q) = sech(½ log q)` (`RH.ClassGaugeBridge`), this means:
   - the 2D string tension at the matched coupling is `σ = log((q+1)/(2√q))`;
   - once `WilsonBelowEdge` is closed, the 2D glueball mass satisfies `−log W₂ > −log H₂ = log((4 − r²)/(3r²))`. At the
     photon `q = 2` that is `log(7/6)`.

   The import closure of `Gap` and `CentreDecay` is 37 modules and 7,151 lines, Mathlib-only underneath, on our pin.
   It runs through the Haar measure on `SU(2)` (`YMIRBasin.ConcreteHaarSU2*`, `Compactified.Hopf*`), the character
   expansion and the torus. By the standing rule (re-prove on our objects rather than import a tree), the 2D Migdal
   spectrum is the piece to rebuild, not the whole closure.
3. **The rest** is his 4D programme (`Twist`, `Reflection`, `Q1`, `YMSpec`, `YMIRBasin` polymers, `DobrushinShlosman`).
   Its open problem is the mass gap; none of it closes or feeds one of our open statements. Only the catalogue headings
   were read.

## What it does for our Yang–Mills work

Tom, 2026-12-18: "what does it do for us with our YM work". Our YM work has two parts:

- the gauge modules here: `RH.ClassGaugeBridge`, `RH.HeckeAngleLaw`, `RH.HeckeGauge`, `RH.GapSurvival`,
  `RH.WilsonHecke`, `RH.WilsonBessel`, and `RH.YMDictionary.finite_massGap` on Brandt towers;
- Tom's `latticedefect/ym_gap` (head `8fa5111551`, 2026-11-28), which reduces OpenAI's `JointExistenceWithGap` to
  named hypotheses (its `dag/ROUTES.md`, generated 2026-11-27).

**The gauge modules here**

1. **The bridge beyond spin ½.** Once `WilsonBelowEdge` is closed (his p. 2), the one-link Wilson law at the matched
   coupling `β*(q)` decays strictly faster than the Ramanujan edge at every spin ≥ 1. It is no longer only equal at
   spin ½ (`wilson_one_eq_edge`). Receipt `2026-12-14_hecke_angle_law` recorded "negative beyond spin ½"; that becomes
   a theorem with a sign: gauge matter is heavier than edge matter at every higher spin.
2. **The 2D strip gap.** `RH.HeckeGauge.strip_gap` proves the Hecke weight's strip gap `L log(3q)`, but the Wilson side
   is a number only ("Wilson at β*(2): 0.157 per plaquette"). That number is `−log W₂(β*(2)) = −log 0.8547577 =
   0.1569`. Seth's `Toy2D/Gap.lean` proves the 2D Wilson strip gap `−log ĉ₂` per plaquette as a theorem, and
   `ĉ₂ = decayRatio 2`. With the chain `W₂ < H₂ < W₁²`, the gap at `β*(q)` is bounded below by
   `−log H₂ = log((4 − r²)/(3r²))`, which is `log(7/6) = 0.1542` at `q = 2`.
3. **The mass floor is a string tension.** `RH.HeckeGauge.log_cosh_le_mass` gives the class route with the Hecke link
   law a mass `≥ log cosh η`. Seth's `Toy2D/CentreDecay.lean` proves that the 2D twisted torus's flux free energy
   decays at `σ = −log ĉ₁`. Since `ĉ₁ = r1 = sech η` at `β*(q)`, this is `σ = log cosh η = log((q+1)/(2√q))`, which is
   `0.0589` at `q = 2`. So our mass floor equals the 2D Wilson string tension at the matched coupling. Equivalently,
   `σ = −log(1 − gap floor)` against `RH.GapSurvival.gap_floor_eq`.
4. **The 4D staple norm `κ`.** `RH.ClassGaugeBridge` leaves open "the 4D link's staple norm `κ ∈ [0, 6]` is dynamical
   and not computed". In his notes, the conditional law of a 4D link is our class law at field `β_W κ_e`, with
   `κ_e = s_e = |H_e|` (Wilson-Screening p. 2, Angular-Obstruction p. 5). Two of his bounds bear on it:
   - `6 − κ_e ≤ Σ_{p ∋ e}(1 − ϕ_p)`;
   - at large `β` the spatial plaquette deficit per link is `O(min(R, h, β)^{−1/2})` (Weighted-Tail p. 5), uniformly
     in pins and volume.

   So `κ → 6` in mean as `β_W → ∞`, with a rate. This is a paper estimate and its constant is not explicit. With
   `κ ≈ 6` the 4D link passes `β*(q)` at `β_W ≈ β*(q)/3` (4.33 at `q = 2`, as the bridge row records for six aligned
   staples).

**ym_gap**

- **Nothing in the notes discharges a ym_gap hypothesis.** His Track A target (Coherent-Wilson p. 6:
  `⟨f, (I − T*T) f⟩ ≥ δ‖f‖²`, `T` the conditional expectation onto the next slice) has the same shape as ym_gap's
  `LatticeBlockContraction` / `ContractsAt` (one step contracts off the vacuum). But it is per lattice step on his
  pinned slab, with `δ = 2 log(34/15)/(h − 3)`, not at a fixed physical time. Its large-`β` tail is open by his own
  statement.
- **What it does give ym_gap: four methods that cannot reach a contraction input at weak coupling.** This bears on
  `ConstructedLatticeContraction`, `ConstructedBlockContraction` and the block-spin work of 2026-11-27.
  - Single-link Dobrushin/Wasserstein contraction fails for `β ≥ 4/17` in any link metric, with `ρ → 18`
    (Wilson-Dobrushin).
  - Absolute-value two-copy screening fails at every scale (Wilson-Screening p. 6).
  - A scale-by-scale pairwise contraction cannot start before `k₀ ≥ (1/5) log₂ β` (Angular-Obstruction).
  - Finite four-partition-function certificates fail uniformly on pinned strips, with `δ_β ≥ cβ` (Mixed-Obstruction).
  - ym_gap has no hypothesis of the single-link form, so none of its doors is refuted. A door that needs one of these
    methods should not be built.
- **Strong coupling.** His `|β| < π/16` volume-uniform bounds repeat what ym_gap already proves at small `β`
  (`TimeClustering`, `LimitGap`, `SpectralGap`, `StrongArea`). Those are on no route, so this adds nothing toward
  the terminal.
- **Twists.** His `Twist/*` (a floor of `4/3` on the twisted action of every hard twist on the `1⁴` torus; a
  counterexample to a "positivity lock" and its repair under 6D Bochner positivity) is on the same objects as ym_gap's
  twist inputs (`SheetDoor.FamilyVortexTwistHalves`, `SectorRatio.FamilyTwistDefectGap`, `QuarterTwist`,
  `SlabTwist`). Only the headers were read. Whether the lock counterexample hits any ym_gap statement: not checked.

## Not read, not done

- Seth's "companion archive" and evidence files, which several notes cite: not seen.
- Notes' cited files in his branch: copies of `FRONT.md`/`PARITY.md` sit under `scratch/codex/j81-…`, `j85-…` and
  `j90-…`. `TWIST.md`, `EXCircle.lean` and the r36 packet were not found in the truncated listing. None of them was
  read.
- The Lean close of `WilsonBelowEdgeFromThree`: done on 2026-12-19 as `RH.WilsonEdgeODE` (`NOTES.md`). Needs (a)–(e)
  were met as follows:
  - (a) by two-step inductions, not roots;
  - (b) from `r1_strictMono`;
  - (c) by writing the edge in `c = 1/m` rather than `η`;
  - (d) by bounding `|H_k| ≤ k + 1` instead of `W_k`;
  - (e) by `pos_of_deriv_pos`.
- Whether `W_k < H_k` is already in the Bessel-ratio literature: not checked.
- Not checked: the odd-`L` colouring, the Mixed-Obstruction strip table, Wu's and Rebeschini–van Handel's theorems as
  applied.
