# h4_fold — Moxness's E8 → H4 folding matrix (2026-11-18)

Tom: "read the latest paper in litearutre and apply to lean"; then "its the code and the 9th eignvalue adn the countring
functions vs heck adn L functions". Paper: `literature/papers/E8toH4fold.pdf`, J. G. Moxness, "The 3D Visualization of E8
using an H4 Folding Matrix" (2014, 40 pp.; body pp. 1–14, appendices A (positive roots, Hasse diagram) and B (vertex /
particle / octonion table) are data tables). Intake only: nothing built, nothing in the DAG.

## Quick tests (scratch/, exact in Q(√5) with Sage 10.9 unless noted; numbers as measured)

`scratch/fold_quick.sage`, `fold_cell.sage`, `fold_bridge.sage` (Sage), `foldZ_check.py` (integers, `/usr/bin/python3 -I`).

- Eq. (1) `H4fold` is symmetric and has the block form `[[A, B], [B, A]]`.
- Eq. (5): charpoly `(x + 2)(x − 2)³(x + 2ϕ)(x − 2ϕ)³` (`r5 − 1 = 2ϕ`), i.e. eigenvalues `2·{−1,1,1,1}` and `2ϕ·{−1,1,1,1}`.
- Eq. (6): the **rows** of `eVec` are the eigenvectors (`eVec·H = D·eVec`); the paper's `H = eVecᵀ·D·(eVecᵀ)⁻¹` holds;
  the columns are not eigenvectors.
- Det: `det H4fold = 896 − 384√5 = 256ϕ⁴ = (4ϕ)³(Φ² − ϕ⁴)`, as printed. The paper's next line ("Det(H4fold/Det) ≈ 0,
  suggesting the rows and columns … not independent") is a misreading: `det(H/d) = d⁻⁸·d = d⁻⁷ ≈ 1.0·10⁻¹¹ ≠ 0`, and `H` is
  invertible.
- Not in the paper: `H² = (5 − √5)·1 + 2ϕ·J`, `J` the swap of the two quaternion halves; `(A + B)/2` and `(A − B)/(2ϕ)` are
  the permutation matrices of the transpositions (2 3) and (3 4). So the "space-time signature" `{−1,1,1,1}` of eq. (4)–(5)
  is one coordinate transposition on each half. The first four rows are `[σ + ϕτ | σ − ϕτ]`.
- Eq. (7)–(8): `E8srm·E8srmᵀ` is Appendix A's Cartan matrix; the 8 simple roots are among the 240 SRE roots (D8's 112 and the
  128 half-integer vectors with an even number of plus signs); with the node map `π = [4,7,5,6,3,2,1,0]` (Bourbaki node `i` ↦
  Moxness node `π i`) the Gram matrix is Mathlib's `CartanMatrix.E₈` (the record's `cartanE8`).
- **The fold (Secs. I, VI): exact.** Rows 1–4 send the 240 roots injectively onto 120 vectors of squared length 4 and 120 of
  squared length `6 − 2√5 = 4ϕ²` (radius ratio Φ). Divided by 2 and by 2ϕ, each shell is the same 120-point set: inner
  products with one vertex `1 (1), Φ/2 (12), 1/2 (20), ϕ/2 (12), 0 (30)` and negatives, closed under the quaternion product
  (the binary icosahedral group), equal under 384 signed coordinate permutations to the standard 600-cell of the **odd**
  permutations of `(±Φ, ±1, ±ϕ, 0)/2` (the paper says even: it is the mirror image of the coordinates it names).
- **The fold lands on the record's icosians.** That set is exactly the record's `GoldenIcosian.units`
  (`Definitions/Def_RH_Lattice_IcosianGroup.lean`, `type3` = even permutations of `(0, 1, ϕ, Φ)/2`), with no change of
  coordinates: 120 roots fold onto `2·units`, 120 onto `2ϕ·units` (56 integer + 64 half-integer roots in the outer shell).
  On doubled coordinates `w = 2v` the fold times `φ/2` is the integer map `foldZ w = ⟨(d₀, s₀), (d₁, s₂), (d₃, s₁), (d₂, s₃)⟩`
  (`s = w₁ + w₂`, `d = w₁ − w₂`, the record's pair encoding `(a + bφ)/2`): every `foldZ w` is even, `half ∘ foldZ` is a
  permutation of the record's `GoldenIcosian.roots = units ++ φ·units`, and `e8norm (foldZ w) = 2|w|²`.
- **It is not the record's Coxeter fold.** Carried to SRE coordinates (`S = E8srm` rows in the order `π`), the record's
  `goldE8 = C⁶ + C²⁴` is golden and symmetric, but its eigenspaces are not the fold's kernel / row space, `H` does not commute
  with it, and the shells cross: joint counts `(⟨v, Gv⟩, |fold v|²)`: `(0, 4): 48, (−2, 4): 72, (0, 4ϕ²): 72, (−2, 4ϕ²): 48`.
  So the e8fold notes' open item ("the two shells are not shown to be 600-cells", `plans_2026-11-01/e8fold/NOTES.md`) is
  settled here for Moxness's fold, not yet for `goldE8`'s.
- Rows 1–4 against their Galois conjugate (`ϕ ↦ −Φ`): orthogonal, and `T Tᵀ = (5 − √5)·1`; the fold is a scaled orthogonal
  projection and its conjugate is the internal space (cut-and-project). Rows 5–8 are not the internal space (24 + 24 roots
  have both halves on the same shell).

## Tom's three readings ("its the code and the 9th eignvalue …", "look at all 3"): quick tests

`scratch/three.sage` (Sage 10.9, exact), all three positive:

1. **Counting functions vs Hecke and L-functions.** Through the fold, `E₈`'s count `r(n) = 240 σ₃(n)` (Hecke eigenvalue of
   `T₂` on `Θ_{E₈} = E₄`: `σ₃(2) = 9`; `L = ζ(s) ζ(s − 3)`) is the icosian count summed over the slice
   `Tr(2ν/(5 + √5)) = n` of reduced norms `ν ∈ ℤ[φ]`, and at every `ν` met the icosian count is Moody–Weiss's
   `120 Σ_{𝔟 | ν} N𝔟` (Hecke eigenvalue `1 + N𝔭`: 5 at the inert 2, 6 at `(√5)`, 10 at the inert 3, 12 over 11;
   `L = ζ_K(s) ζ_K(s − 1)`, `ζ_K = ζ · L(χ₅)`): n = 1: `240 = 120 + 120` (ν = 1, φ²); n = 2: `2160 = 120 + 600 + 720 + 600 + 120`
   (ν = φ⁻², 2, √5·φ, 2φ², φ⁴); n = 3: `6720 = 720 + 1200 + 1440 + 1440 + 1200 + 720`; n = 4: `17520` over nine ν, each equal to
   Moody–Weiss. So `9 = σ₃(2) = ½(1 + 5 + 6 + 5 + 1)`, and `σ₃(3) = 28 = ½(6 + 10 + 12 + 12 + 10 + 6)`: on these slices
   `σ₃(n) = ½ Σ_{Tr(2ν/(5+√5)) = n} σ_K(ν)`. Measured for `n ≤ 4` only.
2. **The 9th bit.** Pascal's 9th row `{1, 8, 28, 56, 70, 56, 28, 8, 1}`, `256 − 16 = 240`, `512 − 32 = 480`. The paper's 30
   triad lists (eq. (16)) are distinct Fano planes and are all of them (`7!/168 = 30`); of the `30 · 2⁷ = 3840` signed tables
   exactly 480 are alternative (octonion) algebras, 16 per plane: the paper's count holds. 480 is also the first coefficient
   of `E₄² = E₈` (sealed `qExpansion_E8_eq`); no map between the two was tested: the agreement is a number only.
3. **Affine `E₈`'s 9th node.** The McKay graph (the record's `e8Aff`, nine nodes) has charpoly
   `(x − 2)(x − 1)x(x + 1)(x + 2)(x² − x − 1)(x² + x − 1)`: eigenvalues `2, Φ, 1, ϕ, 0, −ϕ, −1, −Φ, −2`, exactly the nine values
   of `2 Re q` on the fold's 600-cell, taken `1, 12, 20, 12, 30, 12, 20, 12, 1` times; the group of the 120 units (permutation
   group in Sage) has 9 classes and irreducible degrees `1, 2, 2, 3, 3, 4, 4, 5, 6`, the marks. The ninth eigenvalue `2` is the
   one the affine node adds; its eigenvector is the marks vector, `Σ marks² = 120 = #units`.

## The Lean (`H4Fold.lean`, namespace `RH.Connect.H4Fold`)

`lake env lean intake/raw/plans_2026-11-18/h4_fold/H4Fold.lean` (output `H4Fold.out`): no errors, no warnings, about 75 s;
42 theorems, 25 definitions; the 21 printed theorems are on `[propext, Classical.choice, Quot.sound]` (`units_re_count` on
`[propext, Quot.sound]`); finite checks by `decide +kernel`. Imports the vendored `Vendor.Nov02.E8Hodge` (the complete root
list) and the frozen `GoldenIcosian` and `E8Arithmetic` statements; nothing new is axiomatised.

| theorem | statement |
|---|---|
| `foldMat_transpose`, `foldMat_blocks` | eq. (1) is symmetric with quadrants `[[A, B], [B, A]]` (`foldMat t`, `t = Φ`; `t = ψ` its conjugate) |
| `eVec_mul`, `foldMat_eq_conj` | eqs. (5)–(6): `eVec · H = Diag(eVal) · eVec` for `t² = t + 1`, and the paper's `H = eVecᵀ Diag(eVal) (eVecᵀ)⁻¹` |
| `det_foldMat`, `paper_det_form` | `det = 256 (t − 1)⁴ = (4ϕ)³(Φ² − ϕ⁴)` |
| `det_div_det` | the paper's "≈ 0" corrected: `det(H/d) = d⁻⁷ ≠ 0`, `H` invertible |
| `foldMat_sq` | `H² = (6 − 2t)·1 + (2t − 2)·J` |
| `srm_cartan`, `cartanM_eq_E8` | eq. (8) with eq. (7); Appendix A's Cartan matrix is Mathlib's `E₈` under `nodeMap` |
| `sre_roots_perm` | the record's roots (`RH.E8Hodge.rootList`, all `v` with `vᵀ E₈ v = 2`) in the paper's coordinates are `D₈`'s 112 and the 128 even-sign half vectors |
| `fold_real`, `fold_real_conj` | `R t (foldZ w) = (t/2) · topQ t w` for both roots `t` of `t² = t + 1` |
| `fold_even`, `fold_roots_perm` | the icosian of every lattice vector is integral; the 240 roots go one to one onto `GoldenIcosian.roots` |
| **`fold_image`**, `fold_injOn` | rows 1–4 of `H4fold` send the roots of `E₈` onto `2 · Uset φ ∪ 2ϕ · Uset φ`, one to one (with the sealed `Uset_phi_group`: two 600-cells) |
| `e8norm_fold`, **`norm_eq_twisted_trace`** | `vᵀ E₈ v` is the twisted trace of the icosian's norms at `φ` and `ψ` (the sealed `e8_twisted_trace` applied to the fold): reading 1's identity |
| **`mckay_eigen`** | nine distinct values, nine nonzero eigenvectors of `2 − e8Aff`; the eigenvalue-2 vector is `e8Marks` |
| **`units_re_count`** | over `GoldenIcosian.units`, `2 Re q` takes exactly those nine values, `1, 12, 20, 12, 30, 12, 20, 12, 1` times |
| `marks_sq_eq_card` | `Σ e8Marks² = (Uset φ).ncard` (sealed `mckay_marks` and `Uset_ncard` joined) |
| `nrd_fst_fold` | for every `v`, the rational part of `4ν` (ν the icosian's reduced norm, `a + bφ`) is `2 vᵀ E₈ v` (sealed `nrdRaw_fst`): the shell `vᵀ E₈ v = 2n` is exactly the slice `ν = n + bφ`, so the trace slice of reading 1 is "rational part `= n`" |
| `shell2_eq` | the 2160-vector list `shell2` (`scratch/shell2_gen.sage`, base-21 codes, checked by `decide +kernel` under `maxRecDepth 100000`) is all of `{v ∣ vᵀ E₈ v = 4}`: complete by the sealed `rE8_eq` (`rE8 2 = 240 σ₃(2)`) |
| **`second_shell`** | `{v ∣ vᵀ E₈ v = 4}.ncard = 240 σ₃(2)`, `σ₃(2) = 9`, and split by the reduced norm `ν` of the icosian the classes number `120·(1, 5, 6, 5, 1)` over `ν = φ⁻², 2, φ + 2, 2φ + 2, 3φ + 2`, every vector in one of them |
| `shell2_hecke` | those `ν` have norms `1, 4, 5, 4, 1`; `1, 5, 6, 5, 1` is `1` at norm one and `1 + N(ν)` otherwise; `2 σ₃(2) = 1 + 5 + 6 + 5 + 1` |

## `H4FoldClock.lean`: onto the icosian ring, into `E8Block`, onto the torus, the door

Tom: "prove the fold onto the whole icosian ring but tie it to the route attack", "we have all the e8 already defined I
thought and push onto the torus and e8 folking clorck", "maybe try and look at th elean where it should clip into", "just
lean please". Compile: `sh intake/raw/plans_2026-11-18/h4_fold/test.sh H4Fold`, then `… H4FoldClock` (the modules go to
`.lake/intake_build_h4fold/`; `E8Block` is imported from `.lake/intake_build_ymnewer/`, built by `ym_gap_newer/test.sh`;
Lean capped at 16 GB). Output `H4FoldClock.out`: no errors, no warnings, about 45 s; 27 theorems; the 10 printed are on
`[propext, Classical.choice, Quot.sound]`. The clock matrix was computed once (`scratch/clock_gen.sage`) and is checked in
Lean (`clock_spec`, `foldZ_clock`). A first version ran out of memory (exit 137, killed by the system): `omega` over all
eight halved 64-term coordinate equations at once; the fold identity is now proved without halving (`foldZ_clock`, `ring`)
and the halving one coordinate at a time (`twice_mulPhi_half`).

| theorem | statement |
|---|---|
| **`foldHom_range`**, **`foldHom_injective`**, `foldEquiv` | the fold `ℤ⁸ → ℍ` is additive, one to one, and its image is exactly `icosianRing`, the additive group generated by the record's 120 unit icosians (`Uset φ`): **`E₈` is the icosian ring** (`foldEquiv : ℤ⁸ ≃+ icosianRing`) |
| `icosianRing_mul_mem`, `icosianSubring` | it is a subring of `ℍ` (the units are a group, sealed `Uset_phi_group`) |
| `A_icoOf` | into `E8Block` (`ym_gap_newer`): the doubled icosian `icoOf v : Ico` has `E8Block`'s `E₈` form `A = 2 vᵀE₈v` |
| `clock_spec`, `foldZ_clock`, **`half_clock`** | the `E₈` folding clock: an integer matrix `C` on `ℤ⁸` with `C C⁻¹ = 1`, `C² = C + 1`, `Cᵀ E₈ = E₈ C`, and on every lattice icosian it is the step by `φ` (`E8Block`'s `up`) |
| **`qi_clock_three_term`**, **`qi_clock_defect`** | `E8Block`'s identities on `E₈` itself: `Q(Cv) + Q(C⁻¹v) = 3Q(v)`; `4(Q(Cv)Q(C⁻¹v) − Q(v)²) = N ≥ 0`, `N` kept by `C` |
| **`clock_boost`** | `par(Cv) = φ² par(v)`, `perp(Cv) = ψ² perp(v)`; the clock is `φ ·` on the physical icosian (Moxness's fold) and `ψ ·` on the internal one |
| **`clockTorus`** | the clock pushed onto the torus `ℝ⁸/E₈` (`UnitAddTorus (Fin 8)`): an additive automorphism, inverse the step by `φ⁻¹` |
| **`zeta_ne_zero_of_clock_fold`** | the door: the sealed `RH.Window.zeta_ne_zero_of_golden_fold` with `K = clockInternal` (`ψ ·`, `clockInternal_contracts`: `‖K q‖ ≤ φ⁻¹‖q‖`, discharged); open input `hW` |
| `clock_fold_hW_iff` | with this `K`, `hW` reads `weilForm x g = φ⁻¹ ‖A x g‖²` on windows: the Weil form as a square norm, i.e. Weil positivity (RH's strength), the same open input the record gives this door (`RH.GoldenFold.golden_fold_hyps_of_nonneg`) |

## Route (before `H4FoldClock`): none (`dag/backlog.tsv`: `no route`)

No door applies these theorems: `RH.Connect.E8Fold`, `GoldenIcosian` and `RH.Connect.E8Arithmetic` are on no route
(`dag/ROUTES.md` §4: 0 of 212, 0 of 65 used). What each reading still needs before a door can use it:

1. Counting: n = 2 is now in Lean (`second_shell`: `9 = ½(1 + 5 + 6 + 5 + 1)` with the classes counted). Still not in Lean:
   that the fold maps `ℤ⁸` onto the whole icosian ring (so the classes are the icosian counts `r_𝕀(ν)`), that `2` and `√5`
   generate prime ideals (the sealed `not_root_two`, `five_double_root` give the splitting mod 2 and 5, not the ideals),
   Moody–Weiss in general (`#{x ∈ 𝕀 : nrd x = ν} = 120 σ_K(ν)`; an external theorem, `LIVE_PROOF.md` §7.2 bit 11), and
   the slice identity `σ₃(n) = ½ Σ σ_K(ν)` (the diagonal restriction of the parallel-weight-2 Hilbert Eisenstein series of
   `ℚ(√5)` to `E₄`). With both, the sealed `ZE8_eq_zeta` (`ζ(s) ζ(s − 3)`) and the golden route's `ζ_K = ζ · L(χ₅)` meet in
   one statement; the restriction is not multiplicative, so it relates coefficients, not the two L-functions.
2. The 9th bit: no structure tested; the 480 octonion tables are not in Lean.
3. McKay: the character table of the unit group (that `x0` determines the class) is not in Lean; only the values and counts.

Not done: the record's own Coxeter fold (`goldE8`) is not shown to be `W(E₈)`-conjugate to Moxness's, so `E8Fold.two_shells`'
shells are still not shown to be 600-cells.

## Not applied (and why)

- Eqs. (2)–(3), the 3D projection basis, Figs. 1–6, 11–12, 14: drawing, no statement.
- The 6-cube → rhombic triacontahedron by rows 2–4: the paper gives no coordinates for the 6-cube's embedding.
- Sec. II's particle assignments, charges, eqs. (10)–(14), Sec. IV (Higgs mass): physics labels on roots (Distler–Garibaldi,
  the paper's ref. [7], show no such Theory of Everything sits inside E8); nothing to state.
- Sec. V's particle-bit assignment of the 480 octonion tables (eqs. (17)–(19)): labels; the count itself is tested above.

## Quick test: the level-3 Wilson-loop certificate (2026-11-18; not a receipt)

Tom: "can you fucking try", "we need to bring it down with compression to 2 which is 1/2", "7/2 is at 8d". Compression
(`RH.KerrComplexTime.compress_to_base`) followed by the stretch back (`weilForm_dilate`, `arch_drop`) is the sealed
`DilationStep n`, equivalent to the open widening step (`widen_iff_dilation`); its first case, `n = 3`, has the sealed door
`RH.Bootstrap.StepThree.widen_three_of_wilson_loops`, whose weights the record lists as "the open input, no run made".
`scratch/wilson3_lp.py` (`sage -python`, scipy HiGHS LP, kernel as in the Lean: `archKernel = Re ψ(1/4 + iτ/2) − log π`,
`poissonK`, closed-form `photonK`), output `scratch/wilson3_lp.out`: maximising the kernel's minimum over `τ ∈ (0, 60]`
with `K` loops of 2 (`m ≥ 3`) and of 3 (`m ≥ 2`), weights in `[−50, 50]`, any photon multiple: best minimum `−1.243,
−1.039, −0.997, −0.985, −0.981` at `K = 4, 8, 16, 24, 32`, the same on a 10× finer grid to `τ = 400` (minimum at
`τ ≈ 10–35`, `c ≈ 1.85–1.91`). **No loop-only certificate at level 3** in this search. Reading: the loops cannot touch
the level's own Euler modes (`m = 1, 2` at 2, `m = 1` at 3), whose aligned phases cost `≈ 2.94` against `archKernel`
until `τ ≈ 118`, and the photon term decays like `1/τ`. Repeat as a receipt before citing.

