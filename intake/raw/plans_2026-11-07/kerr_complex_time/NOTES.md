# kerr_complex_time — notes (2026-11-07)

Tom: "−k should be put in complex time, u and v the two fixed points", "formalize and try it", "we have the sheet swap for that it
involutes". Source of the Kerr formulas: `intake/raw/openai_near_kerr/paper.pdf` §7.1 (OpenAI, near-Kerr C² inextendibility).
`KerrComplexTime.lean`: 54 theorems, no `sorry`, standard axioms; intake, not built.

* **Two fixed points.** `Δ = r² − 2Mr + a² = (r − r₋)(r − r₊)` (`delta_eq`); `r₊ + r₋ = 2M`, `r₊ r₋ = a²`, `r±² + a² = 2M r±`.
* **Surface gravities.** `κ₊ r₊ = κ₋ r₋` (`kappa_mul`), `κ₋/κ₊ = r₊/r₋` (`kappa_ratio`): the inner horizon's blueshift beats the outer
  redshift by the horizon ratio.
* **Tortoise split.** `(r² + a²)/Δ = 1 + (1/(2κ₊))/(r − r₊) − (1/(2κ₋))/(r − r₋)` (`tortoise_split`), so
  `r* = r + (1/(2κ₊)) log|r − r₊| − (1/(2κ₋)) log|r − r₋|` (`tortoise_hasDerivAt`): each fixed point carries a log with weight `±1/(2κ±)`.
* **Complex time.** The boost `(u, v) ↦ (e^{−κt}u, e^{κt}v)` keeps `uv` and fixes the horizons `u = 0`, `v = 0` (`boost_mul`); at `t = iτ`
  it is the rotation `z ↦ e^{iκτ}z`, period `2π/κ` (`rotation_periodic`); the Wick-rotated lapse `e^{−iκ(u+v)}` has modulus one
  (`wick_lapse_norm`): the paper's blueshift becomes a phase. With `κ` imaginary the logs of the tortoise split become `|r − r±|^{iτ}`,
  Mellin characters at the two fixed points (by hand, not in Lean).
* **Golden Kerr.** Spin `a = 2M/√5` gives `r± = M(1 ± 1/√5)`, `a < M`, `κ₋/κ₊ = φ²` (`golden_kerr`); over `ℚ(√5)` the sealed sheet swap
  `σ : √5 ↦ −√5` exchanges the two horizons (`sheet_swap_horizons`), hence (by `kappa_mul`) the two surface gravities and the two
  thermal circles `2π/κ±` (`β₊/β₋ = φ²`, `β₊ − β₋ = 8πM`, `β₊β₋ = 64π²M²`: by hand from `κ± = 1/(2M(√5 ± 1))`).
* Reading (Tom's, with the paper): evolution through the inner horizon is generically not even C² (the blueshift `e^{κ₋T}`); the other
  sheet is reached by the involution `σ`, not by evolution. For golden Kerr that involution is literally the exchange of the two
  horizons. Not tested against any RH statement yet.
* **Dimension** (Tom: "what happends if we decrease dimenions or increase"; 4 more theorems, 23 in all):
  `κ₊r₊ = κ₋r₋` holds iff `r₊r₋ = a²` (`kappa_law_iff`); Kerr–Newman has `r₊r₋ = a² + Q²`, so the law holds iff `Q = 0`
  (`kerrNewman_kappa_law_iff`): the photon (EM charge) is exactly what breaks it. Up: Myers–Perry with one spin in `D ≥ 5` has at most
  one horizon (`myersPerry_at_most_one_horizon`): no inner horizon, no second fixed point, nothing to swap. Down: BTZ in `2 + 1`
  (`Λ < 0`) keeps two horizons and the law (`btz_two_horizons`). So the two-fixed-point structure, and with it a flip/sheet pair, lives
  in `D = 3, 4` with one rotation (and `D = 5` with two spins, not formalised).
* **Every fold rung is a Kerr black hole** (Tom: "D8 D16 D24 D32", "those are the prime numbers"; 7 more theorems, 30 in all). The rung
  `D` of `RH.FoldOrbits` has zero lines `Re w = ½` and `spinAxis D = (D − 1)/2`, exchanged by `rungRefl D w = D/2 − w`
  (`foldKerr_reflect`). With `M = D/4`, `a = √(D − 1)/2`, `D > 2`: `r₋ = ½`, `r₊ = spinAxis D` (`foldKerr_horizons`),
  `κ₋/κ₊ = D − 1` (`foldKerr_ratio`), `κ₋ = (D − 2)/D`, `κ₊ = (D − 2)/(D(D − 1))` (`foldKerr_kappa`). Photon rung `D = 4`: `κ₋ = ½`
  (the rate of the pole weight `cosh(t/2)`), `κ₊ = 1/6` (`foldKerr_photon_rung`). Even-lattice rungs `D = 8, 16, 24, 32`: ratios
  `7, 15, 23, 31`, horizon gaps `3, 7, 11, 15` (the repo's ladder spins) (`foldKerr_lattice_rungs`); the Leech rung `D = 24` has ratio 23.
  Golden: ratio `φ²` iff `D² − 5D + 5 = 0`, `D = (5 + √5)/2` (`foldKerr_golden`). Observation, not a theorem: `D − 1 ≡ 7 mod 8` for
  `D ≡ 0 mod 8`; 7, 23, 31 are prime and Monster primes, 15 is not prime; the Murty draft's first class-number branch is `p ≡ 7 mod 8`.
* **Compress / expand** (from the papers' §1.4 and Theorem 1.2): the theorem is invariant under `g ↦ M⁻²g`, so only `a/M` (equivalently
  `κ₋/κ₊ = r₊/r₋`) matters; constants are not uniform as `a → M` (horizons compressed together: extremal, `κ± → 0`, no blueshift;
  rung `D → 2`, `κ₋ = (D − 2)/D → 0`) or `a → 0` (horizons pulled apart: Schwarzschild, `r₋ → 0`). In rung units `r₋ = ½` stays fixed and
  `D → ∞` gives `κ₋ → 1`, `a/M = 2√(D − 1)/D → 0`.
* **Propagating the papers' quantities** (Tom: "are you expanding the rest of the math as you change it"; 6 more theorems, 36 in all):
  with the horizon angular velocities `Ω± = a/(r±² + a²)`, `κ±² + Ω±² = 1/(4r±²)` (`kappa_sq_add_omega_sq`) and `Ω±/κ± = 2a/(r₊ − r₋)`
  at both horizons (`omega_div_kappa`): **`κ± + iΩ± = e^{iθ}/(2r±)`, one phase `e^{iθ} = (√(M² − a²) + ia)/M`, `sin θ = a/M`**
  (`complex_surface_gravity`). In rung units (`r₋ = ½`) the inner horizon's `κ₋ + iΩ₋` is a pure phase, `((√(D−1) + i)/√D)²`
  (`foldKerr_phase`), so `D = csc²(θ_D/2)`; photon rung `D = 4`: `θ = π/3`. Golden Kerr's phase is `(1 + 2i)/√5`, the Gaussian prime of
  norm 5 (`golden_phase`). The C¹ paper's positive form `g + 2U♭⊗U♭` has reciprocal eigenvalues `(√(1+s) ± √s)²`, `φ^{±2}` at `s = ¼`
  (`positive_form_golden`).
* **The three papers, read in full by an agent** (C¹ and L² fully, C² by search): C² measures curvature, C¹ measures holonomy
  (parallel transport around loops of size `e^{−κT/16}`, a ± pair of perturbations whose quadratic forcing cancels; `½H″(0) = ±a_p²R`),
  L² measures averaged holonomy over a positive-measure set of observers. All three: vacuum only (no Kerr–Newman, no field), no complex
  time or Euclidean section, nothing singles out a spin. Boost weights `c = κ(n₀ − n₁)/2`, frame exponents `±½`; the corner (both branches)
  is the fixed point of the boost on Kruskal coordinates `Yᵢ = e^{−κyᵢ}` and almost every observer misses it. Dimension: built on
  `ℝ × S²`, 2D screens, 3D Sobolev; BTZ has two horizons but no local degrees of freedom in 2 + 1, so no packet: the mechanism needs 3 + 1.
  Reusable tools: triangular Grönwall (nilpotent), odd (±) cancellation, an 18-node difference formula (`Σ c_j j^k = δ_{k2}`, `k ≤ 17`).
* **Where the two ergospheres touch** (Tom: "the corner is where the two ergosphere touch propagate the flip"; 4 more theorems, 40 in
  all). The ergosurfaces `r_E±(θ) = M ± √(M² − a²cos²θ)` add to `2M`, so the flip `r ↦ 2M − r` swaps them as it swaps the horizons, and at
  the poles they are the horizons (`ergo_mirror`). For real `θ` they never meet (`a < M`); they meet at the imaginary angle `θ = iy`,
  `y = ½ log(r₊/r₋)`: `a cosh y = M`, so `M² − a²cos²(iy) = 0` and both surfaces sit at `r = M`, the fixed point of the flip
  (`ergo_touch`). For fold rung `D`, `y = ½ log(D − 1)`: the half-width of a level-`(D − 1)` window (`foldKerr_touch`); for golden Kerr
  `y = log φ`, a level-`φ²` window (`golden_touch`). The flip sends `iy ↦ −iy`; on the window side that is `w ↦ −w`, which fixes every
  (even) window.
* **The signal compresses going down** (Tom: "the signal compresses doing down"; 5 more theorems, 45 in all). The boost for a time `T` at
  rate `κ` compresses a level-`x` window `g` to `w ↦ g(e^{κT}w)`, a level-`x^{e^{−κT}}` window (`compress_window`, from the sealed
  `isWindow_comp_mul`). Once `T ≥ log(log x / log 2)/κ` the compressed level is in `(1, 2]` (`compress_level`), where the sealed level-2
  base applies: the compressed signal reads no primes, and with zero pole moment its Weil form is `≥ 0` (`compress_to_base`, from
  `RH.Stitch.B2.primeComb_eq_zero_of_le_two` and `photonFree_le_two`). Going down, the inner horizon compresses `e^{2y}` times faster
  than the outer one, `y` the touching angle: `κ₋ = e^{2y}κ₊` (`inner_rate`); for rung `D` a time `T` at `r₋` is a time `(D − 1)T` at `r₊`
  (`foldKerr_inner_rate`). What this does not give: the form of the original window. Compression changes the form (`weilForm_dilate`:
  the moment at `λ` and the comb at `λ` enter), so getting back up from the base to level `x` is exactly the widen/golden step that is
  open; `compress_to_base` also needs the pole moment of the compressed signal, not of `g`. By hand, not in Lean: rung `D ≤ 3` has corner
  level `D − 1 ≤ 2`, inside the sealed base (`D = 3` is level 2, the first prime); the lattice rungs `D = 8, …, 32` have corner levels
  `7, 15, 23, 31`, above it.
* **The corner as the object RH is about** (Tom: "chas it all the way prove its the fundmntal objct"; 9 more theorems, 54 in all). At the
  touching angle both ergosurfaces sit at `r = M` (`corner_radius`); for fold rung `D` that is `Re w = D/4`, the one line `rungRefl D`
  fixes (`foldKerr_corner`, from the sealed `rungRefl_fixed_iff`). `RiemannHypothesis` iff no rung with `2 < D ≤ 4` has a zero of
  `rungM D` on its corner line (`rh_iff_corner`, from the sealed `rh_of_rungDefinite`, `rungDefinite_of_rh`), equivalently iff every rung
  no hotter than the photon rung (inner temperature `κ₋/(2π) ≤ 1/(4π)`) has a zero-free corner (`foldKerr_temp_le_photon_iff`,
  `rh_iff_corner_temperature`): cooling the photon black hole to extremal sweeps the corner from `Re w = 1` down to `½` (and its mirror
  `1 − D/4` from `0` up to `½`), and RH is that the sweep meets no zero. Above the photon rung: the lattice rungs `D = 8k` are definite and
  `D = 8n + 12` are not (`lattice_rungs`, from `rungDefinite_of_gt_four`, `not_rungDefinite_twelve_add`). The modular surface's
  resonances are the photon rung's zeros: for `0 < Re s < ½`, `φ` has a pole at `s` iff `rungM 4 (2s) = 0` (`photon_rung_resonances`), so
  RH iff every resonance has `Re(2s) = r₋`, the photon rung's inner horizon (`rh_iff_resonances_inner_horizon`), and the Lax–Phillips
  line `Re μ = −¼` is `(r₋ − M)/2` (`lp_rate_inner_depth`). What this does not do: prove any corner zero-free below `D = 4`. That is RH
  itself; its downward form is the sealed-equivalent `RH.FoldOrbits.FoldStep` (definiteness propagates down from `D` to `(D − ε, D]`,
  `foldStep_iff_rh`), which is the same open content as `widen_core`.
