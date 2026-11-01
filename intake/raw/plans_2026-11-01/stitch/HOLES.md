# HOLES: what is still open in `Stitch.lean` (2026-11-01)

`RH.Stitch.riemann_hypothesis_stitched : RiemannHypothesis` (file `Stitch.lean`, compiles with `lake env lean` in about 90 s)
is built from the sealed reductions `zeta_ne_zero_of_base_and_transfer` and `riemann_hypothesis_of_zeta_ne_zero`, a base
case and a step. Its only `sorryAx` comes through **one** hole, `RH.Stitch.TransferStep.widen_core`. The earlier second
hole, `base_gap`, is closed.

```
'RH.Stitch.B2.photonFree_le_two'                    depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.Stitch.TransferStep.transfer_step_of_core'      depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RH.Stitch.riemann_hypothesis_stitched'             depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

## Hole 1, `base_gap`: FILLED, and it reaches the whole range `x <= 2`

```lean
theorem RH.Stitch.B2.photonFree_le_two : ∀ x : ℝ, 1 < x → x ≤ 2 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g
```

The largest `x₀` certified is `2` itself, so no gap is left below 2. The stitched `base` is this lemma. It replaces both
the sealed `photonFree_le_seventeen_tenths` and the unproved `17/10 < x <= 2` piece. It does not use Connes–Consani
Theorem 1 or its N1/N2.

**Method.** It is the `band/Band.lean` method (Connes–Consani §3 reduction `g = h/4 − h''`, certified digamma lower
bounds for `k(j/4)`, the sealed `cumulative_bathtub`) with the band bound changed:

* `band/Band.lean` bounded `∫_0^T ĥ²` through the **Hilbert–Schmidt norm** `sqrt(tr (GC)²)` of the degree-`2M` Taylor
  kernel. That is larger than the top eigenvalue the bathtub really needs. Numerically (Sage, `dps` 40–60) the HS version
  with nodes at `j/2` stalls at x ≈ 1.75–1.8 (cumulative sum `−4.5` at 1.8). Replacing HS by the top eigenvalue is
  positive up to 2: the fine-grid LP with the true eigenvalue gives `+66` at x = 2, with HS it fails from ≈ 1.88.
* The top eigenvalue is certified exactly. For the moment vector `μ_m = ∫ h v^{2m}`, the Gram matrix
  `G = (∫ v^{2(m+m')})` and the kernel matrix `C`, Lean proves (`bessel_poly`, `qform_le_of_ldl`) that `μᵀCμ ≤ Λ ∫h²`
  whenever `S G = I` and `Λ S − C = Lᵀ D L` with `D ≥ 0`. The kernel recomputes `S` (Gauss–Jordan over `ℚ`), the exact `LDLᵀ`
  and all identities (`nodeCheck`, `decide +kernel`). The tables only supply `M_j`, `Λ_j`, `θ_j`, `κ_j`
  (`gen_band2_tables.py`, nothing in them is trusted).
* Remaining parameters: nodes `T = j/4`, `1 ≤ j ≤ 64` (all 64 are certified; the tail beyond `T = 16` uses `φ_64`),
  Taylor degree `M_j` from 2 to 12, support half-width `347/1000 ≥ log 2 / 2`, `k(0) > −5.39` (sealed
  `archKernel_zero_gt2`), 120 series terms. The final exact sum `φ_64 + Σ min(0, φ_i − φ_{i+1}) θ_{i+1}` is `+10.2248`
  (`numeric_cert64`, about 0.08 % of the scale of `φ_64`, so the margin is thin but it is exact rational arithmetic).
* `x = 2` exactly: the new prime power `2` appears in the comb, but `autocorr g (log 2) = 0` for a window of level 2
  (`autocorr_endpoint_zero`), so `primeComb 2 g = 0` (`primeComb_eq_zero_of_le_two`).

Not RH-strength, as stated in the brief. Nothing here is sealed yet: `Stitch.lean` is an intake file. To seal it one
would cut it into nodes (`photonFree_le_two` and its lemmas) on a `replan/` branch. The statement to freeze is the one above.

## Hole 2, `transfer_step`: DECOMPOSED, the core is RH

`transfer_step : ∀ x ≥ 2, PFLevel x → ∀ y ∈ [x, x+1], PFLevel y` is now **proved from** one integer statement:

```lean
theorem RH.Stitch.TransferStep.widen_core (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g := by
  sorry
```

In words: the fixed form `W_n` (primes `≤ n`) stays nonnegative on pole-free windows when the support grows from
`log n / 2` to `log(n+1) / 2`.

Proved pieces (all in `Stitch.lean`, no `sorry`):

| lemma | content |
|---|---|
| `B2.autocorr_endpoint_zero` | a window of level `y > 1` has `autocorr g (log y) = 0` (the integrand lives on one point) |
| `weilForm_succ_eq` | for `g` of level `n+1`: `weilForm (n+1) g = weilForm n g` (the term `n+1` of the comb is that endpoint value) |
| `step_succ` | `widen_core` ⇒ `PFLevel n → PFLevel (n+1)` |
| `transfer_step_of_core` | the real-variable step: floor, `pfLevel_mono`, two integer steps, `pfLevel_mono` again |
| `widen_core_of_step` | conversely, `transfer_step` at `x = n`, `y = n+1` gives `widen_core` |
| `widen_core_iff` | `widen_core` ⇔ `PFLevel (n+1)`, so the hypothesis `h` is not even needed to state it |
| `weilForm_succ_eq_of_vonMangoldt_zero` | if `Λ(n+1) = 0`, the comb is unchanged for **every** `g` |

**Why it is RH-strength.** `widen_core` is equivalent to `PFLevel (n+1)`, and `∀ n ≥ 2, PFLevel n` together with the
base case is photon-free positivity at every level, which is RH by the sealed `photonFree_iff_rh`. The hypothesis
`PFLevel n` is the only information the statement gets, and it does not control the new directions. The step adds no prime
(at an integer level `n+1` the new prime-power term vanishes), it only widens the cone of test functions, so the whole
content is "the window form has no new negative direction on the extra support".

**What the sealed structure does and does not give.**
* `PhotonSplit.nonneg_iff_photonFree_and_resolvent`, `photon_split`, `EvenGround.simple_even_ground`, `ground_pos` are
  theorems about `Matrix n n ℝ` (finite, `Fintype n`). The window form lives on smooth even functions on
  `[−log n/2, log n/2]`, which is not a finite matrix. The finite-dimensional ghost/ground-state picture
  (`A₀ + 2|cosh⟩⟨cosh|`, one negative square, `R(1 + 2R) ≥ 0`, `R → −1/2`) says that `PFLevel` means "`A₀` has at most one
  negative square" and that this is stable under adding Z-matrix terms only if the second eigenvalue stays `≥ 0`. That
  last inequality is the core, and no sealed result proves it.
* The window analogue of `photon_split` (positivity ⇔ photon-free positivity ∧ `R(1+2R) ≥ 0` for the Weil form on
  windows) is not in the tree; it would split the full form `StabilityHypothesis` into `PFLevel` plus a resolvent
  inequality, but both halves are still RH-strength (`leaf_iff_stability` and `photonFree_iff_rh`).
* `BrandtTower`, `KreinLanger`, `LocalWeil.pen_frickeOdd_nonneg`, units 17 to 19 (flip, CM points, FLT level involution):
  finite-level analogues. They prove inertia statements for the Brandt/pencil forms at **one** level `p`, not a transfer
  between consecutive windows of the Weil form of ζ. I found no sealed statement that maps to `widen_core`.
* Cayley–Dickson, octonion, E₈ (`intake/raw/thesis_lean_framework/Framework/Substrate/`: `FanoOctonion`,
  `G2AsOctonionAutomorphism`, `E8DecompositionF4G2`, `MagicSquareColumn`): dimension and order identities (168 = 8·3·7,
  14 = dim G₂, 248 = 52 + 14 + 182, the magic-square column). None involves a quadratic form on functions on
  `[−log n/2, log n/2]`, the explicit formula or Perron–Frobenius structure. Nothing from there yields a piece.
* The golden-ratio dilation route (`Fib`) is closed by the sealed negative `kernel_ineq_not_eventually` and
  `hcomp_iff_monotone`. A plain dilation `g(ρ·)`, `ρ = log(n+1)/log n`, maps `V_{n+1}` into `V_n` but destroys
  `poleMoment = 0`, and it moves every prime `log p` by `ε log p`, which costs the full comb derivative.

## Files in this folder
* `Stitch.lean`: everything above in one file (namespaces `RH.Stitch.B2`, `RH.Stitch.TransferStep`, `RH.Stitch`).
  It imports only sealed `Theorems.*`/`Definitions.*` and Mathlib; it does not import the 17/10 node.
* `gen_band2_tables.py`: the Sage generator of the tables in section `tables` (`sage -python gen_band2_tables.py 64 120 64`).
* `HOLES.md`: this file.

## Open items for the coordinator
* Nothing was committed or sealed; `Theorems/`, `Definitions/`, `Solutions/`, `Vendor/` were not touched.
* Sealing `photonFree_le_two` means cutting `B2` into nodes (copies of `band_core` with the eigenvalue hypothesis,
  `bessel_poly`/`qform_le_of_ldl`, the rational certificate, the tables, `cell64`/`tail64`, the assembly).
  `ForMathlib/` or `Certificates/` is the natural home for `nodeCheck`, `kap_check`, `all_nodes`, `numeric_cert64`
  (`decide +kernel` only). Heartbeats were not raised.
* The CLAUDE.md "Never" list is respected in this file: no `native_decide`, no `#eval`, no new axiom. `decide +kernel` is
  used as in the sealed Band nodes.
