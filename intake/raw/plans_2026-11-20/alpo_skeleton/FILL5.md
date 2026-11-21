# alpo_skeleton, fifth pass: their construction under the slope layer, reduced to nearly orthogonal lifted rows (2026-11-21)

Tom: "Yes, next layer" (after pass 4: "bring across their construction layer: the auxiliary map, its height, the gains").

Files: `Lift.lean` (namespace `RH.AlpoSkeleton.Lift`, imports `Slope`), `Lift.out`, `build_lift.sh`; scratch
`scratch/hadamard.lean`, `scratch/lift_lemmas.lean`, `scratch/lift_vandermonde.py`, `.out`.
- Build (repository root): `sh intake/raw/plans_2026-11-20/alpo_skeleton/build_lift.sh`, about 10 s.
- The script compiles `Slope.lean` to `.lake/alpo_skeleton_scratch/Slope.olean` first, when that file is missing or stale.

`Lift.out`:
- one `declaration uses sorry` (`lift_on_windows`), no errors;
- `#print axioms` for 9 declarations: 8 on `[propext, Classical.choice, Quot.sound]`;
- `riemannHypothesis_lift` adds `sorryAx`, through `lift_on_windows` and Core's `host_on_windows`.

## 1. Their construction, as read

Read as text, statements and definitions only (`.lake/alpo/x/lean/src`):
- `Formalism/SharpRestriction/GlobalTheoremInputs.lean` l.60–175;
- `Formalism/LocalRingCardinality/DataDIVDefs.lean` l.1–45;
- `Formalism/LocalRingCardinality/DataArith.lean` l.55–160;
- `Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean` l.76–140 and l.340–375;
- `Formalism/LocalRingCardinality/KernelPlaceMeanBound.lean`.

At each point `x` of a family's windows there is a record `D7` (`RhoDetPrimeEqMuTildeMulChiPow.lean:76`). Its parts:
- **Field and host:** ranks `R`, a host CM field `E/F`, and a totally complex Galois field `LL`.
- **The lifts:** words `u`, each with a member of the lift (`mem u`, Harish-Chandra parameters `hcW u`).
- **The auxiliary map:** `div : DivData LL Word` (`DataArith.lean:139`), with Hermitian lattices `RR` and `Nu u` and the map
  `Bk u : Nu u →ₗ dual RR`.
- **Bk as periods:** `BuRational` (`:364`) says `Bk` is the Bessel-period pairing `Bu u (jN φ) (jEE x)` read in `LL`.
  `besS` (`:353`) is the period `⟨F, P_u φ⟩`, and `BesselId` identifies `Bu` with it up to isometries and a nonzero scalar.

`GlobalTheoremInputs` (`GlobalTheoremInputs.lean:158`) is `LinkG ∧ LinkS ∧ LinkIRR ∧ LinkDIV ∧ LinkMu`. Each input, at the
record:

| input | what it says (as read) | here |
|---|---|---|
| `LinkS_at` | the lifts' Gram data: `hsSq u u' ≤ (1 + η₀) duS u · duS u' / D*` off the diagonal, `hsDiagFull ≤ e₀ duS u`, with `η₀, √e₀ ≤ e^{−x^{ε/8}}` (`LinkS`) | `nearOrth`: each row's Gram entries off the diagonal add up to less than its own |
| `LinkG_at`, inert clause | at a place `w` over an inert prime: `LocLe w ⌊ur τ_w⌋ (NuLat u) (MramL u)` (the kernel lattice lies `τ_w` deep, `DataDIVDefs.lean:31`), and `Σ_j Σ_t (vonMangoldtClassSum − loG) − m flG ≤ Σ_j gain − τ_w` | `dvd_row` (row `i` divisible by `p^{depth i p}`) and `count` (the depths cover `m · ask`) |
| `LinkDIV_at` | `Bk u ≠ 0 → htMap(Bk u) ≤ h u`, and `muDual RR + h u − Fo ≤ MAIN u + err`, with `h = hExpl6` (`KernelPlaceMeanBound.lean:25`: `SZbP + Σ_j kernelPlaceMeanBound − Σ_j L6lo − meanE log κ`, `L6lo` built from `logHook n a = Σ_i log Γ(a_i + n − i) − Σ_{i<l} log(a_i − a_l + l − i)`) | `height`: `log Π_i ‖row i‖ ≤ m · main + E` |
| Harder–Narasimhan (`TheoremF`, through `LatGeom`) | the slope theorem for the map | Hadamard's inequality (`abs_det_le_rowNorm`) |
| `LinkMu`, `LinkIRR` | the kernel's slope against the gains; irreducibility | not needed at this rank |

Not read: how `HypsAlt` builds the records; `link_brest_alt`, `wire_sel_alt`, `toRows_alt`; `DivisionPackageFace.ofOpen`,
`NumFacts`, `rhs_le_record`; `kerPlace`, `SZbP`, `aPlus`.

## 2. On our objects (`Lift.lean`)

§1, three facts about an integer square matrix, proved from Mathlib:
- `abs_det_le_prod_norm`, `abs_det_le_rowNorm`: Hadamard, `|det A| ≤ Π_i ‖row i‖`, from
  `Orientation.abs_volumeForm_apply_le` and `volumeForm_robust`.
- `pow_sum_dvd_det`: if every entry of row `i` is divisible by `p^{d i}`, then `p^{Σ d i} ∣ det A`. Each term of the Leibniz
  sum takes one entry from each row.
- `det_ne_zero_of_nearOrth`: a diagonally dominant Gram matrix `A Aᵀ` gives `det A ≠ 0`, by Levy–Desplanques
  (`det_ne_zero_of_sum_row_lt_diag`) and `det(A Aᵀ) = det A²`.

§2, `LiftAux Λ ξ x m E`, with fields `A`, `nearOrth`, `S`, `prime`, `depth`, `dvd_row`, `count`, `height`.
`LiftAux.inertAux` makes `Z = det A` an `InertAuxM`:
- nonzero by near-orthogonality;
- divisible by `p^{Σ_i depth i p}`;
- of size at most `log Π ‖row i‖` by Hadamard.

§3, on windows:
- the door `inertAuxOnWindows_of_lift`, into the slope layer's node;
- `everyCharacter_of_lift` and `riemannHypothesis_of_lift`, from the hosts and `LiftOnWindows`;
- node `lift_on_windows` (`sorry`).

The chain on this route is now: `RiemannHypothesis` ← `EveryCharacter` ← `WindowBound` ← (`host_on_windows`,
`UnitBoundOnWindows`). `UnitBoundOnWindows` ← `InertAuxOnWindows` ← `LiftOnWindows`, which is `lift_on_windows`.
There are two `sorry`s: `host_on_windows` and `lift_on_windows`.

## 3. What the node asks, field by field, and the quick test

The shape alone is the bound (reasoning, not in Lean). A diagonal matrix with entries `D_i` has orthogonal rows and
`det = Π D_i`, and every nonzero integer row divisible by `D_i` has length at least `D_i`. So choosing the depths after the
count gives a `LiftAux` exactly when `ask − main ≤ E/m`, up to rounding. As in pass 4, the content of the node is a
construction in which:
- the depths come from a reason;
- the lengths are known without the prime count;
- the rows stay nearly orthogonal.

Quick test (`scratch/lift_vandermonde.py`, `.out`; scratch, not a receipt): the integer-point Vandermonde as lifted rows,
`v_i = (1, i, …, i^{N−1})`. This is the auxiliary of the Stepanov tests in `level_z`.

| N | log\|det V\| | Hadamard Σ log‖v_i‖ | loss | loss/(N² log N) | Gram margin (needs > 0) |
|---|---|---|---|---|---|
| 5 | 5.66 | 20.21 | 14.55 | 0.3615 | −253.8 |
| 10 | 48.96 | 137.39 | 88.43 | 0.384 | −1.8e8 |
| 20 | 317.11 | 806.20 | 489.09 | 0.4082 | −4.4e23 |
| 40 | 1787.39 | 4304.68 | 2517.30 | 0.4265 | −1.2e61 |
| 80 | 9295.47 | 21622.71 | 12327.24 | 0.4396 | −4.4e148 |

So the Vandermonde rows are as far from orthogonal as rows get, and Hadamard over-counts their size by about
`0.44 N² log N`, more than the determinant itself. A polynomial (Stepanov) auxiliary cannot go through this layer. Its size
has to be computed exactly (as `level_z` did), and there it met the linear excess `c(μ) x`, `c ≥ 0.0083`. In the outside
tree's construction, near-orthogonality of the lifted forms is what lets the size be read from the rows' lengths. Those
lengths are known from a period formula; that is `hExpl6`, whose archimedean part is the `Γ`-terms of `logHook`.

What the record has against each field (searched in `dag/intake_graph.jsonl` and `dag/graph.jsonl` by name, statements not
composed here):
- **nearOrth:** orthogonality of Hecke eigenvectors (`RH.BrandtTower.Op_isSymmetric`,
  `RH.Connections.NullWindow.eigen_orthogonal`, `RH.Connect.BrandtGolden.golden_mass_orthogonal`). Those are real or
  algebraic eigenvectors, not integer rows.
- **dvd_row:** depth 1 at every prime at once for a reason, `RH.StepanovChase.adams_collapse_mod_p` (`hasseDeriv b (X^{p^n}) ≡
  0 mod p`, `0 < b < p^n`); Eisenstein congruences mod a level (`RH.FillM8.BrandtCert.Eisenstein.eisenstein_congruence`). No
  supersingular-reduction divisibility at the inert primes is in Lean.
- **height:** Ramanujan at every prime level (the FLT tree's `ramanujan_every_level`, memory `all-levels-bound-is-in-the-record`)
  bounds Hecke eigenvalues; no period formula, Rallis inner product or `Γ`-term height is in Lean.

Kerr (reading, not in Lean). The record's Kerr object is the archimedean factor (`kerr_of_rh/FRAMING.md`: `Γ(¼ + it/2)`, the
throat `|Γ(D/4 + it/2)|²`). In this layer the archimedean side enters only through `height`; in their tree that is
`hExpl6`'s `Γ`-terms (`logHook`: `log Γ(a_i + n − i)` against the Weyl-dimension differences). The inert primes enter
through `dvd_row` and `count`, whose weights are the slope layer's `kap_inert_pow` (odd powers of the prograde × retrograde
Kerr pair, `inert_pair_kerr`). No Lean statement joins `logHook` to `RH.Bootstrap.Kerr`.

## 4. Not read, not done

- Not proved: the converse `UnitBoundOnWindows → LiftOnWindows` by the diagonal matrix (the reasoning in §3).
- Not stated: their `LinkMu`, `LinkIRR`, or the variation over words (`HComp`).
- The next layer down is the record's construction (`HypsAlt`, `TopShape.lean:33`): how the lifted forms' Bessel periods
  are built, why they are nearly orthogonal, and where the depths at the inert places come from. Not read.
