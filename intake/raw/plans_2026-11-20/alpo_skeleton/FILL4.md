# alpo_skeleton, fourth pass: the slope engine under the per-unit inequality, reduced, on our objects and the Kerr holes (2026-11-21)

Tom: "start going through their work and see if you can fill it elegantly and reduced", "but still keep our kerr framework".

Files: `Slope.lean` (namespace `RH.AlpoSkeleton.Slope`, imports `Core` and `KerrFactor`), `Slope.out`, `build_slope.sh`.
Build (repository root): `sh intake/raw/plans_2026-11-20/alpo_skeleton/build_slope.sh`, 15–29 s. LEAN_PATH puts
`.lake/alpo_skeleton_scratch/` (Skeleton, Core) first and `.lake/intake_build/` (Bootstrap, KerrFactor) last. Both directories
hold FamilyDoor, FamilyUpper, HeckeTwoTrace, StepanovWindows and UpperLandau, so those names resolve to the skeleton's copies.
Bootstrap and KerrFactor import none of them.

`Slope.out`: one `declaration uses sorry` (`inert_aux_on_windows`) and no errors. `#print axioms` for 13 declarations:
- 11 are on `[propext, Classical.choice, Quot.sound]`;
- `windowBound_slope` and `riemannHypothesis_slope` also show `sorryAx`, through `inert_aux_on_windows` and Core's
  `host_on_windows`.

The outside tree (`.lake/alpo/x/lean/src`) was read as text, statements only:
- `Formalism/SizeWindowBrackets/SChain.lean` l.1–80 (`SizeData₂`, `Ident`, `RestSize`, `ChainCore`);
- `Formalism/RankGapBounds/MeanBoundSecondForm.lean` l.1–200 (`Data`, `Consts`, the eleven conjuncts,
  `MeanBoundSecondForm`);
- `Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean`: `each_unit_bound_statement` (l.175), its
  statement and first twelve lines only.

## 1. Their engine, and what it reduces to

`each_unit_bound_statement` (`LevelOfCongruence.lean:175`) proves `PointwiseBoundVariant`, that is `ASK ≤ Main + ErrX` at
each unit. The proof is real-number algebra on the eleven conjuncts of `SizeData₂` (`SChain.lean:17`), whose fields are in
`MeanBoundSecondForm.lean`.

Read as a chain, the inequality has four links:

| link | theirs (`MeanBoundSecondForm.lean`) | ours (`SlopeChain`) |
|---|---|---|
| the count is at most the gains plus a loss | `Losses`: `umean (ASK − Ga) ≤ LoP` | `losses : ask − gain ≤ loss` |
| the gains raise the kernel lattice's slope | `SlopesN`, second clause: `muM + Ga + Fo − Ee − Lo ≤ muN` | `slopesN : muM + gain + fo ≤ muN` |
| Bost's slope inequality for the nonzero auxiliary map `Bk` | `SlopeIneq`: `s − log|W| − (1 − del)⁻¹(4 uF log(1 + HH/uF) + (η + 4√e) HH) ≤ muCC`, with `s = wmean_u (muN − h)` | `slopeIneq : muN − height ≤ muCC` |
| the height against the main term | `DIV`: `muCC + h − Fo ≤ Σ_t (m (ph(aT) − aT logOm) − aT log T) + err` | `div : muCC + height − fo ≤ muM + main + err` |

`SlopeChain.ask_le` (`ask ≤ main + err + loss`) is the whole deduction, by `linarith`.

The other conjuncts, and where each went:
- Folded into `div`: `Count` (the lower bound on `log T`), `EComp` (`Ee ≈ m · sumA · lg`) and `Slopes` (the bounds on
  `muM`). Combined, the `lg` terms cancel and the `log(π/v)` and `log(v/π)` terms cancel. What is left of
  `Σ_t m (ph(aT) − aT logOm) − Σ_t aT log T + Ee − muM` is `Main = Σ_j Σ_t aT (log aT − 1 − γ + LpL − mean_ρ log w)` plus
  errors.
- Dropped at one unit and one place: `HComp` (the variation of `h + Σ aT log T` over `W`) and `HHBound`, `FParams` (the
  corrections of the slope inequality). At `|W| = 1` with `del = η = e = 0` the slope inequality is `muN − h ≤ muCC`.
- `QuotientSlopeBoundsWith`: not read; it enters only `ErrX`.
- `HidaSetting`: the positivity side conditions; not needed.

## 2. At rank one over `ℤ` the slope inequality is the product formula

`slopeIneq_rank_one`: for a nonzero integer `Z` divisible by `p^{mult p}` at the primes of `S`,
`Σ mult p · log p − log |Z| ≤ 0`. This is the record's sealed M5 count, `RH.StepanovM5.sum_mult_log_le_log_abs`.

`SlopeChain.ofInt` makes any such integer a slope chain:
- gains `= Σ mult p log p`, with the kernel's slope equal to the gains;
- height `= log |Z|`, with the frame and target slopes `0`;
- the count condition is `losses` with no loss, and the size condition is `div`.

So at rank one their engine is our auxiliary integer (`LevelAuxM`, `GzAuxM`, `LevelZ.IntSystem`). Their Harder–Narasimhan
machinery (`TheoremF`, `frame_theorem_sharp`, per TOPG_AUDIT Q3b) is needed only for the higher-rank lattices over the CM
field `K` in their construction, not for the deduction.

## 3. Core's node narrowed to an object

`InertAuxM Λ ξ x m E` is the rank-one slope chain at Core's inert-prime count, with these fields:
- `Z : ℤ`, `Z ≠ 0`, and `p^{mult p} ∣ Z` for the primes of `S`;
- **count**: `m · ask Λ ξ x 1 ≤ Σ_{p∈S} mult p · log p`;
- **size**: `log |Z| ≤ m · main Λ ξ x 1 + E`.

Proved from it (standard axioms):
- `InertAuxM.sub_le`: `Gm x − Tw x ≤ E/m`, by the chain and Core's `ask_sub_main` at `w = 1`;
- `unitBoundAt_of_inertAux`: with `E = 2 m x^{1/2+Cε}` and `m` in `MultWindow ε x m`, Core's `UnitBoundAt`, through
  `unitBoundAt_of_le`;
- `unitBoundOnWindows_of_inertAux`: `InertAuxOnWindows ψ → UnitBoundOnWindows ψ`, Core's node;
- `windowBound_of_inertAux` (N4), `everyCharacter_of_inertAux` (the GRH root's statement, through the proved N3
  `formB_strip_cyc` and `imprimitive`) and `riemannHypothesis_of_inertAux`. Each takes `∀ ψ, HostOnWindows ψ` and
  `∀ ψ, InertAuxOnWindows ψ`.

Node (`sorry`): `inert_aux_on_windows ψ : InertAuxOnWindows ψ`. In their tree this is `ChainTied`'s existence, produced by
`linkCore` (`LossesSmallShares.lean:38`) from the family's auxiliary maps `Bk` (`DataArith.lean:139–156`). Per the remark,
those maps are the `m`-fold theta lift.

The chain on this route is now:
- `RiemannHypothesis` ← `riemannHypothesis_of_everyCharacter` ← `imprimitive` ← `zeroFreeAll_of_windows`, which takes N3
  (proved) and `WindowBound`;
- `WindowBound` ← `windowBound_of_nodes` (the `core_gm` route), which takes `host_on_windows` (**sorry**) and
  `UnitBoundOnWindows`;
- `UnitBoundOnWindows` ← `unitBoundOnWindows_of_inertAux` ← `inert_aux_on_windows` (**sorry**).

Strength: `InertAuxOnWindows ⇒ UnitBoundOnWindows` is proved. The converse is not proved here. Choosing the exponents after
the count (rounding, as `RH.LevelZ.ofAux` and `exists_aux_rounding_once` do for the other auxiliaries) should give an
integer from the bound itself, at a rounding cost of about `Σ_{p≤x} log p ≈ x = m · x^{1/2}`. So the shape alone adds
nothing; the content is a construction of `Z` whose size comes from how it is built, not from the count.

Relation to `LevelZ`:
- `LevelAuxM` / `IntSystem` count every prime with the level weight `c(n) = (6o + 2) + Σ 2 Re χ(n)` and bound `Gm` directly
  (`Gm_le_of_levelAuxM`).
- `InertAuxM` counts the host's inert prime powers and bounds `Gm − Tw`, so it also needs the host bound.
- Both are rank-one slope chains. They are two slots for the same kind of object, against two different counts.

## 4. The inert primes in the Kerr picture

The record's Kerr hole of a prime is `RH.Bootstrap.Kerr`, with `M = (p + 1)/4`, `a = √p/2`, `r₊ = p/2`, `r₋ = ½`. Its
Euler factor on the line is `RH.KerrFactor.euler_factor_normSq`: `|1 − u/√p|² = (4/p)(M − a Re u)`.

- `inert_pair_kerr`: `|1 − u/√p|² · |1 + u/√p|² = (4/p²)(M(p²) − a(p²) Re u²)`. The host's value `ξ(p) = −1` reverses
  the second hole's spin. The prograde and retrograde holes of an inert prime multiply to the Kerr hole of `p²` at the
  doubled angle. This is the record's doubling (`RH.KerrDoubling`, `t ↦ t² − 2`) at the level of the Euler factor.
- `kap_inert_pow`: for a real host with `ξ(p) = −1`, `kap(p^i) = (1 − (−1)^i)` times the level's class weight: twice it at
  odd `i`, `0` at even `i`. Their `vonMangoldtClassSum` (`DataParams₂.lean:240`) also sums over odd `i` only.
- `kap_split_pow`: at a split prime (`ξ(p) = 1`) the weight is `0` at every power.

Reading (classical, not in Lean):
- At an inert prime `p`, every norm from the host's field has even `p`-valuation (`p` stays prime in `O_K`, so
  `v_p(N α) = 2 v_p(α)`).
- So no auxiliary built from norms of the host's integers can carry the count, which lives on the odd powers. The Gaussian
  Vandermonde of `level_z` (its count is `ζ_{ℚ(i)}`'s, weight `Λ(n)(1 + χ₋₄(n))`) is such an auxiliary: its weight is `0`
  exactly where the inert count's is `2`.
- The inert divisibility therefore has to come from something that is not a norm. In the remark that is item 2:
  `D^p ≡ 0` on a CM curve, i.e. the supersingular reduction at the inert `p`, and the `p`-divisibility of
  `D^a θ(0)/Ω^a`. Items 8 and 10 are the `m`-fold theta lift and the lower bound on its divisibility.
- The inert count is `2 · (the count over ℚ) − (the count over K)`. A quotient `V_ℚ²/V_K` would need a lower bound on
  `K`'s count. An auxiliary gives only upper bounds, so that route is closed.

## 5. What is left on this route, and the next layer of theirs

There are two nodes, both stated on our objects:
- **`host_on_windows`** (Core): their `PairEx` (`MeanSquareBounds/pairEx.lean:112`). It is a mean square over quadratic
  twists of enormous conductor in a polylogarithmic range, plus a zero-free box near `Re s = 1`. TRACE_TOPDOWN §2(a) calls
  it "plausible unconditional"; this was not checked. Nothing in our record proves it.
- **`inert_aux_on_windows`** (here): the construction. In their tree it is the class `HypsAlt` and
  `shape_closed_link_n_of_green` (`ThirdPlaceSeries/TopShape.lean:33`), which build the family's `D7` records. Those records
  carry:
  - the auxiliary map `Bk : Nu → dual RR` between Hermitian lattices over a CM field (`DataArith.lean:139–156`);
  - its height, pinned to an explicit formula `hExpl6` (`KernelPlaceMeanBound.lean:25`, `FamP.h_eq`, `ParConsts.lean:73`);
  - the gains at the inert places (`LinkG_at`, `GlobalTheoremInputs.lean:122–136`), supplied through the division package
    `DivisionPackageFace.ofOpen` (`Formalism/LocalToGlobal/Divisibility/RecBridgeMkF.lean:15`).

The next statement layer to bring across is those statements: what `Bk` is (a column pairing of an "indefinite package",
`RecBridge.lean:600–626`), what `hExpl6` adds up, and where the gains come from (`NumFacts`, `rhs_le_record`). None of them
has been read yet.

## 6. Not read, not done

- Not read: the proof of `each_unit_bound_statement` past its first lines (`Ga_bound5`), `QuotientSlopeBoundsWith`,
  `ErrX`'s terms one by one, `PointwiseBoundVariant`'s definition.
- Not proved: the converse `UnitBoundOnWindows → InertAuxOnWindows` (rounding); the even valuation of norms at inert primes;
  `kap ≥ 0`.
- No quick test was run. The trivial inert auxiliaries (the inert part of a Vandermonde) are circular, because their size is
  a sum over the inert primes, which is the unknown itself (N4_MECHANICS §2, item 2).
