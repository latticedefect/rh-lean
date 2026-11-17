# gross_keating — can Gross–Keating intersection numbers supply the height half of the Born–height door? (H106)

The task (from the session that ran the H102–H106 read of `fresh_start/` against `thesis_final/14_number_theory/`; Tom's
words there: "see if there is any number theory and stuff I had worked out for RH that could be useful that got flattened
or disproved in thesis final", "putting stuff in hints is a good idea", "yeah make tasks for all of these and get them in"):
for each field of `RH.Thesis.BornHeight.Construction`, hypothesis by hypothesis, say whether a Gross–Keating-type statement
implies it, implies part of it, or is unrelated. Where it supplies something, state it in Lean and wire it through the
Born–height door. Where it cannot, say which inequality is RH-strength.

**Verdict.** A Gross–Keating-type statement supplies one thing: the sign of its own coefficients. In a `Construction` that
sign is already given by the type of the height term, since `height_psd` is met by the one-dimensional form `y·z`. It does
not supply `split`, and `split` is where everything is. Given any Born half `b`, a height half exists exactly when
`‖b x g‖² ≤ weilForm x g` on every pole-free window of every level (`heightHalf_iff`). With `b = 0` that is the sealed
`WeilHodgeIndex` (`heightHalf_zero_iff`), so RH. This inequality is the RH-strength part, and no local statement reaches
it.

Lean: `GrossKeatingHeight.lean`, namespace `RH.GrossKeatingHeight`, 15 declarations, no `sorry`, every one on
`[propext, Classical.choice, Quot.sound]` (`GrossKeatingHeight.out`, `lake env lean` at the pin). The door is
`riemannHypothesis_of_gkHeight`, which goes through the sealed `RH.Thesis.BornHeight.riemannHypothesis_of_construction`.

## 1. What was read

- Lean: `Definitions/Def_RH_Thesis_BornHeight.lean` (the `Construction` structure),
  `Theorems/Thm_RH_Thesis_BornHeight_nonempty_construction_iff.lean`, the intake source
  `plans_2026-10-31/ricci/BornHeight.lean` (with its docstring: Born part coherent, `p` inert, Gross–Waldspurger;
  height part incoherent, `p` split, Gross–Zagier / Kudla; positivity by Faltings–Hriljac). The converse is the degenerate
  construction `√weilForm`, height 0. Also `Definitions/Def_RH_Paths_WeilHodge.lean` (`WeilHodgeIndex`: no pole-free
  window has `0 < −weilForm x g`), the sealed `widen_core_iff_weilHodgeIndex`, `rh_iff_weilHodgeIndex`, and
  `Definitions/Def_RH_Thesis_WeilForm.lean` (`weilForm x g = 2M₀² + (1/π)∫ĝ²k − 2Σ_{n≤x} Λ(n)n^{−1/2}A_g(log n)`).
- The other `ricci/` files were listed but not read line by line: `CMOrders.lean`, `BrandtFixedOdd.lean` (the sealed
  `RH.BrandtTower.amplitude_split`), `FixedOdd`, `PendantDisc`, `RemainderProfile`, `RemainderSplit`, `FLTAtkinLehner`.
  None of them defines a map from windows to vectors, so none gives a `bornVec` or a `heightVec`.
- Hints H42, H58, H78 (the Gross–Waldspurger weights: `w_f ≥ 0` was already a theorem; moving the weights to L-values
  gives no new sign, receipt `2026-10-26_gross_waldspurger`). `LIVE_PROOF.md` 2026-10-31 FIX on `BornHeight.lean`: "No
  known link from Kudla's program to RH for ζ". `LIVE_PROOF.md` l. 4764: the sealed height Gram
  `RH.Thesis.DeBruijnBudget.heightGram_posSemidef` is used by no door. `dag/STATE.md` §7: "A Gram of level vectors gives
  values of `L`, not its zeros".
- Thesis: `thesis_final/14_number_theory/README.md` ("Step 4 (tempered at v=167 via Gross-Keating)", l. 340–410; receipt
  004 item (E); receipt 015), `proof_classical_rh.md` §24.2 ("the Arakelov Eisenstein ideal … whose positivity side,
  Gross–Keating, is already Step 4's unconditional geometry"), `fresh_start/77` Route I ("O(2,32) Cartan-line lift carries
  ζ(s)ζ(s−15) (rootless BW₃₂; H(1) = ∅; Gross–Keating intersection numbers ≥ 0 unconditionally — the function-field
  Hodge-index playbook on the photon's home variety)"). The thesis's Lean file `thesis_final/lean/Framework/NumberTheory/
  GrossKeating.lean` and the receipts `ch14_number_theory/015_local_positivity_brandt_gross_keating.sage`,
  `ch13_engagements/199_gross_keating_bridge.sage`.
- The paper. Gross–Keating, Invent. Math. 112 (1993), is not in `literature/`. `thesis_final/Refs/_inbox/
  gross_keating_1993_intersection_modular_correspondences.md` is the GDZ cover page only (22 lines, the library's terms,
  no text of the paper). The README says "acquired via GDZ, PDF in Refs/_inbox", but no such PDF exists anywhere under
  `~/Developer/new-physics`. Nothing was downloaded. **What is said of the paper below is from memory and from the thesis's
  account of it, not from the text.** None of the conclusions here depend on the paper's details: the Lean takes the
  Gross–Keating-type statement as the brief states it (local multiplicities ≥ 0 whose weighted sum is an Eisenstein
  Fourier coefficient), and every theorem holds for every such statement.

## 2. The Gross–Keating-type statement, as stated in Lean

`GKType`: cycles meeting properly, indexed by `Idx`; for each `t` a finite set of primes `supp t` where they meet;
multiplicities `loc p t ≥ 0`; and `eisCoeff t = Σ_{p ∈ supp t} loc p t · log p`. The coefficient stands for the Fourier
coefficient at `t` of the weight-2 Siegel–Eisenstein series (in Kudla's reading, its central derivative). The Lean does
not need to know what it is a coefficient of, because the door uses nothing about it except its sign
(`GKType.eisCoeff_nonneg`). That is the first finding: the Born–height door has no slot for the identification with the
Eisenstein series. The identification is GK's content and the thesis's "Step 4", and the door only sees a nonnegative
number.

From memory, for orientation only (not read here). Gross–Keating compute the intersection number of three Hecke
correspondences `T_{m₁}, T_{m₂}, T_{m₃}` on `M × M` over `ℤ` (M the moduli stack of elliptic curves), when they meet
properly (`m₁m₂m₃` not a square). The intersection sits at supersingular points in finitely many characteristics. It is a
sum over positive definite ternary forms with diagonal `(m₁, m₂, m₃)` of local terms `α_p(Q)·log p`. The match with a
genus-3 weight-2 Eisenstein series is their observation (1.19), the one the thesis attributes to Kudla–Zagier, and Kudla
then made it a theorem about the central derivative. At ramified places the thesis's own reading (README l. 390–410) is
that the identification is Yuan–Zhang–Zhang's Conjecture 5.5.1, with only their Proposition 5.5.2 proved.

## 3. Field by field

| field of `Construction` | what a Gross–Keating-type statement gives | Lean |
|---|---|---|
| `E`, `nacg`, `ips` (the Born space) | unrelated: data, and GK is on the incoherent side (supersingular, derivative), not the coherent one (`p` inert, values) | — |
| `bornVec` | unrelated: the Born half is Gross–Waldspurger / Siegel–Weil values (H42, H58, H78); GK gives no map from windows | the door takes any `bornVec` (`GKHeight.bornVec`) |
| `F`, `nacgF`, `ipsF` (the height space) | unrelated: GK suggests `F` = ℝ-span of cycles but gives no inner product, and `F`'s inner product is used by no other field | `GKHeight.toConstruction` takes `F = ℝ` |
| `heightForm` | part, at most: GK gives the finite-place values of a pairing on *properly meeting* cycles, not a bilinear form on a space; self-pairings are never proper intersections | `GKHeight` replaces the form by the coefficients themselves, `heightForm = LinearMap.mul ℝ ℝ` |
| `height_psd : ∀ y, 0 ≤ heightForm y y` | unrelated, and free. Free: the form `y·z` on `ℝ` (or `0`) meets it on any space (`heightHalf_iff`, ⇐). Unrelated: GK's `≥ 0` is for proper intersections, and nonnegative entries do not make a form semidefinite (`hyp_basis_nonneg`, `hyp_hodge`: entries `0, 1, 1, 0`, the class `(1, −1)` of square `−2`). The arithmetic source of a semidefinite height would be Faltings–Hriljac (global: the Néron–Tate height of a degree-0 divisor is minus its Arakelov self-intersection), not GK | `GKHeight.toConstruction.height_psd` = `mul_self_nonneg` |
| `heightVec` | unrelated: GK's cycles are indexed by integers `m` and ternary forms, with no dependence on a window `g` or a level `x` | `GKHeight.cycles`, `GKHeight.weight` are hypotheses, supplied by nothing |
| `split`, hypothesis `1 < x` | unrelated: GK numbers do not depend on `x` | — |
| `split`, hypotheses `IsWindow x g`, `poleMoment g = 0` | unrelated: GK numbers do not depend on `g` | — |
| `split`, the identity `weilForm x g = ‖bornVec x g‖² + heightForm (heightVec x g) (heightVec x g)` | part: if the height term is a nonnegative combination of GK coefficients, GK gives its sign (`GKHeight.height_nonneg`), and the square root that makes it a `heightForm` value (`GKHeight.toConstruction`). That sign is the one `height_psd` already gives for free. The identity itself, the Weil form of `ζ` on every pole-free window written that way, is not given, and its existence is RH (`nonempty_gkHeight_iff`, `gkSplit_noBorn_iff`) | `GKHeight.split` (open input), `riemannHypothesis_of_gkHeight` |

## 4. The Lean (`GrossKeatingHeight.lean`)

- `GKType`, `GKType.eisCoeff_nonneg`: the statement and its only sign.
- `GKHeight G`: a Born half plus, on every pole-free window, `weilForm x g = ‖bornVec x g‖² + Σ_{t ∈ cycles x g}
  weight x g t · eisCoeff t` with `weight ≥ 0`. `GKHeight.toConstruction` gives a `Construction` (height space `ℝ`,
  form `y·z`, height vector `√(height term)`, and the GK sign is used for the square root). **Door:**
  `riemannHypothesis_of_gkHeight : GKHeight G → RiemannHypothesis`, through the sealed
  `RH.Thesis.BornHeight.riemannHypothesis_of_construction`. Its open input is `GKHeight.split`.
- `nonempty_gkHeight_iff G : Nonempty (GKHeight G) ↔ RiemannHypothesis`, for every `G`, including `G` with no cycles
  (the converse uses the Born half `√weilForm`).
- `gkSplit_noBorn_iff G (ht₀ : 0 < G.eisCoeff t₀)`: with no Born half, a representation of the Weil form on every
  pole-free window as a nonnegative combination of `G`'s coefficients exists iff RH. One positive coefficient is enough,
  because the cone the coefficients span is then `[0, ∞)`, so the representation exists exactly when the Weil form is
  `≥ 0`.
- `HeightHalf b`, `heightHalf_iff b`: for any Born half `b` into any real inner product space, a height half exists
  (any `F`, any form with `h y y ≥ 0`, any vector map) iff `‖b x g‖² ≤ weilForm x g` on every pole-free window at every
  level `x > 1`. `riemannHypothesis_of_heightHalf`: through the sealed door. `heightHalf_zero_iff`: with `b = 0`, iff the
  sealed `WeilHodgeIndex`. `heightHalf_zero_iff_rh`: iff RH, through the sealed `rh_iff_weilHodgeIndex`.
- `hyp`, `hyp_basis_nonneg`, `hyp_hodge`: the hyperbolic plane (two rulings of `ℙ¹ × ℙ¹`): basis values `0, 1, 1, 0`
  are all `≥ 0`, the ample class `(1, 1)` has square `2`, and the class `(1, −1)` is orthogonal to it with square `−2`.
- `pointCount_nonneg`, `eq_sqrt_of_castelnuovo_one`: the function-field model (§5).

## 5. Local against global: which inequality is RH-strength

**The RH-strength inequality on this route is `‖bornVec x g‖² ≤ weilForm x g` for every pole-free window `g` of every
level `x > 1`** (`heightHalf_iff`). Any Born half can only make it harder, since `‖b‖² ≥ 0`. With the Born half `0` it is
`WeilHodgeIndex`: no pole-free window has `0 < −weilForm x g`. That is a sealed equivalent of RH and of the live path's
open statement (`rh_iff_weilHodgeIndex`, `widen_core_iff_weilHodgeIndex`). A Gross–Keating statement cannot reach it, for
three reasons, each checked:

1. **It has no window in it.** `split` is required for every `x > 1` and every pole-free `g`. GK numbers are indexed by
   triples of integers and by ternary forms. A map from windows to cycles (`GKHeight.cycles`, `weight`) is exactly what is
   missing, and once one is given, its existence with the identity is RH (`gkSplit_noBorn_iff`). This is the record's
   negative "a Gram of level vectors gives values of `L`, not its zeros" (`STATE.md` §7) once more. Fourier coefficients
   of Eisenstein series, and their central derivatives, are products of local densities. They are *values* of `ζ` and of
   quadratic `L`-functions at fixed points, not the zeros (from memory of the Siegel–Weil and local-density formulas;
   not re-derived here).
2. **Local nonnegativity is not semidefiniteness.** GK's `≥ 0` is the length of a finite module at a proper
   intersection. A self-pairing `heightForm y y` is never a proper intersection. Nonnegative entries can sit in an
   indefinite form: `hyp_hodge` is the Hodge index signature `(1, 1)`, negative on the orthogonal complement of the ample
   class. That orthogonal-complement sign is exactly the one `WeilHodgeIndex` asks of `−weilForm` on the photon-orthogonal
   windows. Even where a global semidefinite height exists unconditionally (Néron–Tate on a Jacobian, by Faltings–Hriljac,
   from memory), its sign comes from the global theorem and not from the local multiplicities. And it lands in
   `height_psd`, which is free anyway.
3. **In the one setting where the Hodge-index playbook works, local positivity is strictly weaker than RH.** Route I of
   `fresh_start/77` invokes Weil's proof for curves. There the local positivity is the fixed-point count
   `N_n = Γ_{Frobⁿ} · Δ ≥ 0` (a proper intersection, multiplicity 1). In the genus-one model with eigenvalues `a, q/a`,
   every count is `≥ 0` for every real `a ∈ [1, q]` (`pointCount_nonneg`: `N_n = (aⁿ − 1)((q/a)ⁿ − 1)`). Only the global
   Castelnuovo–Severi bound `|N_n − qⁿ − 1| ≤ 2g q^{n/2}`, the Hodge index on `C × C`, picks out the line. Already at
   `n = 1` it forces `a = √q` (`eq_sqrt_of_castelnuovo_one`). The analogue of the counts in `weilForm` is
   `Λ(n) n^{−1/2} ≥ 0`, the local weight `log p` at each prime power. It is nonnegative in Mathlib
   (`ArithmeticFunction.vonMangoldt_nonneg`) and enters `weilForm` with a minus sign, times the sign-indefinite
   autocorrelation `A_g(log n)`. So the local positivity is already in the Weil form, and it is not what decides the sign.

## 6. The thesis's use, read against this

- "Step 4 (tempered at v = 167 via Gross–Keating)" is not a height positivity. It is temperedness of the Eisenstein
  sector at the ramified place, argued as follows: BW₃₂ is rootless ⇒ the norm-2 representation number is 0 ⇒ the
  Whittaker derivative at norm 2 vanishes. The thesis's own 2026-06-10 verdict is that GK's local theory at the ramified
  place is theorem-grade (their Prop. 5.4), but its identification with the Eisenstein derivative is GK (1.19) /
  YZZ Conjecture 5.5.1 there. It is a vanishing statement (a coefficient equal to 0), not an inequality, and it says
  nothing about windows.
- The thesis's Lean for it (`thesis_final/lean/Framework/NumberTheory/GrossKeating.lean`) is axioms. The lattice `bw32`
  and its properties are `axiom`s, `representationDensityNorm2` is `opaque`, and the two "theorems"
  (`whittaker_derivative_eq_intersection`, `tempered_at_ramified_from_rootless`) are axioms with conclusion `True`. It
  carries no content and cannot be ported: here `axiom` is forbidden, and a `True` conclusion states nothing.
- Receipt 015's "local intersection positivity" is the entrywise nonnegativity of Brandt matrices `B_ℓ(167)` (counts of
  isogenies). Its own docstring says "the open step is the global assembly". `hyp_hodge` is why entrywise nonnegativity
  gives no definiteness.
- §24.2's "Arakelov Eisenstein ideal … whose positivity side, Gross–Keating, is already Step 4's unconditional geometry".
  The unconditional part is the local multiplicities' sign (§2). On the Born–height route that sign fills
  `height_psd`, which costs nothing. The missing construction §24.2 names (an archimedean divisibility) is a statement
  of RH's strength on its own, as the thesis says.
- Route I's O(2,32) line "carries ζ(s)ζ(s−15)": that is an `L`-function of an Eisenstein series, whose zeros are `ζ`'s
  zeros and their shift by 15. RH for it is RH for `ζ`, which is the lock of H103. A Gross–Keating theory on O(2,n) for
  self-dual lattices exists from memory (Li–Zhang's arithmetic Siegel–Weil for GSpin Shimura varieties; not read here).
  It would give the same kind of object, arithmetic degrees equal to Eisenstein-derivative coefficients, and the same
  three obstructions of §5 apply.

## 7. Open input, and what would change the verdict

The door `riemannHypothesis_of_gkHeight` is open in `GKHeight.split`: a map from windows to finitely many properly
meeting cycles with nonnegative weights, so that `ζ`'s Weil form on every pole-free window is a Born square plus the
weighted Gross–Keating coefficients. That is RH (`nonempty_gkHeight_iff`). What would change the verdict is an identity
that expresses `weilForm x g`, on a window, as an arithmetic self-intersection on a space where the Hodge index theorem
is proved. The record has no such space: `LIVE_PROOF.md` 2026-11-14 on the Arakelov count of `ℤ ⊗ ℤ` (linear where
Weil's argument needs quadratic growth), and the Connes–Consani Riemann–Roch read (NEG for quadratic growth on the
square).

Not done: the paper's text was not read (no copy; Tom to say whether to fetch it from GDZ). The Li–Zhang O(2,n) theory
was not looked up. No computation was run: the question was logical, and the three obstructions are proved in Lean, not
measured.

## 8. Seal

Not sealed; Tom has not asked. The file is ready, and its door applies the sealed Born–height door. If Tom says yes, the
command is:

```
/usr/bin/python3 scripts/seal_whole.py seal GrossKeatingHeight
```

(The stem is resolved through the row `GrossKeatingHeight` in `scripts/intake_modules.tsv`. The module would be
`Vendor/Whole/Nov17/GrossKeatingHeight.lean`. Its imports are frozen statements and Mathlib only, so it needs no other
whole-file module.)
