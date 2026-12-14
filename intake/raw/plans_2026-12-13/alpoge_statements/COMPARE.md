# COMPARE — Alpöge's 41 statements against rh-lean

## What the release is

Levent Alpöge released 41 Lean statements as `statements_only` (`upstream/`).
- Each file ends `theorem statement : Statement := sorry`. The `sorry` stands where a proof is withheld. We cannot check
  those proofs, so here every `Statement` is a hypothesis, and no `sorry` enters rh-lean.
- Taken together, the 41 are one program: effective height inequalities over all places of a number field, with the
  analytic ERH beside them.
  - **The hub is Vojta's inequality** (`VojtaConjecture`): `h_K + h_D ≤ N^{(1)}_S(D) + ε h_A + O(1)` outside a proper
    closed set, with explicit error terms.
  - **Classically it implies:**
    - abc (`AbcInequality*`) and Szpiro (`SzpiroConjecture*`);
    - Roth, Ridout and Schmidt's subspace theorem (`EffectiveRoth`, `EffectiveRidout`, `EffectiveSubspace`), which are
      Vojta for hyperplanes;
    - Bombieri–Lang (`BombieriLang*`, `UniformBombieriLang`), which is Vojta for general type;
    - effective Mordell, Faltings and Shafarevich (`EffectiveMordell*`, `MordellPlaneCurves`, `EffectiveFaltings*`,
      `EffectiveShafarevich`, `ShafarevichVarieties`), which are curves and abelian varieties;
    - the uniform counts (`UniformMordellCount*`, `SharpMordellConjecture`), which go through Bombieri–Lang.
  - **The Galois side:** `SerreUniformityQuestion`, `TorsionConjecture`, `HeightConjecture`, `LangSilvermanConjecture`.
  - **Unlikely intersections and recurrences:** `ZilberPink*`, `SkolemProblem`, `SkolemPositivity`.
  - **Effective Diophantine corollaries:** `FourTermEquation`, `PolynomialValues`, `FueterPolya*`, `ErdosSzemeredi`,
    `ClassGroupsAndFields`, `BogomolovMiyaokaYau` (a Parshin-type bound).
  - **The analytic side:** `ExtendedRiemannHypothesis`, `ArtinHolomorphy`, `DedekindConjecture`.

## Where it meets rh-lean

**The analytic side, proved here** (`Compare.lean`, `CompareKerr.lean`; axioms in `Axioms.out`).
- `criticalLine_of_alpoge`: Alpöge's ERH implies OpenAI's `CriticalLine` (our copy `RH.OpenAIERH.CriticalLine`).
  - OpenAI's extra clause, `g 1 ≠ 0`, follows: `s = 1` has `Re s = 1 > 0` and is off the line.
- `riemannHypothesis_of_alpoge`: Alpöge's ERH implies Mathlib's `RiemannHypothesis`, our RH root's statement, through
  `CriticalLine.riemannHypothesis`.
- `kerrPicture_of_alpoge`: it gives the record's `KerrPicture`, through `RH.KerrOfRH.kerrPicture_of_rh`.
- **`alpoge_iff`: Alpöge's ERH is exactly OpenAI's `CriticalLine` together with `NoZeroRightOfOne`.** `NoZeroRightOfOne`
  says no entire continuation of `(s − 1) ζ_K` vanishes on `Re s ≥ 1`.
  - The two statements differ only on `Re s ≥ 1`: Alpöge forbids zeros there; OpenAI asks only `g 1 ≠ 0`.
  - The proof uses the identity theorem (`eq_of_eq_on_re_gt_one`): two entire functions equal on `Re s > 1` are equal.
  - So once OpenAI's `CriticalLine` is closed in the port (`../../plans_2026-12-12/openai_erh/port/`, three of its four
    inputs discharged), Alpöge's ERH needs only the classical nonvanishing of `ζ_K` on `Re s ≥ 1`. That is not in
    Mathlib at our pin.
- Our GRH root: Alpöge's ERH at cyclotomic fields gives GRH for Dirichlet `L`, through `ζ_{ℚ(ζ_N)} = ∏ L(s, χ*)`. That
  factorisation is not in Mathlib. OpenAI's `FormalConjectures.lean` takes the same step through Artin `L`. **Open here.**
- `ArtinHolomorphy`: Artin `L`-functions of nontrivial irreducible representations are entire. OpenAI's
  `ArtinCriticalStrip` (proved in the port from `CriticalLine`) allows poles on the line and says nothing off the strip.
  **Neither implies the other**; together they place every zero of an Artin `L`-function on the line.
- `DedekindConjecture`: `ζ_K / ζ_k` is entire. It follows classically from Artin holomorphy. **Unrelated** to our roots.

**The height side: the same inequality as ours, read in the hard direction.**
- `OneSitePrice.total_drop_le` / `levelZ_price` (`../../plans_2026-12-12/openai_erh/`, standard axioms) prove
  `Σ_p v_p(Z) log p ≤ log |Z|`. This is the product formula, the trivial direction. The local contributions are counted
  with multiplicity: the untruncated counting function.
- abc and Vojta are the hard direction. The truncated counting function `N^{(1)}` (Alpöge's `logarithmicRadical`, each
  prime once) bounds the height up to `ε`. abc is `h ≤ (1 + ε) · rad + C`; LevelZ's collapse is
  `Σ mult_p log p ≤ log |Z|`. The radical replaces the multiplicity.
- OpenAI's `ArithmeticBound` is a height inequality of the same shape for tensors: `ProductFormulaAt`, a weighted sum
  over places bounded by the archimedean size. `levelZ_manySite` is its many-site arithmetic side.
- The hard direction is in the record since 2026-12-14: OpenAI's abc, ported (`../../plans_2026-12-14/abc_port/`). At `ℚ`
  it is Alpöge's height inequality `AbcInequalityFields` read at `F = ℚ`, with some constant
  (`RH.AbcRow.abc_iff_height_rat`, `Vendor/Whole/Dec14/AbcRow/AbcHeight.lean`). His `logarithmicRadical` at `x = n/d` is
  `log rad(|n| · d · |n − d|)` and his height is `log max(|n|, d)`. His `AbcInequalityRationals` implies OpenAI's and holds
  with some constant (`RH.AbcRow.abc_of_alpoge`, `naturalInequalityAt_exists`). What his statements add at `ℚ` is the
  explicit constant, and beyond `ℚ` the number fields. No statement of rh-lean implies or is implied by Szpiro, Roth,
  subspace, Mordell, Faltings or Vojta.

**The Galois side.**
- `SerreUniformityQuestion`, `TorsionConjecture`, `HeightConjecture` and `LangSilvermanConjecture` use the Galois action
  on torsion points.
- The nearest in rh-lean is `../../plans_2026-12-12/glued_genus/` (`GlobalHolonomy`: Galois representations with given
  Frobenius traces). That concerns automorphic eigen-systems of a lattice genus, not torsion of abelian varieties.
- **Unrelated.**

## Lean between Alpöge's own statements

Most classical links between the 41 (Vojta ⇒ abc ⇒ Szpiro, the sharp ⇒ plain forms) **are not short in Lean, and are open
here.** Each file declares its own copy of its structures: `SmoothCurve`, abelian varieties, `ProjVariety`, Weierstrass
data and conductors. Lean treats two copies of a structure as different types, even with identical text.
- Example: `UniformMordellCountSharp.Count` is `UniformPoints (b ↦ ack 11 (b + 5))`, and `UniformMordellCount` is
  `UniformPoints degreeBound`. `degreeBound` is far larger, and the two `UniformPoints` have the same text. The
  implication still needs an isomorphism between the two `SmoothCurve` structures before monotonicity in the bound applies.
- Only statements written in Mathlib's own objects join directly. `ExtendedRiemannHypothesis` is one, and it is the one
  joined above.

## All 41

| file | claim (from the Lean) | nearest in rh-lean | relation |
|---|---|---|---|
| ExtendedRiemannHypothesis | every number field: an entire `(s−1)ζ_F`, all zeros with `Re s > 0` on `Re s = ½` | `RH.OpenAIERH.CriticalLine`; RH root; `KerrPicture` | **proved**: ⇔ `CriticalLine ∧ NoZeroRightOfOne`; ⇒ RH root; ⇒ `KerrPicture`; ⇒ GRH root open |
| ArtinHolomorphy | Artin `L` of nontrivial irreducible ρ is entire | `ArtinCriticalStrip` | neither implies the other |
| DedekindConjecture | `ζ_K/ζ_k` and the compositum quotient are entire | — | unrelated (classically follows from Artin) |
| VojtaConjecture | Vojta's inequality, explicit error terms | `levelZ_manySite`, `ArithmeticBound` (same shape) | hub; its `ℙ¹ ∖ {0, 1, ∞}` case over `ℚ` is abc, proved (OpenAI) |
| AbcInequalityRationals | abc over ℚ, constant `tower 3 (12n+90)` | OpenAI's `abc.variants.lt_constant_mul` (port) | **implies OpenAI's** (`abc_of_alpoge`); holds with some constant (`naturalInequalityAt_exists`) |
| AbcInequalityFields | abc over number fields, three forms | OpenAI's abc (port) | **at `ℚ` with some constant ⇔ OpenAI's abc** (`abc_iff_height_rat`) |
| AbcInequalityRelative | relative and constant-slope abc | same | same |
| SzpiroConjecture | Szpiro over number fields and over ℚ | — | unrelated (classically ⇐ abc) |
| SzpiroConjectureSharp | sharp Szpiro, `j`-height, Faltings height, Tamagawa | — | unrelated |
| EffectiveRoth | effective Roth | — | unrelated (Vojta for hyperplanes) |
| EffectiveRidout | effective Ridout | — | unrelated |
| EffectiveSubspace | effective subspace theorem | — | unrelated |
| EffectiveMordell | effective Mordell height bound, plane curves | — | unrelated |
| EffectiveMordellSharp | sharp Mordell, Siegel, superelliptic | — | unrelated |
| MordellPlaneCurves | effective Mordell, `max h(x), h(y)` form | — | unrelated |
| SharpMordellConjecture | sharp ψ-height bounds for pointed curves | — | unrelated |
| UniformMordellCount | uniform point count for genus ≥ 2 | — | unrelated |
| UniformMordellCountSharp | sharper count and small models | — | unrelated; ⇒ `UniformMordellCount` open (separate structures) |
| EffectiveFaltings | effective Faltings off cosets | — | unrelated |
| EffectiveFaltingsCosets | explicit Ackermann-level Faltings/Mordell–Lang | — | unrelated |
| EffectiveShafarevich | small plane models with good reduction outside `S` | — | unrelated |
| ShafarevichVarieties | Shafarevich for hypersurfaces and general-type varieties | — | unrelated |
| BombieriLangConjecture | Bombieri–Lang plus an effective form | — | unrelated (Vojta for general type) |
| BombieriLangHeights | effective height bounds for general-type and hyperbolic points | — | unrelated |
| BombieriLangHypersurface | points on a bounded hypersurface, uniformly | — | unrelated |
| UniformBombieriLang | uniform Bombieri–Lang over function-field towers | — | unrelated |
| BogomolovMiyaokaYau | Parshin-type bounds for stable models of curves | — | unrelated |
| HeightConjecture | stable/Néron-model height bounds for abelian varieties | `glued_genus` (Galois reps) | unrelated |
| LangSilvermanConjecture | Lang–Silverman height lower bound, height gap | — | unrelated |
| SerreUniformityQuestion | mod-`p` Galois image of non-CM elliptic curves is large | `glued_genus` `GlobalHolonomy` | unrelated |
| TorsionConjecture | uniform torsion bound for abelian varieties | — | unrelated |
| ZilberPinkConjecture | Zilber–Pink for pure and mixed Shimura data, with bounds | — | unrelated |
| ZilberPinkHeights | heights of optimal subvarieties, model bounds | — | unrelated |
| SkolemProblem | Skolem problem decidable, explicit bounds | — | unrelated |
| SkolemPositivity | positivity of linear recurrences decidable | — | unrelated |
| FourTermEquation | `Σ c_i x_i^N = 0` height bound, `N ≥ 7` | — | unrelated |
| PolynomialValues | few values of binary forms; sector bijections | — | unrelated |
| FueterPolyaConjecture | polynomial bijections of `ℕ²`, `ℤ²`, `ℚ²` | — | unrelated |
| FueterPolyaExplicit | `z₁^n + 3 z₂^n` injective on `ℚ²` for huge odd `n` | — | unrelated |
| ErdosSzemeredi | effective sum-product over number fields | — | unrelated |
| ClassGroupsAndFields | power-saving field counts and class-group torsion | — | unrelated |
