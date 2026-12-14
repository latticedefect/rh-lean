# openai_erh — OpenAI's ERH as nodes, with doors to our roots (2026-12-12)

Tom:
- "the openAI new reiman hypothesis should have some good stuff its stronger extends to Dedekind zeta functions over
  arbitrary number fields & consequently, finite order Hecke L functions."
- Then: "fetch their five definition files and rebuild it".

This follows Tom's rule for outside proofs:
- their statements and definitions are the specification;
- the chain is stated on our pin, with `sorry` at their theorems;
- their tree is never imported or built.

**Read, end to end:**
- their files:
  - `Main.lean` (the copy in `../glued_genus/sources/openai-erh/`)
  - `LFunction/EulerFactors.lean`, `Rational.lean`, `LFunction/CriticalStrip.lean`, `Comparison/CriticalLine.lean` (in
    `sources/`)
- our files:
  - the two roots, and `Thm_RH_riemann_hypothesis_of_zeta_ne_zero` with its solution
  - `../../plans_2026-11-22/masullo/GoldenDedekind.lean`
  - `Vendor/Whole/Nov20/AlpoClose.lean:25`
  - Mathlib's `DedekindZeta.lean`

**Not read:**
- their `DedekindZeta` module (`IsContinuation`, `meromorphicZeta`), `HeckeNonvanishing`, the class field theory, the
  Transcendence tree and the paper;
- `LFunction/Hecke.lean` and `FinitePlace.lean`, which were checked out, but only their declaration lines were listed.

## In the tree (2026-12-13)

Seventeen files (then four more, below) moved raw (`git mv`, CLAUDE.md "The loop") to `Vendor/Whole/Dec12/OpenaiErh/<File>.lean`, modules
`Vendor.Whole.Dec12.OpenaiErh.<File>`, names unchanged: `ERHDefs`, `AlpoLevel`, `ConstructionA`, `CountJoin`, `LevelJoin`,
`GmJoin`, `OneSitePrice`, `ManySitePrice`, `ManySiteLevelZ`, `ExcessJoin`, `CodeTensor`, `DoublingChain`, `FrobTorus`,
`ConstructionE8`, `Rung32`, `Split32`, `Isometry32`. Only import lines changed: bare names became tree names; OpenAI's
modules (`OAI.…`) are imported verbatim from the port's lean_lib `OAIPort` (`Ports/OpenaiErh`), which replaces
`port_layer.py`'s 40-module statement layer; `FrobTorus` imports the tree's Dickson (`Vendor.Oct31.Dickson`, whose
namespace is `RH.CFSG…`; inside `namespace RH.…` the file's `CFSG.…` names resolve to it). Each was built as its own lake
target, in dependency order (`tree_build.log`); `scripts/mk_roots.sh` puts them in `Vendor.lean`; `AxiomsTree.lean` prints
every theorem's axioms from the tree (`AxiomsTree.out`, run with `lake env lean`).

`ERHDefs` is now aliases (`abbrev`, same names and arguments) of OpenAI's own definitions in the port
(`OAI.NumberTheory.ExtendedRiemannHypothesis.Rational`, `…LFunction.EulerFactors`), not a copy of their text: the copies
were different types from the port's, so the port's theorems could not close the nodes by `exact` (rho-delta's point).

Then (2026-12-13, after rho-delta closed three of `ERHNodes`' nodes from the port, 85917352f): `ERHNodes`, `ERHDoors`,
`GoldenDoor` and `RootCheck` moved into the tree too. The one node the port does not supply, `heckeOfDirichlet`, is split out
into `HeckeOfDirichletNode.lean` here (still `by sorry`); in the tree `dirichletCriticalLine_of_nodes` and
`generalizedRH_of_nodes` take `HeckeOfDirichlet` as hypothesis, and `RootCheck` imports the tree's GRH root
(`Theorems.Thm_RH_generalized_riemann_hypothesis`) in place of the scratch `RootGRH`. `RH.OpenAIERH.riemannHypothesis :
RiemannHypothesis` is on `[propext, Classical.choice, Quot.sound]` from the tree (`AxiomsTree.out`).

Still here, and why:
- `HeckeOfDirichletNode.lean`: the open node and its application `generalizedRH_of_node`.
- `ERHUnder` holds the four input nodes of OpenAI's Theorem 1.1; the rho-delta session closes and moves it.
- `build.sh` and `port_layer.py` were the scratch build; they are superseded (no scratch builds).

## Files and build

`sh intake/raw/plans_2026-12-12/openai_erh/build.sh` takes about 13 min (mostly the kernel checks of `Rung32`, `Split32` and `Isometry32`), plus about 2 min the
first time for their layer and 2.5 min for the record's Dickson port.
- The `lake build` of this checkout is absent, so the script compiles three record files into `.lake/openai_erh_scratch/` under
  their own module names: `Def_RH_Golden_Chi5`, `S_RH_riemann_hypothesis_of_zeta_ne_zero` and `GoldenResidue`.
- It also builds `RootGRH`, which is the GRH root file less its `import Architect` and `@[blueprint` lines, because
  LeanArchitect is not built here.

| file | contents | output |
|---|---|---|
| `ERHDefs.lean` | their definitions as their text (`-- PORT:` lines only: namespace, module header) | `ERHDefs.out`: empty |
| `ERHNodes.lean` | `DirichletCriticalLine`, `HeckeOfDirichlet` (ours); the four nodes; their `exists_heckeLFunction`, `exists_artinLFunction` closed from the nodes | `ERHNodes.out`: the four `sorry` warnings, nothing else |
| `ERHDoors.lean` | the ideals and primes of `𝓞 ℚ` (`cardinality_ideals_rat`, `dedekindZeta_rat`, `absNorm_prime`, `primeEquiv`); doors (a), Hecke → Dirichlet, (b), Dirichlet → RH, Masullo at every `K`; the doors applied to the nodes | `ERHDoors.out`: empty |
| `GoldenDoor.lean` | door (c) at `RH.GoldenResidue.K` | `GoldenDoor.out`: empty |
| `RootCheck.lean` | door (b) typed by `type_of% @RH.generalized_riemann_hypothesis` | `RootCheck.out`: empty |
| `Axioms.out` | `#print axioms` for every theorem of the folder | all on `[propext, Classical.choice, Quot.sound]` except the 8 nodes (`ERHNodes`, `ERHUnder`) and their 8 applications, which add `sorryAx` |
| `scratch/` | quick tests: `ratzeta_try.lean`, `eulerfactors_port_try.lean` (their definitions compile as is), `hecke_door_try.lean` | — |
| `ERHUnder.lean` | their four inputs of Theorem 1.1 as nodes; their `critical_line_of_comparison` to our `CriticalLine` and to RH | `ERHUnder.out`: the four `sorry` warnings |
| `port_layer.py` | compiles their 40-module statement layer from `sources/lean` on our pin (three `-- PORT:` edits) | their modules under `.lake/openai_erh_scratch/oai/` |
| `CountJoin`, `LevelJoin`, `AlpoLevel`, `GmJoin`, `ExcessJoin` | the join of their Frobenius-class count with Dirichlet characters and Alpöge's level (`NODES.md`) | each `.out` empty |
| `OneSitePrice`, `ManySitePrice`, `ManySiteLevelZ` | LevelZ in their tensor prices (`NODES.md`) | each `.out` empty |
| `CodeTensor` | the code chain `RM(1, n)` as the `n`-th tensor power of the `ℤ/2` hole, priced (`NODES.md`) | `.out` empty |
| `DoublingChain` | the doubling Z₂ → E8: Kerr rung horizons as the Frobenius pair, ergosphere, flip, code (`NODES.md`) | `.out` empty |
| `ConstructionA`, `Rung32`, `Split32`, `Isometry32` | Construction A with a certified basis, in general; the two rank-32 codes and their even unimodular lattices; the split between the codes, and between the lattices (`NODES.md`). the kernel checks take most of `build.sh`'s 13 minutes | each `.out` empty |
| `ConstructionE8` | E8 from the rung-3 code: Construction A of `RM(1, 3)` isometric to `ℤ⁸` with `CartanMatrix.E₈` (`NODES.md`) | `.out` empty |
| `FrobTorus` | the record's Huppert II.8.4 (Dickson port, compiled as module `Dickson`) at the rungs `q = 2^m − 1`: the Frobenius inversion doubles the torus to `D` (`NODES.md`) | `.out` empty |
| `ARITHMETIC_BOUND.md`, `reading/` | their `ArithmeticBound` proof read in four parts, set against these files | — |

## The chain, from Lean

```
Under.primeTarget, hasDigitPrimes, arithmeticBound, gainLowerBound          (nodes; their four inputs, ERHUnder.lean)
 └─ Under.criticalLine_of_inputs (their critical_line_of_comparison) ─────→ CriticalLine   (proved; also riemannHypothesis_of_inputs)
dedekindZeta_criticalLine : CriticalLine                                  (node; their Theorem 1.1)
 ├─ CriticalLine.riemannHypothesis ──────────────────────────────────────→ RiemannHypothesis   (door (a), proved)
 ├─ dedekindZeta_zeros_re_of_criticalLine / golden_… ─────────────────────→ Masullo's target    (door (c), proved)
 └─ heckeCriticalStrip_of_criticalLine : CriticalLine → HeckeCriticalStrip (node; their Corollary 1.2, class field theory)
     └─ dirichletCriticalLine_of_heckeCriticalStrip (+ heckeOfDirichlet, node) → DirichletCriticalLine  (proved)
         ├─ generalizedRH_of_dirichletCriticalLine ──────────────────────→ GRH root            (door (b), proved)
         └─ riemannHypothesis_of_dirichletCriticalLine ──────────────────→ RiemannHypothesis   (proved)
```

The open inputs of the GRH route are `dedekindZeta_criticalLine`, `heckeCriticalStrip_of_criticalLine` and
`heckeOfDirichlet`. The RH route needs only `dedekindZeta_criticalLine`.

## What is proved (standard axioms)

**`cardinality_ideals_rat`, `dedekindZeta_rat`.** `𝓞 ℚ` has one ideal of each norm, so `ζ_ℚ = ζ` on `Re s > 1`. Their
`Rational.lean:25,44` has the same lemmas under the same names and with the same argument: `(n)` has norm `n`, and an ideal of
norm `n` contains `n`, so it divides `(n)` with a cofactor of norm 1. Ours are written independently, before their file was
read, and agree with theirs.

**`absNorm_prime`, `primeOf`, `primeEquiv : FinitePrime ℚ ≃ Nat.Primes`.**
- The map is `v ↦ N(v)`.
- `N(v)` is prime because `v = (N(v))` is a prime ideal, and `c ∈ v` gives `N(v) ∣ c` (`Ideal.absNorm_dvd_absNorm_of_le`).
- `(p)` is prime because its norm is irreducible (`Ideal.isPrime_of_irreducible_absNorm`).

**Door (a) `CriticalLine.riemannHypothesis`.**
- It has their name and statement (`Rational.lean:85`). Their proof goes through `nontrivial_zero_in_strip` and their
  `IsContinuation`; ours does not.
- At `K = ℚ`, `g` and `(s − 1)ζ(s)` agree on `ℂ ∖ {1}` by the identity theorem. A zero of `ζ` with `1/2 < Re s < 1` is
  therefore a strip zero of `g`.
- Mathlib covers `Re s ≥ 1`, and the record's first reduction (`P2MW.S_RH_riemann_hypothesis_of_zeta_ne_zero.solution`)
  covers the left half.

**`dirichletCriticalLine_of_heckeCriticalStrip`.** For `χ` mod `N`:
1. `HeckeOfDirichlet` gives `ψ`, and their `HeckeCriticalStrip ℚ ψ` gives `D` with `HasHeckeEulerFactors ψ D`.
2. For `S` = the primes `v` with `N(v) ∣ N`, it gives `L` with `IsLFunction D S L` and `RegularOffCriticalLine L`. `S` is
   finite through `primeEquiv` and the divisors of `N`.
3. The factors match. On `S` the factor is `1`, and `χ(p) = 0` (`MulChar.map_nonunit`). Off `S`, `D v s = 1 − χ(p) p^{-s}`.
4. `Equiv.hasProd_iff` along `primeEquiv` and `HasProd.unique` with Mathlib's `DirichletCharacter.LSeries_eulerProduct_hasProd`
   give `L = L(χ, ·)` on `Re s > 1`.
5. `L − L(χ, ·)` is meromorphic on `ℂ ∖ {1}` (their `nf` field), and its order is `⊤` at `2`, hence everywhere there. So `L`
   agrees with `L(χ, ·)` on punctured neighbourhoods.
6. Off the line in the strip, `RegularOffCriticalLine` makes `L` analytic and nonzero at `s`. By continuity
   (`tendsto_nhds_unique`), `L(χ, s) = L s ≠ 0`.
7. Their `IsLFunction` puts `if v ∈ S` under `open scoped Classical`, so the door is stated under the same scope.

**Door (b) `generalizedRH_of_dirichletCriticalLine`.**
- The node covers the strip, and Mathlib's `LFunction_ne_zero_of_one_le_re` covers `Re s ≥ 1`.
- `RootCheck.lean` types the door by the root constant, so the kernel checks the conclusion.
- The statement is word for word `RH.AlpoClose.EveryCharacter`, the input of the `AlpoClose`, `GRHWire`, `MasulloGolden` and
  `MasulloGaps` doors. That match is by text only: `AlpoClose` imports `Theorems` modules, which need LeanArchitect.

**`riemannHypothesis_of_dirichletCriticalLine`.** At the character mod `1`, `L = ζ`.

**`dedekindZeta_zeros_re_of_criticalLine` and door (c) `golden_dedekindZeta_zeros_re_of_criticalLine`.**
- `f − g/(s − 1)` has order `⊤` everywhere, so a strip point of positive order of `f` is a zero of `g`.
- Door (c) is this at `RH.GoldenResidue.K`, with the binders of `RH.MasulloGolden.golden_dedekindZeta_zeros_re` and `h`
  replaced. That match is by text only: `GoldenDedekind.lean` cannot be rebuilt here, because the `.lake/hecke_touch_scratch`
  and `.lake/alpo_topshape_scratch` modules its build needs are absent.

## Their statements taken as nodes, against ours, hypothesis by hypothesis

### `CriticalLine` (their `Rational.lean:17`; the node's statement, their `Main.lean:16`)

- **The statement.** It is their text: `K : Type` with `[Field K] [NumberField K]`, and an entire `g` with `g 1 ≠ 0`,
  `g = (s − 1) · NumberField.dedekindZeta K` on `Re s > 1`, and every strip zero of `g` on `Re s = 1/2`.
- **The constants.** `NumberField.dedekindZeta` is Mathlib's at both pins. At ours it is the `LSeries` of the ideal counts; at
  `d13f23b7` it was not read.
- **Against RH.** RH is the `K = ℚ` case (door (a)).
- **Against GRH.** The Lean route to GRH is through their Hecke corollary (the next section).
- **A second route.** The cyclotomic factorization `ζ_{ℚ(ζ_N)} = ∏ L(χ)` would give `DirichletCriticalLine` from
  `CriticalLine` directly. It is not in Mathlib at `0df444a`, and in the record it exists only at `N = 5`
  (`RH.GoldenResidue.dedekindZeta_eq`). It stays an attack point that would replace `heckeCriticalStrip_of_criticalLine` and
  `heckeOfDirichlet` by record work.

### `HeckeCriticalStrip` (their `EulerFactors.lean:104`; the node's statement through their `CriticalStrip.lean:37`)

| piece | their definition | against `DirichletCriticalLine` and Mathlib's `L(χ, s)` |
|---|---|---|
| field | every number field `K : Type` | `ℚ` only |
| character | `HeckeCharacter K`: `Ideles K →ₜ* ℂ`, continuous on the units of Mathlib's `AdeleRing (𝓞 K) K`, `= 1` on principal idèles, finite order | `DirichletCharacter ℂ N`. The bridge is `heckeOfDirichlet`, an open node |
| Euler data | `HasHeckeEulerFactors χ D`: at every finite prime `v` a uniformizer exists (`Valued.v x = exp(−1)`), and for every uniformizer `D v s = 1 − χ(ideleSingle v x) N(v)^{-s}` if `χ` is unramified at `v` (trivial on local units), else `1` | Mathlib's `L(χ, s)` has `1 − χ(p) p^{-s}` for `p ∤ N` and `1` for `p ∣ N` |
| removed factors | `∀ S : Finset (FinitePrime K)`: finite primes only, no archimedean places | the door takes `S` = the primes dividing `N`. At ramified primes their factor is already `1`, so `S = ∅` gives the primitive (finite, not completed) Hecke `L` |
| the function | `IsLFunction D S L`: `MeromorphicNFOn L univ`; `HasProd` of the factors (`1` on `S`) to `L s` on `Re s > 1`; `L s ≠ 0` there | `L` is pinned to Mathlib's `L(χ, ·)` on `ℂ ∖ {1}` by the Euler product and the identity theorem. The value at `1` is not used |
| strip | `∀ s, 0 < Re s < 1 → AnalyticAt ℂ L s` | not used by the door. Mathlib proves it for `L(χ, ·)` |
| conclusion | `RegularOffCriticalLine L`: off `Re s = 1/2` in the open strip, `L` is analytic and nonzero (no zero, no pole) | `DirichletCriticalLine`: strip zeros of `L(χ, ·)` on the line. The door proves this from theirs |

The earlier reading, which was made from names and docstrings only, guessed `RegularOffCriticalLine` to mean "strip zeros on the
line". Their definition is stronger: it excludes poles too, and it says "analytic and nonzero" rather than "zeros on the line".
For `L(χ, ·)`, which has no poles in the strip, the two agree.

### `HeckeOfDirichlet` (ours)

`∀ N [NeZero N] (χ : DirichletCharacter ℂ N), ∃ ψ : HeckeCharacter ℚ, ∀ D, HasHeckeEulerFactors ψ D → ∀ v s,
IsUnit (N(v) : ZMod N) → D v s = 1 − χ(N(v)) N(v)^{-s}`.

**Why it is true.**
- Take the idèle class character of the primitive character behind `χ`, with the component on `∏_{q | f} ℤ_q^×` chosen as
  `χ⁻¹`.
- Triviality on the principal idèle `p` then gives `ψ_p(p) = χ(p)` for `p ∤ f`.
- At `p ∤ N`, `ψ` is unramified, and `ψ(ideleSingle p x) = χ(p)` for every uniformizer `x`.

**Where it is missing.**
- Not in Mathlib at `0df444a`.
- Not in the record: Alpöge's `bijective_toFiniteOrder` was on his own `HeckeCharacter ℚ` and is not in this checkout.
- Their `LFunction/Hecke.lean` (`HeckeTransport.asHecke`, from their `CFT.Hecke K`) was not read.

**What proving it takes.** A Lean proof has to build a continuous character of Mathlib's idèles of `ℚ`. That needs the
decomposition `𝔸_ℚ^× = ℚ^× · (ℝ_{>0} × ∏ ℤ_p^×)` on `RestrictedProduct`.

### `ArtinCriticalStrip` (node `artinCriticalStrip_of_criticalLine`)

Stated and closed as in their `Main.lean`. It has no door to our roots; every route to a root goes through the Hecke or
Dedekind nodes.

### The roots' own statements

- `RH.riemann_hypothesis : RiemannHypothesis` is Mathlib's constant, and both RH doors conclude it.
- `RH.generalized_riemann_hypothesis` is checked by `RootCheck.lean`.

## Doors already in the record (search of `dag/ROUTES.md`, `dag/graph.jsonl`, `dag/intake_graph.jsonl`)

The search covered `dedekindZeta`, `DirichletCharacter.LFunction`, `EveryCharacter` and `riemann_hypothesis_of_zeta_ne_zero`.

- **`RH.GoldenResidue.riemannHypothesis_of_dedekindGolden`** (`Vendor.Whole.Nov15.GoldenDoor`).
  - It takes `G` differentiable on `Re s > 1/2`, equal to `(s − 1)ζ_{ℚ(√5)}` on `Re s > 1`, and nonzero there, and gives RH.
  - The golden instance of `CriticalLine` gives `G` and the strip part.
  - `Re s ≥ 1` would need `ζ_{ℚ(√5)} = ζ · L(χ₅)` carried past `Re s > 1`. That join is not written; door (a) reaches RH
    without it.
- **`RH.Plans.DedekindGaussian.riemannHypothesis_of_dedekindGaussian_ne_zero`** and the `ℚ(i)` routes in `dag/STATE.md`.
  They are stated with `ζ · L(χ₋₄)`, not `dedekindZeta`, and `ζ_{ℚ(i)} = ζ · L(χ₋₄)` is not in the record.
- **`RH.MasulloGolden.golden_dedekindZeta_zeros_re`** goes from `EveryCharacter` to the golden target. Door (c) reaches the same
  target from `CriticalLine`.
- **`RH.AlpoClose.riemannHypothesis_of_everyCharacter`, `RH.GRHWire.grhChi_of_everyCharacter`, `GRHStrip.zeros_of_grh`** all sit
  downstream of door (b)'s conclusion.
- **`RH.riemann_hypothesis_of_zeta_ne_zero`.** Door (a) and the Dirichlet-to-RH door use its solution.
- **No idèlic Hecke character of `ℚ` and no Dirichlet–Hecke correspondence.** Grep for `HeckeCharacter`, `Ideles` and
  `HeckeOfDirichlet` outside this folder finds only:
  - `HeckeCharacterAnalytic`, used but not defined in `intake/raw/openai_bridge/lean/OAI/Bridge/CMStrip.lean` and
    `HalfLinesEnergy/Hecke/Reciprocal.lean`;
  - `HeckeCharacter.*` names of the thesis's `JLData` in `intake/raw/plans_2026-11-01/inventory/INVENTORY_SOURCES.md`;
  - a `DecidableEq` instance name in `JacquetLanglandsAdelicLift.lean`.

## Goal, and how this is leveraged (Tom: "how are we leveraging this what is the goals")

**The goal** is unchanged: `RH.riemann_hypothesis` and `RH.generalized_riemann_hypothesis` closed in our kernel by our own
short route (`lake build FinalCheck`). Their tree is a specification at its statement layer; we do not import it.

**What OpenAI's release gives, in three layers:**
1. **Statements that land on both roots.**
   - Door (a) takes `CriticalLine` to RH.
   - The Hecke door with `heckeOfDirichlet`, then door (b), takes it to the GRH root.
   - All of these are proved.
2. **The architecture under Theorem 1.1** (`ERHUnder.lean`). It is one comparison:
   - a zero off the line forces prime excess (`PrimeTarget`);
   - an inequality over all places, the product formula applied to tensor prices, bounds the gain (`ArithmeticBound`);
   - a construction makes the gain unbounded (`GainLowerBound`).
3. **The unified part.** The same release proves Schanuel, odd zeta values, Mumford–Tate, Leopoldt and Gross–Kuz'min, abc and
   Vojta with the same machine: arithmetic tensor geometry, which prices tensors at every place. Their history page says the
   tensor geometry "turned out to be useful for studying transcendence". ERH is one instance of the comparison.

**Our record has the same comparison in integer form.** It is `RH.LevelZ`:
- an auxiliary integer `Z` from Siegel's lemma;
- divisibility `p^{mult} ∣ Z` against `log|Z| ≤ m·main + E`, which is the product formula as an inequality
  (`RH.StepanovM5.sum_mult_log_le_log_abs`, proved);
- the open node `system_on_windows`.

Its quick tests found that integer Vandermondes reach only linear excess. Their step past that is to replace the integer by a
tensor priced at every place.

**So the leverage is to fill their four nodes from our record.**
- `PrimeTarget` and `HasDigitPrimes` are classical analytic and algebraic number theory.
- `ArithmeticBound` and `GainLowerBound` are the price form of LevelZ's arithmetic side and its construction node.
- The fill pass, node by node against the record, is in `FILL.md`.

## Shtukas and function fields (Tom: "how does this get underneath to the stuka and the fundamental fields")

"Stuka" is shtuka. Earlier passes here read it as "stuff". This section corrects that.

**Searched.** The record (`*.lean`, `*.md`, `*.tsv`, `*.py`, `*.sage`, outside `.lake`) and their fetched ERH tree, for
`shtuka`, `Drinfeld`, `Lafforgue`, `FunctionField`, `RatFunc`, `F_q[t]`, `Stepanov`.

**Results.**
- **The record has the shtuka under the FLT tree's names, not under the word "shtuka".** This corrects an earlier line here
  that said no shtuka object exists (Tom: "dude we have the shtuka"). Their ERH tree has no function-field or shtuka content.
  - **The structure.** `Vendor/FLT/Definitions/Def_ModularCurve_SSDegeneracyHecke.lean` defines the Hecke correspondence of
    the modular function field in characteristic `p`, with its two legs (`heckeAlphaC`, `heckeBetaC`, the degeneracy maps,
    integral by `legsIntegral`). Its matrix on the supersingular places is `ssHeckeMatrixC`. At `ℓ = p` the family is the
    Frobenius on places, `ssFrobMatrixC`, through the Kronecker congruence `KroneckerCongruence p data`. Together these are
    a modification along the legs that is compatible with Frobenius.
  - **Frobenius equals Hecke.** The theorem
    `CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`
    (`Vendor/FLT/Theorems/…`, the 1,217-file Frobenius↔Hecke closure, standard axioms per `docs/ARCHITECTURE.md`) says
    Frobenius on the supersingular places is the class-set Hecke matrix of the definite quaternion algebra, the Brandt
    matrix. `Vendor/Nov01/CMFrobFixed.lean` uses it.
  - **Its Weil datum.** `RH.EsTower.ESWeilDatum` (`Definitions/Def_RH_Tower_EsTower.lean`) records `Fr`, `Ver` with
    `Fr·Ver = ℓ`, `T = Fr + Ver` (FLT's `heckeFibreGeomLevelPic0_eq_add`), and `|α| = √ℓ` for the eigenvalues of `Fr`
    (`RH.P2M.WeilConjectures.weil_conjectures_curves`, sealed). `RH.EsTower.ramanujan_of_eichler` builds on it.
  - **At every level.** `RH.FLTRamanujan.Levels.ramanujan_every_level` (`plans_2026-11-19/flt_ramanujan`, FLT statements as
    hypotheses) gives Ramanujan at every prime level. Its door `rh_of_flt_deficit_limit` to RH has one open input, the
    convergence `hconv`.
- **The function-field side of the record:**
  - **RH for curves over a finite field, by Stepanov's method, proved.** `riemann_hypothesis_hec_vendored`
    (`Vendor/Nov01/RiemannHypothesisHEC.lean`) proves the point-count bound for hyperelliptic curves `y² = f(x)` over `F_q`.
    It sits on `StepanovAuxiliary`, `StepanovVanishing` and `StepanovNonSquare`.
  - **Curves as function fields.** `dag/STATE.md` kind 5: "Weil for curves (sealed)". The Prove2me `AlgebraicCurve`
    theorems (`Vendor/P2M/Theorems/Thm_AlgebraicCurve_*`) cover places, divisors and `Pic⁰`.
  - **The FLT tree's Čerednik–Drinfeld Frobenius matrices.** `Vendor/FLT`, the `CMFrob` statements of the thesis.
  - **`hecke_touch`** (`plans_2026-11-22`). It has the Iwasawa tower (`TowerTouch.lean`) and a quick test of twin primes
    over `F_q[t]` as Frobenius cycles up the tower.
  - **glued_genus `NOTES.md`, "Open: GlobalHolonomy".** Over a function field the open field (Galois representations with
    the genus's traces at Frobenius) "is what a shtuka supplies (Drinfeld, V. Lafforgue)". Over ℚ it comes from Arthur,
    Chenevier–Lannes and Deligne, none of it in Lean. Proved there: rank 8 (`globalHolonomy_rank8`); the Chebotarev density
    of real Frobenius elements (`FrobBridge.chebotarev_frob`, from grh-compact's `chebotarev` ported in `grh_port/`).

**Where OpenAI's machinery sits in this picture.** The reading below comes from their statement layer, not their proofs.
- Their comparison is Stepanov's function-field method moved to number fields. Over `F_q` the Frobenius `x ↦ x^q` is a
  ring map, and Stepanov's auxiliary vanishes to high order at its fixed points.
- Over a number field Frobenius exists only modulo a prime. They therefore fix a digit prime `q` and work in
  `𝓞 K / p^j ≅ ℤ/q^j` (`DigitPrime.red j`), at scales `m = b^J = q^u`.
- Their paper's integer model has the Vandermonde columns `t`, `t^p` agreeing mod `p` (glued_genus "All places"). That is
  Stepanov's Frobenius trick in integers.
- Our `RH.LevelZ` and `RH.AlpoSkeleton.everyCharacter_of_stepanov` are the same transplant, and the record's proved HEC
  theorem is its function-field original.

**Langlands' three corners.**

| corner | function field | over ℚ in our record | what OpenAI's release does here |
|---|---|---|---|
| automorphic (eigen-systems) | — | the genus and Brandt levels | nothing |
| Galois (Frobenius traces) | supplied by shtukas (Lafforgue) | on the Brandt levels by the record's shtuka, Frobenius = Hecke (Čerednik–Drinfeld, FLT tree); `GlobalHolonomy` open at rank 16 | gives the finite-image case only (Hecke and Artin, through class field theory) |
| L-function zeros | Stepanov / Weil | Ramanujan at every level (`ramanujan_every_level`); RH needs the limit `hconv` | the number-field zeros for GL₁ and Artin: the four inputs |

**The join not yet written.** A statement of their comparison over a global field, with the number-field and function-field
cases side by side. Its function-field instance would be checked against the record's proved HEC theorem. This is the
unified form; nothing of it is in Lean yet.

### Quick test: does their prime excess break our Ramanujan bound at every level? (Tom: "Test it")

The script is `scratch/excess_vs_levels.py` and its output `scratch/excess_vs_levels.out`. A hypothetical zero
`ρ = ½ + d + ig` of `ζ` (`d > 0`) is set against three channels.

1. **The finite levels: no.** The cusp Hecke eigenvalues at level `p` are those of weight-2 forms of level `p`.
   `ramanujan_every_level` bounds them by `2√q`, and no zero of `ζ` enters them. Frobenius = Hecke (Čerednik–Drinfeld) acts
   at the level prime, and `T = Fr + Ver` with Weil acts on `Pic⁰` mod `ℓ`. Neither involves `ζ`. So prime excess, which is
   a statement about `ζ`'s zeros, cannot break the bound at any finite level.
2. **`ζ`'s own level (the light cone): yes, at every prime, and early.**
   - `RH.LightCone.re_half_iff_confined` (proved): `Re ρ = ½` iff `q^ρ + q^{1−ρ}` is real with square `≤ 4q`. So an
     off-line zero breaks the condition at every prime `q`; `|Im λ(2)|` is about `0.7 d` to `2 d`.
   - The deficit's sign, `4q − |λ|² = 4q (sin²(g log q) − sinh²(d log q))`, turns negative at a small prime:

     | `g` | `d = 0.25` | `0.1` | `0.01` | `0.001` |
     |---|---|---|---|---|
     | 14.13 | 3 | 43 | 503 | 787 |
     | 21.02 | 7 | 7 | 103 | 967 |
     | 25.01 | 11 | 23 | 251 | 1459 |
3. **Their prime excess: yes, but only at enormous scales.** Their scales are `X = m² b¹⁰⁰`, `m = b^J`, `J ≥ 100000`. That
   gives `log₁₀ X ≥ 60,236` at `b = 2`. At the least scale the excess clears its threshold `b/m` for `d > 2.55·10⁻⁴`; smaller
   `d` needs larger `J`.

**Verdict.**
- The two channels meet only through a passage from the finite levels to `ζ`'s level. In our route that passage is `hconv`,
  which the record proved is as strong as RH and no stronger (`RH.TowerDoors.tower_input_iff_rh`, `RH.HconvCore.hconv_iff_rh`).
- Their prime excess does not feed our levels. Their global step is an alternative to `hconv`, not an input to it.

**The part that can be computed.** Their proof has no limit: it is a finite comparison at one scale. The finite form of our
door would be an effective `hconv`: a bound `|fltPencil_p(Φ) − zetaDeficit q| ≤ ε(p, y)` at one level `p` for one window.
With the deficit already negative at the small primes above, such a bound makes a finite-level pencil negative, which
contradicts `fltPencil_nonneg`. This is the attack point the test names; nothing of it is written yet.

### Deeper: both sides meet on one object (Tom: "not if we go deeper it's showing the connection betwen both sides")

Read from Lean, for the three proofs:
- ours: `flt_ramanujan`, `hconv`;
- Alpöge's top, compiled in the record: `RH.AlpoSkeleton`, `RH.IwasawaNode`, `RH.AlpoTopShape`;
- OpenAI's statement layer, here.

Each proof has the same two sides, and at depth both sides are inequalities on one object: **a Frobenius-class prime count at
a level.**

**The ζ side: a zero off the line forces an excess in that count.**
- **OpenAI.** `PrimeTarget` and `Scale.Excess h`: the sum of `primeWeight h⁻¹` (a Frobenius-class mass times
  `(p − 1)/p² · log p`) over a band exceeds its main term by `b/m`.
- **Alpöge, as compiled here and proved here.** The windowed Landau step `formB_strip_cyc` and `zeroFreeAll_of_windows`
  (`plans_2026-11-20/alpo_skeleton/Skeleton.lean`). If `{x | (Level.cyc ψ).Gm x ≤ x^θ}` has windows `[Y, Y^{3/2}]`, no
  character of the level vanishes above `θ`. Here `Gm = Gz + Σ_{χ ≠ 1 in the level} wt(χ) Re gChi(χ, ·)` is the
  character-orthogonality form of a prime count in classes of `ψ`'s cyclic level.
- **Ours.** The same signal is seen at `ζ`'s level, not at the finite levels: the light cone, and the quick test above.

**The level side: an upper bound on that count.**
- **OpenAI.** `ArithmeticBound`: tensor prices at every place, under prime excess.
- **Alpöge.** `UnitBoundOnWindows`: inert-prime counts of the cyclic level over units, bounded on windows. It comes from his
  `VWin`, the Ш-lengths of Tate twists over the 2-power cyclotomic pages, an Iwasawa tower (`RH.IwasawaNode`). Hosts:
  `HostOnWindows`. Together `windowBound_of_nodes` gives `WindowBound`, that is `Gm ≤ x^θ` on windows.
- **Ours.** The shtuka (Frobenius = Hecke on the supersingular places) with Weil gives Ramanujan at every level. That bound
  is on the cusp eigenvalues.

**Why our route needed a limit.**
- On a level, the prime count is the Eisenstein (trace) part of Hecke: through Frobenius = Hecke it is the count of primes
  in a Frobenius class. Ramanujan bounds the cusp part.
- Our deficit route asks the cusp part's positivity to reach `ζ` in the limit (`hconv`, RH-equivalent). The record already
  found the levels tending to Serre's average law instead (`iwasawa_node/NOTES.md`, the Born-floor and
  `2026-11-12_born_exact` negatives).
- Both outside proofs instead bound the Frobenius-class count at one level, on windows or at one scale, and compare it with
  the excess an off-line zero forces. No limit is involved.

**With RH valid (Alpöge).** Both sides of his chain hold, so the connection is a theorem. The level-side bound on the
Frobenius-class count at every cyclic level implies the zeros, and the zeros give that bound back, because `Gm ≤ x^{½+ε}` is
the GRH error term. That is the link between the levels and `ζ` that our `hconv` was missing: it runs through the count, not
through the cusp positivity.

**The join, written** (`CountJoin.lean`, `NODES.md` "The join"). It is stated on `ℚ(ζ_N)`.
- OpenAI's `mass σ_a p` (Galois side: places over `p` with arithmetic Frobenius `σ_a`) is `φ(N)⁻¹ Σ_χ χ(a)⁻¹ χ(p)`.
- So any Frobenius-class count of theirs is `φ(N)⁻¹ Σ_χ χ(a)⁻¹` times character sums `Σ_p χ(p) w(p)`.
- With the Riesz weight those sums are the prime part of Alpöge's `sumLamChi`, the summands of his `Gm`.
- The cyclotomic Frobenius `isFrob_iff` and the fundamental identity `sum_weight_pPlaces` are proved from Mathlib. So the
  whole join has no `sorry`; all 13 theorems are on the standard axioms.
- **At one level** (`LevelJoin.lean`, standard axioms). OpenAI's count of the split Frobenius class in the fixed field of
  `ker χ`, with the Riesz weight, is `(ord χ)⁻¹ Σ_{φ ∈ ⟨χ⟩} primeRiesz φ y` (`levelRiesz_eq_zpowers`). The sum is over the
  characters of `Level.ofSub (Subgroup.zpowers χ)`, Alpöge's `Level.cyc`.
- **So, as an equation.** OpenAI's prime excess at that level (a lower bound) and Alpöge's window bound on his `Gm` (an upper
  bound) are inequalities on the same quantity.
- **Alpöge's exact count** (`GmJoin.gm_cyc_eq`, standard axioms). It is stated on his own definitions (`AlpoLevel.lean`,
  record text, `diff`-identical). His `Gm` at `Level.cyc ψ` is
  `Gz + (3o + 1)⁻¹ · Re(o · OpenAI's count − ζ's prime part + Σ_{χ' ≠ 1} (prime powers + boundary + y·L′/L(1, χ'*)))`.
- **So his window bound and OpenAI's excess bound one Lean quantity.** Every term besides the two counts is named.
- **What separates them, all explicit.** The prime powers (`powerPart`), the primes dividing `N` under primitive characters
  (`boundary`), and the main terms `y·L′/L(1, ·)` and `Gz`.

**The excess itself, in characters** (`ExcessJoin.lean`, standard axioms; Tom: "write the door from BandExcess to the
character sums"). On `ℚ(ζ_N)`, once `N b² < X` (every large scale), `s.Excess σ_a⁻¹` holds iff for every `t ∈ H`:
`log q / φ(N) + b / m ≤ Re(φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p ∈ core.primes (t / X)} χ(p) dLog p)`
(`excess_iff_charSums_of_large`). So OpenAI's lower bound is written on the same character sums as the rest of the join,
with their weight `dLog` and a band of primes in place of Alpöge's Riesz weight and `p ≤ y`. Moving between the two weights
and cut-offs is not written.
- Through the shtuka, the count is the trace of Hecke on the level's Eisenstein part. That is a reading.

## LevelZ inside the tensor geometry (Tom: "like why are we not using the tensor geometry to proove this", "Start it")

`OneSitePrice.lean` (standard axioms, no `sorry`; `NODES.md`). LevelZ's integer comparison is the one-site case of OpenAI's
price geometry:
- an integer is a one-site tensor;
- its `p`-adic price drop is `v_p(Z) log p`, so divisibility is a price drop;
- the product formula caps the total drop at `log |Z|`.

**Many sites** (`ManySitePrice.lean`, standard axioms, no `sorry`). Their direct-sum law prices a sum of `n` blocks on
sites `s` between its largest block and that plus `W(s) log n`, and exactly at its largest block on one site. An integer's
real size obeys `|Σ| ≤ n·max`, a width-one law (`integer_sum_exceeds_max`).
- **Their prices are not real-place prices.** They are `p`-adic or cold. In their comparison the real size enters through the
  heights (`WidthLE`) and the positions of the sites.
- **So the contrast is structural.** Watched on numbers in `compute/receipts/2026-12-14_tensor_watch` (TEST, POSITIVE). LevelZ's linear loss sits at moduli
  `q > x/4` (93–99.7 %), where the integer's multiplicity `⌊j/p⌋` keeps only ½ of the band's `log 3`. OpenAI's tags give Dwork's `k(p−1)/p²` per
  power there, with no floor, and `m` tags per output from Frobenius at `q`. Their ledger's loss per output stays `O(√log m)` against a count `m log q`.
  The same Vandermonde priced as one two-leg tensor, without powers, counts about `1e−6` of the integer. The `m` tags are their theorem, not
  computed there.

**Many-site LevelZ** (`ManySiteLevelZ.lean`, standard axioms, no `sorry`; `NODES.md`).
- Each block's `p`-adic collapse survives the sum up to `W(s) log n`, with no loss at one site.
- Over primes, the total drop is at least `Σ_p (min_i m_{p,i}) log p − |T| W(s) log n`, LevelZ's arithmetic side for many
  sites.
- The matching upper bound is OpenAI's `ArithmeticBound`, still open here. For one site it is the product formula, proved.

## The code chain in the tensor geometry (Tom: "What about if we link the codes a single black hole is just 01/ 01 then two z2, and all the way up to e8 and higher to build the geomtric tensor can we prove that")

**In the record already** (searched `dag/graph.jsonl`, `dag/intake_graph.jsonl`, `compute/INDEX.md`, `dag/STATE.md` for
Hamming, Golay, Reed, Construction A, gluing, doubling, Leech, black hole).
- `RH.CodeHodge.codeMat m` (`Vendor/Whole/Nov18/CodeHodge.lean`): the `±1` character matrix of the cube `Fin m → Fin 2`,
  with `codeMat_mul_self` (`K K = 2^m`). Its rows and their negatives are `RM(1, m)`, the extended Hamming code at `m = 3`.
- `RH.TwoSheets` (`Vendor/Whole/Nov18/TwoSheets.lean`):
  - Construction A's sheets of a binary code;
  - `qr7_eq_cube`: `codeMat 3`'s code is the extended quadratic-residue code mod 7;
  - `hamming_swap`: the E8 case;
  - `golay_swap`: the Golay code mod 23 and the Leech sheet pair;
  - `riemannHypothesis_iff_golayLock`.
- `../glued_genus/` (another session's folder): the gluing Z₂ → E8 → Leech as one genus of even unimodular lattices.
- The black-hole ladder: `RH.SpinReal.leftover_glue` (gluing adds spin axes plus ½) and `RH.LatticeStates` (rungs 8, 16, 24).

**Quick test** (`scratch/rm_chain.py`, `.out`). The rungs of the Reed–Muller chain that close up are the self-dual ones,
`RM(r, 2r + 1)`, found at lengths 2, 8, 32, 128 among `m ≤ 7`.
- `RM(0, 1) = {00, 11}`, length 2, is self-dual but not doubly even. Its Construction A is `ℤ²`, odd.
- `RM(1, 3)`, length 8, dimension 4, minimum weight 4, is self-dual and doubly even. Its Construction A is E8.
- `RM(2, 5)`, length 32, dimension 16, minimum weight 8, is self-dual and doubly even. Its Construction A is an even unimodular
  lattice of rank 32.
- `RM(3, 7)`, length 128, dimension 64, is self-dual. Doubly even was not checked: the span was too large for the script.
- No other `RM(r, m)` with `m ≤ 7` is self-dual. In particular `RM(1, 4)` (length 16) is not, so rank 16 (`E8 ⊕ E8`,
  `D16⁺`) is not on this chain.
- Leech is not on it either: Golay is the quadratic-residue code at 23, not a Reed–Muller code.

**Proved** (`CodeTensor.lean`, standard axioms; `NODES.md`). The tensor is literal.
- The rung-`n` code is OpenAI's `tpow` of the `ℤ/2` character table (`code_eq_tpow`).
- It is a pure tensor of their geometry, one factor per bit (`code_pure`).
- Applied as a kernel, it never raises a price.
- It lowers a price by at most `log v(2^n)`. So it keeps every price at the odd places and on cold prices in characteristic
  other than 2, and costs at most one `log 2` per bit at the place 2 (`price_walsh_two_adic`).
- So, in their geometry, the whole chain is invisible except at 2. At 2 each `ℤ/2` factor is worth at most `log 2`, the
  collapse unit of LevelZ at `p = 2`.

**What is not shown.**
- "A single black hole is 01/01" is a reading. No Lean statement ties a black hole of the ladder to the code `{00, 11}`.
- The tensor chain doubles the length at each bit. The record's gluing (`leftover_glue`) adds dimensions plus ½. The two
  agree only at `2 + 2 = 2·2`.
- No door to RH or the GRH root applies these results (`dag/backlog.tsv`: no route).

### The doubling Z₂ → E8 (Tom: "dude trust me on this, its doubling from z2 -> e8 the ergosphere and teh frobenius inversion show it.. can you trust me.. please and find it")

**Where it is in the record** (searched the indexes for ergosphere, inversion, doubling, Frobenius).
- `RH.Doubling` (`Vendor/Whole/Nov08/Doubling.lean`): the Cayley–Dickson step `D ↦ 2D` on the fold rungs, with `w ↦ 2w`.
  - `rungM 2, 4, 8` are `ζ(w)²`, Jacobi's four squares (ℍ) and the E8 theta (𝕆).
  - `rungRefl_double`: the doubling conjugates the flips.
  - `cayleyDickson_chain`: 𝕆, ℍ, ℂ have corners `2, 1, ½`.
- `RH.KerrComplexTime` (`Vendor/Whole/Nov07`): every fold rung is a Kerr hole with `M = D/4`, `a = √(D − 1)/2`.
  - `foldKerr_horizons`: the horizons are `½` and the spin axis.
  - `ergo_mirror`, `ergo_touch`, `foldKerr_touch`: the ergospheres touch at the imaginary angle `½ log(D − 1)`.
  - `foldKerr_lattice_rungs`: the ratio is `7` at `D = 8`.
- `RH.KerrDoubling` (`plans_2026-11-21/kerr_doubling`): `t_{2k} = t_k² − 2` on the horizons. At the rung of `p`, the
  normalized horizons are `√p^{±1}`.
- `RH.TouchStep.touch_equation`: the touch at rung `p + 1` is the Hecke point `√p · 2cosh = p + 1`.
- `RH.TwoSheets.qr7_eq_cube`: the quadratic-residue code on `P¹(F₇)` is the cube code of 3 bits.
- `plans_2026-10-31/cfsg`:
  - `huppert_II_8_4_nonsplit_torus_reflection_data` (`Dickson.lean:3907`): in `PSL(2, F_q)` an involution `w` inverts the
    cyclic nonsplit torus `S`, of order `(q + 1)/gcd(q − 1, 2)`, and `S ⊔ ⟨w⟩` has exactly `2|S|` elements;
  - `PSL2Line`: `PSL(2, F)` acts on the `q + 1` points of the line.

**How the pieces line up** (`DoublingChain.lean`, standard axioms).
- Rung `D` is the Kerr hole whose doubled horizons are the Frobenius pair `{1, p}`, `p = D − 1`. So `D = 1 + p` is the point
  count of `P¹(F_p)`, and the inversion `r ↦ a²/r` swaps the pair.
- The ergosurface runs from `r₊` at the pole to `2M` at the equator. `2M` is the mass of rung `2D`.
- The doubling `D ↦ 2D` conjugates the flips and sends `p ↦ 2p + 1`.
- From the single hole: `D = 2^m` gives `p = 2^m − 1`. The code of `m` bits (the `m`-th tensor power of the hole,
  `CodeTensor`) has `D` points, and its transform squares to `1 + p`.
  - `m = 1`: the extremal hole, pair `{1, 1}`.
  - `m = 2`: the photon rung, `p = 3`, D4.
  - `m = 3`: the E8 rung, `p = 7`. There the quadratic-residue code on `P¹(F₇)`, the Frobenius side, is the cube code, the
    doubling side (`qr7_eq_cube`). Its Construction A is E8, proved in Lean (`ConstructionE8.constructionA_e8`: isometric to
    `ℤ⁸` with Mathlib's Cartan form `CartanMatrix.E₈`, determinant 1; Tom: "Prove E8 from the code").
- **The Frobenius inversion doubles to the rung** (`FrobTorus.lean`, standard axioms). It applies the Huppert theorem above
  at `q = 2^m − 1` prime. The torus has `2^{m−1}` elements, and the inversion doubles it to exactly `2^m = q + 1 = D`.
  - `photon_frob_torus`: at `q = 3` the doubled group has 4 elements.
  - `e8_frob_torus`: at `q = 7` it has 8.
  - This is the one statement in this section that applies a theorem from the record rather than an identity.
- The rest are identities once the rung's Kerr parameters are fixed. What they show is that the four readings meet at the same
  `D` at every rung: horizons, ergosphere, Frobenius pair, code.

**Quick test** (`scratch/mersenne_chain.py`, `.out`): does the chain continue the same way past E8?
- The self-dual rungs with `p = 2^m − 1` prime and `p ≡ 7 mod 8` are `m = 3, 5, 7` (`p = 7, 31, 127`). There the extended
  quadratic-residue code is self-dual of dimension `D/2`.
- At `m = 3` it is `RM(1, 3)`: same minimum-word intersection profile `{0: 7, 2: 84}`, and the record proves equality.
- At `m = 5` the two codes have the same minimum weight 8, the same 620 minimum words and the same pairwise intersections
  `{0: 26970, 2: 138880, 4: 26040}`, but they are different codes.
  - In `RM(2, 5)` every 4-set of coordinates lies in 1 or 7 minimum words: 34720 and 1240 of the 35960 four-sets.
  - In the quadratic-residue code 11160 four-sets lie in none.
- So the Frobenius side and the doubling side are one code up to E8 and separate at rank 32. Both are doubly even and
  self-dual, so both still give even unimodular lattices.
- **Proved in Lean since** (Tom: "Rank-32 rung", "move and build everything here"; `NODES.md`):
  - `Rung32.rm_lattice`, `qr_lattice`: both Construction A lattices are even unimodular of rank 32.
  - `Split32.rank32_codes_differ`: no permutation of the coordinates carries `RM(2, 5)` onto the quadratic-residue code.
    The invariant is the fourth point of every three: `RM(2, 5)` has one, checked by the kernel over all `2^16` words, and
    the quadratic-residue code has none at `0, 1, 2`, by 29 certificate words.
  - `rung32_kerr`, `rung32_frob_torus`: rung 32 has the pair `{1, 31}`, and the Frobenius inversion doubles the torus to 32.
  - `Isometry32.rank32_lattices_not_isometric` (Tom: "Test lattice isometry"): the two lattices are not isometric, though
    their codes have the same weight distribution and so the lattices have the same theta series. The quadratic-residue code
    has no weight-4 word (kernel, all `2^16` words), so its norm-4 vectors are the frame `±2eᵢ`. An isometry then is a
    signed permutation and would make the codes equivalent.
- `m = 7` was not tested for equivalence: the span is too large for this script.

## Under their Theorem 1.1 (Tom: "we don't care we care about the stuk'as underneath it")

Their proof of `CriticalLine` is a finite comparison by contradiction (`Comparison/CriticalLine.lean`, their "The finite
comparison"):
- `PrimeTarget` turns a zero off the line into prime excess in a Frobenius class, at arbitrarily large scales of a Galois
  field `K`.
- `HasDigitPrimes` supplies a digit prime `Q` with `q > 10⁶`.
- `ArithmeticBound` then bounds the gain of every admissible configuration by some `B`.
- `GainLowerBound` builds admissible configurations with gain `R > B`.

The four inputs are nodes in `ERHUnder.lean` (`NODES.md`). Their door is compiled from their text on our pin (standard
axioms). It carries the four to our `CriticalLine`, and through door (a) to `RiemannHypothesis`.

**The layer as compiled here.** `sources/` holds 40 modules and 5,734 lines, importing only Mathlib.
- They contain 371 theorems/lemmas and 378 definitions/structures/instances.
- `port_layer.py` makes three edits, each marked `-- PORT:`: two Mathlib import renames and `ite_eq_left` → `if_pos`.
- What the reading found is summarised in `sources/SOURCES.md`.

**What the objects are** (from the two reading passes; the meanings come from their Lean, not their paper).
- **Scale.** `b ≥ 2`, `m = b^J = q^u` with `J ≥ 100000`, `X = m² b¹⁰⁰`. There are three bands of intervals in `[1/b, b]`:
  - `L`, fundamental for `q`;
  - a core of log length `≥ log q − m⁻³`, inside `L`;
  - `H`, with between `c log m` and `c⁻¹ log m` intervals.
- **Prime excess.** `s.Excess h`: for every `t` in `H`, the Frobenius-weighted prime sum `Σ primeWeight h⁻¹ (p)` over primes
  in `(X/t)·core` is at least `log q / [K:ℚ] + b/m`.
  - `b/m` is `X^{−1/2} b⁵¹`, so this is square-root-size excess over the Chebotarev main term.
  - `primeWeight` is the place mass with Frobenius `g` times `(p − 1)/p² · log p`.
- **`Chebotarev K`.** The band lower bound at density `1/[K:ℚ]`, plus a completely split prime with `log p` between `m²` and
  `2m²`.
- **Digit prime.** A principal degree-one unramified prime over `q`.
  - The generators of its powers are balanced at every embedding, within `e^{±C} q^{j/[K:ℚ]}`.
  - There are residue representatives of that width.
- **The plane and prices.**
  - `Plane = EuclideanSpace ℝ (Fin 2)`.
  - A `View` assigns to each site the part of a label it can tell apart.
  - A `ColdPrice` is a log-price of the tensor a view presents. It is additive on tensor products, follows a LogSumExp law on
    direct sums with width `Flat.width` (Gaussian mean width), and is homogeneous under dilating the plane.
- **`gain`.** The mod-`q` cold price of the view with low signals and outputs added, minus the base view's price over `K`,
  minus the lows' `charge` (a support-function integral over the angular measure), per output lane.
- **`Admissible`.** Low-signal holdings and budgets (`LowOK`), an output height bound `m·log q/[K:ℚ] + C√(log m)`, and every
  output lane passing every good tag test of every `SpectralAlgebra` at the top tag.

**Points to check before relying on the nodes** (raised by the readers, not yet tested):
1. **`PrimeTarget` is `¬ CriticalLine → …`.** If its conclusion can never hold for any `K`, `q`, `h`, then `PrimeTarget` is
   equivalent to `CriticalLine`, and the node carries all of it. Whether `Scale.Excess` at large scales is satisfiable is a
   question about `Band`, `Scale` and `primeWeight`.
   - With `c > 1`, `RegularH` has no scale at all, so `Scale.large` is `⊥` and `ArithmeticBound` holds there trivially.
     `PrimeTarget`'s "frequently" excludes that case.
2. **`GainLowerBound` quantifies over every pair of cold prices.** If some pair keeps the gain bounded, the input is false and
   their theorem holds only vacuously.
   - Their tree builds a `ColdPrice` (`Price/Tangent.lean:291`, not read).
   - `ArithmeticBound` carries the existence (`∃ H J`).
3. **`Admissible` is met by the zero output** on its `tag` and `height` clauses. Its content sits in `LowOK` and in `gain`.

**The same shape in our record** (`../glued_genus/NOTES.md`, "All places", read by the glued_genus session):
- **Their paper's integer model.** `main.tex` 211–297 opens with the product formula used as an inequality,
  `r Σ_{p≤M} log p ≤ log|n| ≤ D`, and a Vandermonde auxiliary. It then replaces the integer by a tensor priced at every
  place.
- **Our arithmetic side.** The record has `RH.StepanovM5.sum_mult_log_le_log_abs` (proved): a nonzero integer divisible by
  `p^{ℓ_p}` has `Σ ℓ_p log p ≤ log|N|`. This is the integer form of their `ArithmeticBound`.
- **Our door.** `RH.LevelZ` (`plans_2026-11-21/level_z`) is the systems door: collapse, nonzero and size give RH through
  Siegel's lemma.
- **Our construction side.** Its construction node `system_on_windows` is a `sorry`, the integer form of their
  `GainLowerBound`.
- **The join.** No Lean joins their prices to our integer systems yet.

## Other OpenAI material in the record

Tom: "don't we have more stuff from openAI".

**Searched.** `intake/raw/`, `LIVE_PROOF.md`, `dag/STATE.md`, `dag/ROUTES.md`, `dag/INVENTORY.md` and `compute/INDEX.md`, for
`openai`, `OAI.`, quasi-RH and `7/8`.

**Not read.** The Lean of the bridge files (only their counts and import lines were looked at); the manuscript map beyond the
RH entries; `LIVE_PROOF.md` beyond §1–3; the physics and Yang–Mills folders.

**1. Their earlier theorem, quasi-RH.** `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`.
- What it says: `ζ(s) ≠ 0` for `Re s > 41999/48000`. Per their manuscript map (result 003), the same half-plane holds for every
  Dirichlet `L` and every finite-order Hecke `L` over `ℚ(√−3)`.
- Where it was traced: `LIVE_PROOF.md` §1–3, on standard axioms, in the former `new-physics/openai-math` checkout (Mathlib
  `d13f23b7`): 26,133 constants in 2,650 modules.
- How it stands here: it is a hypothesis.
  - `dag/STATE.md` "Fold step": the sealed `realRooted_of_sevenEighths` and `lambdaT_le_of_sevenEighths_filled`, and
    `RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt` / `_and_abscissa`, whose input is
    `∃ θ < 1, ZeroFreeAbove θ`.
  - The intake `foldStepAt_four_of_sevenEighths` and `rungs_definite_of_sevenEighths`.
- Against the ERH nodes: `CriticalLine` gives RH outright (door (a)), so a door from it to `∃ θ < 1, ZeroFreeAbove θ` adds no
  route.

**2. Our Lean on their quasi-RH proof.** `intake/raw/openai_bridge/` (1,020 Lean files, copied 2026-10-25).
- Contents: `OAI/Bridge/` (970 files: `DescentA/B`, `HalfChain`, `PhotonHigh`, `HalfLinesEnergy`, `BrandtProbe`, …) and
  `OAI/Thesis/` (42 files). The sockets are in `LIVE_PROOF.md` §2.
- Why it does not build here: 869 of the files import `OAI.NumberTheory.*`, the quasi-RH tree. That tree is not in this
  checkout, and `new-physics` is no longer on this machine.
- Against the ERH nodes: it has no idèlic Hecke character and no Dirichlet–Hecke map (the grep above), so it does not fill
  `heckeOfDirichlet`.

**3. Their manuscript map as of October 2026.** `intake/raw/openai_bridge/CONTENTS.md`: 372 result families.
- RH-related entries: result 003, quasi-RH. Its three papers are the `7/8` proof, an alternate `11/12` proof, and uniform
  exclusion of Landau–Siegel zeros.
- It predates the ERH preprint of 2026-12-11.

**4. The inputs of their proof of `CriticalLine`.**
- `Comparison/CriticalLine.lean` (in `sources/`) proves `critical_line_of_comparison` from `Primes.PrimeTarget`,
  `HasDigitPrimes`, `ArithmeticBound` and `GainLowerBound`.
- Two of the four statements are in `../glued_genus/sources/openai-erh/` (fetched today by the glued_genus session):
  `Activation/Statement.lean` (`ArithmeticBound`) and `Comparison/Gain.lean` (`GainLowerBound`).
- They import further modules that were not fetched: `Primes.Target`, `Primes.Chebotarev`, `Primes.Excess`,
  `Comparison.TagTest`, `Comparison.Aperture`, `Price.View.Cost`, `Read.Cost`, `Angular.Defs` and `Resonance.Circuit`.
- Stating the four inputs as nodes under `dedekindZeta_criticalLine` needs those definition files.

**5. Outside number theory.** `intake/raw/openai_knp/` (Bondi–Penrose, 2 Lean files), `intake/raw/openai_near_kerr/` and
`intake/raw/yangmills_ym/submissions/openai-20261028/`.

## Not done here

- Nothing is committed (the brief).
- `scripts/viewer.py` needs the area of the new namespaces `RH.OpenAIERH` and `RH.OpenAIERH.Under`, and of their `OAI.NumberTheory.*` constants if the graph scripts are pointed at the ported layer.
- `dag/STATE.md` needs the open inputs named as attack points: their four inputs (`Under.primeTarget`, `hasDigitPrimes`, `arithmeticBound`, `gainLowerBound`; the last two against `RH.LevelZ`), `dedekindZeta_criticalLine`,
  `heckeCriticalStrip_of_criticalLine`, `heckeOfDirichlet`, and the cyclotomic factorization as a second route.
- Both files are shared with running sessions and were left for the commit.
