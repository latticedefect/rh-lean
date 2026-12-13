# port — OpenAI's ERH proof, compiled on our pin

Tom, 2026-12-13, relayed by the top session: "just copy them over and fix", "why not just take the so what and put them a
hypothesis", "and solve the real thing". This replaces the rule of `../NOTES.md` that their tree is never imported or built.
The plan: port and build the proofs of the four inputs of their Theorem 1.1 node by node, smallest first. These are the
open nodes of `../ERHUnder.lean`: `PrimeTarget`, `HasDigitPrimes`, `ArithmeticBound`, `GainLowerBound`. Then close the
roots through the existing doors.

## What was copied, and from where

`src/OAI/` holds the import cone of their `ExtendedRiemannHypothesis/Main.lean`: 1080 files, 199,518 lines, 10 MB. It comes
from openai/math @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, folder `lean/`, Apache-2.0 (`LICENSE`, copied from
`lean/LICENSE`; the repository has no NOTICE). Paths are kept, so module names stand (`OAI.…`). `MANIFEST.sha256` lists the
files as copied, before the repairs. `cone.py` computed the cone from import lines (`cone_*.txt`, one list per node) and made
the copy. The checkout was a blobless sparse clone in a session scratchpad, not committed.

| node | their proof | cone files | cone lines |
|---|---|---|---|
| `HasDigitPrimes` | `Primes/Digit/Exists.lean` `hasDigitPrimes` | 61 | 15,742 |
| `PrimeTarget` | `Primes/Theorem.lean` `Primes.primeTarget` | 168 | 34,437 |
| `HeckeCriticalStrip` (the GRH door) | `LFunction/CriticalStrip.lean` | 184 | 36,061 |
| `ArithmeticBound` | `Activation/Theorem.lean` `arithmeticBound` | 487 | 100,401 |
| `GainLowerBound` | `Comparison/UnboundedGain.lean` `gainLowerBound` | 557 | 94,387 |
| all of `Main.lean` | | 1080 | 199,518 |

The cone is 630 ERH files, 377 Transcendence files and 73 others (`LinearAlgebra.SpectralBooks`, `Analysis.AffineBernstein`,
`Probability.Perceptron`). Outside their tree it imports only Mathlib and Lean. Their other dependencies and their `patches/`
(for those dependencies) are not needed.

CLAUDE.md asks that a file be read end to end before it is pulled in. These files were not read: Tom asked for the copy.
This is the precedent of `../../glued_genus/grh_port/` and `plans_2026-11-21/alpo_topshape`.
- In place of reading, every file was scanned (`cone.py`). There is no `sorry`, `axiom`, `native_decide`, `implemented_by`,
  `@[extern`, `unsafe`, `#eval`, `run_cmd` or `initialize`.
- Five files run code at compile time. They are read end to end before their node is built:
  - `opaque` in `Transcendence/Tensor/Diagonal/BoundCore`;
  - `syntax` / `elab` in `Transcendence/Shared/GenericPoint`, `Transcendence/Tensor/Diagonal/Bound` and
    `Transcendence/Arith/Scl`;
  - `macro` in `ExtendedRiemannHypothesis/Resonance/Geometry/Tactic`.

  They sit in the cones of `ArithmeticBound` and `GainLowerBound`.
  - `Tensor/Diagonal/BoundCore` and `Tensor/Diagonal/Bound` were read end to end before node 3.
    - `BoundCore`'s `opaque evalBundle` has a value and only blocks evaluation of huge numbers during unfolding; it is not
      an axiom.
    - `Bound` is a `meta` tactic, `diag_bound`, that builds proof terms from `BoundCore`'s lemmas; the kernel checks them.
      It does no IO and changes nothing in the environment.
    - Flag: `Bound` uses `partial def` (`num?`, the mutual `derive`) in that tactic code. CLAUDE.md bans `partial def` in
      filed proofs. Here it is compile-time code; no proof term contains it.
- 12 files raise `maxHeartbeats`, and 3 set a `backward` option.

## Build

`lake env /usr/bin/python3 -I intake/raw/plans_2026-12-12/openai_erh/port/build.py [jobs] [root module]...` compiles the
cone of the given modules into `.lake/oai_port_scratch/`, in import order, with their option `autoImplicit=false`. It is
restartable and writes `build_status.txt`, `build_times.tsv` and `build_failures.log`. Their pin is Lean v4.34.1 / Mathlib
`d13f23b7`; ours is v4.33.1 / `0df444a`. The module system works on ours.

## Repairs (`port_edits.py`, idempotent; every change marked `-- PORT:`)

- `src/OAI/PortShim.lean`: names their pin has and ours lacks, each proved from ours. These are `ite_eq_left` / `ite_eq_right`
  (`if_pos` / `if_neg`), `dite_eq_left` / `dite_eq_right` (`dif_pos` / `dif_neg`), `Finset.prod_le_prod₀`
  (`Finset.prod_le_prod`) and `finprod_le_finprod₀` (`finprod_le_finprod`). A file that uses one gets
  `public import OAI.PortShim`.
- Mathlib modules renamed between the pins: `Mathlib.Basic.X` is ours `Mathlib.Data.X`.
- Proof-text edits (`EDITS`):
  - `Arith/Galois.lean`: `set_option backward.isDefEq.respectTransparency false`, because the `Algebra ℚ` diamond on
    intermediate fields of `ℂ` unifies on their pin and not at instance transparency on ours. The kernel still checks
    every proof. Also `qPart_bot`, whose simp set differs.
  - `Arith/Thesis/LocalHaar.lean`: `eLpNorm_one_eq_lintegral_enorm` takes no argument on our pin; our `MemLp` is a pair;
    our `Lp.eLpNorm_le_of_ae_tendsto` takes no measurability of the limit; a `conv` leaves no side goal.
  - `Arith/Relative.lean`, `Arith/Local/FiniteLevel.lean`: the same `Algebra ℚ` diamond, so the same option.
  - `Arith/Local/Adic.lean`: our `HenselianLocalRing.TFAE` lists the class at index 0, so their `.out 1 2` is ours
    `.out 0 1`.
  - `Arith/Artin/EulerMultiplicity.lean`: our `simp` closes a goal before their final `exact`.
- Tensor-product inductions (`| tmul`, `| add`, no `| zero`) get `| zero => simp`: our `TensorProduct.induction_on` has a
  zero case. This is applied automatically, in `Artin/HomBaseChange`, `Artin/Blocks` and `Gauge/Operations`.
- The shim's `ite_eq_*` / `dite_eq_*` take the `Decidable` instance as an implicit argument, as core's `if_pos` does, with
  their argument names `t`, `e`. Their goals carry classical instances that our instance search would not find. The shim
  also has `logDeriv_fun_mul`, `logDeriv_fun_prod` (our `logDeriv_mul`, `logDeriv_prod`).
- Node 3 needed more of the same kinds of repair:
  - shim names `Finset.prod_le_one₀`, `Finset.one_le_prod₀`, `AddSubgroup.isClosed_of_discreteTopology`,
    `Finsupp.mapDomain_apply_of_injective`, `MvPolynomial.monomial_mul_monomial`, `Complex.isIntegral_I`;
  - `IsNonarchimedean.apply_natCast_le_one` / `apply_intCast_le_one` take no side-condition arguments on our pin;
  - their one-argument monoid `Finset.prod_le_prod` is our `prod_le_prod'`;
  - `Mathlib.Analysis.Normed.Module.Seminorm.Basic` is our `Mathlib.Analysis.Seminorm`;
  - their abbrev `MvPolynomial.coeff` is Mathlib's on our pin, so it is dropped;
  - tactic drift: `gcongr` side goals, `convert` goal order and an extra `LE` instance goal, `Finset.sum_boole` being
    `simp`, an empty sigma type left by `simp`, and `IsSeminorm` zero cases proved from `smul` at 0.
- No statement or definition is edited.

## Progress, node by node

1. **`HasDigitPrimes`: discharged in the port.** 62/62 modules build: its 61 and the shim. 24 of the 61 carry 30
   `-- PORT:` lines: 22 shim imports, 2 module renames and 6 proof repairs. Their
   `OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes : HasDigitPrimes` depends on axioms
   `[propext, Classical.choice, Quot.sound]` (`.lake/oai_port_scratch/CheckDigit.lean`).
2. **`PrimeTarget`: discharged in the port.** 169/169 modules build: its 168 and the shim. 51 of the 168 carry 57
   `-- PORT:` lines. Their `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget : Primes.PrimeTarget` depends
   on axioms `[propext, Classical.choice, Quot.sound]` (`.lake/oai_port_scratch/CheckPrime.lean`).
3. **`HeckeCriticalStrip` (the GRH door) and `ArtinCriticalStrip`: proved in the port.** 185/185 modules build. 46 of
   the 184 carry 55 `-- PORT:` lines. Their `heckeCriticalStrip_of_criticalLine : CriticalLine → HeckeCriticalStrip` and
   `artinCriticalStrip_of_criticalLine : CriticalLine → ArtinCriticalStrip` depend on axioms
   `[propext, Classical.choice, Quot.sound]` (`.lake/oai_port_scratch/CheckStrip.lean`).
4. **`ArithmeticBound`: discharged in the port.** 488/488 modules build: its 487 and the shim. 134 of the 487 carry 154
   `-- PORT:` lines. Their `OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound : ArithmeticBound` depends on
   axioms `[propext, Classical.choice, Quot.sound]` (`.lake/oai_port_scratch/CheckArith.lean`). The first attempt ran 10
   jobs and the machine ran out of memory, with other sessions building too. `build.py` is now run with 4 jobs.
5. **`GainLowerBound`: discharged in the tree.** Its cone (557 files, 559 modules with the two shims) builds 559/559 in
   the tree's lean_lib `OAIPort` (see "In the tree"). Their `OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound :
   GainLowerBound` depends on axioms `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`, run with
   `lake env lean` against the tree's build). The three compile-time-code files in its cone were read end to end before it was
   built: `Resonance/Geometry/Tactic` (a macro expanding to `scl`), `Shared/GenericPoint` (a `filter_upwards`-style tactic
   that preallocates metavariable slots; no IO, no environment change; `partial def` at elaboration only) and `Arith/Scl`
   (the frontend of the `scl` solver: it builds proof terms from the `Asym`/`Rules` lemmas and `Classical.byContradiction`;
   no IO, `addDecl`, axiom, `unsafe` or `implemented_by`; its submodules contain the same kind of compile-time code, none
   of those calls either).
   Repairs for this node (EDITS entries, each `-- PORT:`):
   - names their pin has and ours does not, stated as theirs in `OAI/PortShim2.lean` (a plain file, imported by rule
     `SHIM2_NAMES`): `charFun_map_eq_charFun_map_inner_one` (their proof), `Measurable.of_eval` (our `measurable_pi_lambda`),
     `Finset.sum_sq_eq_zero_iff` (their proof);
   - renames at the call site: `Isometry.lipschitzWith` (ours `Isometry.lipschitz`);
   - their `Measure.map` is a Dirac measure when `f` is not a.e.-measurable, ours is `0`: so their unconditional instance
     `IsProbabilityMeasure (map f μ)` is our `Measure.isProbabilityMeasure_map (hf : AEMeasurable f μ)` (Trial,
     CovarianceMatrix, PoissonLaplace), and their `Measure.map_smul (c) {μ} {f} (hf)` is our `map_smul (c) (μ) (f)`
     (SphereIsometryMap, MarkedTotalBiasedLaw); their `mgf_gaussianReal` takes `HasLaw`, ours its `map_eq` (SphereHeat);
   - simp/elaboration drift: our `simp` cannot prove `↑n ≤ ∞` (TriangleDensity: `exact_mod_cast le_top`); our `convert`
     leaves an extra `LE` instance goal (Crossing: `· rfl`); our `filter_upwards` leaves `{ω | …} ω = {ω | …} ω`
     (FiniteOverlap: `change`, as their second branch does); our `coeff` is Mathlib's def, so `coeff_sum` is named
     (Grid/Mv).
   - `port_edits.py` rule 2 inserted `public import` into files outside the module system; it now inserts plain `import`
     there (11 files corrected).
   Nothing of their text is removed.

## In the tree (2026-12-13)

Tom: "no more working in scratch just jam it raw in the trees it just sits there dead", then for the ports "Own lean_libs".
`src/OAI/**` (1082 files with the two shims) moved by `git mv` to `Ports/OpenaiErh/OAI/**` (commit e97c24673), under the
same module names, as `lakefile.lean`'s `lean_lib OAIPort` (srcDir `Ports/OpenaiErh`, their option `autoImplicit=false`,
`--tstack=400000`), built only when targeted. `LICENSE` is beside it. `port_edits.py` now edits `Ports/OpenaiErh`.
`lake_cone.py <srcDir> <tag> <batch> <root>…` builds a cone with `lake build`, at most `batch` (≤ 4) unbuilt modules per
call, in import order, logging `<tag>_status.txt` and `<tag>_failures.log`. `build.py` and `.lake/oai_port_scratch/` are
retired; the scratch builds above (nodes 1-4) are being redone in the tree (their Main cone, 1080 modules).
