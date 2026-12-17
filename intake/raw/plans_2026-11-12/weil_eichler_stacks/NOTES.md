# The Stacks module on the Weil–Eichler route

Item 5 of `dag/plans/2026-11-10_wire_routes.md` ("The Stacks module for Weil–Eichler"), on the route of `dag/STATE.md` §4
row "Weil–Eichler" (doors `pencil_hodge_of_eichler`, `RH.P2M.WeilConjectures.weil_conjectures_curves`, `WireWeil`).
Every file compiled at the pin (Lean v4.33.1, Mathlib `0df444a`) by `test.sh` into `.lake/intake_build_stacks/`
(gitignored), with the prebuilt intake modules of `.lake/intake_build/` on the search path; each `.out` is Lean's output.
`ZetaCounts` and `WireStacks` are rows of `scripts/intake_modules.tsv` (on the map).

## What the Stacks module provides to the route

The AxiomMath/Stacks file `PositiveExponentialSums` is Deligne's Lemme 1.5.2 (Weil II) for exponential sums. Its four
theorems and what they feed:

| Stacks statement | feeds |
|---|---|
| `Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg` (if `‖a i‖ ≤ R` and `Re (∑ a i ^ n − ∑ b k ^ n) ≥ 0` for large `n`, then `‖b k‖ ≤ R`) | the Ramanujan bound at each Hecke prime, hence `EichlerCorrespondence`, the hypothesis `hE` of `pencil_hodge_of_eichler`. Already applied in `WireWeil` through `test_ramanujan_of_pointCount` (door `eichlerCorrespondence_of_weil_pointCount`, with AxiomMath's `WeilConjecturesStatement` as hypothesis `hW`) and `test_ramanujan_of_weil_kummer` (door `eichlerCorrespondence_of_tate_lefschetz`, the `weil` field of `ESWeilDatum`). Here: applied against the Frobenius family `A 1` of the P2M `weil_conjectures_curves`, so no `hW`, and Eichler–Shimura is needed only as an eventual inequality |
| `Stacks.EtaleCohomology.exists_pow_near_one` | only inside the lemma above |
| `Stacks.EtaleCohomology.norm_le_pow_of_eventually_re_sum_pow_sub_sum_pow_ge`, `norm_le_of_forall_rankin` (Rankin form, Lemme 1.5.2 proper) | nothing the route needs: they are how Deligne proves the bound `‖a‖ = √ℓ` itself, which `weil_conjectures_curves` already gives for curves. Their dominance hypothesis (the `H²` bound of the `2i`-th tensor power) is supplied by nothing (test `plans_2026-11-07/weil_deligne/RankinFromDeligne.lean`) |

No Stacks statement feeds `HeckeMatch`'s two open lemmas ((L4) `ℓ + 1` Hecke elements in distinct cosets, (G) the
geometric fibre count: quaternionic and moduli statements identifying the Brandt matrix with FLT's supersingular Hecke
matrix), the embedding `φ`, or the doors `eichlerCorrespondence_of_zeta_numerator` and `_tate_embedding` of `WireWeil`.

## The port

The Stacks file compiles verbatim at the pin (the `module` system is supported at v4.33.1), with one deprecation warning
(`tendsto_finset_sum`, line 115) and no error. It is the intake module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PositiveExponentialSums`
(`intake/raw/axiommath_stacks/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/PositiveExponentialSums.lean`, intake commit
`19b19453`, itself AxiomMath/Stacks @ `012108f61d7f`, https://github.com/AxiomMath/Stacks, Apache-2.0; sha256
`1f7a6976613c2a3c3e1fd78263aac6e28b29d5ee96dde4584f0ef0cfeef15107`), a row of `scripts/intake_modules.tsv`; `WireStacks.lean`
imports it by that name. (This folder first held a byte copy compiled as the module `PositiveExponentialSums`, declaring the
same names; removed 2026-11-12 so the names are declared once.)

## Files

| file | what it is |
|---|---|
| `ZetaCounts.lean` | lines 33–231 (`Bridge/Zeta.lean`) and 275–395 (`Bridge/ZetaField.lean`) of `Vendor/P2M/Sol/S_WeilConjectures_weil_conjectures_curves.lean` @ `063da8fd` (the vendored solution of `weil_conjectures_curves`), verbatim, `private` kept; imports cut to `Mathlib` and `Vendor.P2M.Definitions.Def_WeilConjectures_zetaFunction`. Appended, rh-lean's own: `RHIntake.ZetaCount.count_eq_of_map_zetaOfCounts_mul`, the copied `cast_count_eq_of_map_zetaOfCounts_mul` at `β = {1, q}` with public names |
| `WireStacks.lean` | rh-lean's own (`RH.EsTower.WireStacks`): the doors. Imports the intake module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PositiveExponentialSums`, `ZetaCounts`, the intake module `EichlerFromRamanujan` (`plans_2026-11-07/weil_deligne/`, commit `589da6b5`) and `Theorems.Thm_RH_P2M_WeilConjectures_weil_conjectures_curves` |
| `test.sh` | `sh intake/raw/plans_2026-11-12/weil_eichler_stacks/test.sh <File>`, in the order `ZetaCounts`, `WireStacks` |
| `*.out` | `ZetaCounts.out` (empty: no message), `WireStacks.out` (the axiom lines) |

`EichlerFromRamanujan` imports only `Theorems.Thm_RH_EsTower_pencil_hodge_of_eichler`.

## Statements

Every axiom line, as printed in `WireStacks.out`: `[propext, Classical.choice, Quot.sound]`.

| name | statement |
|---|---|
| `Stacks.EtaleCohomology.exists_pow_near_one`, `norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg`, `norm_le_pow_of_eventually_re_sum_pow_sub_sum_pow_ge`, `norm_le_of_forall_rankin` | the Stacks file, verbatim |
| `RHIntake.ZetaCount.count_eq_of_map_zetaOfCounts_mul` | `map (zetaOfCounts N) · (1 − T)(1 − qT) = ∏_{a ∈ A} (1 − aT)` in `ℂ⟦T⟧` ⇒ `N m = 1 + q^m − ∑_{a ∈ A} a^m` for `m ≥ 1` |
| `RH.EsTower.WireStacks.pointCount_eq_frobenius` | for a smooth projective geometrically irreducible curve `f : X ⟶ Spec k` over a finite field: some `A : Multiset ℂ` has `‖a‖ = √#k` on `A` and `pointCount p f m = 1 + #k^m − ∑_{a ∈ A} a^m` for `m ≥ 1` (from `weil_conjectures_curves`) |
| `RH.EsTower.WireStacks.ramanujan_of_pointCount_le` | such a curve over `𝔽_ℓ` and `α β : κ → ℂ` with `Re ∑_j (α j^n + β j^n) ≤ 1 + ℓ^n − pointCount ℓ f n` for large `n` ⇒ `‖α j‖, ‖β j‖ ≤ √ℓ`, `‖α j + β j‖ ≤ 2√ℓ` (the Stacks sign lemma against `A`) |
| `RH.EsTower.WireStacks.EichlerShimuraPointCountLe m B primes` (def) | at every `ℓ ∈ primes`: `ℓ` prime, a field `k` of characteristic `ℓ` with `ℓ` elements, a smooth projective geometrically irreducible curve `f : X ⟶ Spec k`, `α β : κ → ℂ` with the inequality above, and every eigenvalue `λ` of `B ℓ` on a nonzero real `v` with `m ⬝ᵥ v = 0` equal to some `α j + β j` |
| `RH.EsTower.WireStacks.EichlerShimuraPointCount m B primes` (def) | the same with `pointCount ℓ f n = 1 + ℓ^n − ∑_j (α j^n + β j^n)` for every `n ≥ 1` |
| `RH.EsTower.WireStacks.EichlerShimuraPointCount.le` | the equality form implies the inequality form |
| `RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCountLe` | `EichlerShimuraPointCountLe m B primes → EichlerCorrespondence m B primes` |
| `RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCount` | `EichlerShimuraPointCount m B primes → EichlerCorrespondence m B primes` |
| `RH.EsTower.WireStacks.pencil_hodge_of_pointCountLe` | `EichlerShimuraPointCountLe L.m L.B L.primes` ⇒ `HodgeHyp (pencilForm L.m (2√ℓ) (L.B ℓ)) (fun _ => 1)` at every `ℓ ∈ L.primes`, through `pencil_hodge_of_eichler` |

## Open inputs

The door `eichlerCorrespondence_of_pointCountLe` has one hypothesis, `EichlerShimuraPointCountLe m B primes`. At each
Hecke prime `ℓ` it asks for:
1. the curve: `X₀(q) mod ℓ` as a `Scheme.{0}` over `Spec 𝔽_ℓ`, smooth of relative dimension 1, geometrically
   irreducible, `WeilConjectures.IsProjectiveOver`. Neither Mathlib nor `Vendor/FLT` (which has the function field
   `modularFunctionFieldC`, not the scheme) nor AxiomMath/Weil constructs it;
2. Eichler–Shimura's point count through the Brandt cusp spectrum, as an eventual inequality:
   `Re ∑_j (α_j^n + β_j^n) ≤ 1 + ℓ^n − #X(𝔽_{ℓ^n})` with the Brandt cusp eigenvalues among the `α_j + β_j`. The classical
   equality (Eichler–Shimura on `J₀(q)` and the Brandt module carrying the `T_ℓ` spectrum of weight-2 cusp forms of level
   `q`: Eichler, Jacquet–Langlands) gives it; none of it is in Mathlib, `Vendor/FLT` or AxiomMath.
`φ` and `HeckeMatch`'s (L4), (G) are not inputs of this door; they stay the inputs of `WireWeil`'s Tate-module doors.

Not frozen; nothing filed by this folder (rows for `dag/backlog.tsv` and `intake/MANIFEST.md` are left to the coordinator).

## In the tree (2026-12-16)

`WireStacks.lean` moved raw: `Vendor/Whole/Nov12/WeilEichlerStacks/WireStacks.lean`, importing the tree's Stacks lemma `Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums`, `Vendor.Whole.Nov12.ZetaCounts` and `Vendor.Whole.Nov07.EichlerFromRamanujan`. Axioms: `Axioms.lean` → `axioms.out`. Record: `intake/raw/plans_move_2026-12-16/` (Tom: "yeah move evreything into the tree all the good stuff is sitting in intake").
