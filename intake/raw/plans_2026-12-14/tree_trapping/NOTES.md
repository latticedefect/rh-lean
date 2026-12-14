# tree_trapping: the bound state of a point defect on the tree, threshold `V > 2 sinh η` (2026-12-14)

Tom, 2026-12-14: "Yes, build them" (the corrected trapping threshold from the fresh_start dig, item 2, and the
thesis dig, item 8), under the standing "put it all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/TreeTrapping/TreeTrapping.lean`, module
`Vendor.Whole.Dec14.TreeTrapping.TreeTrapping`, namespace `RH.TreeTrapping`. It imports `RH.BoostRotation`
(`Vendor/Whole/Dec13/BoostRotation/`: `rapidity`, `exp_rapidity`, `cosh_rapidity`, `sinh_rapidity`, `vacuum_eq`) and
Mathlib (`Arsinh`, `Arcosh`, `SpecificLimits.Normed`). Not yet imported by `Vendor.lean` (a shared file; the parent
session adds it). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.TreeTrapping.TreeTrapping`; `Axioms.lean` here prints the axioms of its 52 theorems into
`axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide`.

## Sources

* `new-physics/thesis_final` (checkout at `43fd40e84`), Ch 15 §15.7.3, `15_self_energy_synthesis/chapter.md`
  l.803–819: "The framework's Kerr-cell trapping threshold (Chapter 4 §4.6.3, corrected form per receipt 057)",
  `V_c(q) = (q − 1)/√q` at l.808, with `V_c(1) = 0`, `V_c(2) = 1/√2`, `V_c(3) = 2/√3` (l.810–813).
* The same thesis, Ch 4 §4.6.3, `04_substrate/chapter.md` l.10943–10962: "a one-site attractive defect on the infinite
  `(q+1)`-regular tree", a localized state outside the band iff `V > V_c = (q − 1)/√q`, stated at the lower band edge
  `E = −2√q` with branch self-energy `−1/√q` and Green function `−√q/(q − 1)`; "not an iff threshold on the finite
  fifteen-state Brandt graph"; "a tree bound state also has a decaying tail, not exact support on thirteen sites" (l.10958).
* The older notes: `new-physics/fresh_start/37_the_bridge_completed_dynamical_lagrangian_2026-05-25.md` l.98–102
  ("traps a localized bound state only when V > 1/√q = 1/√2"; "At V=3/2 the bound state sits exactly at C=3"; "Mass gap
  = 3 − 2√2 = (√2−1)²") and `51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` l.175–177 ("iff V > 1/√q = 1/√2";
  "localized on the defect + its 12 kissing neighbors (a 13-cell cluster)").
* Two readers' numerical checks (2026-12-14, scratch, not receipts): `fs/B/chk3.py` (depth-400 radial Jacobi matrix,
  q = 2, 3, 5, V = 0.9 Vc, 1.1 Vc, 2 sinh 2η, 3) and `fs/C/check2.py` l.38–60 (the `V_c` table at q = 2, 3, 5, 7 and the
  depth-4000 matrix at V/Vc = 0.9, 1.1, 1.5). `fs/C/check1.py` is about the Brandt module at 167, not the tree.
* `intake/raw/plans_2026-12-14/fresh_start_dig/LOOKED_AT.md` item 2 and `thesis_dig/LOOKED_AT.md` item 8 (not edited here).

## Is the thesis's "Kerr trapping threshold" the same object?

Yes, as mathematics. Ch 15 §15.7.3 names no model of its own; it points to Ch 4 §4.6.3, and that is exactly this module's
model: the adjacency of the infinite `(q + 1)`-regular tree plus one on-site defect. Its formula is `threshold_eq`
(`2 sinh η = (q − 1)/√q`), and its three values are `threshold_one`, `threshold_two`, `threshold_three`. Ch 4 states
it at the lower band edge, for an attractive defect pushing a state below `−2√q`. That is `bound_state_below_iff`
(`V < −2 sinh η`), the mirror image of `bound_state_iff` under the bipartite flip `ψ_r ↦ (−1)^r ψ_r`
(`isBoundState_flip`). Ch 4's `−√q/(q − 1)` is `rootGreen_zero` with the sign of the flip, `G(−E) = −G(E)`; the
negative-energy Green function is not a separate theorem here.

What is not the same object, and stays an identification: the name "Kerr-cell", the readings of §15.7.3 (`V_c(1) = 0`
as "every color charge binds", `insight:confinement-is-recurrence`), mass as binding energy, and the 13-cell cluster.
`binds_at_one` proves only the tree statement at `q = 1` (the line: every `V > 0` binds, at `E = √(V² + 4)`). The thesis
writes `(q − 1)/√q`, not `2 sinh η`; the boost form is this module's (`threshold_eq`, on `RH.BoostRotation`'s rapidity).

The old notes: on the 3-regular graph (`q = 2`) all three numbers of note 37 are right: the threshold `1/√2`
(`threshold_two`), the bound state at `E = 3` for `V = 3/2` (`vacuum_bound_state_two`, forced by `vacuum_energy`), and
`3 − 2√2 = (√2 − 1)²` (`binding_two`, the distance of that state above the band edge). As a law in `q`, `1/√q` is wrong
except at `q = 2` (`threshold_eq_inv_sqrt_iff`); at `q = 3` the threshold is `2/√3 ≈ 1.155`, twice `1/√3`. The notes
also put the model on "the 3-regular 2-isogeny graph", which at 167 is finite (15 vertices); the theorem is for the
infinite tree, its universal cover, and the thesis itself says it is not an iff on the finite graph. Note 51's 13-cell
support is not the tree bound state: that is nonzero on every sphere (`bound_state_support`).

## What it says

Radial `ψ : ℕ → ℝ`; `RootEq q V E ψ`: `(q + 1)ψ₁ + Vψ₀ = Eψ₀`; `BulkEq q E ψ`: `ψ_r + qψ_{r+2} = Eψ_{r+1}`;
`Normalisable q ψ`: `Σ|S_r|ψ_r² < ∞`, `|S₀| = 1`, `|S_{r+1}| = (q + 1)q^r` (`sphere`); `IsBoundState q V E ψ`: `ψ ≠ 0`
and all three. `η = rapidity q = ½ log q`. All for real `q > 0` unless stated.

| Theorem | Statement |
|---|---|
| `jacobi_eqs`, `normalisable_iff_jacobi`, `sphere_nonneg`, `sqrt_sphere_succ_succ` | on `u_r = √|S_r| ψ_r` the radial equations are those of the symmetric tridiagonal matrix (`V`; `√(q + 1)`, then `√q`), the matrix of the numerical checks; normalisable iff `Σ u_r² < ∞` |
| `bulk_geometric`, `bulkEq_add`, `grow_char`, `decay_char` | `cρ^r` solves the bulk equation when `qρ² − Eρ + 1 = 0`; `e^{±ξ}/√q` are the roots at `E = 2√q cosh ξ` |
| `bulk_growing`, `bulk_decaying` | **1.** `(e^{∓ξ}/√q)^r` solve `Eψ_r = ψ_{r−1} + qψ_{r+1}` at `E = 2√q cosh ξ` |
| `bulk_ext`, `bulk_eq_combination` | the bulk equation fixes `ψ` from `ψ₀, ψ₁`; for `ξ ≠ 0` every solution is `a(e^ξ/√q)^r + b(e^{−ξ}/√q)^r` |
| `root_identity` | **2.** `e^η(e^ξ + e^{−ξ}) − (e^{2η} + 1)e^{−η−ξ} = 2 sinh(η + ξ)` |
| `root_value`, `root_decaying_iff` | `E − (q + 1)e^{−ξ}/√q = 2 sinh(η + ξ)`; the decaying solution solves the root equation iff `V = 2 sinh(η + ξ)` |
| `normalisable_geometric_iff`, `normalisable_decaying_iff`, `not_normalisable_growing` | **3.** `cρ^r` normalisable iff `qρ² < 1`; the decaying one iff `ξ > 0`; the growing one never for `ξ ≥ 0` |
| `tendsto_weighted`, `normalisable_bulk_decaying` | normalisable gives `√q^r ψ_r → 0`; a normalisable bulk solution at `ξ > 0` is `ψ₀(e^{−ξ}/√q)^r` (normalisability kills the growing part) |
| `isBoundState_decaying` | the decaying solution is a bound state at `V = 2 sinh(η + ξ)`, `E = 2√q cosh ξ`, `ξ > 0` |
| `bound_state_above` | the converse: a bound state with `E > 2√q` has `E = 2√q cosh ξ`, `ξ > 0`, `V = 2 sinh(η + ξ)`, `ψ_r = ψ₀(e^{−ξ}/√q)^r` (unique up to scale) |
| `bound_state_iff` | **4.** a bound state with `E > 2√q` exists iff `V > 2 sinh η` |
| `bound_state_energy`, `energy_eq_exp` | its energy is `2√q cosh(arsinh(V/2) − η) = e^s + q e^{−s}`, `s = arsinh(V/2)` |
| `flip_flip`, `isBoundState_flip` | the flip `ψ_r ↦ (−1)^r ψ_r` carries a bound state at `(V, E)` to `(−V, −E)` |
| `bound_state_below_iff`, `bound_state_energy_below` | a bound state with `E < −2√q` exists iff `V < −2 sinh η`, at `E = −2√q cosh(arsinh(−V/2) − η)` |
| `no_bound_state_in_band` | for `|E| ≤ 2√q` the only normalisable radial solution of the bulk equation is `0` (any `V`) |
| `bound_state_classification` | every radial bound state is one of the two above, with its energy |
| `sinh_rapidity_nonneg`, `bound_state_pos_iff` | for `q ≥ 1`, `V > 0`: a radial bound state exists iff `V > 2 sinh η` |
| `bound_state_support` | a bound state is nonzero on every sphere |
| `threshold_eq`, `threshold_two`, `threshold_three`, `threshold_one` | **5.** `2 sinh η = (q − 1)/√q`; `1/√2`, `2/√3`, `0` at `q = 2, 3, 1` |
| `binds_at_one` | on the line (`q = 1`) every `V > 0` binds |
| `threshold_eq_inv_sqrt_iff` | `2 sinh η = 1/√q` iff `q = 2` |
| `two_sinh_two_rapidity`, `vacuum_bound_state`, `vacuum_energy` | `2 sinh 2η = (q² − 1)/q`; there (`q > 1`) the bound state is `q^{−r}` at `E = q + 1`, and the energy is forced |
| `vacuum_bound_state_two`, `binding_two` | `q = 2`: `V = 3/2`, `E = 3`, `ψ_r = 2^{−r}`; `3 − 2√2 = (√2 − 1)²` |
| `rootGreen_eq`, `green_solves`, `green_unique` | **6.** `G = 1/(E − (q + 1)e^{−ξ}/√q) = 1/(2 sinh(η + ξ))`; for `q ≥ 1`, `ξ > 0`, `G m^r` is the unique normalisable radial `g` with `(E − A)g = δ₀` |
| `bound_state_iff_green` | Koster–Slater: for `q ≥ 1`, `ξ > 0`, a bound state at `E` exists iff `V G(E) = 1` |
| `rootGreen_zero`, `tendsto_rootGreen`, `threshold_eq_inv_green` | `G(2√q) = √q/(q − 1)`, the limit from above the band; the threshold is `1/G(2√q)` |

## Proved, cited, identified

* **Proved here**: everything about the radial sequences, for real `q > 0`: the two geometric solutions and that they
  span; the root equation; normalisability; the bound-state iff with its energy, its uniqueness up to scale and its
  support; the lower band; the empty band; the thresholds; the vacuum case; the Green function in the radial sector
  (existence, uniqueness, Koster–Slater, band-edge value and limit); the Jacobi form of the numerical checks.
* **Cited, not proved**: the reduction of `A + V δ₀` on `ℓ²(tree)` to its radial sector. `δ₀` is radial and the radial
  subspace is invariant under `A`, so on its orthogonal complement `H = A`, whose spectrum on the whole tree is
  `[−2√q, 2√q]` (Kesten 1959; Cartier 1973). Hence every eigenvalue of `H` outside the band has a radial eigenfunction,
  and the radial theorems are the whole statement outside the band. Also cited: that `|S_r|` counts the vertices at
  distance `r` (the definition `sphere` is the formula). The tree, its Hilbert space and the resolvent as an operator are
  not built in Lean; `rootGreen` is the radial root value, proved to be the unique normalisable radial solution of
  `(E − A)g = δ₀`.
* **Identifications, not proved**: "Kerr-cell", colour charge, confinement as recurrence, mass as binding, the 13-cell
  cluster, and anything about the finite 15-vertex graph at 167.

## Numerical check

Receipt `compute/receipts/2026-12-14_tree_trapping/` (script `compute/sage/tree_trapping/tree_trapping.py`, run with
`sage -python`). VERDICT: mixed, by the registered rule. Every closed form of the module holds to 4e−50 at 50 digits;
the top eigenvalue of the depth-4000 radial Jacobi matrix matches `bound_state_energy` to 9e−16 in all 30
above-threshold rows (q = 1, 2, 3, 5, 7, with the vacuum rows at exactly `q + 1`). The bottom eigenvalue matches
`bound_state_energy_below`, and the free resolvent's root value matches `rootGreen` to 2e−14. The clause that failed
was my own expectation for the no-bound-state rows (`top − 2√q` positive and falling): the truncated top eigenvalue
sits just below `2√q` and rises towards it like `1/n²`. No bound state appears, and no Lean statement is contradicted.
