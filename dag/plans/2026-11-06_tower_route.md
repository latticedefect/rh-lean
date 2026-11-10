> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# The tower route to the root: one chain, each node's status (2026-11-06)

Tom: "why NOT" (one page per route, so the state is clear). Read the Lean, not this page, when they disagree.
Status: **SEALED** (tag `sealed/<id>`), **INTAKE** (proved, pure trio, in an intake file; not in the DAG), **OPEN** (no proof).

## The chain

```
RiemannHypothesis (Mathlib)
 └ RH.riemann_hypothesis_of_zeta_ne_zero ............................................ SEALED
    └ RH.zeta_ne_zero_of_half_lt_re (the leaf) ......................................... wired (2026-11-06) to the
       stitched door: its one open input is RH.Stitch.TransferStep.widen_core (dag/plans/2026-11-06_wire_leaf.md)
       └ (alternative) RH.CascadeBridge.rh_of_cascadeBridge : CascadeBridge → RH .......... SEALED, not wired
          ├ (A) the tower: levels + transition maps
          └ (B) the window map U (fields vis, vis_exhaust, U, U_orth, U_weil, U_F, U_T, U_compat)
```

Wiring the leaf to the door (so the `sorry` sits on the door's input, not on the leaf) is a `replan/` step: a
statement node for the input, the leaf's closing line set to the door applied to it. Gate A.

## (A) the tower — the Brandt levels `167·N`

| node | status | where |
|---|---|---|
| finite level ⟹ at most `n − 1` Weil-positive windows | SEALED | `window_rank_bound`, `level167_window_rank_le_14` |
| the tower must be unbounded | SEALED | `CascadeBridge.dimension_unbounded` |
| level builder from Brandt facts (Hodge by Perron–Frobenius) | INTAKE | `fill/FillM8.lean` `toCascadeLevel`, `toCascadeLevelC`, `scaleForm` |
| box splitting `Λ ⊗ Ẑ = ∏ Λ_v` | SEALED (vendored FLT) | `Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox` |
| Hecke law of the forgetful map `ClassSet U' → ClassSet U` at `ℓ ∤ N` | SEALED (unit 33) | `RH.FLTLaws.heckeIncidence_forget_eichler` (hsub, hsep, hsurj, `stabilizer_le`) |
| fibre masses `Σ 1/|Γ ∩ gU'g⁻¹| = [U:U']/|Γ ∩ xUx⁻¹|` | SEALED (unit 33) | `RH.FLTLaws.fibre_mass` |
| FLT's `classWeight = |Γ ∩ xUx⁻¹|/2` | SEALED (unit 33) | `RH.FLTLaws.classWeight_eq` |
| pullback along a fibre map: isometry (`J` scales `ψ²`, `Lap` `ψ`), Hecke, Fricke, composition | INTAKE | `fill/FillM8.lean` Parts 5–6 `formC_pull`, `pull_hecke`, `pull_fricke`; `pull_comp` (checked, not committed) |
| `Lam1 m` is an order in `ℍ[ℚ, −1, −(4m+3)]` | SEALED | `RH.Thesis.Ricci.CMOrders.isOrder_Lam1` |
| `Lam1 m` is maximal for every prime `p = 4m + 3` | SEALED (unit 33) | `RH.MaximalLam1.isMaximalOrder_Lam1` |
| ramified exactly at `p` (`IsDefiniteRamifiedExactlyAt (−1) (−p) p`) | OPEN | norm form `x² + y² + p(z² + w²)`; no Hilbert symbol in Mathlib |
| mass self-adjointness of FLT's `T_ℓ` | OPEN | involution `h ↦ ℓh⁻¹` of `primeHeckeSet` + `fibre_mass`, `classWeight_eq` |
| `B ⊗ ℚ_ℓ ≅ M₂(ℚ_ℓ)` (`ℓ ≠ p`) and row sums `ℓ + 1` | OPEN (hard) | local splitting; count of index-`ℓ` sublattices |
| FLT's class set is finite | OPEN (hard) | finiteness of the class number; FLT takes `Fintype` as a hypothesis |
| Eichler orders of level `N` in `Lam1 41`, their class sets | OPEN | after the two hard rows |
| a `CascadeLevel` at each `167·N`, the directed family | OPEN | assembly of the rows above |
| `first_eq`: level 167 ≅ sealed `L167` | OPEN | FLT's 15 classes and `T₂` = `brandt167` (`Bridge167.e`, `.hT2`), or restate generally |
| certificate versions (Sage data, kernel-checked) | INTAKE | `fill/FillM8.lean` (58 primes; `map167_501`, `map167_835`, `map23_67`) — certificates, not proofs |

## (B) the window map U

| node | status |
|---|---|
| a linear `U` from photon-free windows into the tower with `weilForm = −B(Ug, Ug)`, `Ug ⟂ H`, exhausting every window | OPEN — RH-strength; no construction exists |

(A) without (B) does not fill the leaf. (B) is the step that decides RH.

## Next, in order (each a commit; DAG entries need Gate A / Gate B)

1. Seal the INTAKE rows: one vendored unit (`stubs_plan.py` on the `flt_laws/` files, as unit 32 for Hardy). Gate A, B.
2. Add the OPEN rows of (A) and the (B) row as statement nodes (`by sorry`) on a `replan/` branch. Gate A.
3. Wire the leaf to `rh_of_cascadeBridge` with its input as a node. Gate A.
4. Fill the OPEN rows of (A) in order: ramification, mass self-adjointness, local splitting + row sums, finiteness.
