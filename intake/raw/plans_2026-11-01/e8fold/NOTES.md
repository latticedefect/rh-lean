# e8fold — the order-5 fold of E8 (2026-11-01)

Tom: "so order 5 is when the e8 nodes bunch together", "yes can you prove that"; "yeah but it should be in the
cubic/hexagonal"; "e8 is the static roots, its not the motion, the projection, fold action".

`E8Fold.lean` (one file, `import Mathlib` only, namespace `RH.Connect.E8Fold`, intake / not built). `coxE8`, `goldE8`,
`cartanE8` are copied verbatim (from `Definitions/Def_RH_Thesis_GoldenFive` and `connect_groups/E8Arithmetic.lean`), as the
other intake files do. Compiled alone with `lake env lean` at the pin (about 85 s, one process at a time). No `sorry`,
no axiom beyond the trio (`propext`, `Classical.choice`, `Quot.sound`), no `native_decide`/`#eval`.

## Layout (Tom's framing: static / motion / fold)

1. **Static** — the 240 roots as an explicit list (`rootCodes`, decoded by `decode`; each root is packed as the Nat
   `sum (v_i + 6) 13^i`, only to make the literal elaborate and the kernel membership test cheap; `decode_enc` proves the
   packing faithful on the box [-6,6]^8). Checked: 240 distinct, Gram norm 2 for the cartan form, the 8 simple roots are in it,
   closed under the 8 simple reflections and under negation.
2. **Motion** — `C = coxE8`. By `decide +kernel`: `c15_neg` (C^15 = -1), `c5_sum` (C^5 + C^25 = 1),
   `c10_sum` (C^10 + C^20 = -1), `c6_cyclotomic` (1 + C^6 + C^12 + C^18 + C^24 = 0), `c6_pow_five`, `c5_pow_six`,
   `c10_pow_three`, `cox_split` (C = C^25 * C^6, commuting), `c25_eq`. Over Q (via `cQ`): no fixed vector for C^5, C^6, C^10, C^15
   (`c5_no_fixed`, `c6_no_fixed`, `c10_no_fixed`, `c15_no_fixed`, each from the corresponding sum identity), then
   `c6_orbit_card_five` (every nonzero v in Q^8: the C^6-orbit has exactly 5 points), `c5_orbit_card_six`,
   `c10_orbit_card_three`. On the roots: `roots_cox_closed`, and `c6_roots_orbits` (5 distinct per orbit, 48 orbits),
   `c5_roots_orbits` (6 distinct, 40 hexagons), `c10_roots_orbits` (3 distinct, 80 triangles), `c15_roots_orbits`
   (120 antipodal pairs).
3. **Fold** — `goldE8_trace` (trace G = -4), `pQ_sq` (P^2 = (5/4) I over Q, P = G + 1/2), `pQ_trace` (trace P = 0).
   Over R: the projectors `proj t = (1/2 + t/10) 1 + (t/5) G` for t^2 = 5 are idempotent (`proj_idem`), have trace 4 and
   `finrank` 4 (`proj_finrank`, via `LinearMap.IsProj.trace`), `eigenspace_eq_range`, `finrank_eigenspace`, and
   **`golden_split`**: eigenspaces of G for `phi^-1` and `-phi` both have finrank 4 and are `IsCompl`.
   Optional part, reached: `Bf_proj_left` (the projector is self-adjoint for the E8 form, so it is the orthogonal projector),
   `shell_formula`, `roots_G_values`/counts (<v, Gv> is 0 for 120 roots and -2 for 120), and **`two_shells`**: the projected
   squared length of every root is `1 + sqrt5/5` or `1 - sqrt5/5`, 120 each, and `1 + sqrt5/5 = phi^2 (1 - sqrt5/5)`.
   Done in R with `Real.sqrt 5` directly (not by pair arithmetic over Q(sqrt5)): the pair form (a, b) is `(1, 1/5)` and `(1, -1/5)`.

## Not proved / caveats

- **Completeness of the root list.** The list is closed under the simple reflections and contains the simple roots, so it
  contains the Weyl orbit of the simple roots; that this orbit is *all* of the 240 norm-2 vectors is the classical fact
  (count 240 is checked, and the list was generated as that orbit by a closure script). Not proved: every norm-2 vector of the
  lattice is in the list (would need a finiteness/bounding argument for the positive definite form).
- **Orbit count as orbit minima.** "48 orbits" is stated as `numOrbits (C^6) 5 = 48`, the number of roots whose packed code
  is minimal in their orbit, together with "every orbit has 5 distinct elements" (and `(C^6)^5 = 1`, `c6_pow_five`). That
  is the orbit count because each orbit then has exactly one minimum; it is not a `Quotient` cardinality statement.
  Orbits as lists are `v, g v, ..., g^(n-1) v`; the closing `g^n = 1` is the matrix identity.
- **The two shells are not shown to be 600-cells.** Proved: two shells of 120 projected roots with squared radii in ratio
  phi^2 (radius ratio phi). Not proved: that the 120 projected points of a shell form the vertices of a 600-cell
  (needs the icosian / H4 root-system structure), nor that the projection is injective on each shell. For another fold
  of the same roots, Moxness's matrix, both are proved in `plans_2026-11-18/h4_fold/` (`fold_image`, `fold_injOn`: its
  shells are the record's unit icosians scaled by 2 and 2ϕ); `goldE8`'s fold is not that one (the shells cross, 48/72/72/48)
  and is not shown conjugate to it, so for `goldE8` both stay open.
- **Euclidean form.** The inner product is the Cartan Gram form in simple-root coordinates (`Bf`, `cartanE8` cast to R);
  `coxE8_isometry` and `cartanE8_symm` are checked, `goldE8_selfadj` (G^T A = A G) is checked by `decide +kernel`.
- McKay/Moody-Patera are cited, not proved; the identification of the 1/phi- and -phi-eigenspaces with H4 root lattices
  is the classical statement and is *not* formalised here beyond the dimension/complement/shell data above.
- `Set.ncard` statements are for orbits indexed by all natural k (not just 0..n-1); the roots' orbits use the finite list.

## Costs

The Static + Motion decides take most of the ~85 s (Nat-coded membership; the first version, comparing `Fin 8 -> Z`
vectors in the kernel, took ~75 s for the static part alone). Heartbeats unchanged (default) except none needed.
