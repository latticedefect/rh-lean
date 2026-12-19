# seth_wilson_notes (2026-12-18)

Tom, 2026-12-18: "read these notes from seth.. is it already proved or what can we learn", "we have his repo anything
worth useing?", "so just look at recent branches".

- `READING.md`: the reading. It has the verdict, every equation of the eight notes accounted for, his proof of the open
  Wilson-Hecke half mapped onto `RH.WilsonBessel` (with two Lean link tests that compile), and what his two live
  branches hold for us.
- `pdf/`: the eight notes (Seth Schultz, 15 December 2026). `Wilson-Hecke.pdf` is the one about rh-lean.
- `check_seth_notes.py` and `check_seth_notes.out`: a quick test of every checkable formula, 41 checks, all pass.
  Run with `sage -python check_seth_notes.py > check_seth_notes.out`.
- `ym_branch_a85548f47b/`: files read from his `yang-mills` branch at `a85548f47b` (fetched through the GitHub API, not
  cloned). They are not built and not in the tree.

**The Lean is in the tree** (Tom, 2026-12-19: "prove WilsonBelowEdgeFromThree with Seth's route or find useful
intergraion"): `Vendor/Whole/Dec18/SethWilsonNotes/WilsonEdgeODE.lean`, module
`Vendor.Whole.Dec18.SethWilsonNotes.WilsonEdgeODE`, namespace `RH.WilsonEdgeODE`, 35 theorems and 8 definitions.
`Axioms.lean` here prints the axioms of every theorem into `axioms.out`: each is `[propext, Classical.choice, Quot.sound]`.

- `wilsonBelowEdgeFromThree` proves `RH.WilsonBessel.WilsonBelowEdgeFromThree`. `wilsonBelowEdge` proves
  `RH.WilsonHecke.WilsonBelowEdge`, through the door `wilsonBelowEdge_of_fromThree`.
- `wilson_sandwich` is the full chain `0 < W_k < H_k < W₁ᵏ` for `k ≥ 2`, through the door
  `sandwich_of_wilsonBelowEdge`.
- `wilson_lt_edge_couplingStar`: at `β*(q)`, `decayRatio k β* < a_k(2√q)/a_k(q + 1) < r1(β*)ᵏ`. This makes receipt
  `2026-12-14_hecke_angle_law`'s negative beyond spin ½ a theorem.

How Seth's route was built, and where it departs from his page 2:

- **Chebyshev bounds without roots.** Seth proves `m ≤ cU_m'/U_m ≤ m(m+2)/3` from the roots of `U_m`. Here `U_n`
  and `U_n'` are defined by their recursion (`cu`, `cv`). Both bounds follow by two-step inductions (`cu_L`, `cu_U`)
  from the identity `(n+1)U_{n+1} = (n+2)cU_n + (c²−1)U_n'` (`cu_K`) and `U_n ≥ 1` on `c ≥ 1`.
- **`r' ≥ 0` without a variance integral.** `m(x) = r1(x/2)`, `r1` is increasing (`r1_strictMono`), and Mathlib's
  `HasDerivAt.nonneg_of_monotone` gives `m' ≥ 0` (`pX_nonneg`).
- **No `arcosh`.** The edge is written along `x` as `(k+1)/U_k(1/m(x))` (`hX`). `U_k(cosh η) = boostChar k η`
  (`cu_cosh`) converts back at the end.
- **The comparison.** `Φ_k = x^{k+1}(J₁H_k − J_{k+1})` has derivative `Φ_{n+1}' = x^{n+2}J₁G_n + xΦ_n`
  (`hasDerivAt_phiX`), and `G_n ≥ 0` (`gX_nonneg`). `Φ₂ > 0` is `gW_pos` (`phiX_two_pos`). `Φ_k → 0` at `0⁺`
  (`tendsto_phiX`), so a positive derivative makes `Φ_k > 0` (`pos_of_deriv_pos`, `phiX_pos`). Only `m' ≥ 0` is
  needed, because strictness comes from `Φ₂ > 0`.
