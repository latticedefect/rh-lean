# hamming_hodge — the extended Hamming code as the home of a Hodge realisation (2026-11-18)

Tom, 2026-11-18: "this new decoding hamming code is sort of maybe a hodge solution", "look at the ymrepo", "yeah but now
we know what it is.. exactly".

## The object (new-physics, read, not copied)

`new-physics/ym_gap/YMGap/E8Names.lean` (commit `72c6296cf` and after), checked by the kernel on the table of Moxness's
appendix B (rh-lean `literature/papers/E8toH4fold.pdf`):
- `hamming_code`: the 16 rows named Hamming are the extended Hamming code `[8, 4, 4]`.
- `hamming_half`: those rows are exactly the half-integer roots of `E₈` whose sign word is a codeword (Construction A).
- `hamming_extend` and `hamming_puncture`: it is the thesis's `[7, 4, 3]` code of Ch 8 §8.5.3b with a parity digit on
  axis 0.
- `support_code`: it is `ProjectedAreas.supports` once axes 3 and 4 are exchanged.
- The draft `ym_gap/scratch_e8_appendix/shioda_join.lean` puts the appendix's 240 roots onto this record's
  `RH.Plans.E8Hodge.rootList` (`rows_eq_rootList`, `rows_shioda_height`), the classes of Shioda height 2 in
  `U ⊕ E₈(−1)`, the lattice of the sealed `RH.E8Hodge` with its Hodge index (`lattice_hodgeHyp`,
  `lattice_signature_1_9`).

## The quick test (`scratch/NoFiniteHome.lean`, `scratch/NoFiniteHome.out`)

Can that exact lattice be the home `N x` of a `RH.HodgeRealisation.HodgeRealisation`? (Its door
`rh_of_hodgeRealisation` gives Mathlib's RH, and `rh_iff_nonempty_hodgeRealisation` is the converse.)

- `RH.HammingHodge.not_finiteDimensional_home`: no Hodge realisation has a finite-dimensional home at level 2.
- `RH.HammingHodge.not_hamming_home`: in particular the home is not the space of `U ⊕ E₈(−1)`.
- The proof is the sealed argument of `RH.Connections.WindowTower.not_windowRealisation_tower`, with the realisation's
  map `U 2` in place of the tower's map. A linear map from `ℝ^(dim + 2)` (the bump family `fam`) to
  `N 2 × ℝ` (`U` and the pole moment) has a nonzero kernel vector. That vector is a nonzero photon-free level-2 window
  on which the Weil form is `−B(0, 0) = 0`, while the sealed `weilForm_pos_le_two` makes it positive.
- `lake env lean` exit 0; both theorems on `[propext, Classical.choice, Quot.sound]`. It is a quick test, not a receipt.

Before this, the sealed `rank_obstruction` and `rank_obstruction_lattice` (2026-11-02) bounded the positive directions
per level by the dimension. `RH.CascadeBridge.CascadeBridge.dimension_unbounded` says the same for a bridge.

## What it means for the idea

The code fixes the cell exactly, and a Hodge solution built on it needs an infinite-dimensional home at every level:
infinitely many copies of the cell, or the Reed–Muller / Barnes–Wall family that the extended Hamming code
`RM(1, 3)` starts (`BW₁₆`, `BW₃₂`; H103's BW lock is in `plans_2026-11-17/leech_lock/`).

What is then open is the map `U`: windows to codewords, with `weilForm x g = −B(U g, U g)` and `U g ⊥ H`.
- Linear maps of windows to level vectors were measured negative: `2026-11-14_linear_gram`, with the distance rising
  over the levels as 0.527, 0.654, 0.736; and `2026-10-29_fricke_parity_v2`.
- A map through the code (data digits as the window's modes, parity as the photon) has not been tried here.

On the YM side the matching open input is `ym_gap/YMGap/HodgeIndex.lean`'s `FamilyHodge`: the pole-paid sum of squares
`P(u) + c·φ(u)² = Σ aₖ lₖ(u)²`. That file's notes say "no sum of squares is exhibited". The code's parity checks as
the `lₖ` are not tested; that is the ym_gap sessions' work, outside this repository.

Intake, not built, nothing sealed. No route: the scratch theorems are a no-go on the home, and no door applies them.
