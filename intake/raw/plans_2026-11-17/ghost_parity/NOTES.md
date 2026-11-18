# ghost_parity — Turok's weak ghost symmetry against the Weil form (quick test, 2026-11-17)

Tom: "can we apply weak ghost symmetry to the weil form". The source is Bateman–Turok 2026, "Escape from Ostrogradsky via
Hidden Ghost Parity" (arXiv:2607.00096), as read in the thesis's note
`thesis_final/notes/Turok Correspondance/1_their_work/12_2607.00096_hidden_ghost_parity_2026_READ.md`. The paper's text is
not in `new-physics`, so it was not read. In the paper, `Prob(A) = tr(A†A)` in a Krein space with ghost parity κ;
`A = B + C` with `B = κBκ` and `C` null and orthogonal (`tr C†C = 0 = tr B†C`) gives `Prob(A) = tr(B†κBκ) ≥ 0`.

## The Weil form's Krein structure is already sealed

`RH.EFBridge.weilForm_eq_onLine_add_offLine` and `offLineSum_eq` (`Vendor/Whole/Nov05/EFBridge.lean`):
`W_x(g) = Σ_{on line} m_ρ ĝ(γ)² + Σ_{off line} m_ρ (A_ρ(g)² − B_ρ(g)²)`. Here `A = coshPart` and `B = sinhPart`, and
`abs_sinhPart_le` gives `|B_ρ(g)| ≤ sinh(|δ| log x / 2) ∫|g|`. Each off-line zero is a hyperbolic plane. In Turok's
coordinates, `Ω = A + iB` and `Υ = A − iB` (the transform at `ρ` and at `1 − ρ̄`), the zero pays `Re Ω²`, and `ΩΥ = A² + B²`
is the κ-positive form.

## Quick test (`scratch/WeakGhost.lean`, lean-lsp diagnostics: no errors, no warnings, all five on standard axioms)

- `coshPart_reflect`, `sinhPart_reflect`: reflection in the critical line, `ρ ↦ 1 − ρ̄`, fixes `A` and negates `B`. So the
  ghost parity of the Weil form's zero side is that reflection, and the ghost coordinates are `B` at the off-line zeros. The
  ghost sector is empty exactly when every zero is on the line, i.e. RH.
- `weakGhost_nonneg`: Turok's (8) in vector form (a weakly ghost-symmetric vector has Krein square ≥ 0).
- `weakGhost_iff`: with two even directions and one ghost, weakly ghost-symmetric ⇔ Krein square ≥ 0. The explicit
  decomposition takes `c₊ = a p + t p⊥`, `a = β²/N`, `t = |β|√(N − β²)/N`.
- `not_weakGhost_one_one`: with one even direction it is strictly stronger: `(2, 1)` has square 3 and no decomposition.

## Reading

Applied window by window, weak ghost symmetry is the Weil form's nonnegativity itself. The even sector is never
one-dimensional here: every on-line zero and every `A_ρ` is an even direction. So "every pole-free window is weakly
ghost-symmetric for the critical-line κ" is photon-free positivity, which is RH. Turok gets positivity with ghosts present
because only a restricted class of observables (tree-level on-shell amplitudes) has to be positive, and he produces the
decomposition structurally: a Bogoliubov map from an O(1,1) host in which κ is the manifest charge conjugation. The Weil
form has no restricted class, since an off-line zero gives a negative pole-free window (Weil's criterion; sealed for
`ℚ(i)` and `ℚ(√−3)` as `weilCriterionK`, `weilCriterionE`). What could transfer is only the structural step: a host for
windows in which the critical-line reflection is a manifest symmetry and the windows' ghost-odd parts are null. No such
host is in the record. The nearest objects are the Π₁ / `KappaOne` route (`LIVE_PROOF.md` §7.10, the photon as the one
ghost) and H51 (Tom's "Krein and the ghost space, Born rule or Ward identity").

Not done: no door, nothing filed on the record (a quick test). The `.lean` was checked through the lean-lsp server; it has
no `.out`.
