import Framework.Bedrock.Constants
import LeanSage

/-!
# `CP3LaplaceSpectrum` — the cell-horizon CP³ Laplace ladder {1, 15, 84, 300, …}

## The claim

The 8D extremal three-spin Myers–Perry cell's horizon is a squashed `S⁷` with
Hopf fibration `S¹ → S⁷ → CP³` and isometry group `SU(4)`. The Fubini–Study
Laplacian on `CP³` has eigenvalues `λ_k = 4k(k+3)` with eigenspace
multiplicities equal to the `SU(4)` `(k,0,k)` irreducible-representation
dimensions (Berger–Gauduchon–Mazet 1971):

  `dim_k = (k+1)² (k+2)² (2k+3) / 12  =  {1, 15, 84, 300, 825, …}`

This file attests those integers and the two matches the framework reads off the
cell horizon (Chapter 5 §5.2.4, Chapter 4 §4.1.4/§4.1.7):

  - `k = 1`: `dim₁ = 15` = the `SU(4) ≅ SO(6)` adjoint dimension
    = the supersingular curve count at level 167
    (`Framework.Brandt.supersingular_eq_SU4_adjoint`).
  - `k = 2`: `dim₂ = 84` = the off-diagonal middle Hodge number
    `h^{4,3} = h^{3,4}` of the cubic sevenfold `ℙ⁸[3]` — the special-Fano
    variety (charge `Q = n_c = 3`) of the 2-loop double-pentagon QED integral
    (`Framework.YangMills.c3_double_pentagon_hodge`: `84 = 2²·3·7`;
    Schimmrigk 2025).

## ⚠ TIER DISCIPLINE — read this before reading the theorems

This is the file where it is easiest to over-read the formalization, so the line
is drawn sharply:

- **THEOREM-GRADE (what this file actually proves).** The multiplicity *integers*
  `{1, 15, 84, 300, 825}`, the eigenvalues `λ_k = 4k(k+3)`, and the *integer
  equalities* `dim₁ = 15` and `dim₂ = 84`. These are `SU(4)` representation
  dimensions (Berger–Gauduchon–Mazet), here trivially decidable Nat arithmetic.
  Sage owns the heavy geometry; Lean attests the cheap integer artifact
  (`feedback-sage-owns-brandt-pipeline`).

- **IDENTIFICATION-GRADE (what this file does NOT assert).** That the `k=1` mode
  *is* the 15 supersingular curves; that the `k=2` mode (84) *is* the
  double-pentagon amplitude cohomology — i.e. that the cell horizon `CP³` and the
  special-Fano variety `ℙ⁸[3]` are *faces of one geometry*. `CP³` (a threefold)
  and `ℙ⁸[3]` (a cubic sevenfold) are **different varieties**; what Lean proves is
  only that two integers coincide (`84 = 84`), reached by two unrelated formulas
  (a Fubini–Study multiplicity vs. a Jacobian-ring Hodge number, both `= C(9,3)`).

- **OPEN.** Whether that coincidence is *structural* (one cell, two faces) or a
  *same-dimension coincidence* between distinct varieties is **not settled** — the
  honest probe is geometric (does `ℙ⁸[3]` relate to the cell horizon?), NOT
  integer-rarity. See Chapter 5 §5.2.4: the thesis itself marks this
  `[identification]` and flags "the open skeptic's question is whether
  `15 = H(167)` is structural or a same-dimension coincidence." **Do not read
  `cp3_dim2 = 84` below as proving amplitudes live on the horizon.** It proves the
  multiplicity is 84. Nothing more.

## Source pointers

- `thesis_final/05_brandt_hamiltonian/chapter.md` §5.2.4 (the 15 = 1+2+12 / CP³
  ladder, marked `[identification]` with the skeptic's question flagged).
- `thesis_final/04_substrate_kerr_jitterbug/chapter.md` §4.1.4 (horizon topology,
  dim 15), §4.1.7 (the Fano shadow / [111] collapse / orbital reading).
- `thesis_final/experiments/sage/ch05_brandt/14_cp3_ladder_vs_specialfano_hodge.sage`
  (the two independent computations: CP³ multiplicities and the Jacobian-ring
  Hodge numbers).
- Berger, Gauduchon, Mazet, *Le spectre d'une variété riemannienne* (1971).

## Cross-references

- `Framework.Brandt.SupersingularCurveCount` — `supersingular_eq_SU4_adjoint`
  (the `dim₁ = 15` match's arithmetic side); this file is the companion the
  open-follow-up there named.
- `Framework.YangMills.QEDLoopCoefficients` — `c3_double_pentagon_hodge` (84),
  `c3_propagator_hodge_266`/`_1108` (the special-Fano amplitude Hodge numbers).
-/

namespace Framework.Substrate

/-- The `CP³` Fubini–Study Laplace eigenvalue at level `k`: `λ_k = 4k(k+3)`. -/
def cp3LaplaceEigenvalue (k : Nat) : Nat := 4 * k * (k + 3)

/-- The `CP³` Laplace eigenspace multiplicity at level `k` = the `SU(4)`
    `(k,0,k)` irrep dimension `= (k+1)²(k+2)²(2k+3)/12`. (Nat division is exact
    here for every `k` because the product is always divisible by 12.) -/
def cp3LaplaceMult (k : Nat) : Nat := (k + 1) ^ 2 * (k + 2) ^ 2 * (2 * k + 3) / 12

/-- **The ladder** — `dim_k` for `k = 0..4` is `{1, 15, 84, 300, 825}`. -/
theorem cp3_ladder_values :
    (List.range 5).map cp3LaplaceMult = [1, 15, 84, 300, 825] := by sage

/-- `k = 0`: the constant mode, multiplicity 1. -/
theorem cp3_dim0 : cp3LaplaceMult 0 = 1 := by sage

/-- `k = 1`: first non-trivial mode, multiplicity **15** = `SU(4) ≅ SO(6)` adjoint
    = supersingular count at 167 (`Framework.Brandt.supersingular_eq_SU4_adjoint`).
    [identification]-grade that these are the *same* 15; the equality of integers
    is theorem-grade. -/
theorem cp3_dim1 : cp3LaplaceMult 1 = 15 := by sage

/-- `k = 2`: second mode, multiplicity **84** = `h^{4,3}(ℙ⁸[3])`
    (`Framework.YangMills.c3_double_pentagon_hodge`). The integer equality
    `84 = 84` is theorem-grade; that the CP³ mode and the special-Fano amplitude
    cohomology are the *same geometry* is [identification], structural-vs-
    coincidence OPEN (see the TIER DISCIPLINE note above). -/
theorem cp3_dim2 : cp3LaplaceMult 2 = 84 := by sage

/-- `k = 3`: third mode, multiplicity 300. -/
theorem cp3_dim3 : cp3LaplaceMult 3 = 300 := by sage

/-- The eigenvalues `λ_k = 4k(k+3)` for `k = 0..3` are `{0, 16, 40, 72}`. -/
theorem cp3_eigenvalues :
    (List.range 4).map cp3LaplaceEigenvalue = [0, 16, 40, 72] := by sage

/-- The `k = 1` multiplicity equals the `SU(4)` adjoint dimension `4² − 1 = 15`
    — the integer identity behind the cell-horizon ↔ supersingular-count bridge
    (the bridge itself is [identification], §5.2.4). -/
theorem cp3_dim1_eq_su4_adjoint : cp3LaplaceMult 1 = 4 ^ 2 - 1 := by sage

end Framework.Substrate
