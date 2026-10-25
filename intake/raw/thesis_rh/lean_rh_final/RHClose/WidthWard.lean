/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import ClassicalRH.HeckeComposition
import ClassicalRH.Confluence.PhotonLine
import RiemannHypothesis.SigmaSpine
import RiemannHypothesis.CombBridge
import RHClose.HeckeLiterals167

/-!
# RHClose.WidthWard — the Ward line along the WIDTH at the vacuum 167, in the kernel

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on:** `ClassicalRH/BrandtData.lean` (`B167`, the Brandt matrix `B₂(167)`),
`ClassicalRH/HeckeComposition.lean` (the explicit Hecke matrices `B3, B4, B5, B6, B7, B9, B10,
B15` at level 167 and the composition identities `hecke_T2_T3_eq_T6`, `hecke_T2_sq`, …, all
`decide`), `ClassicalRH/Confluence/PhotonLine.lean` (`ward_row_sums : ∀ i, Σ_j B167 i j = 3`, the
Ward identity at Hecke index 2), `RiemannHypothesis/SigmaSpine.lean` (`tower_line_brandt :
L(σ₁, s) = ζ(s) ζ(s−1)` for `Re s > 2`), `RiemannHypothesis/CombBridge.lean`
(`vonMangoldt_mul_sigma_one : Λ ∗ σ₁ = log ∗ id`). Nothing here is new mathematics: it is the
Ward identity carried from index 2 to every explicit Hecke index in the tree, so that the photon
channel's coefficient along the width is `σ₁(m)` as a kernel fact (ledger H-283: "the Eisenstein
channel's coefficient `σ₁(m)` is the Ward eigenvalue at every level").

## Why (ledger 2026-09-03, the physics route's gap)

`FiniteBornPositivity`'s witness reads only `Tm 2`, so its tower can only be the level tower, whose
limit is Plancherel (H-266, Serre). The carrier is the Hecke index at fixed level (H-283). The first
kernel fact about the width is the Ward line: every row of `B_m` sums to `σ₁(m)`, so the photon
(Eisenstein) channel of the crystal at 167 has Dirichlet coefficients `σ₁(m)` and L-function
`ζ(s)ζ(s−1)`; what the width tower adds beyond it is the cusp remainder `Tr B_m − σ₁(m)`, the
matter trace, whose sign along the width is the open content of the transfer.
-/

namespace RHClose.WidthWard

open ClassicalRH.BrandtData ClassicalRH.HeckeComposition RHClose.HeckeLiterals167
open scoped ArithmeticFunction.sigma

/-! ## The Ward line along the width: row sums of `B_m` are `σ₁(m)` -/

theorem rowsum_B3 : ∀ i : Fin 15, ∑ j : Fin 15, B3 i j = 4 := by decide
theorem rowsum_B4 : ∀ i : Fin 15, ∑ j : Fin 15, B4 i j = 7 := by decide
theorem rowsum_B5 : ∀ i : Fin 15, ∑ j : Fin 15, B5 i j = 6 := by decide
theorem rowsum_B6 : ∀ i : Fin 15, ∑ j : Fin 15, B6 i j = 12 := by decide
theorem rowsum_B7 : ∀ i : Fin 15, ∑ j : Fin 15, B7 i j = 8 := by decide
theorem rowsum_B9 : ∀ i : Fin 15, ∑ j : Fin 15, B9 i j = 13 := by decide
theorem rowsum_B10 : ∀ i : Fin 15, ∑ j : Fin 15, B10 i j = 18 := by decide
theorem rowsum_B15 : ∀ i : Fin 15, ∑ j : Fin 15, B15 i j = 24 := by decide

/-- The divisor sums at the same indices: `σ₁(m)` for `m ∈ {2,3,4,5,6,7,9,10,15}`. -/
theorem sigma_one_values :
    σ 1 2 = 3 ∧ σ 1 3 = 4 ∧ σ 1 4 = 7 ∧ σ 1 5 = 6 ∧ σ 1 6 = 12 ∧ σ 1 7 = 8 ∧
      σ 1 9 = 13 ∧ σ 1 10 = 18 ∧ σ 1 15 = 24 := by
  decide

/-- **The Ward line along the width, packaged:** at every explicit Hecke index `m` in the tree the
row sum of `B_m` is `σ₁(m)`. (Index 2 is `PhotonLine.ward_row_sums`.) -/
theorem ward_line_width :
    (∀ i : Fin 15, ∑ j : Fin 15, B167 i j = σ 1 2) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B3 i j = σ 1 3) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B4 i j = σ 1 4) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B5 i j = σ 1 5) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B6 i j = σ 1 6) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B7 i j = σ 1 7) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B9 i j = σ 1 9) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B10 i j = σ 1 10) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B15 i j = σ 1 15) := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h9, h10, h15⟩ := sigma_one_values
  rw [h2, h3, h4, h5, h6, h7, h9, h10, h15]
  exact ⟨ClassicalRH.Confluence.PhotonLine.ward_row_sums, rowsum_B3, rowsum_B4, rowsum_B5,
    rowsum_B6, rowsum_B7, rowsum_B9, rowsum_B10, rowsum_B15⟩

/-! ## The traces along the width and the cusp remainder -/

theorem trace_B167 : Matrix.trace B167 = 4 := by decide
theorem trace_B3 : Matrix.trace B3 = 6 := by decide
theorem trace_B4 : Matrix.trace B4 = 20 := by decide
theorem trace_B5 : Matrix.trace B5 = 8 := by decide
theorem trace_B6 : Matrix.trace B6 = 4 := by decide
theorem trace_B7 : Matrix.trace B7 = 14 := by decide
theorem trace_B9 : Matrix.trace B9 = 27 := by decide
theorem trace_B10 : Matrix.trace B10 = 16 := by decide
theorem trace_B15 : Matrix.trace B15 = 22 := by decide

/-- **The cusp remainder** `Tr B_m − σ₁(m) = Σ_f a_f(m)` over the 14 cusp forms — the matter trace
along the width — at the explicit indices:
`m = 2, 3, 4, 5, 6, 7, 9, 10, 15 ↦ 1, 2, 13, 2, −8, 6, 14, −2, −2`. -/
theorem cusp_remainder_values :
    Matrix.trace B167 - (σ 1 2 : ℤ) = 1 ∧ Matrix.trace B3 - (σ 1 3 : ℤ) = 2 ∧
    Matrix.trace B4 - (σ 1 4 : ℤ) = 13 ∧ Matrix.trace B5 - (σ 1 5 : ℤ) = 2 ∧
    Matrix.trace B6 - (σ 1 6 : ℤ) = -8 ∧ Matrix.trace B7 - (σ 1 7 : ℤ) = 6 ∧
    Matrix.trace B9 - (σ 1 9 : ℤ) = 14 ∧ Matrix.trace B10 - (σ 1 10 : ℤ) = -2 ∧
    Matrix.trace B15 - (σ 1 15 : ℤ) = -2 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h9, h10, h15⟩ := sigma_one_values
  rw [trace_B167, trace_B3, trace_B4, trace_B5, trace_B6, trace_B7, trace_B9, trace_B10,
    trace_B15, h2, h3, h4, h5, h6, h7, h9, h10, h15]
  norm_num

/-! ## The photon channel's L-function along the width -/

/-- The photon channel of the crystal at every level has Dirichlet coefficients `σ₁(m)`
(`ward_line_width`) and L-function `ζ(s) ζ(s−1)` (`SigmaSpine.tower_line_brandt`), restated here as
the width tower's Eisenstein line. -/
theorem photon_channel_LSeries {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) :=
  RiemannHypothesis.SigmaSpine.tower_line_brandt hs

/-! ## The width at `q = 11` (Ricci-flat) and `q = 13` (receipt 291 literals) -/

theorem rowsum_B11 : ∀ i : Fin 15, ∑ j : Fin 15, B11 i j = 12 := by decide
theorem rowsum_B13 : ∀ i : Fin 15, ∑ j : Fin 15, B13 i j = 14 := by decide
theorem trace_B11 : Matrix.trace B11 = 12 := by decide
theorem trace_B13 : Matrix.trace B13 = 18 := by decide

theorem sigma_one_values' : σ 1 11 = 12 ∧ σ 1 13 = 14 := by decide

/-- **The Ricci-flat prime has zero matter trace along the width:** `Tr B₁₁ − σ₁(11) = 0`, i.e.
`Σ_f a_f(11) = 0` over the 14 cusp forms (thesis Ch4 Weyl–Ricci, `q = 11` Ricci-flat, `a₁₁ = 0`,
now a kernel fact); at `q = 13` the remainder is `4`. -/
theorem cusp_remainder_11_13 :
    Matrix.trace B11 - (σ 1 11 : ℤ) = 0 ∧ Matrix.trace B13 - (σ 1 13 : ℤ) = 4 := by
  obtain ⟨h11, h13⟩ := sigma_one_values'
  rw [trace_B11, trace_B13, h11, h13]
  norm_num

/-- The Ward line at `q = 11, 13`: row sums are `σ₁(q)`. -/
theorem ward_line_width_11_13 :
    (∀ i : Fin 15, ∑ j : Fin 15, B11 i j = σ 1 11) ∧
    (∀ i : Fin 15, ∑ j : Fin 15, B13 i j = σ 1 13) := by
  obtain ⟨h11, h13⟩ := sigma_one_values'
  rw [h11, h13]
  exact ⟨rowsum_B11, rowsum_B13⟩

end RHClose.WidthWard
