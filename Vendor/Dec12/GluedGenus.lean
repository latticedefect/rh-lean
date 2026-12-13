-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus): the module laid out at Gate A as Plans.Dec12.GluedGenus, minus the
-- declarations frozen in ['Def_U64_GluedGenus'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Mathlib
import Definitions.Def_U64_GluedGenus

/-!
# The glued genus

The gluing Z₂ → E8 → Leech as one object across all places: a genus of even unimodular lattices
(its classes, automorphism orders and theta counts), the gluing operators at every prime `p` (Kneser
`p`-neighbour counts), Siegel's mass formula as an identity for ranks 8 and 16 (Mathlib's Bernoulli
numbers), and the global holonomy: a continuous `ℓ`-adic representation of the absolute Galois group of
`ℚ` whose Frobenius traces are the gluing eigenvalues, stated as a `Prop`.

The structure is data: Lean checks the arithmetic on the numbers, not that they count lattices. The
automorphism orders, theta counts and rank-16 2-neighbour counts in the instances are measured in
`compute/receipts/2026-12-12_glued_genus_neighbours`; `NOTES.md` says what is measured, cited and open.
-/

namespace RH

/-! ## The object -/




attribute [instance] GluedGenus.instFintype GluedGenus.instDecEq

end RH

namespace RH.GluedGenus



















/-! ## Frobenius elements and the global holonomy (the open field) -/













/-- The restriction to the algebraic integers is the Galois action: `σ` and `restrictToZbar σ` agree
on every algebraic integer. -/
theorem algebraMap_restrictToZbar_vendored (σ : Field.absoluteGaloisGroup ℚ) (x : Zbar) :
    algebraMap Zbar (AlgebraicClosure ℚ) (restrictToZbar σ x) =
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) (algebraMap Zbar _ x) :=
  algebraMap_galRestrict_apply ℤ σ x

/-- At a prime `p`, `IsFrobeniusAt σ p` says: some prime `Q` of the algebraic integers over `p` has
`σ x - x ^ p ∈ Q` for every algebraic integer `x`. This is the Frobenius condition that the holonomy's
traces are read at. -/
theorem isFrobeniusAt_iff_vendored {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) :
    IsFrobeniusAt σ p ↔ ∃ Q : Ideal Zbar, Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} ∧
      ∀ x : Zbar, restrictToZbar σ x - x ^ p ∈ Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  constructor
  · rintro ⟨Q, hQ, hu, hF⟩
    refine ⟨Q, hQ, hu, fun x => ?_⟩
    have := hF x
    rw [hu, hcard] at this
    exact this
  · rintro ⟨Q, hQ, hu, hF⟩
    refine ⟨Q, hQ, hu, fun x => ?_⟩
    show _ - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q
    rw [hu, hcard]
    exact hF x







/-- `HasGaloisRep` reads `a` only at primes. -/
theorem HasGaloisRep.congr_vendored {n : ℕ} {a b : ℕ → ℚ} (h : ∀ p, p.Prime → a p = b p)
    (ha : HasGaloisRep n a) : HasGaloisRep n b := by
  obtain ⟨ℓ, hℓ, ρ, S, hc, htr⟩ := ha
  exact ⟨ℓ, hℓ, ρ, S, hc, fun p hp hS σ hσ => by rw [htr p hp hS σ hσ, h p hp]⟩

/-! ## Bernoulli numbers and the mass formula in ranks 8 and 16 -/

theorem bernoulli_two_eq_vendored : bernoulli 2 = 1 / 6 := by decide +kernel
theorem bernoulli_four_eq_vendored : bernoulli 4 = -1 / 30 := by decide +kernel
theorem bernoulli_six_eq_vendored : bernoulli 6 = 1 / 42 := by decide +kernel
theorem bernoulli_eight_eq_vendored : bernoulli 8 = -1 / 30 := by decide +kernel
theorem bernoulli_ten_eq_vendored : bernoulli 10 = 5 / 66 := by decide +kernel
theorem bernoulli_twelve_eq_vendored : bernoulli 12 = -691 / 2730 := by decide +kernel
theorem bernoulli_fourteen_eq_vendored : bernoulli 14 = 7 / 6 := by decide +kernel

/-- Siegel's mass in rank 8 is `1 / 696729600`. -/
theorem siegelMass_eight_vendored : siegelMass 8 = 1 / 696729600 := by
  simp only [siegelMass]
  rw [show Finset.Icc 1 (8 / 2 - 1) = {1, 2, 3} by decide]
  simp [Finset.prod_insert, bernoulli_four_eq_vendored, bernoulli_six_eq_vendored]
  norm_num

/-- Siegel's mass in rank 16 is `691 / 277667181515243520000`. -/
theorem siegelMass_sixteen_vendored : siegelMass 16 = 691 / 277667181515243520000 := by
  simp only [siegelMass]
  rw [show Finset.Icc 1 (16 / 2 - 1) = {1, 2, 3, 4, 5, 6, 7} by decide]
  simp [Finset.prod_insert, bernoulli_four_eq_vendored, bernoulli_six_eq_vendored, bernoulli_eight_eq_vendored,
    bernoulli_ten_eq_vendored, bernoulli_twelve_eq_vendored, bernoulli_fourteen_eq_vendored]
  norm_num

/-! ## Rank 8: one class, E8 -/







/-- The mass formula in rank 8: `1 / |Aut E8|` is Siegel's product. -/
theorem mass_rank8_vendored : mass rank8 = siegelMass 8 := by
  rw [siegelMass_eight_vendored]
  simp [mass, rank8]

/-- Reciprocity in rank 8 (one class). -/
theorem balanced_rank8_vendored : Balanced rank8 := by
  intro p _ i j
  rw [Subsingleton.elim i j]

/-- The constant function on the one class is a gluing eigenvector with eigenvalue the neighbour
count at every prime. -/
theorem isHeckeEigen_rank8_vendored : IsHeckeEigen rank8 (fun _ => 1) (fun p => (e8Neighbours p : ℚ)) := by
  refine ⟨fun h => by simpa using congrFun h 0, fun p _ => ?_⟩
  ext i
  simp [heckeAt, rank8, Matrix.mulVec, dotProduct]

/-- In rank 8 the open field is one statement: an 8-dimensional continuous `ℓ`-adic representation
of the absolute Galois group of `ℚ` with Frobenius trace `1 + p + ⋯ + p⁶ + p³` at almost every
prime. -/
theorem globalHolonomy_rank8_iff_vendored :
    GlobalHolonomy rank8 ↔ HasGaloisRep 8 (fun p => (e8Neighbours p : ℚ)) := by
  constructor
  · intro h
    exact h _ _ isHeckeEigen_rank8_vendored
  · rintro h f a ⟨hf, ha⟩
    have h0 : f 0 ≠ 0 := by
      intro h0
      apply hf
      funext i
      rw [Subsingleton.elim i 0, h0]
      rfl
    refine HasGaloisRep.congr_vendored (fun p hp => ?_) h
    have := congrFun (ha p hp) 0
    simp [heckeAt, rank8, Matrix.mulVec, dotProduct] at this
    exact this.resolve_right h0

/-! ## Rank 16: two classes, E8 ⊕ E8 and D16⁺ -/







/-- The mass formula in rank 16: `1 / |Aut (E8 ⊕ E8)| + 1 / |Aut D16⁺|` is Siegel's product. -/
theorem mass_rank16_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : mass (rank16 nbrOdd) = siegelMass 16 := by
  rw [siegelMass_sixteen_vendored]
  simp [mass, rank16, Fin.sum_univ_two, Nat.factorial]
  norm_num




/-- Each class of rank 16 has `(2⁸ - 1)(2⁷ + 1) = 32895` neighbours at 2: the constant function is a
gluing eigenvector at 2 with eigenvalue 32895. -/
theorem hecke_rank16_two_const_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![1, 1] = (32895 : ℚ) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [heckeAt, rank16, nbr16Two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- The other gluing eigenvector at 2 in rank 16: `(405, -286)`, orthogonal to the constants for the
mass inner product (`405 / 286 = |Aut (E8 ⊕ E8)| / |Aut D16⁺|`), with eigenvalue 1800. -/
theorem hecke_rank16_two_cusp_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![405, -286] = (1800 : ℚ) • ![405, -286] := by
  ext i
  fin_cases i <;> simp [heckeAt, rank16, nbr16Two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

end RH.GluedGenus

#print axioms RH.GluedGenus.algebraMap_restrictToZbar_vendored
#print axioms RH.GluedGenus.isFrobeniusAt_iff_vendored
#print axioms RH.GluedGenus.HasGaloisRep.congr_vendored
#print axioms RH.GluedGenus.bernoulli_two_eq_vendored
#print axioms RH.GluedGenus.bernoulli_four_eq_vendored
#print axioms RH.GluedGenus.bernoulli_six_eq_vendored
#print axioms RH.GluedGenus.bernoulli_eight_eq_vendored
#print axioms RH.GluedGenus.bernoulli_ten_eq_vendored
#print axioms RH.GluedGenus.bernoulli_twelve_eq_vendored
#print axioms RH.GluedGenus.bernoulli_fourteen_eq_vendored
#print axioms RH.GluedGenus.siegelMass_eight_vendored
#print axioms RH.GluedGenus.siegelMass_sixteen_vendored
#print axioms RH.GluedGenus.mass_rank8_vendored
#print axioms RH.GluedGenus.balanced_rank8_vendored
#print axioms RH.GluedGenus.isHeckeEigen_rank8_vendored
#print axioms RH.GluedGenus.globalHolonomy_rank8_iff_vendored
#print axioms RH.GluedGenus.mass_rank16_vendored
#print axioms RH.GluedGenus.balancedAt_rank16_two
#print axioms RH.GluedGenus.hecke_rank16_two_const_vendored
#print axioms RH.GluedGenus.hecke_rank16_two_cusp_vendored
