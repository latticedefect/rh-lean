import Mathlib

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

/-- A genus of glued lattices, as data: finitely many classes `ι`, the rank, the order `aut i` of the
automorphism group of class `i`, `nbr p i j` the number of Kneser `p`-neighbours of a lattice of class
`i` that lie in class `j`, and `theta i n` the number of vectors of norm `2n` in class `i`. On the
gluing picture this is the object across all places: gluing across `p` is the `p`-neighbour step,
gluing across 2 is the Z₂ gluing. -/
structure GluedGenus where
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  rank : ℕ
  aut : ι → ℕ
  aut_pos : ∀ i, 0 < aut i
  nbr : ℕ → ι → ι → ℕ
  theta : ι → ℕ → ℕ

attribute [instance] GluedGenus.instFintype GluedGenus.instDecEq

end RH

namespace RH.GluedGenus

/-- The mass `∑ᵢ 1 / |Aut i|` of the genus: the left side of Siegel's mass formula. -/
def mass (G : GluedGenus) : ℚ := ∑ i, 1 / (G.aut i : ℚ)

/-- The gluing operator at `p`: the matrix of `p`-neighbour counts, acting on functions on the
classes by `(T f) i = ∑ⱼ nbr p i j * f j`. -/
def heckeAt (G : GluedGenus) (p : ℕ) : Matrix G.ι G.ι ℚ := Matrix.of fun i j => (G.nbr p i j : ℚ)

/-- The Smith–Minkowski–Siegel mass of even unimodular lattices of rank `n` (`n ≡ 0 mod 8`):
`|B_{n/2}| / n * ∏_{j=1}^{n/2-1} |B_{2j}| / (4j)`, with Mathlib's Bernoulli numbers. The right side of
the mass formula, the product over all places. -/
noncomputable def siegelMass (n : ℕ) : ℚ :=
  |bernoulli (n / 2)| / n * ∏ j ∈ Finset.Icc 1 (n / 2 - 1), |bernoulli (2 * j)| / (4 * j)

/-- Reciprocity of the gluing at `p` (Kneser, Eichler): `nbr p i j * |Aut j| = nbr p j i * |Aut i|`,
that is, `T_p` is self-adjoint for the mass inner product `⟨f, g⟩ = ∑ᵢ f i g i / |Aut i|`. -/
def BalancedAt (G : GluedGenus) (p : ℕ) : Prop :=
  ∀ i j, G.nbr p i j * G.aut j = G.nbr p j i * G.aut i

/-- Reciprocity of the gluing at every prime. -/
def Balanced (G : GluedGenus) : Prop := ∀ p, p.Prime → BalancedAt G p

/-- `f` is a nonzero common eigenvector of the gluing operators at every prime, with eigenvalue
`a p` at `p`. The eigen-systems are what the global holonomy must carry. -/
def IsHeckeEigen (G : GluedGenus) (f : G.ι → ℚ) (a : ℕ → ℚ) : Prop :=
  f ≠ 0 ∧ ∀ p, p.Prime → (heckeAt G p).mulVec f = a p • f

/-! ## Frobenius elements and the global holonomy (the open field) -/

/-- The algebraic integers: the integral closure of `ℤ` in `ℚ̄`. -/
abbrev Zbar : Type := integralClosure ℤ (AlgebraicClosure ℚ)

instance : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ

/-- An element of the absolute Galois group of `ℚ`, restricted to the algebraic integers. -/
noncomputable def restrictToZbar (σ : Field.absoluteGaloisGroup ℚ) : Zbar ≃ₐ[ℤ] Zbar :=
  galRestrict ℤ ℚ (AlgebraicClosure ℚ) Zbar σ

/-- `σ` in the absolute Galois group of `ℚ` is an arithmetic Frobenius element at the prime `p`: there
is a prime `Q` of the algebraic integers over `p` with `σ x ≡ x ^ p (mod Q)` for every algebraic integer
`x` (Mathlib's `AlgHom.IsArithFrobAt`). These are the real Frobenius elements, so the trace condition
of the holonomy is a condition on the real Galois group. -/
def IsFrobeniusAt (σ : Field.absoluteGaloisGroup ℚ) (p : ℕ) : Prop :=
  ∃ Q : Ideal Zbar, Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} ∧
    (restrictToZbar σ).toAlgHom.IsArithFrobAt Q

/-- The restriction to the algebraic integers is the Galois action: `σ` and `restrictToZbar σ` agree
on every algebraic integer. -/
theorem algebraMap_restrictToZbar (σ : Field.absoluteGaloisGroup ℚ) (x : Zbar) :
    algebraMap Zbar (AlgebraicClosure ℚ) (restrictToZbar σ x) =
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) (algebraMap Zbar _ x) :=
  algebraMap_galRestrict_apply ℤ σ x

/-- At a prime `p`, `IsFrobeniusAt σ p` says: some prime `Q` of the algebraic integers over `p` has
`σ x - x ^ p ∈ Q` for every algebraic integer `x`. This is the Frobenius condition that the holonomy's
traces are read at. -/
theorem isFrobeniusAt_iff {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) :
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

/-- There is a prime `ℓ`, a continuous representation `ρ` of the absolute Galois group of `ℚ` on
`ℚ̄_ℓ ^ n`, and a finite set `S`, such that at every prime `p ∉ S` every Frobenius element at `p` has
trace `a p`. Continuity is what keeps this from being satisfied by an abstract homomorphism. -/
def HasGaloisRep (n : ℕ) (a : ℕ → ℚ) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)

/-- The global holonomy of the genus, its one open field: every eigen-system of the gluing operators
is the system of Frobenius traces of a continuous `ℓ`-adic representation of the absolute Galois group
of `ℚ` of dimension the rank. Over a function field this is the piece a shtuka supplies. -/
def GlobalHolonomy (G : GluedGenus) : Prop :=
  ∀ f a, IsHeckeEigen G f a → HasGaloisRep G.rank a

/-- `HasGaloisRep` reads `a` only at primes. -/
theorem HasGaloisRep.congr {n : ℕ} {a b : ℕ → ℚ} (h : ∀ p, p.Prime → a p = b p)
    (ha : HasGaloisRep n a) : HasGaloisRep n b := by
  obtain ⟨ℓ, hℓ, ρ, S, hc, htr⟩ := ha
  exact ⟨ℓ, hℓ, ρ, S, hc, fun p hp hS σ hσ => by rw [htr p hp hS σ hσ, h p hp]⟩

/-! ## Bernoulli numbers and the mass formula in ranks 8 and 16 -/

theorem bernoulli_two_eq : bernoulli 2 = 1 / 6 := by decide +kernel
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by decide +kernel
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by decide +kernel
theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by decide +kernel
theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by decide +kernel
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by decide +kernel
theorem bernoulli_fourteen_eq : bernoulli 14 = 7 / 6 := by decide +kernel

/-- Siegel's mass in rank 8 is `1 / 696729600`. -/
theorem siegelMass_eight : siegelMass 8 = 1 / 696729600 := by
  simp only [siegelMass]
  rw [show Finset.Icc 1 (8 / 2 - 1) = {1, 2, 3} by decide]
  simp [Finset.prod_insert, bernoulli_four_eq, bernoulli_six_eq]
  norm_num

/-- Siegel's mass in rank 16 is `691 / 277667181515243520000`. -/
theorem siegelMass_sixteen : siegelMass 16 = 691 / 277667181515243520000 := by
  simp only [siegelMass]
  rw [show Finset.Icc 1 (16 / 2 - 1) = {1, 2, 3, 4, 5, 6, 7} by decide]
  simp [Finset.prod_insert, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq,
    bernoulli_ten_eq, bernoulli_twelve_eq, bernoulli_fourteen_eq]
  norm_num

/-! ## Rank 8: one class, E8 -/

/-- The number of Kneser `p`-neighbours of `E8`: the isotropic lines of `E8 / p E8`,
`(p⁴ - 1)(p³ + 1)/(p - 1) = 1 + p + ⋯ + p⁶ + p³`. -/
def e8Neighbours (p : ℕ) : ℕ := ∑ j ∈ Finset.range 7, p ^ j + p ^ 3

/-- The genus of rank 8: the single class `E8`, `|Aut E8| = |W(E8)| = 696729600`, every `p`-neighbour
is `E8`, theta counts `240 σ₃(n)`. -/
abbrev rank8 : GluedGenus where
  ι := Fin 1
  rank := 8
  aut _ := 696729600
  aut_pos _ := by norm_num
  nbr p _ _ := e8Neighbours p
  theta _ n := if n = 0 then 1 else 240 * ∑ d ∈ n.divisors, d ^ 3

/-- The mass formula in rank 8: `1 / |Aut E8|` is Siegel's product. -/
theorem mass_rank8 : mass rank8 = siegelMass 8 := by
  rw [siegelMass_eight]
  simp [mass, rank8]

/-- Reciprocity in rank 8 (one class). -/
theorem balanced_rank8 : Balanced rank8 := by
  intro p _ i j
  rw [Subsingleton.elim i j]

/-- The constant function on the one class is a gluing eigenvector with eigenvalue the neighbour
count at every prime. -/
theorem isHeckeEigen_rank8 : IsHeckeEigen rank8 (fun _ => 1) (fun p => (e8Neighbours p : ℚ)) := by
  refine ⟨fun h => by simpa using congrFun h 0, fun p _ => ?_⟩
  ext i
  simp [heckeAt, rank8, Matrix.mulVec, dotProduct]

/-- In rank 8 the open field is one statement: an 8-dimensional continuous `ℓ`-adic representation
of the absolute Galois group of `ℚ` with Frobenius trace `1 + p + ⋯ + p⁶ + p³` at almost every
prime. -/
theorem globalHolonomy_rank8_iff :
    GlobalHolonomy rank8 ↔ HasGaloisRep 8 (fun p => (e8Neighbours p : ℚ)) := by
  constructor
  · intro h
    exact h _ _ isHeckeEigen_rank8
  · rintro h f a ⟨hf, ha⟩
    have h0 : f 0 ≠ 0 := by
      intro h0
      apply hf
      funext i
      rw [Subsingleton.elim i 0, h0]
      rfl
    refine HasGaloisRep.congr (fun p hp => ?_) h
    have := congrFun (ha p hp) 0
    simp [heckeAt, rank8, Matrix.mulVec, dotProduct] at this
    exact this.resolve_right h0

/-! ## Rank 16: two classes, E8 ⊕ E8 and D16⁺ -/

/-- The 2-neighbour counts in rank 16, rows and columns `(E8 ⊕ E8, D16⁺)`. -/
def nbr16Two : Fin 2 → Fin 2 → ℕ := ![![14670, 18225], ![12870, 20025]]

/-- The genus of rank 16: class `0` is `E8 ⊕ E8` (`|Aut| = 2 · 696729600²`), class `1` is `D16⁺`
(`|Aut| = 2¹⁵ · 16!`), both with theta counts `480 σ₇(n)`. The gluing at 2 is `nbr16Two`; at the
other primes it is the input `nbrOdd`. -/
abbrev rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : GluedGenus where
  ι := Fin 2
  rank := 16
  aut := ![2 * 696729600 ^ 2, 2 ^ 15 * Nat.factorial 16]
  aut_pos i := by fin_cases i <;> simp [Nat.factorial_pos]
  nbr p := if p = 2 then nbr16Two else nbrOdd p
  theta _ n := if n = 0 then 1 else 480 * ∑ d ∈ n.divisors, d ^ 7

/-- The mass formula in rank 16: `1 / |Aut (E8 ⊕ E8)| + 1 / |Aut D16⁺|` is Siegel's product. -/
theorem mass_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : mass (rank16 nbrOdd) = siegelMass 16 := by
  rw [siegelMass_sixteen]
  simp [mass, rank16, Fin.sum_univ_two, Nat.factorial]
  norm_num

/-- Reciprocity of the gluing at 2 in rank 16. -/
theorem balancedAt_rank16_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : BalancedAt (rank16 nbrOdd) 2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [nbr16Two, Nat.factorial]

/-- Each class of rank 16 has `(2⁸ - 1)(2⁷ + 1) = 32895` neighbours at 2: the constant function is a
gluing eigenvector at 2 with eigenvalue 32895. -/
theorem hecke_rank16_two_const (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![1, 1] = (32895 : ℚ) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [heckeAt, rank16, nbr16Two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- The other gluing eigenvector at 2 in rank 16: `(405, -286)`, orthogonal to the constants for the
mass inner product (`405 / 286 = |Aut (E8 ⊕ E8)| / |Aut D16⁺|`), with eigenvalue 1800. -/
theorem hecke_rank16_two_cusp (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![405, -286] = (1800 : ℚ) • ![405, -286] := by
  ext i
  fin_cases i <;> simp [heckeAt, rank16, nbr16Two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

end RH.GluedGenus

#print axioms RH.GluedGenus.algebraMap_restrictToZbar
#print axioms RH.GluedGenus.isFrobeniusAt_iff
#print axioms RH.GluedGenus.HasGaloisRep.congr
#print axioms RH.GluedGenus.bernoulli_two_eq
#print axioms RH.GluedGenus.bernoulli_four_eq
#print axioms RH.GluedGenus.bernoulli_six_eq
#print axioms RH.GluedGenus.bernoulli_eight_eq
#print axioms RH.GluedGenus.bernoulli_ten_eq
#print axioms RH.GluedGenus.bernoulli_twelve_eq
#print axioms RH.GluedGenus.bernoulli_fourteen_eq
#print axioms RH.GluedGenus.siegelMass_eight
#print axioms RH.GluedGenus.siegelMass_sixteen
#print axioms RH.GluedGenus.mass_rank8
#print axioms RH.GluedGenus.balanced_rank8
#print axioms RH.GluedGenus.isHeckeEigen_rank8
#print axioms RH.GluedGenus.globalHolonomy_rank8_iff
#print axioms RH.GluedGenus.mass_rank16
#print axioms RH.GluedGenus.balancedAt_rank16_two
#print axioms RH.GluedGenus.hecke_rank16_two_const
#print axioms RH.GluedGenus.hecke_rank16_two_cusp
