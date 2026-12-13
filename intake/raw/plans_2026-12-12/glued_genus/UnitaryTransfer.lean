import E8Holonomy

/-!
# Skeleton: the holonomy of the glued genus through definite unitary groups

The open field `GlobalHolonomy` of an orthogonal genus over `ℚ`, reached the way the outside Lean reaches Galois
representations: grh-compact (lsernau/grh-lean, `SphericalCompat`) proves them for eigenforms on definite unitary
groups over CM fields. The chain, for each imaginary quadratic `E = ℚ(√-D)`:

1. transfer: every eigen-system of the orthogonal genus is an eigen-system of a definite unitary genus over `E`, with
   the same values at the primes split in `E` (`UnitaryTransfer`; Arthur's transfer to `GL_n`, then base change and
   descent to `U_n`);
2. grh-compact's theorem: every eigen-system of the unitary genus is the Frobenius traces of a continuous `ℓ`-adic
   representation of `Gal(ℚ̄/E)` (`UnitaryHolonomyAt`);
3. descent: representations of every `Gal(ℚ̄/ℚ(√-D))` with the same traces give one of `Gal(ℚ̄/ℚ)`
   (`QuadraticDescent`, a hypothesis).

Steps 1 and 2 compose to a representation over each `E` (`holonomyOver_of_transfer`, proved); with step 3 they give
`GlobalHolonomy` (`globalHolonomy_of_unitary`, proved, with the descent as hypothesis). No `sorry`: the descent is the
named hypothesis `QuadraticDescent`.
For E8, steps 1 and 2 are `transfer_rank8`, proved: the representation is the cyclotomic one of `E8Holonomy`,
restricted to `Gal(ℚ̄/E)`.
-/

namespace RH.GluedGenus

open Polynomial

/-! ## The Galois group of an imaginary quadratic field inside `Gal(ℚ̄/ℚ)` -/

/-- A square root of `-D` in `ℚ̄`. -/
noncomputable def sqrtNeg (D : ℕ) : AlgebraicClosure ℚ :=
  Classical.choose (IsAlgClosed.exists_root (X ^ 2 + C (D : AlgebraicClosure ℚ))
    (by rw [degree_X_pow_add_C (by norm_num)]; norm_num))

theorem sqrtNeg_sq (D : ℕ) : sqrtNeg D ^ 2 = -(D : AlgebraicClosure ℚ) := by
  have h := Classical.choose_spec (IsAlgClosed.exists_root (X ^ 2 + C (D : AlgebraicClosure ℚ))
    (by rw [degree_X_pow_add_C (by norm_num)]; norm_num))
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at h
  rw [← sqrtNeg] at h
  linear_combination h

noncomputable instance : MulAction (Field.absoluteGaloisGroup ℚ) (AlgebraicClosure ℚ) :=
  inferInstanceAs (MulAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ))

/-- `Gal(ℚ̄/ℚ(√-D))`: the elements of the absolute Galois group of `ℚ` that fix `√-D`. -/
noncomputable def galE (D : ℕ) : Subgroup (Field.absoluteGaloisGroup ℚ) := MulAction.stabilizer _ (sqrtNeg D)

/-- Some Frobenius element at `p` fixes `√-D`: `p` has a prime of residue degree one in `ℚ(√-D)` (for `p ∤ 2D`, `p` splits
there). -/
def SplitsIn (D p : ℕ) : Prop := ∃ σ : galE D, IsFrobeniusAt σ p

/-- A continuous representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` on `ℚ̄_ℓ ^ n` whose Frobenius elements at every prime `p ∤ 2Dℓ`
have trace `a p`. Over `E` only the Frobenius elements that lie in `Gal(ℚ̄/E)` are constrained, so these are the primes
split in `E`. -/
def HasGaloisRepOverAt (ℓ : ℕ) [Fact ℓ.Prime] (D n : ℕ) (a : ℕ → ℚ) : Prop :=
  ∃ ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
    Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)

/-! ## The definite unitary genus over `ℚ(√-D)` -/

/-- A genus of definite Hermitian lattices over `ℚ(√-D)`, as data: classes `κ`, the rank, automorphism orders, and
`nbr p i j` the number of neighbours at a rational prime `p` split in `ℚ(√-D)` (along one of its two places) of a lattice
of class `i` that lie in class `j`. On the gluing picture it is where the orthogonal genus goes after `⊗ 𝒪_E`. -/
structure UnitaryGenus (D : ℕ) where
  κ : Type
  [instFintype : Fintype κ]
  [instDecEq : DecidableEq κ]
  rank : ℕ
  aut : κ → ℕ
  aut_pos : ∀ i, 0 < aut i
  nbr : ℕ → κ → κ → ℕ

attribute [instance] UnitaryGenus.instFintype UnitaryGenus.instDecEq

/-- The gluing operator of the unitary genus at `p`. -/
def heckeAtU {D : ℕ} (U : UnitaryGenus D) (p : ℕ) : Matrix U.κ U.κ ℚ := Matrix.of fun i j => (U.nbr p i j : ℚ)

/-- `g` is a nonzero common eigenvector of the unitary gluing operators at the split primes, eigenvalue `b p` at `p`. -/
def IsUnitaryEigen {D : ℕ} (U : UnitaryGenus D) (g : U.κ → ℚ) (b : ℕ → ℚ) : Prop :=
  g ≠ 0 ∧ ∀ p, p.Prime → SplitsIn D p → (heckeAtU U p).mulVec g = b p • g

/-- grh-compact's `SphericalCompat`, the trace part, at `ℓ`: every eigen-system of the unitary genus is the Frobenius
traces of a continuous representation of `Gal(ℚ̄/ℚ(√-D))` of dimension the rank. -/
def UnitaryHolonomyAt (ℓ : ℕ) [Fact ℓ.Prime] {D : ℕ} (U : UnitaryGenus D) : Prop :=
  ∀ g b, IsUnitaryEigen U g b → HasGaloisRepOverAt ℓ D U.rank b

/-- The transfer from the orthogonal genus to the unitary one: equal rank, and every eigen-system of the gluing of `G`
is an eigen-system of the gluing of `U` with the same values at the primes split in `ℚ(√-D)`. -/
def UnitaryTransfer (G : GluedGenus) {D : ℕ} (U : UnitaryGenus D) : Prop :=
  U.rank = G.rank ∧ ∀ f a, IsHeckeEigen G f a →
    ∃ g b, IsUnitaryEigen U g b ∧ ∀ p, p.Prime → SplitsIn D p → b p = a p

/-! ## The doors -/

/-- **Transfer and grh-compact's theorem give the holonomy over each imaginary quadratic field.** -/
theorem holonomyOver_of_transfer (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) {D : ℕ} (U : UnitaryGenus D)
    (hT : UnitaryTransfer G U) (hU : UnitaryHolonomyAt ℓ U) :
    ∀ f a, IsHeckeEigen G f a → HasGaloisRepOverAt ℓ D G.rank a := by
  intro f a hf
  obtain ⟨hrank, hT⟩ := hT
  obtain ⟨g, b, hg, hba⟩ := hT f a hf
  have hb := hU g b hg
  rw [hrank] at hb
  obtain ⟨ρ, hc, htr⟩ := hb
  exact ⟨ρ, hc, fun p hp hpd σ hσ => by rw [htr p hp hpd σ hσ, hba p hp ⟨σ, hσ⟩]⟩

/-- **Descent (hypothesis).** If for every imaginary quadratic field `ℚ(√-D)` the system `a` is the Frobenius traces of
a continuous `n`-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ(√-D))`, it is the Frobenius traces of one of
`Gal(ℚ̄/ℚ)`. The last step of the chain; grh-compact descends along quadratic steps in place of the patching lemma. -/
def QuadraticDescent (n ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ a : ℕ → ℚ, (∀ D, Squarefree D → 0 < D → HasGaloisRepOverAt ℓ D n a) → HasGaloisRep n a

/-- **The holonomy of the genus from the unitary side.** A transfer to a unitary genus with grh-compact's theorem over
every imaginary quadratic field gives `GlobalHolonomy`, given the descent. -/
theorem globalHolonomy_of_unitary (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) (hdesc : QuadraticDescent G.rank ℓ)
    (h : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer G U ∧ UnitaryHolonomyAt ℓ U) :
    GlobalHolonomy G := by
  intro f a hf
  refine hdesc a fun D hD hD0 => ?_
  obtain ⟨U, hT, hU⟩ := h D hD hD0
  exact holonomyOver_of_transfer ℓ G U hT hU f a hf

/-- A unitary genus datum over `ℚ(√-D)` with one class, rank 8, and `E8`'s neighbour counts. -/
abbrev unitaryE8 (D : ℕ) : UnitaryGenus D where
  κ := Fin 1
  rank := 8
  aut _ := 1
  aut_pos _ := one_pos
  nbr p _ _ := e8Neighbours p

/-- An eigen-system of `unitaryE8` has eigenvalue `e8Neighbours p` at every prime `p` split in `ℚ(√-D)`. -/
theorem eigenvalue_unitaryE8 {D : ℕ} {g : (unitaryE8 D).κ → ℚ} {b : ℕ → ℚ} (h : IsUnitaryEigen (unitaryE8 D) g b)
    {p : ℕ} (hp : p.Prime) (hs : SplitsIn D p) : b p = e8Neighbours p := by
  obtain ⟨hg, hb⟩ := h
  have h0 : g 0 ≠ 0 := by
    intro h0
    apply hg
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  have := congrFun (hb p hp hs) 0
  simp [heckeAtU, Matrix.mulVec, dotProduct] at this
  exact (this.resolve_right h0).symm

/-- **Transfer and grh-compact's theorem for E8.** Over every imaginary quadratic field there is a unitary genus datum
(`unitaryE8`) to which the gluing of `E8` transfers and whose eigen-systems have Galois representations of
`Gal(ℚ̄/ℚ(√-D))` at `ℓ`: the cyclotomic representation `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` restricted to `Gal(ℚ̄/ℚ(√-D))`. -/
theorem transfer_rank8 (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (_hD : Squarefree D) (_hD0 : 0 < D) :
    ∃ U : UnitaryGenus D, UnitaryTransfer rank8 U ∧ UnitaryHolonomyAt ℓ U := by
  refine ⟨unitaryE8 D, ⟨rfl, fun f a hf => ⟨fun _ => 1, fun p => (e8Neighbours p : ℚ), ⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · intro h
    simpa using congrFun h 0
  · intro p _ _
    ext i
    simp [heckeAtU, Matrix.mulVec, dotProduct]
  · intro p hp _
    exact (eigenvalue_rank8 hf hp).symm
  · intro g b hgb
    refine ⟨(diagCyc ℓ e8Exps).comp (galE D).subtype, (diagCyc_e8 ℓ).1.comp continuous_subtype_val,
      fun p hp hpd σ hσ => ?_⟩
    have hpl : p ≠ ℓ := fun h => hpd (h ▸ dvd_mul_left p (2 * D))
    rw [eigenvalue_unitaryE8 hgb hp ⟨σ, hσ⟩]
    exact (diagCyc_e8 ℓ).2 p hp hpl σ hσ

/-- **The skeleton run for E8**: `GlobalHolonomy rank8` through `transfer_rank8`, given the descent at `ℓ`. (Without the
descent it is `globalHolonomy_rank8`.) -/
theorem globalHolonomy_rank8_skeleton (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent 8 ℓ) :
    GlobalHolonomy rank8 :=
  globalHolonomy_of_unitary ℓ rank8 hdesc fun D hD hD0 => transfer_rank8 ℓ D hD hD0

/-- **The door for rank 16**: given the transfer and grh-compact's theorem over every imaginary quadratic field for the
rank-16 genus (its odd-prime gluing `nbrOdd`), `GlobalHolonomy` follows, given the descent. -/
theorem globalHolonomy_rank16_of_unitary (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hdesc : QuadraticDescent 16 ℓ)
    (h : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomyAt ℓ U) :
    GlobalHolonomy (rank16 nbrOdd) :=
  globalHolonomy_of_unitary ℓ (rank16 nbrOdd) hdesc h

end RH.GluedGenus

#print axioms RH.GluedGenus.sqrtNeg_sq
#print axioms RH.GluedGenus.holonomyOver_of_transfer
#print axioms RH.GluedGenus.globalHolonomy_of_unitary
#print axioms RH.GluedGenus.eigenvalue_unitaryE8
#print axioms RH.GluedGenus.transfer_rank8
#print axioms RH.GluedGenus.globalHolonomy_rank8_skeleton
#print axioms RH.GluedGenus.globalHolonomy_rank16_of_unitary
