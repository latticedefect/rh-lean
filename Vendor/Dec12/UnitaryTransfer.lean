-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer): the module laid out at Gate A as Plans.Dec12.UnitaryTransfer, minus the
-- declarations frozen in ['Def_U64_UnitaryTransfer'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec12.E8Holonomy
import Definitions.Def_U64_E8Holonomy
import Definitions.Def_U64_UnitaryTransfer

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
`GlobalHolonomy` (`globalHolonomy_of_unitary`, proved, with the descent as hypothesis). The descent is the named
hypothesis `QuadraticDescent`.
For E8, steps 1 and 2 are `transfer_rank8`, proved: the representation is the cyclotomic one of `E8Holonomy`,
restricted to `Gal(ℚ̄/E)`.
-/

namespace RH.GluedGenus

open Polynomial

/-! ## The Galois group of an imaginary quadratic field inside `Gal(ℚ̄/ℚ)` -/




theorem sqrtNeg_sq_vendored (D : ℕ) : sqrtNeg D ^ 2 = -(D : AlgebraicClosure ℚ) := by
  have h := Classical.choose_spec (IsAlgClosed.exists_root (X ^ 2 + C (D : AlgebraicClosure ℚ))
    (by rw [degree_X_pow_add_C (by norm_num)]; norm_num))
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at h
  rw [← sqrtNeg] at h
  linear_combination h













/-! ## The definite unitary genus over `ℚ(√-D)` -/




attribute [instance] UnitaryGenus.instFintype UnitaryGenus.instDecEq













/-! ## The doors -/

/-- **Transfer and grh-compact's theorem give the holonomy over each imaginary quadratic field.** -/
theorem holonomyOver_of_transfer_vendored (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) {D : ℕ} (U : UnitaryGenus D)
    (hT : UnitaryTransfer G U) (hU : UnitaryHolonomyAt ℓ U) :
    ∀ f a, IsHeckeEigen G f a → HasGaloisRepOverAt ℓ D G.rank a := by
  intro f a hf
  obtain ⟨hrank, hT⟩ := hT
  obtain ⟨g, b, hg, hba⟩ := hT f a hf
  have hb := hU g b hg
  rw [hrank] at hb
  obtain ⟨ρ, hc, htr⟩ := hb
  exact ⟨ρ, hc, fun p hp hpd σ hσ => by rw [htr p hp hpd σ hσ, hba p hp ⟨σ, hσ⟩]⟩




/-- **The holonomy of the genus from the unitary side.** A transfer to a unitary genus with grh-compact's theorem over
every imaginary quadratic field gives `GlobalHolonomy`, given the descent. -/
theorem globalHolonomy_of_unitary_vendored (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) (hdesc : QuadraticDescent G.rank ℓ)
    (h : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer G U ∧ UnitaryHolonomyAt ℓ U) :
    GlobalHolonomy G := by
  intro f a hf
  refine hdesc a fun D hD hD0 => ?_
  obtain ⟨U, hT, hU⟩ := h D hD hD0
  exact holonomyOver_of_transfer_vendored ℓ G U hT hU f a hf




/-- An eigen-system of `unitaryE8` has eigenvalue `e8Neighbours p` at every prime `p` split in `ℚ(√-D)`. -/
theorem eigenvalue_unitaryE8_vendored {D : ℕ} {g : (unitaryE8 D).κ → ℚ} {b : ℕ → ℚ} (h : IsUnitaryEigen (unitaryE8 D) g b)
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
theorem transfer_rank8_vendored (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (_hD : Squarefree D) (_hD0 : 0 < D) :
    ∃ U : UnitaryGenus D, UnitaryTransfer rank8 U ∧ UnitaryHolonomyAt ℓ U := by
  refine ⟨unitaryE8 D, ⟨rfl, fun f a hf => ⟨fun _ => 1, fun p => (e8Neighbours p : ℚ), ⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · intro h
    simpa using congrFun h 0
  · intro p _ _
    ext i
    simp [heckeAtU, Matrix.mulVec, dotProduct]
  · intro p hp _
    exact (eigenvalue_rank8_vendored hf hp).symm
  · intro g b hgb
    refine ⟨(diagCyc ℓ e8Exps).comp (galE D).subtype, (diagCyc_e8_vendored ℓ).1.comp continuous_subtype_val,
      fun p hp hpd σ hσ => ?_⟩
    have hpl : p ≠ ℓ := fun h => hpd (h ▸ dvd_mul_left p (2 * D))
    rw [eigenvalue_unitaryE8_vendored hgb hp ⟨σ, hσ⟩]
    exact (diagCyc_e8_vendored ℓ).2 p hp hpl σ hσ

/-- **The skeleton run for E8**: `GlobalHolonomy rank8` through `transfer_rank8`, given the descent at `ℓ`. (Without the
descent it is `globalHolonomy_rank8`.) -/
theorem globalHolonomy_rank8_skeleton_vendored (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent 8 ℓ) :
    GlobalHolonomy rank8 :=
  globalHolonomy_of_unitary_vendored ℓ rank8 hdesc fun D hD hD0 => transfer_rank8_vendored ℓ D hD hD0

/-- **The door for rank 16**: given the transfer and grh-compact's theorem over every imaginary quadratic field for the
rank-16 genus (its odd-prime gluing `nbrOdd`), `GlobalHolonomy` follows, given the descent. -/
theorem globalHolonomy_rank16_of_unitary_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hdesc : QuadraticDescent 16 ℓ)
    (h : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomyAt ℓ U) :
    GlobalHolonomy (rank16 nbrOdd) :=
  globalHolonomy_of_unitary_vendored ℓ (rank16 nbrOdd) hdesc h

end RH.GluedGenus

#print axioms RH.GluedGenus.sqrtNeg_sq_vendored
#print axioms RH.GluedGenus.holonomyOver_of_transfer_vendored
#print axioms RH.GluedGenus.globalHolonomy_of_unitary_vendored
#print axioms RH.GluedGenus.eigenvalue_unitaryE8_vendored
#print axioms RH.GluedGenus.transfer_rank8_vendored
#print axioms RH.GluedGenus.globalHolonomy_rank8_skeleton_vendored
#print axioms RH.GluedGenus.globalHolonomy_rank16_of_unitary_vendored
