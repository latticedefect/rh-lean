import Vendor.Whole.Dec14.CdBalance.CdBalance
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_one
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_diagonal_mul
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_eq_ofFiniteIdele_iff

/-!
# The global `π` is Čerednik–Drinfeld's adelic `π`

`RH.AbsoluteShtuka.cd_frobenius` reads Čerednik–Drinfeld on the class set `ℍ[ℚ]ˣ \ (ℍ ⊗ 𝔸_f)ˣ / U` with an adelic `π`
(the FLT tree's `exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`: the prime Hecke set at the ramified
prime `q'` is the coset `πU`, and the lattice of `π` is `{h ∈ R | q' ∣ nrd h}`); `RH.CdBalance` balances the lattice shift
by a global `π ∈ ℍ[ℚ, a, b]`. This file identifies the two:

* **the shift sees only the coset `πU`** (`classSetShift_mul_of_mem`, `shift_eq_of_mem_primeHeckeSet`);
* **a global `γ` and its lattice** (`ofFiniteIdele_diagonal`): the lattice of the diagonal idele `γ` is `γR` (the FLT tree's
  `ofFiniteIdele_one`, `ofFiniteIdele_diagonal_mul`);
* **the identification** (`diag_mem_primeHeckeSet_iff`, `diag_mem_primeHeckeSet_iff_nrd`): the diagonal image of `γ` lies
  in the prime Hecke set, i.e. in `πU`, exactly when `γR` is the lattice of `π`, i.e. exactly when
  `γR = {h ∈ R | h = 0 ∨ q' ∣ nrd h}`;
* **Frobenius is the shift by the global `γ`** (`cd_frobenius_global`, `cd_frobenius_global_of_cerednikDrinfeld`): on the
  supersingular places Frobenius sends the place of `c` to the place of `c · γ`, and the Hecke operator at `q'` on the class
  set is that shift;
* **the same `γ` balances the lattice** (`det_mulLeft`, `relIndex_mulLeft`, `leftMod`, `leftMod_balancedInf_iff`,
  `cd_global_balanced`): `R ↦ γR` has indices `q'²` and `1` and is balanced with `∞` as a leg exactly at the form scaled by
  `1/q'`, lengths `q'^{−1/2}`.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Pointwise Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld ModularCurve

namespace RH.CdBalance

section Left

variable {R : Type*} [CommRing R] {a b : R}

/-- The matrix of left multiplication by `x` on `ℍ[R, a, b]` in the basis `1, i, j, k`. -/
theorem toMatrix_mulLeft (x : ℍ[R, a, b]) :
    LinearMap.toMatrix (basisOneIJK a 0 b) (basisOneIJK a 0 b) (LinearMap.mulLeft R x) =
      !![x.re, a * x.imI, b * x.imJ, -(a * b) * x.imK;
         x.imI, x.re, b * x.imK, -(b * x.imJ);
         x.imJ, -(a * x.imK), x.re, a * x.imI;
         x.imK, -x.imJ, x.imI, x.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, basisOneIJK, Module.Basis.coe_ofEquivFun]

/-- **`det(x ↦ γ·x) = nrd(γ)²`** on `ℍ[R, a, b]`, over any commutative ring. -/
theorem det_mulLeft (x : ℍ[R, a, b]) : LinearMap.det (LinearMap.mulLeft R x) = nrd x ^ 2 := by
  rw [← LinearMap.det_toMatrix (basisOneIJK a 0 b), toMatrix_mulLeft, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, nrd]
  ring

end Left

section Index

variable {a b : ℚ}

/-- **The index of an invertible linear image.** For a lattice `I` spanned by a `ℚ`-basis and an invertible `ℚ`-linear
`f` with `f(I) ⊆ I`: `[I : f(I)] = |det f|`. -/
theorem relIndex_map_of_det (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (f : ℍ[ℚ, a, b] →ₗ[ℚ] ℍ[ℚ, a, b])
    (hdet : LinearMap.det f ≠ 0)
    (hle : (AddSubgroup.closure (Set.range bI)).map f.toAddMonoidHom ≤ AddSubgroup.closure (Set.range bI)) :
    (((AddSubgroup.closure (Set.range bI)).map f.toAddMonoidHom).relIndex
      (AddSubgroup.closure (Set.range bI)) : ℚ) = |LinearMap.det f| := by
  let e : ℍ[ℚ, a, b] ≃ₗ[ℚ] ℍ[ℚ, a, b] := LinearEquiv.ofIsUnitDet (f := f) (v := bI) (v' := bI)
    (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr hdet)
  have he : ∀ x, e x = f x := fun x => rfl
  have h₁ : (AddSubgroup.closure (Set.range bI)).map f.toAddMonoidHom =
      AddSubgroup.closure (Set.range (bI.map e)) := by
    rw [AddMonoidHom.map_closure]
    congr 1
    ext y
    simp [Module.Basis.map_apply, he]
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hle (bI.map e) bI h₁ rfl]
  have hc : ⇑(bI.map e) = f ∘ bI := by funext i; simp [Module.Basis.map_apply, he]
  rw [hc, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-- **`[I : γI] = nrd(γ)²`** for a lattice spanned by a `ℚ`-basis with `γI ⊆ I`. -/
theorem relIndex_mulLeft (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) (hγ : nrd γ ≠ 0)
    (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) :
    (((AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom).relIndex
      (AddSubgroup.closure (Set.range bI)) : ℚ) = nrd γ ^ 2 := by
  rw [relIndex_map_of_det bI _ (by rw [det_mulLeft]; exact pow_ne_zero 2 hγ) hle, det_mulLeft,
    abs_of_nonneg (sq_nonneg _)]

/-- **The left shift `I ↦ γI` as a modification**: legs the primes of `q = nrd γ`. -/
def leftMod (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0) (hq : nrd γ = q)
    (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) : RH.AbsoluteShtuka.LegModification ℍ[ℚ, a, b] where
  L := AddSubgroup.closure (Set.range bI)
  L' := (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom
  legs := q.primeFactors
  legs_prime _ hp := Nat.prime_of_mem_primeFactors hp
  down_ne_zero := by
    rw [inf_eq_right.mpr hle]
    have h := relIndex_mulLeft bI γ (by rw [hq]; exact_mod_cast hq0) hle
    intro h0
    rw [h0, hq] at h
    push_cast at h
    exact pow_ne_zero 2 (by exact_mod_cast hq0 : (q : ℚ) ≠ 0) h.symm
  up_ne_zero := by rw [inf_eq_right.mpr hle, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by
    rw [inf_eq_right.mpr hle]
    have h := relIndex_mulLeft bI γ (by rw [hq]; exact_mod_cast hq0) hle
    rw [hq] at h
    have h' : ((AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom).relIndex
        (AddSubgroup.closure (Set.range bI)) = q ^ 2 := by exact_mod_cast h
    rw [h', Nat.primeFactors_pow _ two_ne_zero]
  up_legs := by rw [inf_eq_right.mpr hle, AddSubgroup.relIndex_self]; simp

/-- `down = q²`, `up = 1` for the left shift. -/
theorem leftMod_down_up (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0)
    (hq : nrd γ = q) (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) :
    (leftMod bI γ q hq0 hq hle).down = q ^ 2 ∧ (leftMod bI γ q hq0 hq hle).up = 1 := by
  constructor
  · show (AddSubgroup.closure (Set.range bI) ⊓
        (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom).relIndex
        (AddSubgroup.closure (Set.range bI)) = q ^ 2
    rw [inf_eq_right.mpr hle]
    have h := relIndex_mulLeft bI γ (by rw [hq]; exact_mod_cast hq0) hle
    rw [hq] at h
    exact_mod_cast h
  · show (AddSubgroup.closure (Set.range bI) ⊓
        (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom).relIndex
        ((AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom) = 1
    rw [inf_eq_right.mpr hle, AddSubgroup.relIndex_self]

/-- **The left shift is balanced with `∞` as a leg exactly at `c = q⁻¹`**, and not at the finite legs alone unless
`q = 1`. -/
theorem leftMod_balancedInf_iff (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0)
    (hq : nrd γ = q) (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulLeft ℚ γ).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) {c : ℝ} (hc : 0 < c) :
    ((leftMod bI γ q hq0 hq hle).Balanced ↔ q = 1) ∧
      (degChangeInf (leftMod bI γ q hq0 hq hle) 4 c = 0 ↔ c = (q : ℝ)⁻¹) := by
  obtain ⟨hd, hu⟩ := leftMod_down_up bI γ q hq0 hq hle
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hdeg : (leftMod bI γ q hq0 hq hle).degChange = -(2 * Real.log q) := by
    rw [RH.AbsoluteShtuka.LegModification.degChange, hd, hu]
    push_cast
    rw [Real.log_one, Real.log_pow]
    ring
  refine ⟨?_, ?_⟩
  · rw [RH.AbsoluteShtuka.LegModification.balanced_iff, hd, hu, pow_eq_one_iff]
    simp
  · rw [degChangeInf, hdeg]
    constructor
    · intro h
      have hl : Real.log c = Real.log ((q : ℝ)⁻¹) := by rw [Real.log_inv]; push_cast at h ⊢; linarith
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr hc) (Set.mem_Ioi.mpr (inv_pos.mpr hqpos)) hl
    · rintro rfl
      rw [Real.log_inv]
      push_cast
      ring

end Index

section Identification

variable {a b : ℚ}

/-- **The class-set shift sees only the right coset**: `c ↦ c·(n u)` and `c ↦ c·n` agree on
`ℍ[ℚ]ˣ \ (ℍ ⊗ 𝔸_f)ˣ / U` for `u ∈ U`. -/
theorem classSetShift_mul_of_mem (U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (n u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hu : u ∈ U) :
    classSetShift U (n * u) = classSetShift U n := by
  funext x
  unfold classSetShift
  rw [← mul_assoc]
  exact (DoubleCoset.eq _ _ _ _).mpr ⟨1, one_mem _, u⁻¹, inv_mem hu, by group⟩

/-- **Every element of the prime Hecke set gives the shift by `π`**, when the prime Hecke set is the coset `πU` (as the
FLT tree proves at the ramified prime of a definite algebra). -/
theorem shift_eq_of_mem_primeHeckeSet {S : Submodule ℤ ℍ[ℚ, a, b]} {q' : ℕ}
    {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    (hT : primeHeckeSet S q' = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer S, h = π * u})
    {g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (hg : g ∈ primeHeckeSet S q') :
    classSetShift (Submodule.finiteIdeleStabilizer S) g = classSetShift (Submodule.finiteIdeleStabilizer S) π := by
  rw [hT] at hg
  obtain ⟨u, hu, rfl⟩ := hg
  exact classSetShift_mul_of_mem _ π u hu

/-- **The lattice of a global element is its left multiple**: `ofFiniteIdele S (diag γ) = γS` for an order `S`. -/
theorem ofFiniteIdele_diagonal {S : Submodule ℤ ℍ[ℚ, a, b]} (hS : IsOrder S) (γ : (ℍ[ℚ, a, b])ˣ) :
    Submodule.ofFiniteIdele S (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ) = γ • S := by
  have := Submodule.ofFiniteIdele_diagonal_mul S γ 1
  rwa [mul_one, Submodule.ofFiniteIdele_one S hS.fg hS.spanTop] at this

/-- **The identification.** With the prime Hecke set the coset `πU`: the diagonal image of a global `γ` lies in the
prime Hecke set (so in `πU`) exactly when `γS` is the lattice of `π`. -/
theorem diag_mem_primeHeckeSet_iff {S : Submodule ℤ ℍ[ℚ, a, b]} (hS : IsOrder S) {q' : ℕ}
    {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    (hT : primeHeckeSet S q' = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer S, h = π * u})
    (γ : (ℍ[ℚ, a, b])ˣ) :
    Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ ∈ primeHeckeSet S q' ↔
      γ • S = Submodule.ofFiniteIdele S π := by
  have hiff := Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff S hS.fg hS.spanTop π
    (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ)
  rw [ofFiniteIdele_diagonal hS] at hiff
  rw [hT, eq_comm, hiff]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [h, ← mul_assoc, inv_mul_cancel, one_mul]; exact hu
  · intro h
    exact ⟨_, h, by group⟩

/-- **The identification in reduced norms.** If the lattice of `π` is `{h ∈ S | h = 0 ∨ q' ∣ nrd h}` (as the FLT tree
proves), the diagonal image of `γ` lies in the prime Hecke set exactly when `γS` is that lattice. -/
theorem diag_mem_primeHeckeSet_iff_nrd {S : Submodule ℤ ℍ[ℚ, a, b]} (hS : IsOrder S) {q' : ℕ}
    {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    (hT : primeHeckeSet S q' = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer S, h = π * u})
    (hπP : ∀ h : ℍ[ℚ, a, b], h ∈ Submodule.ofFiniteIdele S π ↔
      h ∈ S ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h)))
    (γ : (ℍ[ℚ, a, b])ˣ) :
    Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ ∈ primeHeckeSet S q' ↔
      ∀ h : ℍ[ℚ, a, b], h ∈ γ • S ↔ h ∈ S ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h)) := by
  rw [diag_mem_primeHeckeSet_iff hS hT, SetLike.ext_iff]
  simp only [hπP]

end Identification

section Frobenius

variable {a b : ℚ}

open Classical in
/-- **Frobenius is the shift by the global `γ`.** Under `cd_frobenius`'s hypotheses with `T p` the prime Hecke set, given
as the coset `πU`: for a global `γ` whose diagonal image lies in the prime Hecke set, Frobenius sends the supersingular
place of `c` to the place of `c · γ`, and the Hecke operator at `p` on the class set is the shift by `γ`. -/
theorem cd_frobenius_global {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [DecidableEq K] {N : ℕ}
    [NeZero N] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    {S : Submodule ℤ ℍ[ℚ, a, b]} {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} [Fintype ↥(ssPlaces p N K)]
    (e : ClassSet (Submodule.finiteIdeleStabilizer S) ≃ ↥(ssPlaces p N K))
    (hCD : ∀ i j, ssFrobMatrixC p K N data hKr (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S p) i j)
    (hTset : primeHeckeSet S p = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer S, h = π * u})
    (hT : classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S p) =
      Matrix.of (fun i j : ClassSet (Submodule.finiteIdeleStabilizer S) =>
        if classSetShift (Submodule.finiteIdeleStabilizer S) π j = i then (1 : ℤ) else 0))
    (γ : (ℍ[ℚ, a, b])ˣ) (hγ : Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ ∈ primeHeckeSet S p) :
    (RH.AbsoluteShtuka.cdModuli (Submodule.finiteIdeleStabilizer S) (fun ℓ => primeHeckeSet S ℓ) e).PointFrobeniusAt
        p (frobOnPlacesGeomLevel K N data hKr) (fun c => (e c).1) ∧
      (∀ c, frobOnPlacesGeomLevel K N data hKr (e c).1 =
        (e (classSetShift (Submodule.finiteIdeleStabilizer S) (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ) c)).1) ∧
      ∀ i j, (RH.AbsoluteShtuka.cdModuli (Submodule.finiteIdeleStabilizer S) (fun ℓ => primeHeckeSet S ℓ) e).hecke
          p i j =
        if classSetShift (Submodule.finiteIdeleStabilizer S) (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ) i = j
        then 1 else 0 := by
  have hsh := shift_eq_of_mem_primeHeckeSet hTset hγ
  have hT' : classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S p) =
      Matrix.of (fun i j : ClassSet (Submodule.finiteIdeleStabilizer S) =>
        if classSetShift (Submodule.finiteIdeleStabilizer S) (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ) j = i
        then (1 : ℤ) else 0) := by
    rw [hsh]; exact hT
  have h := RH.AbsoluteShtuka.cd_frobenius (T := fun ℓ => primeHeckeSet S ℓ) data hKr e hCD hT'
  exact ⟨h.1, fun c => RH.OggShtuka.frob_eq_shift_of_matrix data hKr e hCD hT' c, h.2⟩

open Classical in
/-- **Čerednik–Drinfeld with a global `γ`.** On the record's Čerednik–Drinfeld data (as in
`RH.AbsoluteShtuka.cd_frobenius_of_cerednikDrinfeld`), let `γ ∈ ℍ[ℚ, a, b]ˣ` generate the prime of the Eichler order `R`
above `q'`: `γR = {h ∈ R | h = 0 ∨ q' ∣ nrd h}`. Then the diagonal image of `γ` lies in the prime Hecke set at `q'` (the
coset `πU` of the FLT tree's adelic `π`), and Frobenius on the supersingular places sends the place of `c` to the place of
`c · γ`: the moduli-level Frobenius is the shift by the global `γ`. -/
theorem cd_frobenius_global_of_cerednikDrinfeld
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data) [Fintype ↥(ssPlaces q' N κ)]
    (γ : (ℍ[ℚ, a, b])ˣ)
    (hγ : ∀ h : ℍ[ℚ, a, b], h ∈ γ • R ↔ h ∈ R ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h))) :
    Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ ∈ primeHeckeSet R q' ∧
      (RH.AbsoluteShtuka.cdModuli (Submodule.finiteIdeleStabilizer R) (fun ℓ => primeHeckeSet R ℓ) e).PointFrobeniusAt
        q' (frobOnPlacesGeomLevel κ N data hKr) (fun c => (e c).1) ∧
      ∀ c, frobOnPlacesGeomLevel κ N data hKr (e c).1 =
        (e (classSetShift (Submodule.finiteIdeleStabilizer R) (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ) c)).1 := by
  have hEich : IsEichlerOrder R N := ⟨Λ₁, Submodule.conjByFiniteIdele Λ₁ m, hΛ₁, hm, hR, hRN⟩
  obtain ⟨π, -, -, -, -, hTset, hT, hπP⟩ :=
    QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt
      (Fact.out : q'.Prime) hdef hEich
  have hCD := fun i j =>
    CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace
      q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr i j
  have hmem := (diag_mem_primeHeckeSet_iff_nrd hEich.isOrder hTset hπP γ).mpr hγ
  have h := cd_frobenius_global data hKr e hCD hTset (by convert hT) γ hmem
  exact ⟨hmem, h.1, h.2.1⟩

end Frobenius

section Lattice

variable {a b : ℚ}

/-- `γS`, as an additive group, is the image of `S` under left multiplication by `γ`. -/
theorem smul_toAddSubgroup (S : Submodule ℤ ℍ[ℚ, a, b]) (γ : (ℍ[ℚ, a, b])ˣ) :
    (γ • S).toAddSubgroup = S.toAddSubgroup.map (LinearMap.mulLeft ℚ (γ : ℍ[ℚ, a, b])).toAddMonoidHom := by
  ext h
  simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_map, LinearMap.toAddMonoidHom_coe,
    LinearMap.mulLeft_apply]
  constructor
  · intro hh
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists h γ S).mp hh
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.smul_mem_pointwise_smul x γ S hx

/-- **The global `γ` balances the lattice.** For an order `S` spanned by a `ℚ`-basis, and `γ` generating
`{h ∈ S | h = 0 ∨ q' ∣ nrd h}` with `nrd γ = q`: the left shift `S ↦ γS` (the lattice of Čerednik–Drinfeld's `π`, by
`diag_mem_primeHeckeSet_iff_nrd`) has indices `q²` and `1`, is not balanced at the finite legs unless `q = 1`, and with `∞`
as a leg is balanced exactly when the form at `∞` is scaled by `q⁻¹`. -/
theorem cd_global_balanced (S : Submodule ℤ ℍ[ℚ, a, b]) (bS : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b])
    (hbS : S.toAddSubgroup = AddSubgroup.closure (Set.range bS)) (q' : ℕ) (γ : (ℍ[ℚ, a, b])ˣ)
    (hγ : ∀ h : ℍ[ℚ, a, b], h ∈ γ • S ↔ h ∈ S ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h)))
    (q : ℕ) (hq0 : q ≠ 0) (hq : nrd (γ : ℍ[ℚ, a, b]) = q) :
    ∃ hle : (AddSubgroup.closure (Set.range bS)).map (LinearMap.mulLeft ℚ (γ : ℍ[ℚ, a, b])).toAddMonoidHom ≤
        AddSubgroup.closure (Set.range bS),
      (leftMod bS γ q hq0 hq hle).L' = (γ • S).toAddSubgroup ∧
      (leftMod bS γ q hq0 hq hle).down = q ^ 2 ∧ (leftMod bS γ q hq0 hq hle).up = 1 ∧
      ((leftMod bS γ q hq0 hq hle).Balanced ↔ q = 1) ∧
      ∀ c : ℝ, 0 < c → (degChangeInf (leftMod bS γ q hq0 hq hle) 4 c = 0 ↔ c = (q : ℝ)⁻¹) := by
  have hmap : (γ • S).toAddSubgroup =
      (AddSubgroup.closure (Set.range bS)).map (LinearMap.mulLeft ℚ (γ : ℍ[ℚ, a, b])).toAddMonoidHom := by
    rw [smul_toAddSubgroup, hbS]
  have hle : (AddSubgroup.closure (Set.range bS)).map (LinearMap.mulLeft ℚ (γ : ℍ[ℚ, a, b])).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bS) := by
    rw [← hmap, ← hbS]
    intro h hh
    exact ((hγ h).mp hh).1
  obtain ⟨hd, hu⟩ := leftMod_down_up bS γ q hq0 hq hle
  refine ⟨hle, hmap.symm, hd, hu, (leftMod_balancedInf_iff bS γ q hq0 hq hle one_pos).1,
    fun c hc => (leftMod_balancedInf_iff bS γ q hq0 hq hle hc).2⟩

end Lattice

end RH.CdBalance
