import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_ComponentGroup
set_option maxHeartbeats 4000000

/-!
The Ramanujan bound for an integer matrix `B` whose action on the degree-zero lattice is the Hecke action on a toric
part, from Eichler–Shimura and a Weil polynomial on the prime-power torsion of an ambient group; the three inputs are
hypotheses. On the proof path: with `J₀(q)`, its toric part at `q` and the Brandt matrix `B(ℓ)` they are the inputs of
`brandt_ramanujan`.
-/

set_option autoImplicit false

open Polynomial
open scoped Matrix

namespace RHIntake.BrandtRamanujan

/-! ### The norm polynomial `R(y) = Res_x(P(x), x² − y x + ℓ)` -/

/-- `x ^ k ≡ (ac ℓ k).1 + (ac ℓ k).2 · x` modulo `x² − y x + ℓ`, coefficients in `ℤ[y]`. -/
noncomputable def ac (ℓ : ℤ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | k + 1 => (-(C ℓ) * (ac ℓ k).2, (ac ℓ k).1 + X * (ac ℓ k).2)

/-- The constant part of `P(x)` modulo `x² − y x + ℓ`. -/
noncomputable def normA (ℓ : ℤ) (P : ℤ[X]) : ℤ[X] := P.sum fun k a => C a * (ac ℓ k).1

/-- The `x`-part of `P(x)` modulo `x² − y x + ℓ`. -/
noncomputable def normC (ℓ : ℤ) (P : ℤ[X]) : ℤ[X] := P.sum fun k a => C a * (ac ℓ k).2

/-- `R(y) = A(y)² + y A(y) C(y) + ℓ C(y)²`, the norm of `P(x) = A(y) + C(y) x` from `ℤ[y][x]/(x² − y x + ℓ)` to `ℤ[y]`.
On the proof path: `R(T_ℓ)` kills every module on which `T_ℓ = σ + ℓσ⁻¹` and `P(σ) = 0`, and `R(μ) = 0` forces
`|μ| ≤ 2√ℓ` when the roots of `P` have absolute value `√ℓ`. -/
noncomputable def normPoly (ℓ : ℤ) (P : ℤ[X]) : ℤ[X] :=
  normA ℓ P ^ 2 + X * normA ℓ P * normC ℓ P + C ℓ * normC ℓ P ^ 2

theorem pow_eq_ac {S : Type*} [CommRing S] (ℓ : ℤ) (s t : S) (hst : s * t = ℓ) (k : ℕ) :
    s ^ k = aeval (s + t) (ac ℓ k).1 + aeval (s + t) (ac ℓ k).2 * s := by
  induction k with
  | zero => simp [ac]
  | succ k ih =>
    simp only [ac, map_mul, map_neg, map_add, aeval_X, eq_intCast, map_intCast]
    rw [pow_succ, ih]
    linear_combination -(aeval (s + t) (ac ℓ k).2) * hst

theorem aeval_eq_normA_normC {S : Type*} [CommRing S] (ℓ : ℤ) (P : ℤ[X]) (s t : S) (hst : s * t = ℓ) :
    aeval s P = aeval (s + t) (normA ℓ P) + aeval (s + t) (normC ℓ P) * s := by
  rw [aeval_def, eval₂_eq_sum, normA, normC]
  simp only [Polynomial.sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_eq_ac ℓ s t hst k]
  simp only [map_mul, eq_intCast, map_intCast, algebraMap_int_eq]
  ring

/-- In a commutative ring, `s t = ℓ` gives `R(s + t) = P(s) P(t)`. On the proof path: with `s, t` the two roots of
`x² − μx + ℓ` it turns `R(μ) = 0` into `P(α) = 0` for a root `α`. -/
theorem aeval_normPoly {S : Type*} [CommRing S] (ℓ : ℤ) (P : ℤ[X]) (s t : S) (hst : s * t = ℓ) :
    aeval (s + t) (normPoly ℓ P) = aeval s P * aeval t P := by
  have h1 := aeval_eq_normA_normC ℓ P s t hst
  have h2 := aeval_eq_normA_normC ℓ P t s (by rw [mul_comm, hst])
  rw [add_comm t s] at h2
  rw [h1, h2, normPoly]
  simp only [map_add, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
  linear_combination -(aeval (s + t) (normC ℓ P)) ^ 2 * hst

theorem eval₂_normPoly {S : Type*} [CommRing S] (ℓ : ℤ) (P : ℤ[X]) (s t : S) (hst : s * t = ℓ) :
    (normPoly ℓ P).eval₂ (Int.castRingHom S) (s + t) =
      P.eval₂ (Int.castRingHom S) s * P.eval₂ (Int.castRingHom S) t := by
  have h := aeval_normPoly ℓ P s t hst
  simpa only [aeval_def, algebraMap_int_eq] using h

open scoped IsMulCommutative in
/-- In any ring, commuting `s, t` with `s t = ℓ` give `R(s + t) = P(s) P(t)`. On the proof path: with `s = σ` and
`t = ℓσ⁻¹` in the endomorphisms of the torsion of a Jacobian, `R(T_ℓ) = P(σ) P(ℓσ⁻¹)`. -/
theorem aeval_normPoly_of_commute {E : Type*} [Ring E] (ℓ : ℤ) (P : ℤ[X]) (s t : E)
    (hc : Commute s t) (hst : s * t = ℓ) :
    aeval (s + t) (normPoly ℓ P) = aeval s P * aeval t P := by
  let A := Algebra.adjoin ℤ ({s, t} : Set E)
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℤ (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact hc
    · exact hc.symm
    · rfl)
  let s' : A := ⟨s, Algebra.subset_adjoin (by simp)⟩
  let t' : A := ⟨t, Algebra.subset_adjoin (by simp)⟩
  have h := eval₂_normPoly ℓ P s' t' (Subtype.ext (by simpa using hst))
  have h2 := congrArg (A.val : A →+* E) h
  rw [map_mul, Polynomial.hom_eval₂, Polynomial.hom_eval₂, Polynomial.hom_eval₂] at h2
  have hc' : (A.val : A →+* E).comp (Int.castRingHom A) = Int.castRingHom E := RingHom.ext_int _ _
  rw [hc', map_add] at h2
  simp only [aeval_def, algebraMap_int_eq]
  exact h2

/-! ### The complex bound -/

theorem norm_eq_sqrt_of_mul {α β : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hαβ : α * β = ℓ) (hα : ‖α‖ = Real.sqrt ℓ) :
    ‖β‖ = Real.sqrt ℓ := by
  have h := congrArg norm hαβ
  rw [norm_mul, hα, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ] at h
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  exact mul_left_cancel₀ hs.ne' (h.trans (Real.mul_self_sqrt hℓ.le).symm)

/-- If every complex root of `P` has absolute value `√ℓ` and `R(μ) = 0`, then `|μ| ≤ 2√ℓ`. On the proof path: the last
step from the Weil polynomial of `X₀(q)` mod `ℓ` to the Ramanujan bound for `B(ℓ)`. -/
theorem norm_le_of_aeval_normPoly_eq_zero (ℓ : ℕ) (hℓ : 0 < ℓ) (P : ℤ[X])
    (hP : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (μ : ℂ) (h : aeval μ (normPoly ℓ P) = 0) :
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (μ ^ 2 - 4 * (ℓ : ℂ))
  set α := (μ + s) / 2
  set β := (μ - s) / 2
  have hsum : α + β = μ := by simp only [α, β]; ring
  have hprod : α * β = ((ℓ : ℤ) : ℂ) := by
    simp only [α, β, Int.cast_natCast]; linear_combination (1/4 : ℂ) * hs
  rw [← hsum, aeval_normPoly (ℓ : ℤ) P α β hprod] at h
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hroot : ∀ z : ℂ, aeval z P = 0 → ‖z‖ = Real.sqrt ℓ := fun z hz => hP z (by
    rw [IsRoot, ← hz, aeval_def, eval₂_eq_eval_map]; rfl)
  have hprod' : α * β = ((ℓ : ℝ) : ℂ) := by rw [hprod]; norm_cast
  rw [← hsum]
  rcases mul_eq_zero.mp h with h | h
  · have ha := hroot α h
    have hb := norm_eq_sqrt_of_mul hℓ' hprod' ha
    exact (norm_add_le _ _).trans (by rw [ha, hb]; ring_nf; rfl)
  · have hb := hroot β h
    have ha := norm_eq_sqrt_of_mul hℓ' (by rw [mul_comm]; exact hprod') hb
    exact (norm_add_le _ _).trans (by rw [ha, hb]; ring_nf; rfl)

/-! ### Polynomials in an endomorphism, as sums of iterates -/

theorem aeval_apply_eq_sum {A : Type*} [AddCommGroup A] (f : Module.End ℤ A) (p : ℤ[X]) (a : A) :
    aeval f p a = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • f^[i] a := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Module.End.pow_apply]

/-- An additive map that intertwines `f` and `g` intertwines every polynomial in them. -/
theorem aeval_intertwine {A B : Type*} [AddCommGroup A] [AddCommGroup B] (i : A →+ B)
    (f : Module.End ℤ A) (g : Module.End ℤ B) (h : ∀ a, i (f a) = g (i a)) (p : ℤ[X]) (a : A) :
    i (aeval f p a) = aeval g p (i a) := by
  have hit : ∀ k : ℕ, i (f^[k] a) = g^[k] (i a) := fun k =>
    (Function.Semiconj.iterate_right (f := i) (ga := f) (gb := g) (fun a => h a) k) a
  rw [aeval_apply_eq_sum, aeval_apply_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, hit]

/-- Two endomorphisms that agree on the `N`-torsion agree there with every polynomial. -/
theorem aeval_eq_of_eqOn_torsion {A : Type*} [AddCommGroup A] (N : ℕ) (f g : Module.End ℤ A)
    (h : ∀ a, N • a = 0 → f a = g a) (p : ℤ[X]) (a : A) (ha : N • a = 0) :
    aeval f p a = aeval g p a := by
  have hit : ∀ k : ℕ, f^[k] a = g^[k] a ∧ N • g^[k] a = 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, ha⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨h _ ih.2, by rw [← map_nsmul, ih.2, map_zero]⟩
  rw [aeval_apply_eq_sum, aeval_apply_eq_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [(hit k).1]

/-! ### Eichler–Shimura and Weil on torsion give `R(T) = 0` -/

/-- On an abelian group `J` with an automorphism `σ` and an endomorphism `T`: if `σ² − Tσ + ℓ = 0` and `P(σ) = 0` on the
`N`-torsion, then `R(T) = 0` on the `N`-torsion. On the proof path: `J = J₀(q)(ℚ̄)`, `σ` a Frobenius at `ℓ`, `T = T_ℓ`,
`N = r^n`; Eichler–Shimura gives the first hypothesis and the Weil polynomial of `X₀(q)` mod `ℓ` the second. -/
theorem aeval_normPoly_eq_zero_of_torsion {J : Type*} [AddCommGroup J] (ℓ : ℕ) (P : ℤ[X]) (N : ℕ)
    (σ : J ≃+ J) (T : J →+ J)
    (hES : ∀ z : J, N • z = 0 → σ (σ z) - T (σ z) + ℓ • z = 0)
    (hW : ∀ z : J, N • z = 0 → aeval (σ : J →+ J).toIntLinearMap P z = 0)
    (z : J) (hz : N • z = 0) :
    aeval T.toIntLinearMap (normPoly ℓ P) z = 0 := by
  set s : Module.End ℤ J := (σ : J →+ J).toIntLinearMap
  set si : Module.End ℤ J := (σ.symm : J →+ J).toIntLinearMap
  set t : Module.End ℤ J := (ℓ : Module.End ℤ J) * si
  have hssi : s * si = 1 := LinearMap.ext fun w => by simp [s, si]
  have hsis : si * s = 1 := LinearMap.ext fun w => by simp [s, si]
  have hc : Commute s t := by
    show s * ((ℓ : Module.End ℤ J) * si) = (ℓ : Module.End ℤ J) * si * s
    rw [← mul_assoc, (Nat.cast_commute ℓ s).symm.eq, mul_assoc, mul_assoc, hssi, hsis]
  have hst : s * t = ((ℓ : ℤ) : Module.End ℤ J) := by
    show s * ((ℓ : Module.End ℤ J) * si) = _
    rw [← mul_assoc, (Nat.cast_commute ℓ s).symm.eq, mul_assoc, hssi, mul_one, Int.cast_natCast]
  have hT : ∀ w : J, N • w = 0 → T.toIntLinearMap w = (s + t) w := by
    intro w hw
    have hw' : N • σ.symm w = 0 := by rw [← map_nsmul, hw, map_zero]
    have h := hES _ hw'
    simp only [AddEquiv.apply_symm_apply] at h
    simp only [AddMonoidHom.coe_toIntLinearMap, LinearMap.add_apply, s, t, si, Module.End.mul_apply,
      Module.End.natCast_apply, AddMonoidHom.coe_coe]
    rw [sub_add_eq_add_sub, sub_eq_zero] at h
    exact h.symm
  rw [aeval_eq_of_eqOn_torsion N _ (s + t) hT _ z hz, aeval_normPoly_of_commute ℓ P s t hc hst,
    Module.End.mul_apply]
  exact hW _ (by rw [← map_nsmul, hz, map_zero])

/-! ### The character lattice detects divisibility -/

open ModularCurve in
/-- A degree-zero vector on which every homomorphism to `G` killed by `N` vanishes has every coordinate divisible by
`N`, when `G` has an element of exact order `N`. On the proof path: the toric part of `J₀(q)` is `Hom(X, k̄ˣ)`, and
`k̄ˣ` has elements of every order `r^n`, `r ≠ q`. -/
theorem dvd_of_forall_hom {S : Type*} [Fintype S] {G : Type*} [CommGroup G] {N : ℕ} {ζ : G}
    (hζ : IsPrimitiveRoot ζ N) (v : characterLattice S)
    (hv : ∀ φ : characterLattice S →+ Additive G, N • φ = 0 → φ v = 0) (s : S) :
    (N : ℤ) ∣ (v : S → ℤ) s := by
  let φ : characterLattice S →+ Additive G :=
    { toFun := fun x => ((x : S → ℤ) s) • Additive.ofMul ζ
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul] }
  have hφ : N • φ = 0 := by
    ext x
    show N • (((x : S → ℤ) s) • Additive.ofMul ζ) = 0
    rw [smul_comm, ← ofMul_pow, hζ.pow_eq_one, ofMul_one, smul_zero]
  have h := hv φ hφ
  change ((v : S → ℤ) s) • Additive.ofMul ζ = 0 at h
  rw [← ofMul_zpow, ← ofMul_one] at h
  exact (hζ.zpow_eq_one_iff_dvd _).mp (Additive.ofMul.injective h)

/-- An integer divisible by `r^n` for every `n`, `r ≥ 2`, is `0`. -/
theorem eq_zero_of_forall_pow_dvd {r : ℕ} (hr : 2 ≤ r) {c : ℤ} (h : ∀ n : ℕ, ((r ^ n : ℕ) : ℤ) ∣ c) :
    c = 0 := by
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h c.natAbs) ?_
  rw [Int.natAbs_natCast]
  exact Nat.lt_pow_self (by omega)

/-! ### From the toric part to the lattice -/

open ModularCurve in
/-- If `R(T) = 0` on the `r^n`-torsion of `J` for every `n`, and `J` contains `Hom(X, G)` (as `Tor`, through an injective
`ι`) with `T` acting there by precomposition with `Bx`, and `G` has elements of every order `r^n`, then `R(Bx) = 0` on the
degree-zero lattice `X`. On the proof path: `Tor` is the toric part of `J₀(q)` at `q`, `Bx` the Brandt matrix on
degree-zero divisors of supersingular points. -/
theorem aeval_eq_zero_on_lattice {S : Type*} [Fintype S] (R : ℤ[X]) (r : ℕ) (hr : 2 ≤ r)
    {J : Type*} [AddCommGroup J] (T : J →+ J)
    (hR : ∀ (n : ℕ) (z : J), (r ^ n) • z = 0 → aeval T.toIntLinearMap R z = 0)
    {Tor : Type*} [AddCommGroup Tor] (ι : Tor →+ J) (hι : Function.Injective ι)
    (Tℓ : Tor →+ Tor) (hTℓ : ∀ y, ι (Tℓ y) = T (ι y))
    {G : Type*} [CommGroup G] (hG : ∀ n : ℕ, ∃ ζ : G, IsPrimitiveRoot ζ (r ^ n))
    (ε : Tor ≃+ (characterLattice S →+ Additive G))
    (Bx : Module.End ℤ (characterLattice S))
    (hε : ∀ y x, ε (Tℓ y) x = ε y (Bx x)) (x : characterLattice S) :
    aeval Bx R x = 0 := by
  let pre : Module.End ℤ (characterLattice S →+ Additive G) :=
    { toFun := fun φ => φ.comp Bx.toAddMonoidHom
      map_add' := fun φ ψ => AddMonoidHom.add_comp φ ψ _
      map_smul' := fun c φ => by ext; simp }
  have hpre : ∀ (k : ℕ) (φ : characterLattice S →+ Additive G) (x : characterLattice S),
      (pre^[k] φ) x = φ (Bx^[k] x) := by
    intro k
    induction k with
    | zero => intro φ x; rfl
    | succ k ih =>
      intro φ x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      exact ih φ (Bx x)
  have hpre_aeval : ∀ (φ : characterLattice S →+ Additive G) (x : characterLattice S),
      (aeval pre R φ) x = φ (aeval Bx R x) := by
    intro φ x
    rw [aeval_apply_eq_sum, aeval_apply_eq_sum, map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [AddMonoidHom.coe_smul, Pi.smul_apply, hpre, map_zsmul]
  have hcoord : ∀ (n : ℕ) (φ : characterLattice S →+ Additive G), (r ^ n) • φ = 0 →
      φ (aeval Bx R x) = 0 := by
    intro n φ hφ
    set y := ε.symm φ
    have hy : (r ^ n) • y = 0 := by rw [← map_nsmul, hφ, map_zero]
    have h1 := aeval_intertwine ι Tℓ.toIntLinearMap T.toIntLinearMap hTℓ R y
    rw [hR n (ι y) (by rw [← map_nsmul, hy, map_zero])] at h1
    have h0 : aeval Tℓ.toIntLinearMap R y = 0 := hι (h1.trans (map_zero ι).symm)
    have h2 := aeval_intertwine (ε : Tor →+ (characterLattice S →+ Additive G)) Tℓ.toIntLinearMap pre
      (fun y => AddMonoidHom.ext fun x => hε y x) R y
    rw [h0, map_zero] at h2
    have h3 := congrArg (fun ψ : characterLattice S →+ Additive G => ψ x) h2
    simp only [AddMonoidHom.zero_apply] at h3
    rw [h3.trans (hpre_aeval _ x)]
    simp [y]
  apply Subtype.ext
  funext s
  refine eq_zero_of_forall_pow_dvd hr fun n => ?_
  obtain ⟨ζ, hζ⟩ := hG n
  exact dvd_of_forall_hom hζ (aeval Bx R x) (fun φ hφ => hcoord n φ hφ) s

/-! ### From the lattice to the matrix, and to its complex eigenvalues -/

open ModularCurve in
/-- If `R(Bx) = 0` on the degree-zero lattice, where `Bx` is `B` acting by `D ↦ B D`, and every column of `B` sums to `c`,
then `R(B)(B − c) = 0` as an integer matrix. On the proof path: `c = ℓ + 1`, the photon eigenvalue; the factor `B − c`
carries every vector into the degree-zero lattice. -/
theorem aeval_mul_sub_eq_zero {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ) (c : ℤ)
    (hcol : ∀ i, ∑ j, B j i = c) (R : ℤ[X])
    (Bx : Module.End ℤ (characterLattice S)) (hBx : ∀ x, (Bx x : S → ℤ) = B *ᵥ (x : S → ℤ))
    (hR : ∀ x, aeval Bx R x = 0) :
    aeval B (R * (X - C c)) = 0 := by
  have hmem : ∀ D : S → ℤ, (B - c • 1) *ᵥ D ∈ characterLattice S := by
    intro D
    rw [mem_characterLattice, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Matrix.mulVec,
      dotProduct, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, ← Finset.mul_sum, sub_self]
  have hmv : aeval (Matrix.mulVecLin B) R = Matrix.mulVecLin (aeval B R) :=
    Polynomial.aeval_algHom_apply
      ((Matrix.toLinAlgEquiv' : Matrix S S ℤ ≃ₐ[ℤ] Module.End ℤ (S → ℤ)).toAlgHom) B R
  have hlin : ∀ D : S → ℤ, (aeval B R) *ᵥ ((B - c • 1) *ᵥ D) = 0 := by
    intro D
    have h1 := aeval_intertwine (characterLattice S).subtype.toAddMonoidHom Bx (Matrix.mulVecLin B)
      (fun x => hBx x) R ⟨_, hmem D⟩
    rw [hR, map_zero, hmv] at h1
    exact h1.symm
  have hQ : aeval B (R * (X - C c)) = aeval B R * (B - c • 1) := by
    simp
  rw [hQ]
  ext i j
  have h := congrFun (hlin (Pi.single j 1)) i
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h

/-- If `Q(B) = 0` for an integer matrix `B`, every complex eigenvalue `μ` of `B` is a root of `Q`. -/
theorem aeval_eq_zero_of_eigen {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ) (Q : ℤ[X])
    (hQ : aeval B Q = 0) (v : S → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (hev : (B.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    aeval μ Q = 0 := by
  set Bc := B.map (Int.cast : ℤ → ℂ)
  have hQc : aeval Bc Q = 0 := by
    have := Polynomial.aeval_algHom_apply ((Algebra.ofId ℤ ℂ).mapMatrix (m := S)) B Q
    have h : ⇑(Algebra.ofId ℤ ℂ) = (Int.cast : ℤ → ℂ) := funext fun a => by simp
    simp only [AlgHom.mapMatrix_apply, h, hQ] at this
    rw [this]; ext; simp
  set f : Module.End ℂ (S → ℂ) := Matrix.toLin' Bc
  have hf0 : aeval f Q = 0 := by
    have h0 := Polynomial.aeval_algHom_apply
      ((Matrix.toLinAlgEquiv' : Matrix S S ℂ ≃ₐ[ℂ] Module.End ℂ (S → ℂ)).toAlgHom.restrictScalars ℤ) Bc Q
    rw [hQc, map_zero] at h0
    exact h0
  have hpow : ∀ k : ℕ, (f ^ k) v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, Matrix.toLin'_apply, hev, smul_smul, pow_succ]
  have h : aeval f Q v = aeval μ Q • v := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, hpow, smul_assoc]
  rw [hf0, LinearMap.zero_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hv

/-! ### The assembled bound -/

open ModularCurve in
/-- **Ramanujan from the toric part.** Let `B` be an integer matrix on a finite set `S` whose columns sum to `ℓ + 1`.
Suppose an abelian group `J` carries an automorphism `σ` and an endomorphism `T` with `σ² − Tσ + ℓ = 0` and `P(σ) = 0`
on its `r^n`-torsion for every `n` (`r ≥ 2`), where every complex root of `P` has absolute value `√ℓ`; and `J` contains,
through an injective `ι` compatible with `T`, a group `Tor ≃ Hom(X, G)` (`X` the degree-zero lattice of `S`, `G` with
elements of every order `r^n`) on which `T` acts by precomposition with `D ↦ B D`. Then every complex eigenvalue
`μ ≠ ℓ + 1` of `B` has `|μ| ≤ 2√ℓ`. On the proof path: with `J = J₀(q)(ℚ̄)`, `σ` a Frobenius at `ℓ`, `T = T_ℓ`, `Tor`
the toric part at `q`, `S` the supersingular points mod `q` and `B` the Brandt matrix `B(ℓ)`, this is
`brandt_ramanujan`, the input to the `ramanujan` field of `RH.BrandtTower`. -/
theorem ramanujan_of_toric {S : Type*} [Fintype S] [DecidableEq S]
    (B : Matrix S S ℤ) (ℓ : ℕ) (hℓ : 0 < ℓ) (hcol : ∀ i, ∑ j, B j i = (ℓ : ℤ) + 1)
    (P : ℤ[X]) (hP : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (r : ℕ) (hr : 2 ≤ r)
    {J : Type*} [AddCommGroup J] (σ : J ≃+ J) (T : J →+ J)
    (hES : ∀ (n : ℕ) (z : J), (r ^ n) • z = 0 → σ (σ z) - T (σ z) + ℓ • z = 0)
    (hW : ∀ (n : ℕ) (z : J), (r ^ n) • z = 0 → aeval (σ : J →+ J).toIntLinearMap P z = 0)
    {Tor : Type*} [AddCommGroup Tor] (ι : Tor →+ J) (hι : Function.Injective ι)
    (Tℓ : Tor →+ Tor) (hTℓ : ∀ y, ι (Tℓ y) = T (ι y))
    {G : Type*} [CommGroup G] (hG : ∀ n : ℕ, ∃ ζ : G, IsPrimitiveRoot ζ (r ^ n))
    (ε : Tor ≃+ (characterLattice S →+ Additive G))
    (Bx : Module.End ℤ (characterLattice S)) (hBx : ∀ x, (Bx x : S → ℤ) = B *ᵥ (x : S → ℤ))
    (hε : ∀ y x, ε (Tℓ y) x = ε y (Bx x))
    (v : S → ℂ) (hv : v ≠ 0) (μ : ℂ) (hev : (B.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v)
    (hne : μ ≠ (ℓ : ℂ) + 1) :
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by
  have hR : ∀ (n : ℕ) (z : J), (r ^ n) • z = 0 → aeval T.toIntLinearMap (normPoly ℓ P) z = 0 :=
    fun n z hz => aeval_normPoly_eq_zero_of_torsion ℓ P (r ^ n) σ T (hES n) (hW n) z hz
  have hX := aeval_eq_zero_on_lattice (normPoly ℓ P) r hr T hR ι hι Tℓ hTℓ hG ε Bx hε
  have hB := aeval_mul_sub_eq_zero B ((ℓ : ℤ) + 1) hcol (normPoly ℓ P) Bx hBx hX
  have hμ := aeval_eq_zero_of_eigen B _ hB v hv μ hev
  rw [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero] at hμ
  refine norm_le_of_aeval_normPoly_eq_zero ℓ hℓ P hP μ (hμ.resolve_right fun h => hne ?_)
  rw [sub_eq_zero] at h
  rw [h]; simp

/-! ### The twist `t ↦ 1/t` on the Frobenius pair -/

/-- For `t ≠ 0`: `t⁻¹ = t̄` exactly when `|t| = 1`. On the proof path: with `t = α/√ℓ` the normalised Frobenius root, the
twist `t ↦ 1/t` (Frobenius ↔ Verschiebung, `α ↦ ℓ/α`) is complex conjugation exactly when Ramanujan holds at `ℓ`. -/
theorem inv_eq_conj_iff_norm_eq_one {t : ℂ} (ht : t ≠ 0) : t⁻¹ = (starRingEnd ℂ) t ↔ ‖t‖ = 1 := by
  have hn : Complex.normSq t ≠ 0 := Complex.normSq_eq_zero.not.mpr ht
  have hc : (starRingEnd ℂ) t ≠ 0 := (_root_.map_ne_zero _).mpr ht
  rw [Complex.inv_def]
  constructor
  · intro h
    have h1 : (((Complex.normSq t)⁻¹ : ℝ) : ℂ) = 1 := mul_left_cancel₀ hc (by rw [mul_one]; exact h)
    have h2 : Complex.normSq t = 1 := inv_eq_one.mp (by exact_mod_cast h1)
    rw [← Complex.sq_norm] at h2
    nlinarith [norm_nonneg t]
  · intro h
    rw [← Complex.sq_norm, h]; simp

/-- For `α β : ℂ` with `α β = ℓ > 0`: `β = ᾱ` exactly when `|α| = √ℓ`. On the proof path: the two roots `α, ℓ/α` of
`x² − T_ℓ x + ℓ` are exchanged by the twist; under the Weil bound the twist is complex conjugation, and then
`T_ℓ = α + ᾱ` is real with `|T_ℓ| ≤ 2√ℓ`. -/
theorem eq_conj_iff_norm_eq_sqrt {α β : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hαβ : α * β = ℓ) :
    β = (starRingEnd ℂ) α ↔ ‖α‖ = Real.sqrt ℓ := by
  have hα : α ≠ 0 := by rintro rfl; simp at hαβ; exact hℓ.ne' (by exact_mod_cast hαβ.symm)
  have hβ : β = (ℓ : ℂ) / α := by field_simp; rw [mul_comm]; exact hαβ
  have hs : (0 : ℝ) < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  set t : ℂ := α / (Real.sqrt ℓ : ℂ)
  have hsC : (Real.sqrt ℓ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht : t ≠ 0 := div_ne_zero hα hsC
  have hsq : ((Real.sqrt ℓ : ℝ) : ℂ) * (Real.sqrt ℓ : ℂ) = (ℓ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hℓ.le]
  have hconj : (starRingEnd ℂ) t = (starRingEnd ℂ) α / (Real.sqrt ℓ : ℂ) := by
    simp [t, map_div₀, Complex.conj_ofReal]
  have key : β = (starRingEnd ℂ) α ↔ t⁻¹ = (starRingEnd ℂ) t := by
    rw [hconj, hβ]
    constructor
    · intro h; rw [← h]; simp only [t]; field_simp; rw [← hsq]; ring
    · intro h
      have h' : (Real.sqrt ℓ : ℂ) / α = (starRingEnd ℂ) α / (Real.sqrt ℓ : ℂ) := by rw [← h]; simp [t]
      rw [← hsq]; field_simp at h' ⊢; linear_combination h'
  rw [key, inv_eq_conj_iff_norm_eq_one ht, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    div_eq_one_iff_eq hs.ne']

end RHIntake.BrandtRamanujan
