import Mathlib
import Vendor.Nov01.Ramanujan167

/-!
# Feeding examples to the cohomology specification: the finite-dimensional (graph) analogue (2026-11-01)
Tom: "can we feed it some examples and see if it works".

`SpecGraph Q c` is the finite-dimensional analogue of `RH.Paths.SpecZ.SpecZCohomology`
(`paths/SpecZCohomology.lean`): a real inner product space `H` and a LINEAR map `U` from `n → ℝ` to `H`
such that the quadratic form `vᵀ Q v` is the squared norm `‖U v‖²` on every photon-free `v` (`c ⬝ᵥ v = 0`).

* **Example 1 (PASS).** The Ramanujan certificate at 167 (`N167 = L167 · diag D167 · L167ᵀ`, `D167 ≥ 0`, vendored module
  `Vendor.Nov01.Ramanujan167`) is exactly such an object: `H = EuclideanSpace ℝ (Fin 15)`, `U v = (√D) · L167ᵀ v`,
  so `vᵀ N v = ‖U v‖²` for EVERY `v`, and `vᵀ (83 · M (8 − B²)) v = ‖U v‖²` on mass-orthogonal (photon-free) `v`.
  The positivity of the Ramanujan certificate is "explained" as a squared norm, and the same `U` gives the bound
  `λ² ≤ 8` back as a corollary of `SpecGraph.nonneg`.
* **Example 3 (FAIL).** Two broken matrices have a photon-free `v` with `vᵀ Q v < 0` (kernel `decide` on integers),
  so no `SpecGraph` object exists: a squared norm cannot be negative. (a) two disjoint copies of `K₄` with
  `Q = 8 − B²` (the nontrivial eigenvalue `3 = k` violates `λ² ≤ 8`); (b) the 167 Brandt matrix with the bound `8`
  replaced by `1` (the golden eigenvalue `φ² ≈ 2.618 > 1`).
* **Bonus (the spec is exactly photon-free positivity).** `specGraph_iff`: for finite `n`, a `SpecGraph` exists iff
  `Q` is nonnegative on `c^⊥` (Mathlib GNS-type quotient + a complement projection). A one-component `K₄` passes.

Nothing here is a proof about ζ; it is the specification run on finite models.
-/

namespace RH.Paths.SpecZ.Examples

open Matrix

/-! ## The finite-dimensional specification -/

/-- **The graph specification.** A real inner product space `H` and a linear `U : (n → ℝ) → H` with
`vᵀ Q v = ‖U v‖²` on every photon-free `v` (`c · v = 0`). Same shape as `SpecZCohomology`. -/
structure SpecGraph {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (c : n → ℝ) where
  H : Type
  [ng : NormedAddCommGroup H]
  [ips : InnerProductSpace ℝ H]
  U : (n → ℝ) →ₗ[ℝ] H
  form_eq_norm : ∀ v : n → ℝ, c ⬝ᵥ v = 0 → v ⬝ᵥ (Q *ᵥ v) = ‖U v‖ ^ 2

attribute [instance] SpecGraph.ng SpecGraph.ips

section Generic
variable {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} {c : n → ℝ}

/-- A `SpecGraph` object forces `Q ⪰ 0` on the photon-free vectors. -/
theorem SpecGraph.nonneg (S : SpecGraph Q c) (v : n → ℝ) (hv : c ⬝ᵥ v = 0) : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  rw [S.form_eq_norm v hv]; positivity

/-- **Detection of failure.** A photon-free `v` with `vᵀ Q v < 0` rules out every `SpecGraph` object. -/
theorem SpecGraph.isEmpty_of_neg (v : n → ℝ) (hv : c ⬝ᵥ v = 0) (hneg : v ⬝ᵥ (Q *ᵥ v) < 0) :
    IsEmpty (SpecGraph Q c) :=
  ⟨fun S => absurd (S.nonneg v hv) (not_le.mpr hneg)⟩

end Generic

/-! ## Example 1: the 167 graph (PASS) -/

section Ex1
open RH.Thesis.Ramanujan167

/-- The real Brandt matrix `B₂(167)`. -/
def B167 : Matrix (Fin 15) (Fin 15) ℝ := brandt167.map (Int.cast : ℤ → ℝ)

/-- The Eichler mass vector, the photon `c` (the form is mass-weighted). -/
def m167 : Fin 15 → ℝ := fun i => (mass167 i : ℝ)

/-- The Ramanujan form `Q = 83 · M (8 − B²)`, `M = diag(mass)`. -/
noncomputable def Q167 : Matrix (Fin 15) (Fin 15) ℝ :=
  (83 : ℝ) • (diagonal m167 * ((8 : ℝ) • 1 - B167 * B167))

/-- The completed form `N = Q + m mᵀ`, as a real matrix. -/
noncomputable def N167R : Matrix (Fin 15) (Fin 15) ℝ := Q167 + vecMulVec m167 m167

theorem N167R_eq : N167R = N167.map (Rat.cast : ℚ → ℝ) := by
  have h := map_qN (fun i => (mass167 i : ℚ)) brandt167
  unfold N167
  rw [h]
  simp only [N167R, Q167, B167, Rat.cast_intCast]
  rfl

/-- The square roots of the pivots (real). -/
noncomputable def sqrtD : Fin 15 → ℝ := fun i => Real.sqrt (D167 i : ℝ)

/-- The factor `S = diag(√D) · L167ᵀ`, so that `N = Sᵀ S`. -/
noncomputable def S167 : Matrix (Fin 15) (Fin 15) ℝ :=
  diagonal sqrtD * (L167.map (Rat.cast : ℚ → ℝ))ᵀ

/-- `U v = (√D) · L167ᵀ · v`, into `EuclideanSpace ℝ (Fin 15)`. -/
noncomputable def U167 : (Fin 15 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 15) :=
  (WithLp.linearEquiv 2 ℝ (Fin 15 → ℝ)).symm.toLinearMap ∘ₗ Matrix.mulVecLin S167

theorem norm_sq_U167 (v : Fin 15 → ℝ) : ‖U167 v‖ ^ 2 = ∑ i, (S167 *ᵥ v) i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [U167, sq_abs]

/-- `vᵀ N v = ‖U v‖²` for EVERY `v`: the sealed `L D Lᵀ` certificate, as a squared norm. -/
theorem N167R_form (v : Fin 15 → ℝ) : v ⬝ᵥ (N167R *ᵥ v) = ‖U167 v‖ ^ 2 := by
  rw [norm_sq_U167, N167R_eq, N167_ldl, map_ldl]
  set L : Matrix (Fin 15) (Fin 15) ℝ := L167.map (Rat.cast : ℚ → ℝ)
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal, S167, ← mulVec_mulVec, sqrtD]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hD : (0 : ℝ) ≤ (D167 i : ℝ) := by exact_mod_cast D167_nonneg i
  have := Real.sq_sqrt hD
  rw [mul_pow, this]
  ring

/-- On photon-free (mass-orthogonal) `v`, `vᵀ Q v = vᵀ N v`. -/
theorem Q167_form_eq (v : Fin 15 → ℝ) (hv : m167 ⬝ᵥ v = 0) : v ⬝ᵥ (Q167 *ᵥ v) = v ⬝ᵥ (N167R *ᵥ v) := by
  have : v ⬝ᵥ (vecMulVec m167 m167 *ᵥ v) = 0 := by
    rw [vecMulVec_mulVec, hv]
    simp
  rw [N167R, add_mulVec, dotProduct_add, this, add_zero]

/-- **Example 1: the 167 graph meets the graph specification.** `H = EuclideanSpace ℝ (Fin 15)`,
`U v = (√D) · L167ᵀ · v`, `vᵀ (83 · M(8 − B²)) v = ‖U v‖²` on every mass-orthogonal `v`. -/
noncomputable def specGraph167 : SpecGraph Q167 m167 where
  H := EuclideanSpace ℝ (Fin 15)
  U := U167
  form_eq_norm v hv := by rw [Q167_form_eq v hv, N167R_form]

/-- Corollary through the spec: the quadratic form `vᵀ M (8 − B²) v` is nonnegative on photon-free `v`
(the Ramanujan positivity at `p = 2`, as a consequence of being a squared norm). -/
theorem ramanujan167_form_nonneg (v : Fin 15 → ℝ) (hv : m167 ⬝ᵥ v = 0) :
    0 ≤ v ⬝ᵥ (Q167 *ᵥ v) := specGraph167.nonneg v hv

/-- The sealed Ramanujan bound `λ² ≤ 8` for a photon-free eigenvector, recovered from the squared-norm form
(`Q167` on an eigenvector is `83 (8 − λ²) Σ mᵢ vᵢ²`, `qform_N`). -/
theorem ramanujan167_via_spec (v : Fin 15 → ℝ) (lam : ℝ) (hv : B167 *ᵥ v = lam • v)
    (hperp : m167 ⬝ᵥ v = 0) (hne : v ≠ 0) : lam ^ 2 ≤ 8 := by
  have h1 := ramanujan167_form_nonneg v hperp
  have h2 : v ⬝ᵥ (Q167 *ᵥ v) = 83 * (8 - lam ^ 2) * ∑ i, m167 i * v i ^ 2 := by
    rw [Q167_form_eq v hperp]
    exact qform_N m167 B167 lam v hv hperp
  have hpos : 0 < ∑ i, m167 i * v i ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
    have hm : ∀ i, (2 : ℝ) ≤ m167 i := by
      intro i
      have : (2 : ℤ) ≤ mass167 i := by revert i; decide
      simpa [m167] using (show (2 : ℝ) ≤ (mass167 i : ℝ) by exact_mod_cast this)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => m167 i * v i ^ 2)
      (fun i _ => mul_nonneg (by linarith [hm i]) (sq_nonneg _)) (Finset.mem_univ j))
    exact mul_pos (by linarith [hm j]) (by positivity)
  rw [h2] at h1
  nlinarith

end Ex1


/-! ## Example 3: failure models (FAIL) -/

section Ex3

/-- Integer certificates push to the real statement. -/
theorem SpecGraph.isEmpty_of_int_neg {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (cz v : n → ℤ) (hc : cz ⬝ᵥ v = 0) (hneg : v ⬝ᵥ (A *ᵥ v) < 0) :
    IsEmpty (SpecGraph (A.map (Int.cast : ℤ → ℝ)) (fun i => (cz i : ℝ))) := by
  refine SpecGraph.isEmpty_of_neg (fun i => (v i : ℝ)) ?_ ?_
  · have : ((cz ⬝ᵥ v : ℤ) : ℝ) = 0 := by rw [hc]; simp
    simpa [dotProduct] using this
  · have : ((v ⬝ᵥ (A *ᵥ v) : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
    simpa [dotProduct, mulVec, Matrix.map_apply] using this

/-- (a) Two disjoint copies of `K₄` (3-regular on 8 vertices): adjacency within a block of four. -/
def twoK4 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i ≠ j ∧ i.val / 4 = j.val / 4 then 1 else 0

/-- `Q = 8 − B²`, the Ramanujan form for `k = 3` (`λ² ≤ 4(k − 1) = 8`). -/
def Q_twoK4 : Matrix (Fin 8) (Fin 8) ℤ := (8 : ℤ) • 1 - twoK4 * twoK4

/-- The photon is the all-ones vector; the photon-free `v = (1,1,1,1,−1,−1,−1,−1)` is an eigenvector of eigenvalue `3`. -/
def v_twoK4 : Fin 8 → ℤ := ![1, 1, 1, 1, -1, -1, -1, -1]

theorem twoK4_photonFree : (fun _ : Fin 8 => (1 : ℤ)) ⬝ᵥ v_twoK4 = 0 := by decide +kernel

theorem twoK4_eigen : twoK4 *ᵥ v_twoK4 = (3 : ℤ) • v_twoK4 := by decide +kernel

/-- `vᵀ (8 − B²) v = 64 − 9 · 8 = −8 < 0`. -/
theorem twoK4_neg : v_twoK4 ⬝ᵥ (Q_twoK4 *ᵥ v_twoK4) = -8 := by decide +kernel

/-- **Example 3a (FAIL).** No graph-cohomology object exists for two copies of `K₄`: the form is negative on a
photon-free vector. -/
theorem no_specGraph_twoK4 :
    IsEmpty (SpecGraph (Q_twoK4.map (Int.cast : ℤ → ℝ)) (fun _ => ((1 : ℤ) : ℝ))) :=
  SpecGraph.isEmpty_of_int_neg Q_twoK4 (fun _ => 1) v_twoK4 twoK4_photonFree
    (by rw [twoK4_neg]; norm_num)

open RH.Thesis.Ramanujan167 in
/-- (b) The 167 Brandt form with the Ramanujan bound `8` replaced by `1`: `M (1 − B²)`. -/
def Q_167_bad : Matrix (Fin 15) (Fin 15) ℤ :=
  diagonal mass167 * ((1 : ℤ) • 1 - brandt167 * brandt167)

/-- The golden vector `e₇ − e₈` (mass-orthogonal: both masses are `6`). -/
def gold2 : Fin 15 → ℤ := Pi.single 7 1 - Pi.single 8 1

open RH.Thesis.Ramanujan167 in
theorem gold2_photonFree : mass167 ⬝ᵥ gold2 = 0 := by decide +kernel

open RH.Thesis.Ramanujan167 in
/-- `vᵀ M (1 − B²) v = 12 − 24 = −12`. -/
theorem gold2_neg : gold2 ⬝ᵥ (Q_167_bad *ᵥ gold2) = -12 := by decide +kernel

open RH.Thesis.Ramanujan167 in
/-- **Example 3b (FAIL).** With the bound `8` replaced by `1`, no object exists at 167 either: the golden eigenvalue
(`λ² = φ² ≈ 2.618 > 1`) violates it. The same graph PASSES with `8` (`specGraph167`). -/
theorem no_specGraph_167_bound1 :
    IsEmpty (SpecGraph (Q_167_bad.map (Int.cast : ℤ → ℝ)) (fun i => ((mass167 i : ℤ) : ℝ))) :=
  SpecGraph.isEmpty_of_int_neg Q_167_bad mass167 gold2 gold2_photonFree (by rw [gold2_neg]; norm_num)

end Ex3

/-! ## Bonus: the specification is exactly photon-free positivity -/

section Bonus


section
variable {W : Type} [AddCommGroup W] [Module ℝ W]

/-- type synonym carrying the semi-inner product `B` -/
def Pre (_B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Type := W

instance (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : AddCommGroup (Pre B) := inferInstanceAs (AddCommGroup W)
instance (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Module ℝ (Pre B) := inferInstanceAs (Module ℝ W)

def mkPre (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : W ≃ₗ[ℝ] Pre B := LinearEquiv.refl ℝ W

variable (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hs : ∀ u v, B u v = B v u) (hp : ∀ v, 0 ≤ B v v)

@[instance_reducible] def preCore : PreInnerProductSpace.Core ℝ (Pre B) where
  inner u v := B ((mkPre B).symm u) ((mkPre B).symm v)
  conj_inner_symm u v := by simpa using (hs ((mkPre B).symm v) ((mkPre B).symm u))
  re_inner_nonneg v := by simpa using hp ((mkPre B).symm v)
  add_left u v w := by simp
  smul_left u v r := by simp

end

theorem gns_basic {W : Type} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v, 0 ≤ B v v) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (U : W →ₗ[ℝ] H),
      ∀ w, ‖U w‖ ^ 2 = B w w := by
  let _ : SeminormedAddCommGroup (Pre B) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := preCore B hs hp)
  let _ : InnerProductSpace ℝ (Pre B) := InnerProductSpace.ofCore (preCore B hs hp)
  refine ⟨SeparationQuotient (Pre B), inferInstance, inferInstance,
    (SeparationQuotient.mkCLM ℝ (Pre B)).toLinearMap ∘ₗ (mkPre B).toLinearMap, fun w => ?_⟩
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SeparationQuotient.mkCLM_apply]
  rw [SeparationQuotient.norm_mk, ← real_inner_self_eq_norm_sq]
  rfl

theorem gns_extend {V : Type} [AddCommGroup V] [Module ℝ V] (P : Submodule ℝ V)
    (B : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (hs : ∀ u v, B u v = B v u) (hp : ∀ v, 0 ≤ B v v) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (U : V →ₗ[ℝ] H),
      ∀ v : P, ‖U (v : V)‖ ^ 2 = B v v := by
  obtain ⟨H, _, _, U0, hU⟩ := gns_basic B hs hp
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  refine ⟨H, inferInstance, inferInstance, U0 ∘ₗ Submodule.projectionOnto P Q hQ, fun v => ?_⟩
  simp [Submodule.projectionOnto_apply_left, hU]


/-- The photon-free subspace `c^⊥`. -/
def photonFreeSub {n : Type} [Fintype n] (c : n → ℝ) : Submodule ℝ (n → ℝ) where
  carrier := {v | c ⬝ᵥ v = 0}
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by intro r a ha; simp only [Set.mem_ofPred_eq] at *; rw [dotProduct_smul, ha, smul_zero]

/-- The symmetrised form `½ (uᵀ Q v + vᵀ Q u)` on `c^⊥`. -/
noncomputable def formBilin {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (c : n → ℝ) :
    photonFreeSub c →ₗ[ℝ] photonFreeSub c →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (1 / 2 : ℝ) * ((u : n → ℝ) ⬝ᵥ (Q *ᵥ (v : n → ℝ)) + (v : n → ℝ) ⬝ᵥ (Q *ᵥ (u : n → ℝ))))
    (by intro a b c'; simp only [AddMemClass.coe_add, mulVec_add, add_dotProduct, dotProduct_add]; ring)
    (by intro r a b; simp only [SetLike.val_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)
    (by intro a b c'; simp only [AddMemClass.coe_add, mulVec_add, add_dotProduct, dotProduct_add]; ring)
    (by intro r a b; simp only [SetLike.val_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)

/-- **The graph specification is exactly photon-free positivity.** (GNS-type quotient + complement projection.) -/
theorem specGraph_iff {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (c : n → ℝ) :
    Nonempty (SpecGraph Q c) ↔ ∀ v : n → ℝ, c ⬝ᵥ v = 0 → 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  constructor
  · rintro ⟨S⟩ v hv
    exact S.nonneg v hv
  · intro h
    have hd : ∀ v : photonFreeSub c, formBilin Q c v v = (v : n → ℝ) ⬝ᵥ (Q *ᵥ (v : n → ℝ)) := by
      intro v; simp [formBilin]; ring
    obtain ⟨H, _, _, U, hU⟩ := gns_extend (photonFreeSub c) (formBilin Q c)
      (by intro u v; simp only [formBilin, LinearMap.mk₂_apply]; ring)
      (fun v => by rw [hd]; exact h v v.2)
    refine ⟨⟨H, U, fun v hv => ?_⟩⟩
    have := hU ⟨v, hv⟩
    rw [hd] at this
    exact this.symm

/-- A single `K₄` (3-regular on 4 vertices; `B = J − I`). -/
def oneK4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i ≠ j then 1 else 0

/-- `Q = 8 − B²` for a single `K₄`. -/
def Q_oneK4 : Matrix (Fin 4) (Fin 4) ℤ := (8 : ℤ) • 1 - oneK4 * oneK4

theorem Q_oneK4_eq : Q_oneK4 = !![5, -2, -2, -2; -2, 5, -2, -2; -2, -2, 5, -2; -2, -2, -2, 5] := by
  decide +kernel

/-- **Example 3c (PASS, control).** One component of `K₄`: `Q = 8 − B²` is nonnegative on `c^⊥`
(`B v = −v` there, so `vᵀ Q v = 7 ‖v‖²`), so the object exists, in contrast to `two K₄`. -/
theorem specGraph_oneK4 :
    Nonempty (SpecGraph (Q_oneK4.map (Int.cast : ℤ → ℝ)) (fun _ => ((1 : ℤ) : ℝ))) := by
  rw [specGraph_iff]
  intro v hv
  simp only [dotProduct, Fin.sum_univ_four, Int.cast_one, one_mul] at hv
  have h3 : v 3 = -(v 0 + v 1 + v 2) := by linarith
  rw [Q_oneK4_eq]
  simp [dotProduct, mulVec, Fin.sum_univ_four, Matrix.map_apply, h3]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2),
    sq_nonneg (v 1 + v 2), sq_nonneg (v 0 + v 1 + v 2)]

end Bonus

end RH.Paths.SpecZ.Examples
