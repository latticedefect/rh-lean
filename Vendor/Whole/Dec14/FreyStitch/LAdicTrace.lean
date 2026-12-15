import Vendor.Whole.Nov07.WeilPositivity.HasseElliptic
import Vendor.Whole.Dec14.FreyStitch.FrobeniusTrace
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed

/-!
# The trace of Frobenius on `E[n]`

For an elliptic curve `W` over `𝔽_p` and an algebraically closed `k ⊇ 𝔽_p`, `WeilPos.frobenius_charPoly` (FLT's
characteristic-free `x`-degree) gives `π² − tπ + p = 0` for the `p`-power Frobenius `π` on `W(k)`, with
`t = d(1 + π) − 1 − p`. This file reads that relation on the `n`-torsion `E[n] ≅ (ℤ/n)²` (`(n : k) ≠ 0`), through the
FLT tree's Galois action:

* **Cayley–Hamilton in rank two** (`sq_sub_trace_add_det`, `trace_det_of_quadratic`): a linear map `f` with
  `f² − tf + q = 0` and a cyclic vector `v` (`v`, `f v` independent) has `tr f = t`, `det f = q`;
* **the Galois Frobenius is `π`** (`frobenius_smul_eq`): the FLT tree's action of `frobeniusAlgEquivOfAlgebraic` is
  `WeilPos.frobeniusPoint`;
* **trace and determinant on `E[n]`** (`trace_det_frobenius_torsion`): wherever Frobenius has a cyclic vector on `E[n]`,
  the FLT tree's `galoisTrace` is `t` and the determinant is `p`, in `ℤ/n`; at a prime `n = ℓ` a cyclic vector exists
  as soon as Frobenius is not a scalar on `E[ℓ]` (`exists_linearIndependent_pair`, `trace_det_frobenius_prime`);
* **`t = a_p` from one input** (`natCard_fixed_frobeniusPoint`, `frobeniusTrace_eq_traceOfFrobenius`): the fixed
  points of `π` are the `𝔽_p`-points, so `#Fix(π) = d(1 − π)` (the separable degree of `1 − π`, not proved here) gives
  `t = p + 1 − #E(𝔽_p)`, the FLT tree's `traceOfFrobenius`;
* **the Frey curve** (`freyAB_trace_det_torsion`, `freyAB_galoisTrace_eq_apOfModel`): the same for `E_{A,B}` mod `p`,
  and with the input, `tr(Frob_p | E_{A,B}[n]) = a_p(E_{A,B})` in `ℤ/n`.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.WeierstrassCurve.DualExist (d d_para d_one)

namespace RH.FreyStitch

section CayleyHamilton

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Cayley–Hamilton in rank two**: `f² − tr(f) f + det(f) = 0` for an endomorphism of a free module of rank `2`. -/
theorem sq_sub_trace_add_det (b : Module.Basis (Fin 2) R M) (f : M →ₗ[R] M) :
    f * f - LinearMap.trace R M f • f + LinearMap.det f • (1 : M →ₗ[R] M) = 0 := by
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [map_add, map_sub, map_mul, map_smul, map_smul, map_one, map_zero,
    LinearMap.trace_eq_matrix_trace R b f, ← LinearMap.det_toMatrix b f]
  change (LinearMap.toMatrix b b f) * (LinearMap.toMatrix b b f) - _ • (LinearMap.toMatrix b b f) + _ = 0
  set A := LinearMap.toMatrix b b f
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

/-- **A quadratic relation with a cyclic vector fixes trace and determinant.** In rank two, if `f² − tf + q = 0` and
`v`, `f v` are linearly independent, then `tr f = t` and `det f = q`: subtracting Cayley–Hamilton leaves
`(t − tr f) f = (q − det f)`, which vanishes on `v` only with both coefficients zero. -/
theorem trace_det_of_quadratic (b : Module.Basis (Fin 2) R M) (f : M →ₗ[R] M) (t q : R)
    (hf : f * f - t • f + q • (1 : M →ₗ[R] M) = 0) (v : M) (hv : LinearIndependent R ![v, f v]) :
    LinearMap.trace R M f = t ∧ LinearMap.det f = q := by
  have hc := sq_sub_trace_add_det b f
  have hff : f * f = t • f - q • (1 : M →ₗ[R] M) := by rw [← sub_eq_zero, ← hf]; abel
  rw [hff] at hc
  have hd : (q - LinearMap.det f) • (1 : M →ₗ[R] M) - (t - LinearMap.trace R M f) • f = 0 := by
    have e : (q - LinearMap.det f) • (1 : M →ₗ[R] M) - (t - LinearMap.trace R M f) • f =
        -(t • f - q • (1 : M →ₗ[R] M) - LinearMap.trace R M f • f + LinearMap.det f • (1 : M →ₗ[R] M)) := by
      rw [sub_smul, sub_smul]; abel
    rw [e, hc, neg_zero]
  have hv' := congrArg (fun g : M →ₗ[R] M => g v) hd
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply] at hv'
  rw [LinearIndependent.pair_iff] at hv
  have := hv (q - LinearMap.det f) (-(t - LinearMap.trace R M f))
    (by rw [neg_smul, ← sub_eq_add_neg]; exact hv')
  constructor
  · have h2 := this.2; rw [neg_eq_zero, sub_eq_zero] at h2; exact h2.symm
  · have h1 := this.1; rw [sub_eq_zero] at h1; exact h1.symm

end CayleyHamilton

section CyclicVector

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Over a field, a vector `v ≠ 0` whose image `f v` is not independent of it is an eigenvector. -/
theorem exists_eq_smul_of_not_linearIndependent (f : M →ₗ[K] M) {v : M} (hv : v ≠ 0)
    (h : ¬ LinearIndependent K ![v, f v]) : ∃ c : K, f v = c • v := by
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, hne⟩ := h
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    have hs : s ≠ 0 := fun hs => hne hs rfl
    exact absurd ((smul_eq_zero.mp hst).resolve_left hs) hv
  · refine ⟨-(s / t), ?_⟩
    have : t • f v = -(s • v) := eq_neg_of_add_eq_zero_right hst
    calc f v = t⁻¹ • (t • f v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = -(s / t) • v := by rw [this, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]

/-- **A non-scalar endomorphism in rank two has a cyclic vector**: if `f` is not `c • 1` for any `c`, some `v` has
`v`, `f v` linearly independent (one of `b₀`, `b₁`, `b₀ + b₁` for a basis `b`). -/
theorem exists_linearIndependent_pair (b : Module.Basis (Fin 2) K M) (f : M →ₗ[K] M)
    (hf : ∀ c : K, f ≠ c • (1 : M →ₗ[K] M)) : ∃ v : M, LinearIndependent K ![v, f v] := by
  by_contra hcon
  push Not at hcon
  have h0 : b 0 ≠ 0 := b.ne_zero 0
  have h1 : b 1 ≠ 0 := b.ne_zero 1
  have hli := b.linearIndependent
  have h01 : b 0 + b 1 ≠ 0 := by
    intro h
    have := (LinearIndependent.pair_iff.mp (by
      have e : ![b 0, b 1] = b := by ext i; fin_cases i <;> rfl
      rw [e]; exact hli)) (1 : K) (1 : K) (by rw [one_smul, one_smul]; exact h)
    exact one_ne_zero this.1
  obtain ⟨c0, hc0⟩ := exists_eq_smul_of_not_linearIndependent f h0 (hcon _)
  obtain ⟨c1, hc1⟩ := exists_eq_smul_of_not_linearIndependent f h1 (hcon _)
  obtain ⟨c, hc⟩ := exists_eq_smul_of_not_linearIndependent f h01 (hcon _)
  rw [map_add, hc0, hc1, smul_add] at hc
  have hpair := LinearIndependent.pair_iff.mp (by
    have e : ![b 0, b 1] = b := by ext i; fin_cases i <;> rfl
    rw [e]; exact hli) (c0 - c) (c1 - c) (by rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at hc; rw [← hc]; abel)
  have e0 : c0 = c := sub_eq_zero.mp hpair.1
  have e1 : c1 = c := sub_eq_zero.mp hpair.2
  apply hf c
  apply b.ext
  intro i
  fin_cases i
  · simp [hc0, e0]
  · simp [hc1, e1]

end CyclicVector

section Torsion

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  [Algebra.IsAlgebraic (ZMod p) k] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

omit [IsAlgClosed k] [W.IsElliptic] in
/-- **The Galois Frobenius is `π`.** The FLT tree's action of the `p`-power Frobenius `frobeniusAlgEquivOfAlgebraic` on
`W(k)` is `WeilPos.frobeniusPoint`, the map whose quadratic relation `WeilPos.frobenius_charPoly` proves. -/
theorem frobenius_smul_eq (P : (W⁄k).Point) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) • P = WeilPos.frobeniusPoint k W P := by
  rw [Point.algEquiv_smul_def]
  have : ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k : k ≃ₐ[ZMod p] k) : k →ₐ[ZMod p] k) =
      FiniteField.frobeniusAlgHom (ZMod p) k := by
    ext x
    simp
  rw [this]
  rfl

/-- The torsion `E[n]` is free of rank two over `ℤ/n` (the FLT tree's `E[n] ≅ (ℤ/n)²`, `(n : k) ≠ 0`). -/
def torsionBasis {n : ℕ} (hn : (n : k) ≠ 0) : Module.Basis (Fin 2) (ZMod n) (Submodule.torsionBy ℤ (W⁄k).Point n) :=
  let e := (WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed (K := k) W hn).some
  (Module.Basis.finTwoProd (ZMod n)).map (e.toLinearEquiv (fun c x => ZMod.map_smul e c x))

/-- **`π² − tπ + p = 0` on `E[n]`**, for the FLT tree's Galois Frobenius, with `t` the degree trace
`WeilPos.frobeniusTrace`. -/
theorem frobenius_quadratic_torsion (n : ℕ) :
    let F := Point.galoisRepModuleEnd (ZMod p) W n (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)
    F * F - ((WeilPos.frobeniusTrace k W : ℤ) : ZMod n) • F + ((p : ℤ) : ZMod n) • 1 = 0 := by
  intro F
  have hπ := WeilPos.frobenius_charPoly k W
  rw [ZMod.card] at hπ
  ext x
  have hx := congrArg (fun φ : AddMonoid.End (W⁄k).Point => φ x) hπ
  have hx' : WeilPos.frobeniusPoint k W (WeilPos.frobeniusPoint k W x) -
      WeilPos.frobeniusTrace k W • WeilPos.frobeniusPoint k W x + (p : ℤ) • (x : (W⁄k).Point) = 0 := by
    rw [← AddMonoid.End.intCast_apply, ← AddMonoid.End.intCast_apply]
    exact hx
  have hc : ∀ y : Submodule.torsionBy ℤ (W⁄k).Point n,
      (((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) • y : Submodule.torsionBy ℤ (W⁄k).Point n) :
        (W⁄k).Point) = WeilPos.frobeniusPoint k W y := by
    intro y
    rw [← frobenius_smul_eq (k := k) W (y : (W⁄k).Point)]
    rfl
  have hp : (((p : ZMod n) • x : Submodule.torsionBy ℤ (W⁄k).Point n) : (W⁄k).Point) =
      p • (x : (W⁄k).Point) := by
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  simp [F, Int.cast_smul_eq_zsmul, hc]
  convert hx' using 2
  rw [hp, natCast_zsmul]

/-- **Trace and determinant of Frobenius on `E[n]`.** For an elliptic curve over `𝔽_p`, `(n : k) ≠ 0`, and a vector
`v ∈ E[n]` with `v`, `Frob v` independent over `ℤ/n`: the FLT tree's `galoisTrace` of the `p`-power Frobenius is the
degree trace `t`, and the determinant is `p`, in `ℤ/n`. -/
theorem trace_det_frobenius_torsion {n : ℕ} (hn : (n : k) ≠ 0) (v : Submodule.torsionBy ℤ (W⁄k).Point n)
    (hv : LinearIndependent (ZMod n)
      ![v, Point.galoisRepModuleEnd (ZMod p) W n (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) v]) :
    Point.galoisTrace (ZMod p) W n (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) =
        ((WeilPos.frobeniusTrace k W : ℤ) : ZMod n) ∧
      LinearMap.det (Point.galoisRepModuleEnd (ZMod p) W n (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) =
        (p : ZMod n) := by
  have h := trace_det_of_quadratic (torsionBasis W hn) _ _ _ (frobenius_quadratic_torsion W n) v hv
  rw [Point.galoisTrace_def]
  push_cast at h
  exact h

/-- **At a prime `ℓ ≠ p` where Frobenius is not a scalar on `E[ℓ]`**: trace `t` and determinant `p` in `𝔽_ℓ`. -/
theorem trace_det_frobenius_prime {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hns : ∀ c : ZMod ℓ,
      Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) ≠ c • 1) :
    Point.galoisTrace (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) =
        ((WeilPos.frobeniusTrace k W : ℤ) : ZMod ℓ) ∧
      LinearMap.det (Point.galoisRepModuleEnd (ZMod p) W ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) =
        (p : ZMod ℓ) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_pair (torsionBasis W hℓ) _ hns
  exact trace_det_frobenius_torsion W hℓ v hv

omit [IsAlgClosed k] [W.IsElliptic] in
/-- **The fixed points of `π` are the `𝔽_p`-points**: `#{P ∈ W(k) | πP = P} = #W(𝔽_p)`, the FLT tree's `W.card`. A
point fixed by `x ↦ x^p` has coordinates in `𝔽_p` (`exists_algebraMap_eq_of_pow_eq`). -/
theorem natCard_fixed_frobeniusPoint :
    Nat.card {P : (W⁄k).Point // WeilPos.frobeniusPoint k W P = P} = W.card := by
  set ι := Algebra.ofId (ZMod p) k
  let g : (W⁄(ZMod p)).Point → {P : (W⁄k).Point // WeilPos.frobeniusPoint k W P = P} := fun Q =>
    ⟨Point.map ι Q, by rw [← frobenius_smul_eq]; exact frobenius_smul_map W Q⟩
  have hg : Function.Bijective g := by
    refine ⟨fun Q₁ Q₂ h => Point.map_injective ι (congrArg Subtype.val h), ?_⟩
    rintro ⟨P, hP⟩
    rw [← frobenius_smul_eq] at hP
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      rw [Point.algEquiv_smul_def, Point.map_some, Point.some.injEq] at hP
      obtain ⟨hx, hy⟩ := hP
      have hx' : x ^ p = x := by
        have h2 : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) x = x := hx
        rwa [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card] at h2
      have hy' : y ^ p = y := by
        have h2 : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) y = y := hy
        rwa [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card] at h2
      obtain ⟨a, rfl⟩ := exists_algebraMap_eq_of_pow_eq x hx'
      obtain ⟨b, rfl⟩ := exists_algebraMap_eq_of_pow_eq y hy'
      have h' : (W⁄(ZMod p)).Nonsingular a b := (W.toAffine.baseChange_nonsingular (f := ι)
        ι.toRingHom.injective a b).mp h
      refine ⟨.some a b h', Subtype.ext ?_⟩
      change Point.map ι (.some a b h') = _
      rw [Point.map_some]
      rfl
  rw [← card_baseChange_zmod W]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

/-- **`t = a_p` from the separable degree.** If `#Fix(π) = d(1 − π)` (the number of `𝔽_p`-points is the degree of
`1 − π`, as for a separable isogeny; not proved here), the degree trace `t = d(1 + π) − 1 − p` is the FLT tree's
`traceOfFrobenius`, `p + 1 − #W(𝔽_p)`: the parallelogram law gives `d(1 + π) + d(1 − π) = 2 + 2p`. -/
theorem frobeniusTrace_eq_traceOfFrobenius
    (hcount : (Nat.card {P : (W⁄k).Point // WeilPos.frobeniusPoint k W P = P} : ℤ) =
      d k W (1 - WeilPos.frobeniusPoint k W)) :
    WeilPos.frobeniusTrace k W = W.traceOfFrobenius := by
  have hpara := d_para k W 1 (WeilPos.frobeniusPoint k W) (one_mem _)
    (WeilPos.frobeniusPoint_mem_rationalEndSubring k W)
  rw [d_one, WeilPos.d_frobeniusPoint, ZMod.card] at hpara
  rw [natCard_fixed_frobeniusPoint] at hcount
  rw [WeilPos.frobeniusTrace, WeierstrassCurve.traceOfFrobenius, Nat.card_zmod, ZMod.card]
  linarith

end Torsion

section Frey

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k]
  [Algebra.IsAlgebraic (ZMod p) k] (A B : ℤ) [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic]

/-- **The Frey curve's Frobenius on `E_{A,B}[n]`.** Mod a prime `p` where `E_{A,B}` is elliptic, for `(n : k) ≠ 0` and
a cyclic vector of Frobenius on `E_{A,B}[n]`: trace `t_p` (the degree trace) and determinant `p` in `ℤ/n`. -/
theorem freyAB_trace_det_torsion {n : ℕ} (hn : (n : k) ≠ 0)
    (v : Submodule.torsionBy ℤ ((freyAB (A : ZMod p) (B : ZMod p))⁄k).Point n)
    (hv : LinearIndependent (ZMod n) ![v, Point.galoisRepModuleEnd (ZMod p) (freyAB (A : ZMod p) (B : ZMod p)) n
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) v]) :
    Point.galoisTrace (ZMod p) (freyAB (A : ZMod p) (B : ZMod p)) n
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) =
        ((WeilPos.frobeniusTrace k (freyAB (A : ZMod p) (B : ZMod p)) : ℤ) : ZMod n) ∧
      LinearMap.det (Point.galoisRepModuleEnd (ZMod p) (freyAB (A : ZMod p) (B : ZMod p)) n
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k)) = (p : ZMod n) :=
  trace_det_frobenius_torsion _ hn v hv

/-- **`tr(Frob_p | E_{A,B}[n]) = a_p(E_{A,B})` in `ℤ/n`**, the FLT tree's `apOfModel`, given a cyclic vector and the
separable-degree input `#Fix(π) = d(1 − π)` for the Frey curve mod `p`. -/
theorem freyAB_galoisTrace_eq_apOfModel
    (hcount : (Nat.card {P : ((freyAB (A : ZMod p) (B : ZMod p))⁄k).Point //
        WeilPos.frobeniusPoint k (freyAB (A : ZMod p) (B : ZMod p)) P = P} : ℤ) =
      d k (freyAB (A : ZMod p) (B : ZMod p)) (1 - WeilPos.frobeniusPoint k (freyAB (A : ZMod p) (B : ZMod p))))
    {n : ℕ} (hn : (n : k) ≠ 0)
    (v : Submodule.torsionBy ℤ ((freyAB (A : ZMod p) (B : ZMod p))⁄k).Point n)
    (hv : LinearIndependent (ZMod n) ![v, Point.galoisRepModuleEnd (ZMod p) (freyAB (A : ZMod p) (B : ZMod p)) n
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) v]) :
    Point.galoisTrace (ZMod p) (freyAB (A : ZMod p) (B : ZMod p)) n
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) = (((freyAB A B).apOfModel p : ℤ) : ZMod n) := by
  rw [(freyAB_trace_det_torsion A B hn v hv).1,
    frobeniusTrace_eq_traceOfFrobenius _ hcount, WeierstrassCurve.apOfModel, reductionMod_freyAB]

end Frey

end RH.FreyStitch
