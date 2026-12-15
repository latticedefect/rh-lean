import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_isDualPair_of_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_Point_exists_zsmul_eq_of_isAlgClosed
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_addEquiv_point_variableChange
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularModuli
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# A curve isogenous to a supersingular curve is supersingular

Over an algebraically closed `κ` of characteristic `q'`, let `X₁` have no point of order `q'`, and let `χ : X₁ → W` be a
nonzero rational homomorphism (the FLT tree's `rationalHomSet`). Then `W.j` is a supersingular `j`-invariant (the FLT
tree's `ssJSet`):

* **no `q'`-power torsion** (`eq_zero_of_pow_smul`): no point of order `q'` gives no point of order `q'^k`;
* **`W` has no point of order `q'`** (`noTorsion_of_isogeny`): with `σ` dual to `χ` (`χσ = n`), a point `P ≠ 0` of order
  `q'` has a `q'^N`-th root `Q` (`N = n`, points are divisible), of order `q'^{N+1}`; `σQ` is `q'`-power torsion on `X₁`,
  so `0`, so `nQ = χσQ = 0`, and `q'^{N+1} ∣ n = N`, impossible;
* **every curve with the same `j`** (`mem_ssJSet_of_isogeny`): it is a change of variables of `W` (Mathlib's
  `exists_variableChange_of_j_eq`), whose points are those of `W` (`exists_addEquiv_point_variableChange`).

This is what puts the moduli place of every curve isogenous to `X₁` among the supersingular places, as the moduli-place
form of the Čerednik–Drinfeld matching needs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CdData

/-- **No `p`-power torsion.** If `p • P = 0` forces `P = 0`, so does `p ^ k • P = 0`. -/
theorem eq_zero_of_pow_smul {G : Type*} [AddCommGroup G] (p : ℕ) (h : ∀ P : G, p • P = 0 → P = 0) (k : ℕ)
    (P : G) (hP : p ^ k • P = 0) : P = 0 := by
  induction k generalizing P with
  | zero => simpa using hP
  | succ k ih =>
    apply ih
    apply h
    rw [smul_smul, ← pow_succ']
    exact hP

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **A curve isogenous to a supersingular curve has no point of order `q'`.** -/
theorem noTorsion_of_isogeny (q' : ℕ) [hq : Fact q'.Prime] (X₁ W : WeierstrassCurve κ) [X₁.IsElliptic]
    [W.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (χ : X₁.toAffine.Point →+ W.toAffine.Point) (hχ : χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W)
    (hχ0 : χ ≠ 0) : ∀ P : W.toAffine.Point, q' • P = 0 → P = 0 := by
  obtain ⟨σ, hσ, n, hn, hdual⟩ := WeierstrassCurve.exists_isDualPair_of_mem_rationalHomSet κ X₁ W hχ hχ0
  intro P hP
  by_contra hP0
  set N := n.toNat with hN
  have hnN : n = (N : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpow0 : ((q' ^ N : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero N hq.out.ne_zero)
  obtain ⟨Q, hQ⟩ := WeierstrassCurve.Affine.Point.exists_zsmul_eq_of_isAlgClosed W hpow0 P
  rw [natCast_zsmul] at hQ
  have hQ1 : q' ^ (N + 1) • Q = 0 := by
    rw [pow_succ', ← smul_smul, hQ, hP]
  let Q' : (W.baseChange κ).toAffine.Point := Q
  have hQ1' : q' ^ (N + 1) • Q' = 0 := hQ1
  have hσQ : σ Q' = 0 :=
    eq_zero_of_pow_smul q' hss (N + 1) (σ Q')
      ((map_nsmul σ _ Q').symm.trans ((congrArg σ hQ1').trans (map_zero σ)))
  have hnQ : n • Q = 0 := (hdual.comp_right Q').symm.trans ((congrArg χ hσQ).trans (map_zero χ))
  have hord : addOrderOf Q = q' ^ (N + 1) := addOrderOf_eq_prime_pow (by rw [hQ]; exact hP0) hQ1
  have hdvd : ((q' ^ (N + 1) : ℕ) : ℤ) ∣ n := by
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hnQ
  have hle : ((q' ^ (N + 1) : ℕ) : ℤ) ≤ n := Int.le_of_dvd hn hdvd
  rw [hnN] at hle
  have hle' : q' ^ (N + 1) ≤ N := by exact_mod_cast hle
  have hlt : N < q' ^ (N + 1) :=
    (Nat.lt_pow_self hq.out.one_lt).trans_le (Nat.pow_le_pow_right hq.out.pos (Nat.le_succ N))
  omega

/-- **A curve isogenous to a supersingular curve has supersingular `j`**: `W.j ∈ ssJSet q' κ`. -/
theorem mem_ssJSet_of_isogeny (q' : ℕ) [Fact q'.Prime] (X₁ W : WeierstrassCurve κ) [X₁.IsElliptic]
    [W.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (χ : X₁.toAffine.Point →+ W.toAffine.Point) (hχ : χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W)
    (hχ0 : χ ≠ 0) : W.j ∈ ModularCurve.ssJSet q' κ := by
  intro W'' _ hj P hP
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W W'' hj.symm
  subst hC
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange W C
  have h0 := noTorsion_of_isogeny q' X₁ W hss χ hχ hχ0 (e.symm P) (by rw [← map_nsmul, hP, map_zero])
  rw [← e.apply_symm_apply P, h0, map_zero]

end RH.CdData
