import Mathlib
import Vendor.Whole.Nov19.BrandtLatch
import Vendor.Whole.Nov19.CoinDoor
import Vendor.Whole.Nov11.BornFloor

/-!
# LatchClose — the Brandt latch closed from a lower bound

The latch's door (`RH.BrandtLatch.ramanujanAt_of_deficit_limit`) asks for nonnegative forms converging to `ζ`'s deficit
`zetaDeficit q y v = 4q · W(v) − W(T_q v)`; its proof uses only that the limit is `≥ 0`. Here the limit is replaced by a
lower bound: a nonnegative quantity below the deficit (up to any `ε > 0`) gives `RamanujanAt q`, hence Mathlib's
`RiemannHypothesis` and the coin paying at every height. The nonnegative quantity is the thesis's φ⁴ witness without its
Born–Krein term, `(3/4) QE + 2 G`, on Brandt levels, summed over a finite family of levels with nonnegative weights (the
primes `p ≤ X` with the Riesz weight `log p · (X/p − 1)` as one instance). Nonnegativity is proved; the inequality of the
level sum against `ζ`'s deficit is the open input (`hlow`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.LatchClose

open Matrix RH.Thesis RH.BrandtLatch RH.BoundGivesHeat RH.CoinDoor
open scoped InnerProductSpace

/-! ## §1 The latch from a lower bound -/

/-- The side conditions of the latch on a window: level `y > 1`, `v` and its Hecke image at `q` windows, pole moment `0`. -/
def Side (q : ℕ) (y : ℝ) (v : ℝ → ℝ) : Prop :=
  1 < y ∧ IsWindow y v ∧ IsWindow y (RH.NaturalHodge.heckeW q v) ∧ poleMoment v = 0

/-- If on every pole-free window `ζ`'s deficit at `q` is within every `ε > 0` of a nonnegative number below it, the
window bound holds at `q`. Proof path: the latch's door with a lower bound in place of a limit. -/
theorem ramanujanAt_of_deficit_approx {q : ℕ}
    (h : ∀ y v, Side q y v → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 ≤ d ∧ d ≤ zetaDeficit q y v + ε) :
    RamanujanAt q := by
  intro y hy v hv hTv hm
  have h0 : 0 ≤ zetaDeficit q y v := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨d, hd0, hd⟩ := h y v ⟨hy, hv, hTv, hm⟩ ε hε
    linarith
  unfold zetaDeficit at h0
  linarith

/-- **Lower-bound door.** A form `D` that is nonnegative and at most `ζ`'s deficit at `q` on every pole-free window gives
the window bound at `q`. Proof path: the latch closed from a lower bound, no limit. -/
theorem ramanujanAt_of_deficit_lower {q : ℕ} (D : ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 → 0 ≤ D y v)
    (hle : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      D y v ≤ zetaDeficit q y v) :
    RamanujanAt q :=
  ramanujanAt_of_deficit_approx fun y v ⟨hy, hv, hTv, hm⟩ ε hε =>
    ⟨D y v, hD y v hy hv hTv hm, by linarith [hle y v hy hv hTv hm]⟩

/-- **ε-form of the lower-bound door.** Forms `D ε` nonnegative on pole-free windows and at most `ζ`'s deficit at `q`
plus `ε`, for every `ε > 0`, give the window bound at `q`. Proof path: the lower bound may be approximate. -/
theorem ramanujanAt_of_deficit_lower_eps {q : ℕ} (D : ℝ → ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ ε, 0 < ε → ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      0 ≤ D ε y v)
    (hle : ∀ ε, 0 < ε → ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      D ε y v ≤ zetaDeficit q y v + ε) :
    RamanujanAt q :=
  ramanujanAt_of_deficit_approx fun y v ⟨hy, hv, hTv, hm⟩ ε hε =>
    ⟨D ε y v, hD ε hε y v hy hv hTv hm, hle ε hε y v hy hv hTv hm⟩

/-- The lower-bound door with the one-prime door: Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_deficit_lower {q : ℕ} (hq : q.Prime) (D : ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 → 0 ≤ D y v)
    (hle : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      D y v ≤ zetaDeficit q y v) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_ramanujanAt hq (ramanujanAt_of_deficit_lower D hD hle)

/-- The approximate lower-bound door with the one-prime door: Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_deficit_approx {q : ℕ} (hq : q.Prime)
    (h : ∀ y v, Side q y v → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 ≤ d ∧ d ≤ zetaDeficit q y v + ε) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_ramanujanAt hq (ramanujanAt_of_deficit_approx h)

/-- The lower-bound door ending at the coin: the coin pays at every height. -/
theorem coin_pays_of_deficit_lower {q : ℕ} (hq : q.Prime) (D : ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 → 0 ≤ D y v)
    (hle : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      D y v ≤ zetaDeficit q y v) :
    ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard :=
  rh_iff_coin_pays.1 (riemannHypothesis_of_deficit_lower hq D hD hle)

/-! ## §2 The φ⁴ lower-bound form on a level -/

/-- The thesis's ambient space of a level of rank `n`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The thesis's Brandt level (the sealed copy in `RH.BornFloor`): a Hermitian Hecke family `Tm`, with the photon an
eigenvector of `Tm 2` at eigenvalue `qp1`. -/
abbrev BrandtLevel := RH.BornFloor.BrandtLevel

/-- `c_m = Λ(m) m^{-1/2} g(log m)`: the window-weighted prime coefficient, as in the prime comb of the Weil form. -/
def cCoef (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt m) * (m : ℝ) ^ (-(1 : ℝ) / 2) * g (Real.log (m : ℝ))

/-- The level's witness matrix `Z = Σ_{1 ≤ m ≤ ⌊x⌋} c_m T_m`. -/
def Zmat (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : Matrix (Fin bl.dim) (Fin bl.dim) ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, cCoef g m • bl.Tm m

/-- The photon normalization `e = Σ_{1 ≤ m ≤ ⌊x⌋} c_m σ₁(m)/√m`. -/
def eCoef (_bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, cCoef g m * (ArithmeticFunction.sigma 1 m : ℝ) / Real.sqrt (m : ℝ)

/-- The witness matrix is Hermitian: a real combination of the level's Hermitian Hecke matrices. -/
theorem Zmat_isHermitian (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : (Zmat bl x g).IsHermitian := by
  unfold Zmat Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.transpose_smul]
  congr 1
  have hm := bl.Tm_hermitian m
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hm

/-- The functional calculus of a symmetric operator on `Vec n`: `φ` applied to its eigenvalues on its eigenbasis. -/
def specOp {n : ℕ} {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric) (hn : Module.finrank ℝ (Vec n) = n)
    (φ : ℝ → ℝ) : Vec n →ₗ[ℝ] Vec n :=
  (hT.eigenvectorBasis hn).toBasis.constr ℝ (fun i => φ (hT.eigenvalues hn i) • hT.eigenvectorBasis hn i)

/-- The sign function, `+1` at `0`. -/
def sgnR (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- The sign of the level's Hecke-2 operator, by the functional calculus. -/
def signOp (bl : BrandtLevel) : Vec bl.dim →ₗ[ℝ] Vec bl.dim :=
  specOp (Matrix.isSymmetric_toEuclideanLin_iff.mpr (bl.Tm_hermitian 2)) finrank_euclideanSpace_fin sgnR

/-- The Born–Krein term `Q₅ = (12/(p−1)) (Tr(sgn(T₂) Z²) − e²)`. -/
def Q5 (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) *
    (LinearMap.trace ℝ (Vec bl.dim) (signOp bl ∘ₗ (Zmat bl x g ^ 2).toEuclideanLin) - eCoef bl x g ^ 2)

/-- The golden sector: the sum of the eigenspaces of `T₂` at the roots `φ⁻¹` and `−φ` of `T² + T − 1`. -/
def goldenSector (bl : BrandtLevel) : Submodule ℝ (Vec bl.dim) :=
  Module.End.eigenspace (bl.Tm 2).toEuclideanLin Real.goldenRatio⁻¹ ⊔
    Module.End.eigenspace (bl.Tm 2).toEuclideanLin (-Real.goldenRatio)

/-- The orthogonal projection onto the golden sector. -/
def goldenProj (bl : BrandtLevel) : Vec bl.dim →ₗ[ℝ] Vec bl.dim :=
  ((goldenSector bl).starProjection : Vec bl.dim →ₗ[ℝ] Vec bl.dim)

/-- The golden projection is symmetric. -/
theorem goldenProj_isSymmetric (bl : BrandtLevel) : (goldenProj bl).IsSymmetric :=
  (goldenSector bl).starProjection_isSymmetric

private theorem isSymmetric_conj {n : ℕ} {S T : Vec n →ₗ[ℝ] Vec n}
    (hS : S.IsSymmetric) (hT : T.IsSymmetric) : (S ∘ₗ T ∘ₗ S).IsSymmetric := by
  intro a c
  simp only [LinearMap.comp_apply]
  rw [hS, hT, hS]

private theorem trace_comp_self_nonneg {n : ℕ} {A : Vec n →ₗ[ℝ] Vec n} (hA : A.IsSymmetric) :
    0 ≤ LinearMap.trace ℝ (Vec n) (A ∘ₗ A) := by
  rw [LinearMap.trace_eq_sum_inner (A ∘ₗ A) (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [LinearMap.comp_apply, ← hA _ (A _)]
  exact real_inner_self_nonneg

/-- The golden witness `G = (12/(p−1)) Tr((P Z P)²)`, `P` the golden projection, `Z` the witness matrix. -/
def G (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) * LinearMap.trace ℝ (Vec bl.dim)
    ((goldenProj bl ∘ₗ (Zmat bl x g).toEuclideanLin ∘ₗ goldenProj bl) ∘ₗ
      (goldenProj bl ∘ₗ (Zmat bl x g).toEuclideanLin ∘ₗ goldenProj bl))

private theorem prefactor_nonneg (bl : BrandtLevel) (hp : 1 < bl.p) : 0 ≤ 12 / ((bl.p : ℝ) - 1) := by
  have h2 : (1 : ℝ) < (bl.p : ℝ) := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (by linarith)

/-- `G ≥ 0` at a level with `p > 1`: `P Z P` is symmetric, so the trace of its square is a sum of squares. Proof path:
the golden half of the φ⁴ lower bound. -/
theorem G_nonneg (bl : BrandtLevel) (hp : 1 < bl.p) (x : ℝ) (g : ℝ → ℝ) : 0 ≤ G bl x g := by
  unfold G
  have hZ : ((Zmat bl x g).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Zmat_isHermitian bl x g)
  exact mul_nonneg (prefactor_nonneg bl hp)
    (trace_comp_self_nonneg (isSymmetric_conj (goldenProj_isSymmetric bl) hZ))

/-- The boson witness `QE = (12/(p−1)) (Tr(Z²) − e²)`. -/
def QE (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) *
    (LinearMap.trace ℝ (Vec bl.dim) ((Zmat bl x g ^ 2).toEuclideanLin) - eCoef bl x g ^ 2)

private theorem toEuclideanLin_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (M ^ 2).toEuclideanLin = M.toEuclideanLin ∘ₗ M.toEuclideanLin := by
  ext v
  simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [pow_two, Matrix.mulVec_mulVec]

/-- `QE ≥ 0` at a level with `p > 1` on which the photon is an eigenvector of `Z` with eigenvalue `e`: then `e²` is one
term of `Tr(Z²) = Σ λᵢ²`. Proof path: the boson half of the φ⁴ lower bound. -/
theorem QE_nonneg (bl : BrandtLevel) (hp : 1 < bl.p) (x : ℝ) (g : ℝ → ℝ)
    (hZ : (Zmat bl x g).mulVec bl.photonVec = eCoef bl x g • bl.photonVec) :
    0 ≤ QE bl x g := by
  classical
  unfold QE
  have hZsymm : ((Zmat bl x g).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Zmat_isHermitian bl x g)
  have hcompsq := toEuclideanLin_sq (Zmat bl x g)
  have heig : (Zmat bl x g).toEuclideanLin (WithLp.toLp 2 bl.photonVec)
      = eCoef bl x g • (WithLp.toLp 2 bl.photonVec : Vec bl.dim) := by
    rw [Matrix.toLpLin_toLp, Matrix.toLin'_apply, hZ, WithLp.toLp_smul]
  have hu0ne : (WithLp.toLp 2 bl.photonVec : Vec bl.dim) ≠ 0 := by
    rw [Ne, WithLp.toLp_eq_zero]
    exact bl.photonVec_ne_zero
  set u0 : Vec bl.dim := WithLp.toLp 2 bl.photonVec with hu0def
  set r : ℝ := ‖u0‖ with hrdef
  have hrpos : 0 < r := norm_pos_iff.mpr hu0ne
  have hunorm : ‖r⁻¹ • u0‖ = 1 := norm_smul_inv_norm hu0ne
  have heigu : (Zmat bl x g).toEuclideanLin (r⁻¹ • u0) = eCoef bl x g • (r⁻¹ • u0) := by
    rw [map_smul, heig, smul_comm]
  have heigu2 : (Zmat bl x g ^ 2).toEuclideanLin (r⁻¹ • u0) = eCoef bl x g ^ 2 • (r⁻¹ • u0) := by
    rw [hcompsq, LinearMap.comp_apply, heigu, map_smul, heigu, smul_smul]
    congr 1
    ring
  have hinner : ⟪r⁻¹ • u0, (Zmat bl x g ^ 2).toEuclideanLin (r⁻¹ • u0)⟫_ℝ = eCoef bl x g ^ 2 := by
    rw [heigu2, real_inner_smul_right, real_inner_self_eq_norm_sq, hunorm]
    ring
  have hpsd : ∀ v : Vec bl.dim, 0 ≤ ⟪v, (Zmat bl x g ^ 2).toEuclideanLin v⟫_ℝ := by
    intro v
    rw [hcompsq, LinearMap.comp_apply, ← hZsymm v ((Zmat bl x g).toEuclideanLin v)]
    exact real_inner_self_nonneg
  have hvorth : Orthonormal ℝ ((↑) : ({r⁻¹ • u0} : Set (Vec bl.dim)) → Vec bl.dim) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      simp only [Set.mem_singleton_iff] at ha
      subst ha
      exact hunorm
    · rintro ⟨a, ha⟩ ⟨c, hc⟩ hac
      exfalso
      simp only [Set.mem_singleton_iff] at ha hc
      exact hac (Subtype.ext (ha.trans hc.symm))
  obtain ⟨s, b, hsub, hbcoe⟩ := hvorth.exists_orthonormalBasis_extension
  have hmem : (r⁻¹ • u0 : Vec bl.dim) ∈ s := hsub rfl
  set i0 : (s : Set (Vec bl.dim)) := ⟨r⁻¹ • u0, hmem⟩ with hi0def
  have hbi0 : b i0 = r⁻¹ • u0 := by rw [hbcoe]
  have hge : eCoef bl x g ^ 2 ≤ LinearMap.trace ℝ (Vec bl.dim) ((Zmat bl x g ^ 2).toEuclideanLin) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    calc eCoef bl x g ^ 2 = ⟪b i0, (Zmat bl x g ^ 2).toEuclideanLin (b i0)⟫_ℝ := by
          rw [hbi0]; exact hinner.symm
      _ ≤ ∑ i, ⟪b i, (Zmat bl x g ^ 2).toEuclideanLin (b i)⟫_ℝ :=
          Finset.single_le_sum (fun i _ => hpsd (b i)) (Finset.mem_univ i0)
  exact mul_nonneg (prefactor_nonneg bl hp) (by linarith [hge])

/-- The thesis's φ⁴-completed witness `Q₅ + (3/4) QE + 2 G`. -/
def phi4Witness (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  Q5 bl x g + (3 / 4) * QE bl x g + 2 * G bl x g

/-- The φ⁴ lower-bound form on a level: `(3/4) QE + 2 G`, the φ⁴ witness without its Born–Krein term. Proof path: the
nonnegative level quantity the latch is closed from. -/
def phi4Lower (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (3 / 4) * QE bl x g + 2 * G bl x g

/-- The φ⁴ witness minus its Born–Krein term is the lower-bound form. -/
theorem phi4Witness_sub_Q5 (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) :
    phi4Witness bl x g - Q5 bl x g = phi4Lower bl x g := by
  unfold phi4Witness phi4Lower; ring

/-- The lower-bound form is nonnegative at a level with `p > 1` on which the photon is an eigenvector of `Z` with
eigenvalue `e`. Proof path: the nonnegativity half of the latch's lower bound. -/
theorem phi4Lower_nonneg (bl : BrandtLevel) (hp : 1 < bl.p) (x : ℝ) (g : ℝ → ℝ)
    (hZ : (Zmat bl x g).mulVec bl.photonVec = eCoef bl x g • bl.photonVec) :
    0 ≤ phi4Lower bl x g := by
  unfold phi4Lower
  have := QE_nonneg bl hp x g hZ
  have := G_nonneg bl hp x g
  positivity

/-! ## §3 The sum over the levels -/

/-- The weighted sum of the lower-bound form over a finite family of levels. -/
def phi4LevelSum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (bl : ι → BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, w i * phi4Lower (bl i) x g

/-- The level sum is nonnegative when every weight is, every level has `p > 1`, and at every level the photon is an
eigenvector of `Z` with eigenvalue `e`. Proof path: the lower bound summed over the levels stays nonnegative. -/
theorem phi4LevelSum_nonneg {ι : Type*} (s : Finset ι) (w : ι → ℝ) (bl : ι → BrandtLevel) (x : ℝ) (g : ℝ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 1 < (bl i).p)
    (hZ : ∀ i ∈ s, (Zmat (bl i) x g).mulVec (bl i).photonVec = eCoef (bl i) x g • (bl i).photonVec) :
    0 ≤ phi4LevelSum s w bl x g :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (phi4Lower_nonneg (bl i) (hp i hi) x g (hZ i hi))

/-- The primes `p ≤ X`. -/
def primesUpTo (X : ℝ) : Finset ℕ := (Finset.Iic ⌊X⌋₊).filter Nat.Prime

/-- The Riesz weight `log p · (X/p − 1)`. -/
def rieszWeight (X : ℝ) (p : ℕ) : ℝ := Real.log p * (X / p - 1)

/-- The Riesz weight is nonnegative at each prime `p ≤ X`. -/
theorem rieszWeight_nonneg {X : ℝ} {p : ℕ} (hp : p ∈ primesUpTo X) : 0 ≤ rieszWeight X p := by
  unfold primesUpTo at hp
  rw [Finset.mem_filter, Finset.mem_Iic] at hp
  obtain ⟨hpX, hpr⟩ := hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hX : (p : ℝ) ≤ X := by
    have h0 : 0 ≤ X := by
      by_contra hneg
      push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at hpX
      exact hpr.ne_zero (Nat.le_zero.mp hpX)
    exact (Nat.cast_le.mpr hpX).trans (Nat.floor_le h0)
  have h1 : 1 ≤ X / p := (one_le_div hp0).mpr hX
  exact mul_nonneg (Real.log_nonneg hp1) (by linarith)

/-- The lower-bound form summed over the primes `p ≤ X` with the Riesz weight, one level `bl p` at each prime. -/
def phi4PrimeSum (X : ℝ) (bl : ℕ → BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  phi4LevelSum (primesUpTo X) (rieszWeight X) bl x g

/-- The Riesz-weighted prime level sum is nonnegative when every level has `p > 1` and carries the photon eigen-relation.
Proof path: the instance of the level sum at the primes up to the cut-off. -/
theorem phi4PrimeSum_nonneg (X : ℝ) (bl : ℕ → BrandtLevel) (x : ℝ) (g : ℝ → ℝ)
    (hp : ∀ p ∈ primesUpTo X, 1 < (bl p).p)
    (hZ : ∀ p ∈ primesUpTo X, (Zmat (bl p) x g).mulVec (bl p).photonVec = eCoef (bl p) x g • (bl p).photonVec) :
    0 ≤ phi4PrimeSum X bl x g :=
  phi4LevelSum_nonneg _ _ _ x g (fun _ hi => rieszWeight_nonneg hi) hp hZ

/-! ## §4 The close -/

/-- **The φ⁴ close.** For `q` prime and, at each pole-free window `(y, v)` and cut-off `N`, a finite family of levels
`bl y v N i` with `p > 1`, nonnegative weights, a witness cut-off `xw y v N` and a witness window `Γ y v` on which every
level's photon is an eigenvector of `Z` with eigenvalue `e`: if the weighted φ⁴ level sum comes within every `ε > 0` of
`ζ`'s deficit at `q` from below for some `N` (`hlow`, the open input), Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_phi4_lower {q : ℕ} (hq : q.Prime) {ι : Type*}
    (s : ℝ → (ℝ → ℝ) → ℕ → Finset ι) (w : ℝ → (ℝ → ℝ) → ℕ → ι → ℝ)
    (bl : ℝ → (ℝ → ℝ) → ℕ → ι → BrandtLevel) (xw : ℝ → (ℝ → ℝ) → ℕ → ℝ) (Γ : ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (hw : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N, 0 ≤ w y v N i)
    (hp : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N, 1 < (bl y v N i).p)
    (hZ : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N,
      (Zmat (bl y v N i) (xw y v N) (Γ y v)).mulVec (bl y v N i).photonVec
        = eCoef (bl y v N i) (xw y v N) (Γ y v) • (bl y v N i).photonVec)
    (hlow : ∀ y v, Side q y v → ∀ ε : ℝ, 0 < ε → ∃ N,
      phi4LevelSum (s y v N) (w y v N) (bl y v N) (xw y v N) (Γ y v) ≤ zetaDeficit q y v + ε) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_deficit_approx hq fun y v hs ε hε => by
    obtain ⟨N, hN⟩ := hlow y v hs ε hε
    exact ⟨_, phi4LevelSum_nonneg _ _ _ _ _ (hw y v hs N) (hp y v hs N) (hZ y v hs N), hN⟩

/-- The φ⁴ close ending at the coin: under the hypotheses of `riemannHypothesis_of_phi4_lower`, the coin pays at every
height. -/
theorem coin_pays_of_phi4_lower {q : ℕ} (hq : q.Prime) {ι : Type*}
    (s : ℝ → (ℝ → ℝ) → ℕ → Finset ι) (w : ℝ → (ℝ → ℝ) → ℕ → ι → ℝ)
    (bl : ℝ → (ℝ → ℝ) → ℕ → ι → BrandtLevel) (xw : ℝ → (ℝ → ℝ) → ℕ → ℝ) (Γ : ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (hw : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N, 0 ≤ w y v N i)
    (hp : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N, 1 < (bl y v N i).p)
    (hZ : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N,
      (Zmat (bl y v N i) (xw y v N) (Γ y v)).mulVec (bl y v N i).photonVec
        = eCoef (bl y v N i) (xw y v N) (Γ y v) • (bl y v N i).photonVec)
    (hlow : ∀ y v, Side q y v → ∀ ε : ℝ, 0 < ε → ∃ N,
      phi4LevelSum (s y v N) (w y v N) (bl y v N) (xw y v N) (Γ y v) ≤ zetaDeficit q y v + ε) :
    ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard :=
  rh_iff_coin_pays.1 (riemannHypothesis_of_phi4_lower hq s w bl xw Γ hw hp hZ hlow)

/-- **The φ⁴ close, one level sum.** For `q` prime and, at each pole-free window, a finite family of levels with `p > 1`,
nonnegative weights, a witness cut-off and window on which every level's photon is an eigenvector of `Z` with eigenvalue
`e`: if the weighted φ⁴ level sum is at most `ζ`'s deficit at `q` (`hlow`, the open input), Mathlib's
`RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_phi4_lower_single {q : ℕ} (hq : q.Prime) {ι : Type*}
    (s : ℝ → (ℝ → ℝ) → Finset ι) (w : ℝ → (ℝ → ℝ) → ι → ℝ)
    (bl : ℝ → (ℝ → ℝ) → ι → BrandtLevel) (xw : ℝ → (ℝ → ℝ) → ℝ) (Γ : ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (hw : ∀ y v, Side q y v → ∀ i ∈ s y v, 0 ≤ w y v i)
    (hp : ∀ y v, Side q y v → ∀ i ∈ s y v, 1 < (bl y v i).p)
    (hZ : ∀ y v, Side q y v → ∀ i ∈ s y v,
      (Zmat (bl y v i) (xw y v) (Γ y v)).mulVec (bl y v i).photonVec
        = eCoef (bl y v i) (xw y v) (Γ y v) • (bl y v i).photonVec)
    (hlow : ∀ y v, Side q y v → phi4LevelSum (s y v) (w y v) (bl y v) (xw y v) (Γ y v) ≤ zetaDeficit q y v) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_phi4_lower hq (fun y v _ => s y v) (fun y v _ => w y v) (fun y v _ => bl y v)
    (fun y v _ => xw y v) Γ (fun y v hs _ => hw y v hs) (fun y v hs _ => hp y v hs) (fun y v hs _ => hZ y v hs)
    (fun y v hs ε hε => ⟨0, by linarith [hlow y v hs]⟩)

/-- The one-level-sum φ⁴ close ending at the coin. -/
theorem coin_pays_of_phi4_lower_single {q : ℕ} (hq : q.Prime) {ι : Type*}
    (s : ℝ → (ℝ → ℝ) → Finset ι) (w : ℝ → (ℝ → ℝ) → ι → ℝ)
    (bl : ℝ → (ℝ → ℝ) → ι → BrandtLevel) (xw : ℝ → (ℝ → ℝ) → ℝ) (Γ : ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (hw : ∀ y v, Side q y v → ∀ i ∈ s y v, 0 ≤ w y v i)
    (hp : ∀ y v, Side q y v → ∀ i ∈ s y v, 1 < (bl y v i).p)
    (hZ : ∀ y v, Side q y v → ∀ i ∈ s y v,
      (Zmat (bl y v i) (xw y v) (Γ y v)).mulVec (bl y v i).photonVec
        = eCoef (bl y v i) (xw y v) (Γ y v) • (bl y v i).photonVec)
    (hlow : ∀ y v, Side q y v → phi4LevelSum (s y v) (w y v) (bl y v) (xw y v) (Γ y v) ≤ zetaDeficit q y v) :
    ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard :=
  rh_iff_coin_pays.1 (riemannHypothesis_of_phi4_lower_single hq s w bl xw Γ hw hp hZ hlow)

/-! ## §5 The close at the zero pairs -/

/-- The lower-bound door ending at the zero pairs: a nonnegative number at most `ζ`'s deficit at one prime `q` on every
pole-free window puts every zero of `ξ` within the Ramanujan bound at every prime, `|p^ρ + p^{1−ρ}|² ≤ 4p`. On the proof
path it is the latch's close read zero by zero. -/
theorem pairsWithin_of_deficit_lower {q : ℕ} (hq : q.Prime) (D : ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 → 0 ≤ D y v)
    (hle : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      D y v ≤ zetaDeficit q y v) :
    ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime → RH.BoundGivesHeat.PairWithin p u.val :=
  RH.BoundGivesHeat.rh_iff_pairsWithin.1 (riemannHypothesis_of_deficit_lower hq D hD hle)

/-- The φ⁴ close ending at the zero pairs: under the hypotheses of `riemannHypothesis_of_phi4_lower`, every zero of `ξ` has
its pair `p^ρ + p^{1−ρ}` within the Ramanujan bound at every prime. On the proof path it is the φ⁴ lower bound at one prime
read as the bound on every zero pair. -/
theorem pairsWithin_of_phi4_lower {q : ℕ} (hq : q.Prime) {ι : Type*}
    (s : ℝ → (ℝ → ℝ) → ℕ → Finset ι) (w : ℝ → (ℝ → ℝ) → ℕ → ι → ℝ)
    (bl : ℝ → (ℝ → ℝ) → ℕ → ι → BrandtLevel) (xw : ℝ → (ℝ → ℝ) → ℕ → ℝ) (Γ : ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (hw : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N, 0 ≤ w y v N i)
    (hp : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N, 1 < (bl y v N i).p)
    (hZ : ∀ y v, Side q y v → ∀ N, ∀ i ∈ s y v N,
      (Zmat (bl y v N i) (xw y v N) (Γ y v)).mulVec (bl y v N i).photonVec
        = eCoef (bl y v N i) (xw y v N) (Γ y v) • (bl y v N i).photonVec)
    (hlow : ∀ y v, Side q y v → ∀ ε : ℝ, 0 < ε → ∃ N,
      phi4LevelSum (s y v N) (w y v N) (bl y v N) (xw y v N) (Γ y v) ≤ zetaDeficit q y v + ε) :
    ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime → RH.BoundGivesHeat.PairWithin p u.val :=
  RH.BoundGivesHeat.rh_iff_pairsWithin.1 (riemannHypothesis_of_phi4_lower hq s w bl xw Γ hw hp hZ hlow)

/-- The converse at the zero pairs: if every zero of `ξ` has its pair within the Ramanujan bound at every prime, `ζ`'s
deficit at any prime `q` is nonnegative on every pole-free window, so the zero function is a lower bound of the latch. On
the proof path it shows the lower-bound door asks exactly the zero pairs' bound. -/
theorem zetaDeficit_nonneg_of_pairsWithin
    (h : ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime → RH.BoundGivesHeat.PairWithin p u.val)
    {q : ℕ} (hq : q.Prime) {y : ℝ} {v : ℝ → ℝ} (hs : Side q y v) : 0 ≤ zetaDeficit q y v := by
  obtain ⟨hy, hv, hTv, hm⟩ := hs
  have hR := RH.BoundGivesHeat.ramanujanAt_of_rh (RH.BoundGivesHeat.rh_iff_pairsWithin.2 h) hq y hy v hv hTv hm
  unfold zetaDeficit
  linarith

end RH.LatchClose

#print axioms RH.LatchClose.pairsWithin_of_deficit_lower
#print axioms RH.LatchClose.pairsWithin_of_phi4_lower
#print axioms RH.LatchClose.zetaDeficit_nonneg_of_pairsWithin

#print axioms RH.LatchClose.ramanujanAt_of_deficit_lower
#print axioms RH.LatchClose.ramanujanAt_of_deficit_lower_eps
#print axioms RH.LatchClose.riemannHypothesis_of_deficit_lower
#print axioms RH.LatchClose.coin_pays_of_deficit_lower
#print axioms RH.LatchClose.G_nonneg
#print axioms RH.LatchClose.QE_nonneg
#print axioms RH.LatchClose.phi4Lower_nonneg
#print axioms RH.LatchClose.phi4Witness_sub_Q5
#print axioms RH.LatchClose.phi4LevelSum_nonneg
#print axioms RH.LatchClose.phi4PrimeSum_nonneg
#print axioms RH.LatchClose.riemannHypothesis_of_phi4_lower
#print axioms RH.LatchClose.coin_pays_of_phi4_lower
#print axioms RH.LatchClose.riemannHypothesis_of_phi4_lower_single
#print axioms RH.LatchClose.coin_pays_of_phi4_lower_single
