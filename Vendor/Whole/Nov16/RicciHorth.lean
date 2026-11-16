-- VENDORED from intake/raw/plans_2026-11-16/ricci_clip_horth/RicciHorth.lean@7c50ad6e4 (whole file, sealed as it is; source sha256 f65230d04f1c35ce2b8af9fcf33eed4c6af6a0fa13b667b8a6323d1bbb959b97): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). Tom: "Yes, wire it", "can you look at things for all levels please". The Ricci-flow clip
-- of the photon, at every cascade level, as the photon-compatibility hypothesis `horth` of the Brandt–Banach door
-- `RH.Plans.DoorWiden.rh_of_brandt_banach`. Compile: `lake env lean intake/raw/plans_2026-11-16/ricci_clip_horth/RicciHorth.lean`.
-- Intake only: not built, not in the DAG.
import Definitions.Def_RH_CascadeBridge
import Vendor.Whole.Nov03.DoorWiden
import Theorems.Thm_RH_EsTower_lap_gap_of_eichler
import Vendor.Nov01.RicciBrandt.RicciClip
import Theorems.Thm_RH_FillM8_BrandtCert_lap_gap_two
import Vendor.Nov03.FillM8
import Theorems.Thm_RH_EsTower_lap_gap
import Theorems.Thm_RH_FillM8_BrandtCert_ramanujan_abs
import Theorems.Thm_RH_EsTower_ramanujan_of_eichler

set_option autoImplicit false
noncomputable section

namespace RH.RicciHorth

open RH.CascadeBridge RH.Thesis

/-! ## The flow at a cascade level, for any `B`-self-adjoint operator that kills the photon -/

/-- One flow step `x ↦ x − dt • A x` on a cascade level. It is the step the Brandt–Banach door's `horth` is read off: its
clip (below) is `B`-orthogonal to the photon. -/
def flowStep (L : CascadeLevel) (A : L.V →ₗ[ℝ] L.V) (dt : ℝ) (x : L.V) : L.V := x - dt • A x

/-- `N` flow steps from `x`. -/
def flowIter (L : CascadeLevel) (A : L.V →ₗ[ℝ] L.V) (dt : ℝ) (N : ℕ) (x : L.V) : L.V := (flowStep L A dt)^[N] x

/-- The clip: what `N` flow steps remove from `x`, `x − flowIter N x`. It is the vector the door `rh_of_brandt_banach_clip`
feeds to the Brandt–Banach door in place of a hand-made photon-orthogonal `U`. -/
def clip (L : CascadeLevel) (A : L.V →ₗ[ℝ] L.V) (dt : ℝ) (N : ℕ) (x : L.V) : L.V := x - flowIter L A dt N x

variable {L : CascadeLevel}

/-- If `A` is `B`-self-adjoint and `A H = 0`, one flow step keeps the pairing with the photon: `B (x − dt A x) H = B x H`.
This is why the clip meets `horth` at every cascade level. -/
theorem B_flowStep_H {A : L.V →ₗ[ℝ] L.V} (hA : ∀ a b, L.B (A a) b = L.B a (A b)) (hAH : A L.H = 0)
    (dt : ℝ) (x : L.V) : L.B (flowStep L A dt x) L.H = L.B x L.H := by
  simp [flowStep, hA, hAH]

/-- If `A` is `B`-self-adjoint and `A H = 0`, every number of flow steps keeps the pairing with the photon. -/
theorem B_flowIter_H {A : L.V →ₗ[ℝ] L.V} (hA : ∀ a b, L.B (A a) b = L.B a (A b)) (hAH : A L.H = 0)
    (dt : ℝ) (N : ℕ) (x : L.V) : L.B (flowIter L A dt N x) L.H = L.B x L.H := by
  induction N with
  | zero => simp [flowIter]
  | succ N ih =>
    rw [flowIter, Function.iterate_succ_apply', ← flowIter, B_flowStep_H hA hAH, ih]

/-- **The clip is photon-orthogonal at every level and every finite time.** If `A` is `B`-self-adjoint and `A H = 0`,
then `B (x − flowIter N x) H = 0` for every `x`, `dt` and `N`. This is `horth` of the Brandt–Banach door for clipped
vectors, with no spectral gap and no limit. -/
theorem B_clip_H {A : L.V →ₗ[ℝ] L.V} (hA : ∀ a b, L.B (A a) b = L.B a (A b)) (hAH : A L.H = 0)
    (dt : ℝ) (N : ℕ) (x : L.V) : L.B (clip L A dt N x) L.H = 0 := by
  rw [clip, LinearMap.map_sub₂, B_flowIter_H hA hAH, sub_self]

/-! ## Two operators every level supplies -/

/-- The Hecke Laplacian `(p + 1) − T p` of a cascade level. At a prime `p` of the level it kills the photon and is
`B`-self-adjoint, so its flow clips the photon in the level's own form; this is the flow the Brandt–Banach door can use. -/
def heckeLap (L : CascadeLevel) (p : ℕ) : L.V →ₗ[ℝ] L.V := ((p : ℝ) + 1) • LinearMap.id - L.T p

/-- At a prime `p` of the level, the Hecke Laplacian is `B`-self-adjoint. -/
theorem heckeLap_selfAdj {p : ℕ} (hp : p ∈ L.primes) (a b : L.V) :
    L.B (heckeLap L p a) b = L.B a (heckeLap L p b) := by
  simp [heckeLap, L.T_selfAdj p hp]

/-- At a prime `p` of the level, the Hecke Laplacian kills the photon: `((p + 1) − T p) H = 0`. -/
theorem heckeLap_H {p : ℕ} (hp : p ∈ L.primes) : heckeLap L p L.H = 0 := by
  simp [heckeLap, L.T_H p hp]

/-- The Fricke Laplacian `1 − F` of a cascade level. -/
def frickeLap (L : CascadeLevel) : L.V →ₗ[ℝ] L.V := LinearMap.id - L.F

/-- The Fricke Laplacian is `B`-self-adjoint at every level (`F` is a `B`-isometric involution), so a level with no Hecke
prime still has a flow whose clip is photon-orthogonal. -/
theorem frickeLap_selfAdj (a b : L.V) : L.B (frickeLap L a) b = L.B a (frickeLap L b) := by
  have h : L.B (L.F a) b = L.B a (L.F b) := by
    conv_lhs => rw [← L.F_invol b]
    exact L.F_isom a (L.F b)
  simp [frickeLap, h]

/-- The Fricke Laplacian kills the photon: `(1 − F) H = 0`. -/
theorem frickeLap_H : frickeLap L L.H = 0 := by simp [frickeLap, L.F_H]

/-- The Hecke-flow clip is photon-orthogonal at every level with a Hecke prime `p`, every `dt` and every `N`. -/
theorem B_heckeClip_H {p : ℕ} (hp : p ∈ L.primes) (dt : ℝ) (N : ℕ) (x : L.V) :
    L.B (clip L (heckeLap L p) dt N x) L.H = 0 :=
  B_clip_H (heckeLap_selfAdj hp) (heckeLap_H hp) dt N x

/-- The Fricke-flow clip is photon-orthogonal at every level, every `dt` and every `N`. -/
theorem B_frickeClip_H (dt : ℝ) (N : ℕ) (x : L.V) : L.B (clip L (frickeLap L) dt N x) L.H = 0 :=
  B_clip_H frickeLap_selfAdj frickeLap_H dt N x

/-! ## The door with `horth` discharged by the clip -/

/-- **The Brandt–Banach door with the photon clipped by a flow.** Let `L k` be cascade levels, `A k` an operator on each
that is `B`-self-adjoint and kills the photon, `dt k` and `N k` a step and a time, and `X n k g` any vectors. Put
`U = X − flowIter N X` (the clip). If `−B_k(U, U)` contracts to `weilForm n g` in `k` on photon-free windows, then
`RiemannHypothesis`. This is `rh_of_brandt_banach` with `horth` supplied by the clip (`B_clip_H`); its inputs are `hbanach`
and the vectors `X`. -/
theorem rh_of_brandt_banach_clip
    (L : ℕ → CascadeLevel) (A : ∀ k, (L k).V →ₗ[ℝ] (L k).V)
    (hA : ∀ k a b, (L k).B (A k a) b = (L k).B a (A k b)) (hAH : ∀ k, A k (L k).H = 0)
    (dt : ℕ → ℝ) (N : ℕ → ℕ) (X : ℕ → ∀ k : ℕ, (ℝ → ℝ) → (L k).V)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |(-(L (k + 1)).B (clip (L (k + 1)) (A (k + 1)) (dt (k + 1)) (N (k + 1)) (X n (k + 1) g))
              (clip (L (k + 1)) (A (k + 1)) (dt (k + 1)) (N (k + 1)) (X n (k + 1) g))) - weilForm (n : ℝ) g|
          ≤ κ * |(-(L k).B (clip (L k) (A k) (dt k) (N k) (X n k g))
              (clip (L k) (A k) (dt k) (N k) (X n k g))) - weilForm (n : ℝ) g|) :
    _root_.RiemannHypothesis :=
  RH.Plans.DoorWiden.rh_of_brandt_banach L (fun n k g => clip (L k) (A k) (dt k) (N k) (X n k g))
    (fun _ _ _ _ _ k => B_clip_H (hA k) (hAH k) (dt k) (N k) _) hbanach

/-- **The Brandt–Banach door with the photon clipped by each level's Hecke flow.** As `rh_of_brandt_banach_clip` with
`A k = (p k + 1) − T_{p k}` for a Hecke prime `p k` of each level `L k`. -/
theorem rh_of_brandt_banach_heckeClip
    (L : ℕ → CascadeLevel) (p : ℕ → ℕ) (hp : ∀ k, p k ∈ (L k).primes)
    (dt : ℕ → ℝ) (N : ℕ → ℕ) (X : ℕ → ∀ k : ℕ, (ℝ → ℝ) → (L k).V)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |(-(L (k + 1)).B (clip (L (k + 1)) (heckeLap (L (k + 1)) (p (k + 1))) (dt (k + 1)) (N (k + 1))
                (X n (k + 1) g))
              (clip (L (k + 1)) (heckeLap (L (k + 1)) (p (k + 1))) (dt (k + 1)) (N (k + 1)) (X n (k + 1) g)))
              - weilForm (n : ℝ) g|
          ≤ κ * |(-(L k).B (clip (L k) (heckeLap (L k) (p k)) (dt k) (N k) (X n k g))
              (clip (L k) (heckeLap (L k) (p k)) (dt k) (N k) (X n k g))) - weilForm (n : ℝ) g|) :
    _root_.RiemannHypothesis :=
  rh_of_brandt_banach_clip L (fun k => heckeLap (L k) (p k)) (fun k => heckeLap_selfAdj (hp k))
    (fun k => heckeLap_H (hp k)) dt N X hbanach

/-! ## Every Eichler–Shimura level: the Hecke-flow clip lies where the all-level gap holds -/

section EsLevels
open Matrix RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : RH.EsTower.LevelData ι)

/-- At the cascade level built from Eichler–Shimura level data, the form pairs a vector with the photon (the mass vector)
by its coordinate sum: `B x m = (∑ x) (∑ m)`. So photon-orthogonal is degree zero, the domain of the all-level gap. -/
theorem esForm_mass (x : ι → ℝ) :
    D.toCascadeLevel.B x D.toCascadeLevel.H = (∑ i, x i) * ∑ j, D.m j := by
  show D.form x D.m = _
  rw [RH.EsTower.LevelData.form_eq]
  have hW : Matrix.diagonal (fun j => (D.m j)⁻¹) *ᵥ D.m = fun _ => 1 := by
    funext i; simp [Matrix.mulVec_diagonal, (D.facts.m_pos i).ne']
  have hlap : lap D.m D.μ (D.B D.ℓ₀) *ᵥ D.m = 0 := by
    rw [lap, ← Matrix.mulVec_mulVec, hW]
    funext i
    simp [Matrix.mulVec, dotProduct, D.rowSum0 i, Matrix.one_apply]
  have hJ : Jm *ᵥ D.m = fun _ => ∑ j, D.m j := by
    funext i; simp [Jm, Matrix.mulVec, dotProduct]
  rw [RH.EsTower.LevelData.K, Matrix.sub_mulVec, hlap, sub_zero, hJ]
  simp [dotProduct, Finset.sum_mul]

/-- At every Eichler–Shimura level and every Hecke prime `ℓ` of it, the Hecke-flow clip has coordinate sum zero. -/
theorem sum_heckeClip_eq_zero {ℓ : ℕ} (hℓ : ℓ ∈ D.primes) (dt : ℝ) (N : ℕ) (x : ι → ℝ) :
    ∑ i, clip D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt N x i = 0 := by
  have h : (∑ i, clip D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt N x i) * ∑ j, D.m j = 0 :=
    (esForm_mass D _).symm.trans (B_heckeClip_H (L := D.toCascadeLevel) hℓ dt N x)
  have hm : 0 < ∑ j, D.m j := Finset.sum_pos (fun j _ => D.facts.m_pos j) Finset.univ_nonempty
  exact (mul_eq_zero.mp h).resolve_right hm.ne'

/-- **The all-level gap on the clip.** At every Eichler–Shimura level with the Eichler correspondence, for every Hecke
prime `ℓ`, every `dt`, `N` and `x`, the Hecke-flow clip `c` of `x` satisfies
`(ℓ + 1 − 2√ℓ) ∑ cᵢ²/mᵢ ≤ c · (lap m (ℓ+1) B_ℓ) c`: the Laplacian the flow runs on is bounded below by `(√ℓ − 1)²` on
everything the clip produces. It is the level-`q` form of the level-167 gap behind the photon clip. -/
theorem heckeClip_gap (hE : EichlerCorrespondence D.m D.B D.primes) {ℓ : ℕ} (hℓ : ℓ ∈ D.primes) (dt : ℝ) (N : ℕ)
    (x : ι → ℝ) :
    ((ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ) * ∑ i, (clip D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt N x i) ^ 2 / D.m i
      ≤ clip D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt N x ⬝ᵥ
          (lap D.m ((ℓ : ℝ) + 1) (D.B ℓ)) *ᵥ clip D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt N x :=
  lap_gap_of_eichler D.facts hE ℓ hℓ _ (sum_heckeClip_eq_zero D hℓ dt N x)

/-- **The gap on the clip at every certified level, with no assumption.** For a Brandt certificate `c` good at `q` with a
good Ramanujan certificate `r`, the Hecke-flow clip (`ℓ = 2`) of every `x`, at every `dt` and `N`, satisfies
`(3 − 2√2) ∑ cᵢ²/mᵢ ≤ c · (lap m 3 B₂) c`. This is the certified-level form of the level-167 gap that makes the flow
converge to the photon. -/
theorem heckeClip_gap_cert {n q : ℕ} (c : RH.FillM8.BrandtCert n) (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q)
    (r : RH.FillM8.RamCert n) (hr : r.Good c) (dt : ℝ) (N : ℕ) (x : Fin n → ℝ) :
    ((2 : ℕ) + 1 - 2 * Real.sqrt (2 : ℕ)) *
        ∑ i, (clip (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2) dt N x i) ^ 2 /
          (c.toLevelData hq hq2 hg).m i
      ≤ clip (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2) dt N x ⬝ᵥ
          (lap (c.toLevelData hq hq2 hg).m ((2 : ℕ) + 1) ((c.toLevelData hq hq2 hg).B 2)) *ᵥ
            clip (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2) dt N x := by
  have := c.nonempty hq hg
  exact RH.FillM8.BrandtCert.lap_gap_two c hq hq2 hg r hr _
    (sum_heckeClip_eq_zero (c.toLevelData hq hq2 hg) (Set.mem_singleton 2) dt N x)

end EsLevels

/-! ## The limit at every level: the Hecke flow converges to the photon projection

On `ℝ^ι` with weights `m > 0`, a nonnegative matrix `B` with row sums `μ` and `mᵢ Bᵢⱼ = mⱼ Bⱼᵢ` (a Brandt matrix), and a gap
`g` of the Laplacian `μ − Bᵀ` on coordinate-sum-zero vectors in the form `⟨x, y⟩_W = ∑ xᵢ yᵢ / mᵢ`, the flow
`x ↦ x − dt (μ − Bᵀ) x` with `dt = g / (4μ²)` converges to `(∑ x / ∑ m) · m`, the projection on the photon. -/

section HeckeLimit
open Matrix Filter Topology
variable {ι : Type} [Fintype ι]

/-- `⟨x, y⟩_W = ∑ xᵢ yᵢ / mᵢ`, the reciprocal-Eichler form. -/
def wip (m x y : ι → ℝ) : ℝ := ∑ i, x i * y i / m i

/-- The Hecke Laplacian `μ − Bᵀ` on `ℝ^ι`. -/
def dLap (μ : ℝ) (B : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ := μ • x - Bᵀ *ᵥ x

/-- One flow step `x ↦ x − dt (μ − Bᵀ) x`. -/
def dStep (μ dt : ℝ) (B : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ := x - dt • dLap μ B x

/-- `N` flow steps. -/
def dIter (μ dt : ℝ) (B : Matrix ι ι ℝ) (N : ℕ) (x : ι → ℝ) : ι → ℝ := (dStep μ dt B)^[N] x

variable {m : ι → ℝ} {μ : ℝ} {B : Matrix ι ι ℝ}

theorem sum_dLap (hrow : ∀ i, ∑ j, B i j = μ) (x : ι → ℝ) : ∑ i, dLap μ B x i = 0 := by
  simp only [dLap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, mulVec, dotProduct,
    transpose_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hrow, ← Finset.mul_sum]
  ring

theorem dLap_mass (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) : dLap μ B m = 0 := by
  funext i
  simp only [dLap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply, Pi.zero_apply]
  have : ∑ j, B j i * m j = ∑ j, m i * B i j := Finset.sum_congr rfl fun j _ => by linarith [hsa i j]
  rw [this, ← Finset.mul_sum, hrow]; ring

theorem dLap_add (x y : ι → ℝ) : dLap μ B (x + y) = dLap μ B x + dLap μ B y := by
  simp only [dLap, mulVec_add, smul_add]; abel

theorem dLap_smul (c : ℝ) (x : ι → ℝ) : dLap μ B (c • x) = c • dLap μ B x := by
  simp only [dLap, mulVec_smul, smul_sub, smul_comm c μ]

theorem sum_dIter (hrow : ∀ i, ∑ j, B i j = μ) (dt : ℝ) (N : ℕ) (x : ι → ℝ) :
    ∑ i, dIter μ dt B N x i = ∑ i, x i := by
  induction N with
  | zero => simp [dIter]
  | succ N ih =>
    rw [dIter, Function.iterate_succ_apply', ← dIter]
    simp only [dStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_dLap hrow, mul_zero, sub_zero, ih]

/-- The flow fixes the photon direction and moves only the rest: `flowᴺ (c m + y) = c m + flowᴺ y`. -/
theorem dStep_decomp (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (dt c : ℝ)
    (y : ι → ℝ) : dStep μ dt B (c • m + y) = c • m + dStep μ dt B y := by
  simp only [dStep, dLap_add, dLap_smul, dLap_mass hrow hsa, smul_zero, zero_add]
  abel

theorem dIter_decomp (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (dt c : ℝ) (N : ℕ)
    (y : ι → ℝ) : dIter μ dt B N (c • m + y) = c • m + dIter μ dt B N y := by
  induction N with
  | zero => simp [dIter]
  | succ N ih =>
    simp only [dIter, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, dStep_decomp hrow hsa]

theorem wip_self_nonneg (hm : ∀ i, 0 < m i) (x : ι → ℝ) : 0 ≤ wip m x x :=
  Finset.sum_nonneg fun i _ => div_nonneg (mul_self_nonneg _) (hm i).le

theorem coord_sq_le (hm : ∀ i, 0 < m i) (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ m i * wip m x x := by
  have h : x i * x i / m i ≤ wip m x x :=
    Finset.single_le_sum (f := fun j => x j * x j / m j) (fun j _ => div_nonneg (mul_self_nonneg _) (hm j).le)
      (Finset.mem_univ i)
  have := (hm i).ne'
  calc x i ^ 2 = m i * (x i * x i / m i) := by field_simp
    _ ≤ m i * wip m x x := mul_le_mul_of_nonneg_left h (hm i).le

/-- `‖Bᵀ x‖_W ≤ μ ‖x‖_W` (Cauchy–Schwarz with the weights `Bᵢⱼ`, and reversibility). -/
theorem wip_BT_le (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) (x : ι → ℝ) :
    wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) ≤ μ ^ 2 * wip m x x := by
  set z : ι → ℝ := fun j => x j / m j with hz
  have hBT : ∀ i, (Bᵀ *ᵥ x) i = m i * ∑ j, B i j * z j := by
    intro i
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := (hm j).ne'
    calc B j i * x j = (m j * B j i) * x j / m j := by field_simp
      _ = (m i * B i j) * x j / m j := by rw [hsa i j]
      _ = m i * (B i j * (x j / m j)) := by ring
  have hCS : ∀ i, (∑ j, B i j * z j) ^ 2 ≤ μ * ∑ j, B i j * z j ^ 2 := by
    intro i
    rw [← hrow i]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hB i j)
      (fun j _ => mul_nonneg (hB i j) (sq_nonneg _)) (fun j _ => by ring_nf; rfl)
  calc wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) = ∑ i, m i * (∑ j, B i j * z j) ^ 2 := by
        simp only [wip, hBT]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hm i).ne'
        field_simp
    _ ≤ ∑ i, m i * (μ * ∑ j, B i j * z j ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hCS i) (hm i).le
    _ = μ * ∑ j, z j ^ 2 * ∑ i, m i * B i j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = μ * ∑ j, z j ^ 2 * (m j * μ) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ∑ i, m i * B i j = ∑ i, m j * B j i from Finset.sum_congr rfl fun i _ => hsa i j,
          ← Finset.mul_sum, hrow]
    _ = μ ^ 2 * wip m x x := by
        simp only [wip, Finset.mul_sum, hz]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := (hm j).ne'
        field_simp

/-- `‖(μ − Bᵀ) x‖²_W ≤ 4 μ² ‖x‖²_W`. -/
theorem wip_dLap_le (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) (x : ι → ℝ) :
    wip m (dLap μ B x) (dLap μ B x) ≤ 4 * μ ^ 2 * wip m x x := by
  have hpt : wip m (dLap μ B x) (dLap μ B x) ≤ 2 * μ ^ 2 * wip m x x + 2 * wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) := by
    simp only [wip, dLap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have key : (μ * x i - (Bᵀ *ᵥ x) i) * (μ * x i - (Bᵀ *ᵥ x) i) ≤
        2 * μ ^ 2 * (x i * x i) + 2 * ((Bᵀ *ᵥ x) i * (Bᵀ *ᵥ x) i) := by
      nlinarith [sq_nonneg (μ * x i + (Bᵀ *ᵥ x) i)]
    calc _ ≤ (2 * μ ^ 2 * (x i * x i) + 2 * ((Bᵀ *ᵥ x) i * (Bᵀ *ᵥ x) i)) / m i :=
          div_le_div_of_nonneg_right key (hm i).le
      _ = _ := by ring
  nlinarith [wip_BT_le hm hB hrow hsa x]

/-- `‖x − dt v‖²_W = ‖x‖²_W − 2 dt ⟨x, v⟩_W + dt² ‖v‖²_W`. -/
theorem wip_sub_smul (x v : ι → ℝ) (dt : ℝ) :
    wip m (x - dt • v) (x - dt • v) = wip m x x - 2 * dt * wip m x v + dt ^ 2 * wip m v v := by
  simp only [wip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **One step contracts the photon-free part.** If `g ‖y‖²_W ≤ ⟨y, (μ − Bᵀ) y⟩_W` whenever `∑ y = 0`, then for
`∑ x = 0` and `dt ≥ 0`, `‖flow x‖²_W ≤ (1 − 2 dt g + 4 dt² μ²) ‖x‖²_W`. -/
theorem wip_dStep_le (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) {g : ℝ}
    (hgap : ∀ y : ι → ℝ, ∑ i, y i = 0 → g * wip m y y ≤ wip m y (dLap μ B y)) {dt : ℝ} (hdt : 0 ≤ dt)
    {x : ι → ℝ} (hx : ∑ i, x i = 0) :
    wip m (dStep μ dt B x) (dStep μ dt B x) ≤ (1 - 2 * dt * g + 4 * dt ^ 2 * μ ^ 2) * wip m x x := by
  rw [dStep, wip_sub_smul]
  have h1 := hgap x hx
  have h2 := wip_dLap_le hm hB hrow hsa x
  nlinarith [sq_nonneg dt, mul_le_mul_of_nonneg_left h1 hdt, mul_le_mul_of_nonneg_left h2 (sq_nonneg dt)]

theorem wip_dIter_le (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) {g : ℝ}
    (hgap : ∀ y : ι → ℝ, ∑ i, y i = 0 → g * wip m y y ≤ wip m y (dLap μ B y)) {dt : ℝ} (hdt : 0 ≤ dt)
    (hq : 0 ≤ 1 - 2 * dt * g + 4 * dt ^ 2 * μ ^ 2) {y : ι → ℝ} (hy : ∑ i, y i = 0) (N : ℕ) :
    wip m (dIter μ dt B N y) (dIter μ dt B N y) ≤ (1 - 2 * dt * g + 4 * dt ^ 2 * μ ^ 2) ^ N * wip m y y := by
  induction N with
  | zero => simp [dIter]
  | succ N ih =>
    rw [dIter, Function.iterate_succ_apply', ← dIter]
    have hs : ∑ i, dIter μ dt B N y i = 0 := by rw [sum_dIter hrow, hy]
    calc _ ≤ (1 - 2 * dt * g + 4 * dt ^ 2 * μ ^ 2) * wip m (dIter μ dt B N y) (dIter μ dt B N y) :=
          wip_dStep_le hm hB hrow hsa hgap hdt hs
      _ ≤ (1 - 2 * dt * g + 4 * dt ^ 2 * μ ^ 2) * ((1 - 2 * dt * g + 4 * dt ^ 2 * μ ^ 2) ^ N * wip m y y) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

/-- **The flow converges to the photon projection.** Under the hypotheses above, with a gap `0 < g ≤ 2μ` and the step
`dt = g / (4μ²)`, the flow from any `x` converges to `(∑ x / ∑ m) · m`. This is the clip of the photon at a level, as a
limit: what the flow keeps is the photon component, what it removes is the photon-free part. -/
theorem dIter_tendsto [Nonempty ι] (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) {g : ℝ}
    (hgap : ∀ y : ι → ℝ, ∑ i, y i = 0 → g * wip m y y ≤ wip m y (dLap μ B y)) (hg : 0 < g) (hg2 : g ≤ 2 * μ)
    (x : ι → ℝ) :
    Tendsto (fun N => dIter μ (g / (4 * μ ^ 2)) B N x) atTop (𝓝 (((∑ i, x i) / ∑ i, m i) • m)) := by
  have hμ : 0 < μ := by linarith
  have hM : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  set c := (∑ i, x i) / ∑ i, m i with hc
  set y := x - c • m with hydef
  have hy : ∑ i, y i = 0 := by
    have h1 : ∑ i, y i = ∑ i, x i - c * ∑ i, m i := by
      simp only [hydef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, hc, div_mul_cancel₀ _ hM.ne', sub_self]
  set dt := g / (4 * μ ^ 2) with hdt
  have hdt0 : 0 ≤ dt := by positivity
  set q := 1 - 2 * dt * g + 4 * dt ^ 2 * μ ^ 2 with hqdef
  have hqe : q = 1 - g ^ 2 / (4 * μ ^ 2) := by rw [hqdef, hdt]; field_simp; ring
  have hq0 : 0 ≤ q := by
    rw [hqe, sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hq1 : q < 1 := by
    have : 0 < g ^ 2 / (4 * μ ^ 2) := by positivity
    rw [hqe]; linarith
  have hx : x = c • m + y := by simp [hydef]
  have hdec : ∀ N, dIter μ dt B N x = c • m + dIter μ dt B N y := fun N => by
    conv_lhs => rw [hx]
    exact dIter_decomp hrow hsa dt c N y
  have hzero : Tendsto (fun N => dIter μ dt B N y) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hsq : Tendsto (fun N => (dIter μ dt B N y i) ^ 2) atTop (𝓝 0) := by
      have hlim : Tendsto (fun N : ℕ => m i * (q ^ N * wip m y y)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (wip m y y)).const_mul (m i)
        simpa using this
      refine squeeze_zero (fun N => sq_nonneg _) (fun N => ?_) hlim
      calc (dIter μ dt B N y i) ^ 2 ≤ m i * wip m (dIter μ dt B N y) (dIter μ dt B N y) := coord_sq_le hm _ i
        _ ≤ m i * (q ^ N * wip m y y) :=
            mul_le_mul_of_nonneg_left (wip_dIter_le hm hB hrow hsa hgap hdt0 hq0 hy N) (hm i).le
    have habs : Tendsto (fun N => |dIter μ dt B N y i|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    simpa using (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have := (tendsto_const_nhds (x := c • m)).add hzero
  simp only [add_zero] at this
  exact this.congr fun N => (hdec N).symm

/-- `⟨x, (μ − Bᵀ) x⟩_W` is the quadratic form of EsTower's `lap m μ B = (μ − B) W`. -/
theorem wip_dLap_eq_lap [DecidableEq ι] (x : ι → ℝ) : wip m x (dLap μ B x) = x ⬝ᵥ (RH.EsTower.lap m μ B *ᵥ x) := by
  set z : ι → ℝ := fun j => (m j)⁻¹ * x j with hz
  have hw : ∀ v : ι → ℝ, wip m x v = v ⬝ᵥ z := fun v => by
    simp only [wip, dotProduct, hz]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hd : (Matrix.diagonal fun j => (m j)⁻¹) *ᵥ x = z := by
    funext j; simp [Matrix.mulVec_diagonal, hz]
  rw [hw, RH.EsTower.lap, ← Matrix.mulVec_mulVec, hd]
  simp only [dLap, sub_dotProduct, smul_dotProduct, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul]
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

end HeckeLimit

/-! ## The clip as a limit at every Eichler level and every certified level -/

section LimitLevels
open Matrix Filter Topology RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : RH.EsTower.LevelData ι)

/-- At the cascade level of level data, the flow of the Hecke Laplacian at `ℓ` is the flow of the matrix `(ℓ + 1) − B_ℓᵀ`. -/
theorem flowIter_heckeLap_eq (ℓ : ℕ) (dt : ℝ) (N : ℕ) (x : ι → ℝ) :
    flowIter D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt N x = dIter ((ℓ : ℝ) + 1) dt (D.B ℓ) N x := by
  have hstep : flowStep D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt = dStep ((ℓ : ℝ) + 1) dt (D.B ℓ) := by
    funext y
    simp only [flowStep, dStep, heckeLap, dLap]
    rfl
  show (flowStep D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) dt)^[N] x = (dStep ((ℓ : ℝ) + 1) dt (D.B ℓ))^[N] x
  rw [hstep]
  rfl

omit [Nonempty ι] in
/-- With the Eichler correspondence, the gap `ℓ + 1 − 2√ℓ` of `lap_gap_of_eichler` in the form `⟨·, ·⟩_W`. -/
theorem gap_wip (hE : EichlerCorrespondence D.m D.B D.primes) {ℓ : ℕ} (hℓ : ℓ ∈ D.primes) :
    ∀ y : ι → ℝ, ∑ i, y i = 0 →
      ((ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ) * wip D.m y y ≤ wip D.m y (dLap ((ℓ : ℝ) + 1) (D.B ℓ) y) := by
  intro y hy
  rw [wip_dLap_eq_lap]
  have e : wip D.m y y = ∑ i, y i ^ 2 / D.m i := Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact lap_gap_of_eichler D.facts hE ℓ hℓ y hy

/-- **The Ricci-flow clip of the photon, as a limit, at every Eichler level.** At every Eichler–Shimura level with the
Eichler correspondence and every Hecke prime `ℓ`, the flow of the Hecke Laplacian with step `(ℓ + 1 − 2√ℓ)/(4(ℓ + 1)²)`
converges, from every `x`, to the photon component `(∑ x / ∑ m) · m`. -/
theorem heckeFlow_tendsto_photon (hE : EichlerCorrespondence D.m D.B D.primes) {ℓ : ℕ} (hℓ : ℓ ∈ D.primes)
    (x : ι → ℝ) :
    Tendsto (β := ι → ℝ) (fun N => flowIter D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ)
        (((ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ) / (4 * ((ℓ : ℝ) + 1) ^ 2)) N x) atTop
      (𝓝 (((∑ i, x i) / ∑ i, D.m i) • D.m)) := by
  simp only [flowIter_heckeLap_eq]
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (D.facts.primes_prime ℓ hℓ).1.two_le
  have hs : 1 < Real.sqrt ℓ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ℓ by linarith)
  have hg : 0 < (ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ := by
    nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hs)]
  have hg2 : (ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ ≤ 2 * ((ℓ : ℝ) + 1) := by
    have := Real.sqrt_nonneg (ℓ : ℝ); linarith
  exact dIter_tendsto D.facts.m_pos (D.facts.nonneg ℓ hℓ) (D.facts.rowSum ℓ hℓ) (D.facts.selfAdj ℓ hℓ)
    (gap_wip D hE hℓ) hg hg2 x

/-- The clip itself converges to the photon-free part `x − (∑ x / ∑ m) · m`, which is `B`-orthogonal to the photon. -/
theorem heckeClip_tendsto (hE : EichlerCorrespondence D.m D.B D.primes) {ℓ : ℕ} (hℓ : ℓ ∈ D.primes) (x : ι → ℝ) :
    Tendsto (β := ι → ℝ) (fun N => clip D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ)
        (((ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ) / (4 * ((ℓ : ℝ) + 1) ^ 2)) N x) atTop
      (𝓝 (x - ((∑ i, x i) / ∑ i, D.m i) • D.m)) :=
  (tendsto_const_nhds (x := x)).sub (heckeFlow_tendsto_photon D hE hℓ x)

/-- **The same at every certified level, with no assumption.** For a Brandt certificate `c` good at `q` and a good
Ramanujan certificate, the Hecke flow at `ℓ = 2` with step `(3 − 2√2)/36` converges from every `x` to the photon component
`(∑ x / ∑ m) · m`: the level-167 photon clip, at each of the 58 certified levels `11 ≤ q ≤ 293`, in the level's own form. -/
theorem heckeFlow_tendsto_photon_cert {n q : ℕ} (c : RH.FillM8.BrandtCert n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hg : c.Good q) (r : RH.FillM8.RamCert n) (hr : r.Good c) (x : Fin n → ℝ) :
    Tendsto (β := Fin n → ℝ) (fun N => flowIter (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2)
        ((3 - 2 * Real.sqrt 2) / 36) N x) atTop
      (𝓝 (((∑ i, x i) / ∑ i, (c.toLevelData hq hq2 hg).m i) • (c.toLevelData hq hq2 hg).m)) := by
  have := c.nonempty hq hg
  set D := c.toLevelData hq hq2 hg
  have hgap : ∀ y : Fin n → ℝ, ∑ i, y i = 0 →
      (((2 : ℕ) : ℝ) + 1 - 2 * Real.sqrt ((2 : ℕ) : ℝ)) * wip D.m y y ≤
        wip D.m y (dLap (((2 : ℕ) : ℝ) + 1) (D.B 2) y) := by
    intro y hy
    rw [wip_dLap_eq_lap]
    have e : wip D.m y y = ∑ i, y i ^ 2 / D.m i := Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact RH.FillM8.BrandtCert.lap_gap_two c hq hq2 hg r hr y hy
  have h2 : (2 : ℕ) ∈ D.primes := Set.mem_singleton 2
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hpos : 0 < ((2 : ℕ) : ℝ) + 1 - 2 * Real.sqrt ((2 : ℕ) : ℝ) := by push_cast; nlinarith
  have hle : ((2 : ℕ) : ℝ) + 1 - 2 * Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 * (((2 : ℕ) : ℝ) + 1) := by push_cast; nlinarith
  have hdt : ((3 - 2 * Real.sqrt 2) / 36 : ℝ) =
      (((2 : ℕ) : ℝ) + 1 - 2 * Real.sqrt ((2 : ℕ) : ℝ)) / (4 * (((2 : ℕ) : ℝ) + 1) ^ 2) := by push_cast; ring
  have key := dIter_tendsto D.facts.m_pos (D.facts.nonneg 2 h2) (D.facts.rowSum 2 h2) (D.facts.selfAdj 2 h2)
    hgap hpos hle x
  rw [hdt]
  refine key.congr fun N => ?_
  exact (flowIter_heckeLap_eq D 2 _ N x).symm

end LimitLevels

/-! ## The sharp rate: Ramanujan on both sides, the norm bound, and the step `1/4`

Ramanujan (`|ν| ≤ b` for the eigenvalues of `B` off the photon) bounds the form of `Bᵀ` on both sides,
`|⟨x, Bᵀx⟩_W| ≤ b ‖x‖²_W` on sum-zero `x` (the sealed `lap_gap`, applied to `B` and to `−B`); polarization turns this
into `‖Bᵀx‖_W ≤ b ‖x‖_W`; so a flow step contracts the photon-free part by `|1 − dt μ| + dt b`. At `ℓ = 2` and the step
`1/4` of the thesis's flow this is `(1 + 2√2)/4 < 1`. -/

section SharpRate
open Matrix Filter Topology
variable {ι : Type} [Fintype ι]
variable {m : ι → ℝ} {μ : ℝ} {B : Matrix ι ι ℝ}

theorem wip_comm (x y : ι → ℝ) : wip m x y = wip m y x :=
  Finset.sum_congr rfl fun i _ => by ring

theorem wip_add_left (x y z : ι → ℝ) : wip m (x + y) z = wip m x z + wip m y z := by
  simp only [wip, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem wip_add_right (x y z : ι → ℝ) : wip m x (y + z) = wip m x y + wip m x z := by
  rw [wip_comm, wip_add_left, wip_comm y, wip_comm z]

theorem wip_smul_left (c : ℝ) (x y : ι → ℝ) : wip m (c • x) y = c * wip m x y := by
  simp only [wip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

theorem wip_smul_right (c : ℝ) (x y : ι → ℝ) : wip m x (c • y) = c * wip m x y := by
  rw [wip_comm, wip_smul_left, wip_comm]

theorem wip_neg_left (x y : ι → ℝ) : wip m (-x) y = - wip m x y := by
  rw [show -x = (-1 : ℝ) • x by simp, wip_smul_left]; ring

theorem wip_neg_right (x y : ι → ℝ) : wip m x (-y) = - wip m x y := by
  rw [wip_comm, wip_neg_left, wip_comm]

/-- `Bᵀ` is self-adjoint for `⟨·, ·⟩_W` (reversibility `mᵢ Bᵢⱼ = mⱼ Bⱼᵢ`). -/
theorem wip_BT_symm (hm : ∀ i, 0 < m i) (hsa : ∀ i j, m i * B i j = m j * B j i) (x y : ι → ℝ) :
    wip m (Bᵀ *ᵥ x) y = wip m x (Bᵀ *ᵥ y) := by
  simp only [wip, mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hi := (hm i).ne'
  have hj := (hm j).ne'
  rw [div_eq_div_iff hi hj]
  have := hsa i j
  calc B j i * x j * y i * m j = (m j * B j i) * x j * y i := by ring
    _ = (m i * B i j) * x j * y i := by rw [this]
    _ = x j * (B i j * y i) * m i := by ring

/-- `Bᵀ` keeps the coordinate sum zero. -/
theorem sum_BT (hrow : ∀ i, ∑ j, B i j = μ) {x : ι → ℝ} (hx : ∑ i, x i = 0) : ∑ i, (Bᵀ *ᵥ x) i = 0 := by
  have h := sum_dLap hrow x
  simp only [dLap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
    mul_zero, zero_sub, neg_eq_zero] at h
  exact h

theorem wip_dLap_split (x : ι → ℝ) : wip m x (dLap μ B x) = μ * wip m x x - wip m x (Bᵀ *ᵥ x) := by
  simp only [dLap, sub_eq_add_neg, wip_add_right, wip_smul_right, wip_neg_right]

/-- **Ramanujan, on both sides, as a form bound.** If every eigenvalue `ν` of `B` on a mass-orthogonal eigenvector has
`|ν| ≤ b`, then `|⟨x, Bᵀx⟩_W| ≤ b ‖x‖²_W` for every `x` with coordinate sum zero. -/
theorem form_BT_bound [DecidableEq ι] (hm : ∀ i, 0 < m i) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) {b : ℝ}
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → |ν| ≤ b) {x : ι → ℝ}
    (hx : ∑ i, x i = 0) : |wip m x (Bᵀ *ᵥ x)| ≤ b * wip m x x := by
  have e : ∑ i, x i ^ 2 / m i = wip m x x := Finset.sum_congr rfl fun i _ => by ring
  have up := RH.EsTower.lap_gap m hm B μ hrow hsa b hb x hx
  rw [e, ← wip_dLap_eq_lap, wip_dLap_split] at up
  have hrow' : ∀ i, ∑ j, (-B) i j = -μ := fun i => by simp [Finset.sum_neg_distrib, hrow i]
  have hsa' : ∀ i j, m i * (-B) i j = m j * (-B) j i := fun i j => by simp [hsa i j]
  have hb' : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → (-B) *ᵥ v = ν • v → |ν| ≤ b := by
    intro v ν h1 h2 h3
    have : B *ᵥ v = (-ν) • v := by
      rw [neg_smul, ← h3, Matrix.neg_mulVec, neg_neg]
    simpa using hb v (-ν) h1 h2 this
  have lo := RH.EsTower.lap_gap m hm (-B) (-μ) hrow' hsa' b hb' x hx
  rw [e, ← wip_dLap_eq_lap, wip_dLap_split, Matrix.transpose_neg, Matrix.neg_mulVec, wip_neg_right] at lo
  rw [abs_le]; constructor <;> linarith

/-- **Polarization: the form bound gives the norm bound.** If `Bᵀ` is `W`-self-adjoint, keeps sum zero, and
`|⟨z, Bᵀz⟩_W| ≤ b ‖z‖²_W` for sum-zero `z`, with `b > 0`, then `‖Bᵀx‖²_W ≤ b² ‖x‖²_W` for sum-zero `x`. -/
theorem wip_BT_sq_le (hm : ∀ i, 0 < m i) (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i)
    {b : ℝ} (hb0 : 0 < b) (hform : ∀ z : ι → ℝ, ∑ i, z i = 0 → |wip m z (Bᵀ *ᵥ z)| ≤ b * wip m z z)
    {x : ι → ℝ} (hx : ∑ i, x i = 0) : wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) ≤ b ^ 2 * wip m x x := by
  set y : ι → ℝ := (1 / b) • (Bᵀ *ᵥ x) with hy
  have hy0 : ∑ i, y i = 0 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_BT hrow hx, mul_zero]
  have hu : ∑ i, (x + y) i = 0 := by simp [Finset.sum_add_distrib, hx, hy0]
  have hw : ∑ i, (x - y) i = 0 := by simp [Finset.sum_sub_distrib, hx, hy0]
  have f1 := (abs_le.mp (hform _ hu)).2
  have f2 := (abs_le.mp (hform _ hw)).1
  set a := wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x)
  set c := wip m x x
  have hTy : Bᵀ *ᵥ y = (1 / b) • (Bᵀ *ᵥ (Bᵀ *ᵥ x)) := by rw [hy, Matrix.mulVec_smul]
  have hxy : wip m x (Bᵀ *ᵥ y) = (1 / b) * a := by
    rw [← wip_BT_symm hm hsa, hy, wip_smul_right]
  have hyx : wip m y (Bᵀ *ᵥ x) = (1 / b) * a := by rw [hy, wip_smul_left]
  have hyy : wip m y y = (1 / b) ^ 2 * a := by rw [hy, wip_smul_left, wip_smul_right]; ring
  have hyTy : wip m y (Bᵀ *ᵥ y) = (1 / b) * wip m y (Bᵀ *ᵥ (Bᵀ *ᵥ x)) := by rw [hTy, wip_smul_right]
  have hxy' : wip m x y = (1 / b) * wip m x (Bᵀ *ᵥ x) := by rw [hy, wip_smul_right]
  have eu : wip m (x + y) (Bᵀ *ᵥ (x + y)) =
      wip m x (Bᵀ *ᵥ x) + wip m x (Bᵀ *ᵥ y) + wip m y (Bᵀ *ᵥ x) + wip m y (Bᵀ *ᵥ y) := by
    rw [Matrix.mulVec_add, wip_add_left, wip_add_right, wip_add_right]; ring
  have ew : wip m (x - y) (Bᵀ *ᵥ (x - y)) =
      wip m x (Bᵀ *ᵥ x) - wip m x (Bᵀ *ᵥ y) - wip m y (Bᵀ *ᵥ x) + wip m y (Bᵀ *ᵥ y) := by
    rw [sub_eq_add_neg x y, Matrix.mulVec_add, Matrix.mulVec_neg, wip_add_left, wip_add_right, wip_add_right,
      wip_neg_left, wip_neg_left, wip_neg_right, wip_neg_right]; ring
  have nu : wip m (x + y) (x + y) = c + 2 * wip m x y + wip m y y := by
    rw [wip_add_left, wip_add_right, wip_add_right, wip_comm y x]; ring
  have nw : wip m (x - y) (x - y) = c - 2 * wip m x y + wip m y y := by
    rw [sub_eq_add_neg x y, wip_add_left, wip_add_right, wip_add_right, wip_neg_left, wip_neg_right,
      wip_neg_right, wip_neg_left, wip_comm y x]; ring
  rw [eu, hxy, hyx] at f1
  rw [ew, hxy, hyx] at f2
  rw [nu, hyy] at f1
  rw [nw, hyy] at f2
  have key : 4 * ((1 / b) * a) ≤ b * (2 * c + 2 * ((1 / b) ^ 2 * a)) := by nlinarith
  have hbt : b * (1 / b) = 1 := by field_simp
  have hbt2 : b * (1 / b) ^ 2 = 1 / b := by rw [pow_two, ← mul_assoc, hbt, one_mul]
  have e1 : b * (2 * c + 2 * ((1 / b) ^ 2 * a)) = 2 * (b * c) + 2 * ((1 / b) * a) := by
    linear_combination (2 * a) * hbt2
  have h3 : (1 / b) * a ≤ b * c := by linarith
  have ea : a = b * ((1 / b) * a) := by rw [← mul_assoc, hbt, one_mul]
  calc a = b * ((1 / b) * a) := ea
    _ ≤ b * (b * c) := mul_le_mul_of_nonneg_left h3 hb0.le
    _ = b ^ 2 * c := by ring

/-- **One step of the flow, with Ramanujan.** If `|⟨x, Bᵀx⟩_W| ≤ b ‖x‖²_W` and `‖Bᵀx‖²_W ≤ b² ‖x‖²_W`, then for `dt ≥ 0`
the step `x ↦ x − dt (μ − Bᵀ) x` has `‖·‖²_W ≤ (|1 − dt μ| + dt b)² ‖x‖²_W`. -/
theorem wip_dStep_le_ram {dt b : ℝ} (hdt : 0 ≤ dt) {x : ι → ℝ}
    (hform : |wip m x (Bᵀ *ᵥ x)| ≤ b * wip m x x) (hnorm : wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) ≤ b ^ 2 * wip m x x) :
    wip m (dStep μ dt B x) (dStep μ dt B x) ≤ (|1 - dt * μ| + dt * b) ^ 2 * wip m x x := by
  have hd : dStep μ dt B x = (1 - dt * μ) • x + dt • (Bᵀ *ᵥ x) := by
    funext i; simp only [dStep, dLap, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  set a := 1 - dt * μ
  have hexp : wip m (a • x + dt • (Bᵀ *ᵥ x)) (a • x + dt • (Bᵀ *ᵥ x)) =
      a ^ 2 * wip m x x + 2 * (dt * (a * wip m x (Bᵀ *ᵥ x))) + dt ^ 2 * wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) := by
    simp only [wip_add_left, wip_add_right, wip_smul_left, wip_smul_right]
    rw [wip_comm (Bᵀ *ᵥ x) x]; ring
  rw [hd, hexp]
  have h1 : a * wip m x (Bᵀ *ᵥ x) ≤ |a| * (b * wip m x x) := by
    calc a * wip m x (Bᵀ *ᵥ x) ≤ |a * wip m x (Bᵀ *ᵥ x)| := le_abs_self _
      _ = |a| * |wip m x (Bᵀ *ᵥ x)| := abs_mul _ _
      _ ≤ |a| * (b * wip m x x) := mul_le_mul_of_nonneg_left hform (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hnorm (sq_nonneg dt)
  have h4 := mul_le_mul_of_nonneg_left h1 hdt
  have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
  calc a ^ 2 * wip m x x + 2 * (dt * (a * wip m x (Bᵀ *ᵥ x))) + dt ^ 2 * wip m (Bᵀ *ᵥ x) (Bᵀ *ᵥ x)
      ≤ a ^ 2 * wip m x x + 2 * (dt * (|a| * (b * wip m x x))) + dt ^ 2 * (b ^ 2 * wip m x x) := by linarith
    _ = (|a| + dt * b) ^ 2 * wip m x x := by rw [add_sq, hsq]; ring

/-- **Convergence from a one-step contraction.** If one step multiplies `‖·‖²_W` of every sum-zero vector by at most
`q ∈ [0, 1)`, then the flow from `x` converges to `(∑ x / ∑ m) · m`, and the photon-free part after `N` steps has
`‖·‖²_W ≤ qᴺ ‖x − (∑ x / ∑ m) · m‖²_W`. -/
theorem dIter_tendsto_of_step [Nonempty ι] (hm : ∀ i, 0 < m i) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) {dt q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ y : ι → ℝ, ∑ i, y i = 0 → wip m (dStep μ dt B y) (dStep μ dt B y) ≤ q * wip m y y)
    (x : ι → ℝ) :
    Tendsto (fun N => dIter μ dt B N x) atTop (𝓝 (((∑ i, x i) / ∑ i, m i) • m)) ∧
      ∀ N, wip m (dIter μ dt B N x - ((∑ i, x i) / ∑ i, m i) • m) (dIter μ dt B N x - ((∑ i, x i) / ∑ i, m i) • m)
        ≤ q ^ N * wip m (x - ((∑ i, x i) / ∑ i, m i) • m) (x - ((∑ i, x i) / ∑ i, m i) • m) := by
  have hM : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  set c := (∑ i, x i) / ∑ i, m i with hc
  set y := x - c • m with hydef
  have hy : ∑ i, y i = 0 := by
    have h1 : ∑ i, y i = ∑ i, x i - c * ∑ i, m i := by
      simp only [hydef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, hc, div_mul_cancel₀ _ hM.ne', sub_self]
  have hx : x = c • m + y := by simp [hydef]
  have hdec : ∀ N, dIter μ dt B N x = c • m + dIter μ dt B N y := fun N => by
    conv_lhs => rw [hx]
    exact dIter_decomp hrow hsa dt c N y
  have hrate : ∀ N, wip m (dIter μ dt B N y) (dIter μ dt B N y) ≤ q ^ N * wip m y y := by
    intro N
    induction N with
    | zero => simp [dIter]
    | succ N ih =>
      rw [dIter, Function.iterate_succ_apply', ← dIter]
      have hs : ∑ i, dIter μ dt B N y i = 0 := by rw [sum_dIter hrow, hy]
      calc _ ≤ q * wip m (dIter μ dt B N y) (dIter μ dt B N y) := hstep _ hs
        _ ≤ q * (q ^ N * wip m y y) := mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by ring
  have hsub : ∀ N, dIter μ dt B N x - c • m = dIter μ dt B N y := fun N => by rw [hdec]; abel
  refine ⟨?_, fun N => by rw [hsub]; exact hrate N⟩
  have hzero : Tendsto (fun N => dIter μ dt B N y) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hsq : Tendsto (fun N => (dIter μ dt B N y i) ^ 2) atTop (𝓝 0) := by
      have hlim : Tendsto (fun N : ℕ => m i * (q ^ N * wip m y y)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (wip m y y)).const_mul (m i)
        simpa using this
      refine squeeze_zero (fun N => sq_nonneg _) (fun N => ?_) hlim
      calc (dIter μ dt B N y i) ^ 2 ≤ m i * wip m (dIter μ dt B N y) (dIter μ dt B N y) := coord_sq_le hm _ i
        _ ≤ m i * (q ^ N * wip m y y) := mul_le_mul_of_nonneg_left (hrate N) (hm i).le
    have habs : Tendsto (fun N => |dIter μ dt B N y i|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    simpa using (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have := (tendsto_const_nhds (x := c • m)).add hzero
  simp only [add_zero] at this
  exact this.congr fun N => (hdec N).symm

/-- **The flow at a Ramanujan rate.** With row sums `μ`, reversibility and Ramanujan `|ν| ≤ b` (`b > 0`) off the photon,
a step `dt ≥ 0` with `ρ = |1 − dt μ| + dt b < 1` gives convergence from every `x` to `(∑ x / ∑ m) · m`, the photon-free part
shrinking in `‖·‖_W` by at least `ρ` per step. -/
theorem ramFlow_tendsto [DecidableEq ι] [Nonempty ι] (hm : ∀ i, 0 < m i) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) {b dt : ℝ} (hb0 : 0 < b)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → |ν| ≤ b) (hdt : 0 ≤ dt)
    (hρ : |1 - dt * μ| + dt * b < 1) (x : ι → ℝ) :
    Tendsto (fun N => dIter μ dt B N x) atTop (𝓝 (((∑ i, x i) / ∑ i, m i) • m)) ∧
      ∀ N, wip m (dIter μ dt B N x - ((∑ i, x i) / ∑ i, m i) • m)
          (dIter μ dt B N x - ((∑ i, x i) / ∑ i, m i) • m)
        ≤ ((|1 - dt * μ| + dt * b) ^ 2) ^ N *
          wip m (x - ((∑ i, x i) / ∑ i, m i) • m) (x - ((∑ i, x i) / ∑ i, m i) • m) := by
  have hform : ∀ z : ι → ℝ, ∑ i, z i = 0 → |wip m z (Bᵀ *ᵥ z)| ≤ b * wip m z z :=
    fun z hz => form_BT_bound hm hrow hsa hb hz
  have hstep : ∀ y : ι → ℝ, ∑ i, y i = 0 →
      wip m (dStep μ dt B y) (dStep μ dt B y) ≤ (|1 - dt * μ| + dt * b) ^ 2 * wip m y y :=
    fun y hy => wip_dStep_le_ram hdt (hform y hy) (wip_BT_sq_le hm hrow hsa hb0 hform hy)
  have h0 : 0 ≤ |1 - dt * μ| + dt * b := by positivity
  have hq1 : (|1 - dt * μ| + dt * b) ^ 2 < 1 := by nlinarith
  exact dIter_tendsto_of_step hm hrow hsa (sq_nonneg _) hq1 hstep x

/-- **The step-1/4 flow, at the sharp rate.** With row sums `3`, reversibility and Ramanujan `|ν| ≤ 2√2` off the photon,
the flow `x ↦ x − ¼ (3 − Bᵀ) x = (x + Bᵀx)/4` converges from every `x` to `(∑ x / ∑ m) · m`, and the photon-free part
shrinks in `‖·‖_W` by at least `(1 + 2√2)/4` per step. -/
theorem quarterFlow_tendsto [DecidableEq ι] [Nonempty ι] (hm : ∀ i, 0 < m i) (hrow : ∀ i, ∑ j, B i j = 3)
    (hsa : ∀ i j, m i * B i j = m j * B j i)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → |ν| ≤ 2 * Real.sqrt 2) (x : ι → ℝ) :
    Tendsto (fun N => dIter 3 (1 / 4) B N x) atTop (𝓝 (((∑ i, x i) / ∑ i, m i) • m)) ∧
      ∀ N, wip m (dIter 3 (1 / 4) B N x - ((∑ i, x i) / ∑ i, m i) • m)
          (dIter 3 (1 / 4) B N x - ((∑ i, x i) / ∑ i, m i) • m)
        ≤ (((1 + 2 * Real.sqrt 2) / 4) ^ 2) ^ N *
          wip m (x - ((∑ i, x i) / ∑ i, m i) • m) (x - ((∑ i, x i) / ∑ i, m i) • m) := by
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hρ : |1 - 1 / 4 * (3 : ℝ)| + 1 / 4 * (2 * Real.sqrt 2) = (1 + 2 * Real.sqrt 2) / 4 := by
    rw [show (1 : ℝ) - 1 / 4 * 3 = 1 / 4 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; ring
  have key := ramFlow_tendsto (μ := 3) (dt := 1 / 4) hm hrow hsa (by positivity) hb (by norm_num)
    (by rw [hρ]; nlinarith) x
  rw [hρ] at key
  exact key

end SharpRate

/-! ## The step-1/4 flow at every certified level, and the step `1/(ℓ + 1)` at every Eichler level -/

section SharpLevels
open Matrix Filter Topology RH.EsTower

/-- **The step-1/4 flow at every certified level.** For a Brandt certificate `c` good at `q` with a good Ramanujan
certificate, the Hecke flow at `ℓ = 2` with the step `1/4` converges from every `x` to the photon component, and its
photon-free part shrinks by `(1 + 2√2)/4` per step in `‖·‖_W`: the clip of the photon that the Brandt–Banach door's `horth`
reads, as a limit with a rate, at each certified level. -/
theorem quarterFlow_tendsto_cert {n q : ℕ} (c : RH.FillM8.BrandtCert n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hg : c.Good q) (r : RH.FillM8.RamCert n) (hr : r.Good c) (x : Fin n → ℝ) :
    Tendsto (β := Fin n → ℝ) (fun N => flowIter (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2)
        (1 / 4) N x) atTop
      (𝓝 (((∑ i, x i) / ∑ i, (c.toLevelData hq hq2 hg).m i) • (c.toLevelData hq hq2 hg).m)) ∧
    ∀ N, wip (c.toLevelData hq hq2 hg).m
        (@id (Fin n → ℝ) (flowIter (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2) (1 / 4) N x) -
          ((∑ i, x i) / ∑ i, (c.toLevelData hq hq2 hg).m i) • (c.toLevelData hq hq2 hg).m)
        (@id (Fin n → ℝ) (flowIter (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2) (1 / 4) N x) -
          ((∑ i, x i) / ∑ i, (c.toLevelData hq hq2 hg).m i) • (c.toLevelData hq hq2 hg).m)
      ≤ (((1 + 2 * Real.sqrt 2) / 4) ^ 2) ^ N *
        wip (c.toLevelData hq hq2 hg).m (x - ((∑ i, x i) / ∑ i, (c.toLevelData hq hq2 hg).m i) • (c.toLevelData hq hq2 hg).m)
          (x - ((∑ i, x i) / ∑ i, (c.toLevelData hq hq2 hg).m i) • (c.toLevelData hq hq2 hg).m) := by
  have := c.nonempty hq hg
  set D := c.toLevelData hq hq2 hg
  have h2 : (2 : ℕ) ∈ D.primes := Set.mem_singleton 2
  have hrow : ∀ i, ∑ j, D.B 2 i j = 3 := fun i => by rw [D.facts.rowSum 2 h2 i]; norm_num
  have hb : ∀ (v : Fin n → ℝ) (ν : ℝ), v ≠ 0 → D.m ⬝ᵥ v = 0 → D.B 2 *ᵥ v = ν • v → |ν| ≤ 2 * Real.sqrt 2 :=
    fun v ν h1 h2' h3 => RH.FillM8.BrandtCert.ramanujan_abs c hg r hr v ν h3 h2' h1
  have key := quarterFlow_tendsto D.facts.m_pos hrow (D.facts.selfAdj 2 h2) hb x
  have heq : ∀ N, @id (Fin n → ℝ) (flowIter (c.cascadeLevel hq hq2 hg) (heckeLap (c.cascadeLevel hq hq2 hg) 2)
      (1 / 4) N x) = dIter 3 (1 / 4) (D.B 2) N x := fun N => by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num]
    exact flowIter_heckeLap_eq D 2 (1 / 4) N x
  refine ⟨key.1.congr fun N => (heq N).symm, fun N => ?_⟩
  rw [heq N]
  exact key.2 N

/-- **The Ramanujan-rate flow at every Eichler level.** At every Eichler–Shimura level with the Eichler correspondence
and every Hecke prime `ℓ`, the Hecke flow with step `1/(ℓ + 1)` (one step is `x ↦ Bᵀx/(ℓ + 1)`) converges from every `x`
to the photon component, the photon-free part shrinking in `‖·‖_W` by at least `2√ℓ/(ℓ + 1)` per step. -/
theorem ramFlow_tendsto_eichler {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : RH.EsTower.LevelData ι)
    (hE : EichlerCorrespondence D.m D.B D.primes) {ℓ : ℕ} (hℓ : ℓ ∈ D.primes) (x : ι → ℝ) :
    Tendsto (β := ι → ℝ) (fun N => flowIter D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) (1 / ((ℓ : ℝ) + 1)) N x)
        atTop (𝓝 (((∑ i, x i) / ∑ i, D.m i) • D.m)) ∧
    ∀ N, wip D.m (@id (ι → ℝ) (flowIter D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) (1 / ((ℓ : ℝ) + 1)) N x) -
          ((∑ i, x i) / ∑ i, D.m i) • D.m)
        (@id (ι → ℝ) (flowIter D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) (1 / ((ℓ : ℝ) + 1)) N x) -
          ((∑ i, x i) / ∑ i, D.m i) • D.m)
      ≤ ((2 * Real.sqrt ℓ / ((ℓ : ℝ) + 1)) ^ 2) ^ N *
        wip D.m (x - ((∑ i, x i) / ∑ i, D.m i) • D.m) (x - ((∑ i, x i) / ∑ i, D.m i) • D.m) := by
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (D.facts.primes_prime ℓ hℓ).1.two_le
  have hs : 1 < Real.sqrt ℓ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ℓ by linarith)
  have hl : 0 < (ℓ : ℝ) + 1 := by linarith
  have hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → D.m ⬝ᵥ v = 0 → D.B ℓ *ᵥ v = ν • v → |ν| ≤ 2 * Real.sqrt ℓ :=
    fun v ν h1 h2' h3 => ramanujan_of_eichler D.facts hE ℓ hℓ v ν h1 h2' h3
  have hρ : |1 - 1 / ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1)| + 1 / ((ℓ : ℝ) + 1) * (2 * Real.sqrt ℓ) =
      2 * Real.sqrt ℓ / ((ℓ : ℝ) + 1) := by
    rw [show (1 : ℝ) - 1 / ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) = 0 by field_simp; ring, abs_zero]; ring
  have hlt : 2 * Real.sqrt ℓ / ((ℓ : ℝ) + 1) < 1 := by
    rw [div_lt_one hl]; nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hs)]
  have key := ramFlow_tendsto (b := 2 * Real.sqrt ℓ) (dt := 1 / ((ℓ : ℝ) + 1)) D.facts.m_pos (D.facts.rowSum ℓ hℓ)
    (D.facts.selfAdj ℓ hℓ) (by positivity) hb (by positivity) (by rw [hρ]; exact hlt) x
  rw [hρ] at key
  have heq : ∀ N, @id (ι → ℝ) (flowIter D.toCascadeLevel (heckeLap D.toCascadeLevel ℓ) (1 / ((ℓ : ℝ) + 1)) N x) =
      dIter ((ℓ : ℝ) + 1) (1 / ((ℓ : ℝ) + 1)) (D.B ℓ) N x := fun N => flowIter_heckeLap_eq D ℓ _ N x
  refine ⟨key.1.congr fun N => (heq N).symm, fun N => ?_⟩
  rw [heq N]
  exact key.2 N

end SharpLevels

/-! ## `RicciClip`'s level-167 flow is Euclidean, and its remainder is not photon-orthogonal for `level167` -/

section Euclid167
open RH.Thesis.RicciClip RH.Thesis.SpectralBridge
open scoped InnerProductSpace

/-- `RicciClip`'s flow `x ↦ x − dt H₁₆₇ x` keeps the Euclidean pairing with its photon `1/wᵢ`. -/
theorem euclidFlow_inner_photon (dt : ℝ) (N : ℕ) (x : Vec 15) :
    ⟪RH.Thesis.RicciClip.flowIter dt H167 N x, photonEuclid⟫_ℝ = ⟪x, photonEuclid⟫_ℝ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [RH.Thesis.RicciClip.flowIter_succ, flowMap, inner_sub_left, real_inner_smul_left,
      H167_isSymmetric, H167_photonEuclid, inner_zero_right, mul_zero, sub_zero, ih]

/-- The vector `2e₀ − e₁` on the 15 classes at level 167. -/
def rVec : Fin 15 → ℝ := fun i => if i = 0 then 2 else if i = 1 then -1 else 0

/-- `2e₀ − e₁` is Euclidean-orthogonal to `RicciClip`'s photon `1/wᵢ` (`w₀ = 2`, `w₁ = 1`). -/
theorem rVec_inner_photon : ⟪(WithLp.toLp 2 rVec : Vec 15), photonEuclid⟫_ℝ = 0 := by
  simp [photonEuclid, PiLp.inner_apply, rVec, photonVec, Fin.sum_univ_succ, RH.Thesis.BrandtData.eichlerWeights]

/-- `2e₀ − e₁` pairs with the photon of the cascade level `level167` to `83`. -/
theorem level167_B_rVec : RH.CascadeBridge.level167.B rVec RH.CascadeBridge.level167.H = 83 := by
  show RH.NaturalHodge.L167.BH rVec RH.NaturalHodge.L167.massR = 83
  rw [RH.NaturalHodge.L167.BH_mass_right]
  simp [rVec, Fin.sum_univ_succ]
  norm_num

/-- **`RicciClip`'s level-167 clip does not give `horth` for `level167`.** For every step `dt` in its window, the
Euclidean flow `x ↦ x − dt H₁₆₇ x` from `2e₀ − e₁` tends to `0`, so that clip leaves all of `2e₀ − e₁` as its photon-free part;
yet `2e₀ − e₁` pairs with `level167`'s photon to `83 ≠ 0`. The clip that meets `horth` is the flow of the level's own
Hecke Laplacian (`B_heckeClip_H`), which is `B`-self-adjoint; `H₁₆₇` is self-adjoint for the Euclidean product. -/
theorem euclidClip_not_horth_167 (hn : Module.finrank ℝ (Vec 15) = 15) (dt : ℝ)
    (hwin : ∀ i, H167_isSymmetric.eigenvalues hn i ≠ 0 → |1 - dt * H167_isSymmetric.eigenvalues hn i| < 1) :
    Filter.Tendsto (fun N => RH.Thesis.RicciClip.flowIter dt H167 N (WithLp.toLp 2 rVec)) Filter.atTop (nhds 0) ∧
      RH.CascadeBridge.level167.B rVec RH.CascadeBridge.level167.H ≠ 0 := by
  refine ⟨?_, by rw [level167_B_rVec]; norm_num⟩
  obtain ⟨c, hc⟩ := flow_clips_to_photon_167 hn dt hwin (WithLp.toLp 2 rVec)
  have hlim := Filter.Tendsto.inner (𝕜 := ℝ) hc (tendsto_const_nhds (x := photonEuclid))
  have h0 : (fun N => ⟪RH.Thesis.RicciClip.flowIter dt H167 N (WithLp.toLp 2 rVec), photonEuclid⟫_ℝ) = fun _ => 0 :=
    funext fun N => by rw [euclidFlow_inner_photon, rVec_inner_photon]
  rw [h0] at hlim
  have hzero : ⟪c • photonEuclid, photonEuclid⟫_ℝ = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hzero
  have hph : ‖photonEuclid‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr photonEuclid_ne_zero)
  have hc0 : c = 0 := (mul_eq_zero.mp hzero).resolve_right hph
  simpa [hc0] using hc

end Euclid167

end RH.RicciHorth

#print axioms RH.RicciHorth.B_clip_H
#print axioms RH.RicciHorth.B_frickeClip_H
#print axioms RH.RicciHorth.rh_of_brandt_banach_clip
#print axioms RH.RicciHorth.rh_of_brandt_banach_heckeClip
#print axioms RH.RicciHorth.heckeClip_gap
#print axioms RH.RicciHorth.euclidClip_not_horth_167
#print axioms RH.RicciHorth.heckeClip_gap_cert

-- The certified-level gap on the clip, instantiated at three of the 58 certified levels (11 ≤ q ≤ 293).
open RH.FillM8 in
example (dt : ℝ) (N : ℕ) (x : Fin _ → ℝ) := RH.RicciHorth.heckeClip_gap_cert c23 (by norm_num) (by norm_num) good23 r23
  ram23_vendored dt N x
open RH.FillM8 in
example (dt : ℝ) (N : ℕ) (x : Fin _ → ℝ) := RH.RicciHorth.heckeClip_gap_cert c167 (by norm_num) (by norm_num) good167 r167
  ram167_vendored dt N x
open RH.FillM8 in
example (dt : ℝ) (N : ℕ) (x : Fin _ → ℝ) := RH.RicciHorth.heckeClip_gap_cert c293 (by norm_num) (by norm_num) good293 r293
  ram293_vendored dt N x
#print axioms RH.RicciHorth.dIter_tendsto
#print axioms RH.RicciHorth.wip_dLap_eq_lap

-- The limit, instantiated at three of the 58 certified levels.
open RH.FillM8 in
example (x : Fin _ → ℝ) := RH.RicciHorth.heckeFlow_tendsto_photon_cert c23 (by norm_num) (by norm_num) good23 r23
  ram23_vendored x
open RH.FillM8 in
example (x : Fin _ → ℝ) := RH.RicciHorth.heckeFlow_tendsto_photon_cert c167 (by norm_num) (by norm_num) good167 r167
  ram167_vendored x
open RH.FillM8 in
example (x : Fin _ → ℝ) := RH.RicciHorth.heckeFlow_tendsto_photon_cert c293 (by norm_num) (by norm_num) good293 r293
  ram293_vendored x
#print axioms RH.RicciHorth.heckeFlow_tendsto_photon
#print axioms RH.RicciHorth.heckeClip_tendsto
#print axioms RH.RicciHorth.heckeFlow_tendsto_photon_cert
open RH.FillM8 in
example (x : Fin _ → ℝ) := RH.RicciHorth.quarterFlow_tendsto_cert c167 (by norm_num) (by norm_num) good167 r167
  ram167_vendored x
#print axioms RH.RicciHorth.wip_BT_sq_le
#print axioms RH.RicciHorth.quarterFlow_tendsto
#print axioms RH.RicciHorth.quarterFlow_tendsto_cert
#print axioms RH.RicciHorth.ramFlow_tendsto_eichler
