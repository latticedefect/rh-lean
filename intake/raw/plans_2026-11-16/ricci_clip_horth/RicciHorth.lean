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
