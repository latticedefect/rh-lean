import RHClose.IharaRicciOperator
import RHClose.BrandtVPhotonSplit

/-!
# The Ricci fixed space and the clipped photon

At a good prime, the canonical normalized Brandt Laplacian has the same
photon as the clipped trace. A cusp Ramanujan bound makes its zero
eigenspace exactly that photon line, so the fixed space of the flow step
is the rank-one projector already used by `OrientationPhotonClip`.

The spectral estimate is supplied as an explicit hypothesis. For the
concrete FLT carrier, it must be established at each outer level.
-/

namespace RHClose.RicciPhotonProjection

open Matrix RHClose.InvoluteQToP RHClose.BrandtVPacketSynthesis
open RHClose.BrandtVPhoton RHClose.BrandtVPhotonSplit
open RHClose.MovingBrandtVariance RHClose.BrandtAllPrimePowerV

noncomputable section
variable {H p : ℕ} (S : InvolutedHeckeTower H p)
  (M : HeckeEichlerMetric S)

def normalizedLaplacian (q : ℕ) : Matrix (Fin H) (Fin H) ℝ :=
  ((q : ℝ) + 1) • 1 - packetV S M q 1

theorem normalizedLaplacian_photon
    {q : ℕ} (hq : q.Prime) (hqp : q < p) :
    normalizedLaplacian S M q *ᵥ unitPacketPhoton M = 0 := by
  have hAu := packetV_unitPhoton_eigen S M hq (by omega : 1 ≤ 1)
    (by simpa using hqp : q ^ 1 < p)
  have hmass : vMassNorm (q, 1) = (q : ℝ) + 1 := by simp [vMassNorm, add_comm]
  rw [hmass] at hAu
  unfold normalizedLaplacian
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu]
  simp

theorem normalizedLaplacian_kernel_eq_photon
    (hH : 0 < H) {q : ℕ} (hq : q.Prime) (hqp : q < p)
    (hRamanujan : ∀ w : Fin H → ℝ,
      packetPhoton M ⬝ᵥ w = 0 →
      |w ⬝ᵥ (packetV S M q 1 *ᵥ w)| ≤
        2 * Real.sqrt (q : ℝ) * (w ⬝ᵥ w))
    (w : Fin H → ℝ) :
    normalizedLaplacian S M q *ᵥ w = 0 ↔
      photonProjector (unitPacketPhoton M) *ᵥ w = w := by
  let u := unitPacketPhoton M
  let A := packetV S M q 1
  let L := normalizedLaplacian S M q
  have hu : u ⬝ᵥ u = 1 := unitPacketPhoton_dot_self M hH
  have hAu : A *ᵥ u = ((q : ℝ) + 1) • u := by
    simpa [A, u, vMassNorm, add_comm] using
      (packetV_unitPhoton_eigen S M hq (by omega : 1 ≤ 1)
        (by simpa using hqp : q ^ 1 < p))
  have hLu : L *ᵥ u = 0 := normalizedLaplacian_photon S M hq hqp
  have hgap : 2 * Real.sqrt (q : ℝ) < (q : ℝ) + 1 := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)
    have hn : Real.sqrt (q : ℝ) ≠ 1 := by
      intro h
      nlinarith
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  constructor
  · intro hLw
    change L *ᵥ w = 0 at hLw
    let c : ℝ := u ⬝ᵥ w
    let z : Fin H → ℝ := w - c • u
    have huz : u ⬝ᵥ z = 0 := by
      simp [z, c, dotProduct_sub, dotProduct_smul, hu]
    have hpz : packetPhoton M ⬝ᵥ z = 0 := by
      unfold u at huz
      unfold unitPacketPhoton at huz
      have hc : 0 < 1 / Real.sqrt (packetPhoton M ⬝ᵥ packetPhoton M) := by
        have hh : 0 < packetPhoton M ⬝ᵥ packetPhoton M := by
          have hn := packetPhoton_ne_zero M hH
          exact (Matrix.dotProduct_self_star_pos_iff (v := packetPhoton M)).mpr hn
        positivity
      rw [smul_dotProduct, smul_eq_mul] at huz
      exact (mul_eq_zero.mp huz).resolve_left hc.ne'
    have hLz : L *ᵥ z = 0 := by
      change L *ᵥ (w - c • u) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hLw, hLu]
      simp
    have hAz : A *ᵥ z = ((q : ℝ) + 1) • z := by
      have h := hLz
      change (((q : ℝ) + 1) • 1 - A) *ᵥ z = 0 at h
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
      exact sub_eq_zero.mp h |>.symm
    have hbound := hRamanujan z hpz
    rw [hAz, dotProduct_smul] at hbound
    have hzz : 0 ≤ z ⬝ᵥ z := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    have hzz0 : z ⬝ᵥ z = 0 := by
      have hup := (abs_le.mp hbound).2
      simp only [smul_eq_mul] at hup
      nlinarith
    have hz : z = 0 := dotProduct_self_eq_zero.mp hzz0
    have hw : w = c • u := sub_eq_zero.mp hz
    rw [hw]
    change photonProjector u *ᵥ (c • u) = c • u
    rw [Matrix.mulVec_smul, photonProjector_mulVec_unit u hu]
  · intro hpw
    have hP := photonProjector_mulVec_unit u hu
    have hLP : L * photonProjector u = 0 := by
      unfold photonProjector
      rw [Matrix.mul_vecMulVec, hLu]
      simp
    rw [← hpw]
    change L *ᵥ (photonProjector u *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, hLP, Matrix.zero_mulVec]

end
end RHClose.RicciPhotonProjection

#print axioms RHClose.RicciPhotonProjection.normalizedLaplacian_kernel_eq_photon
