-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/RicciPhotonProjection.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.RicciPhotonProjection, minus the
-- declarations frozen in ['Def_RH_Thesis_RicciPhotonProjection'], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Real
import Vendor.Nov01.RicciBrandt.IharaRicciOperator
import Definitions.Def_RH_Thesis_RicciPhotonProjection

/-!
# The Ricci fixed space and the clipped photon (tower-free port)

Source: thesis `RHClose/RicciPhotonProjection.lean` (lean_flt_base/rhclose_port copy, byte-identical to lean_rh_final),
with `photonProjector` from `RHClose/BrandtVPhotonSplit.lean` and `unitPacketPhoton`/`unitPacketPhoton_dot_self`
from the same file. At a good prime, the normalized Brandt Laplacian has the same photon as the clipped trace. A cusp
Ramanujan bound makes its zero eigenspace exactly that photon line, so the fixed space of the flow step is the
rank-one projector.

The spectral estimate is an explicit hypothesis, as in the source.

TOWER-FREE: the source states this for `packetV S M q 1` and `packetPhoton M` of a carrier tower `S` with Eichler
metric `M` (import cone: 141k lines). Here
* `packetV S M q 1`  is an arbitrary real matrix `A` (the Eichler-symmetrized Hecke operator at the prime `q`);
* `packetPhoton M`   is an arbitrary real vector `m`, with `hm : m ≠ 0` (source: `packetPhoton_ne_zero`, needing `0 < H`)
  and `hAm : A *ᵥ m = (q+1) • m` (source: `packetV_photon_eigen` with `vMassNorm (q,1) = q+1`);
* `unitPacketPhoton M` is `unitPhoton m := (1/√(m ⬝ᵥ m)) • m`.
The proofs are the source's with those three facts as inputs. `hH : 0 < H` is dropped (it follows from `hm`).
-/

namespace RH.Thesis.RicciPhotonProjection

open Matrix

noncomputable section
variable {H : ℕ}




theorem photonProjector_mulVec_unit (u : Fin H → ℝ)
    (hu : u ⬝ᵥ u = 1) :
    photonProjector u *ᵥ u = u := by
  simp [photonProjector, Matrix.vecMulVec_mulVec, hu]




theorem dot_self_pos (m : Fin H → ℝ) (hm : m ≠ 0) : 0 < m ⬝ᵥ m := by
  have h := (Matrix.dotProduct_self_star_pos_iff (v := m)).mpr hm
  simpa using h

theorem unitPhoton_dot_self (m : Fin H → ℝ) (hm : m ≠ 0) :
    unitPhoton m ⬝ᵥ unitPhoton m = 1 := by
  let d := m ⬝ᵥ m
  have hd : 0 < d := dot_self_pos m hm
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  unfold unitPhoton
  rw [smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [show m ⬝ᵥ m = d from rfl]
  calc
    (1 / Real.sqrt d) * ((1 / Real.sqrt d) * d) =
        (1 / Real.sqrt d) ^ 2 * d := by ring
    _ =
        (1 / Real.sqrt d) ^ 2 * (Real.sqrt d) ^ 2 := by
          rw [Real.sq_sqrt hd.le]
    _ = 1 := by field_simp [hs]




/-- `packetV_unitPhoton_eigen`, from the photon eigen-equation (source: `packetV_photon_eigen`). -/
theorem unitPhoton_eigen (A : Matrix (Fin H) (Fin H) ℝ) (m : Fin H → ℝ) {q : ℕ}
    (hAm : A *ᵥ m = ((q : ℝ) + 1) • m) :
    A *ᵥ unitPhoton m = ((q : ℝ) + 1) • unitPhoton m := by
  unfold unitPhoton
  rw [Matrix.mulVec_smul, hAm, smul_comm]

theorem normalizedLaplacian_photon (A : Matrix (Fin H) (Fin H) ℝ) (m : Fin H → ℝ) {q : ℕ}
    (hAm : A *ᵥ m = ((q : ℝ) + 1) • m) :
    normalizedLaplacian A q *ᵥ unitPhoton m = 0 := by
  have hAu := unitPhoton_eigen A m hAm
  unfold normalizedLaplacian
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu]
  simp

theorem normalizedLaplacian_kernel_eq_photon
    (A : Matrix (Fin H) (Fin H) ℝ) (m : Fin H → ℝ) (hm : m ≠ 0)
    {q : ℕ} (hq : q.Prime)
    (hAm : A *ᵥ m = ((q : ℝ) + 1) • m)
    (hRamanujan : ∀ w : Fin H → ℝ,
      m ⬝ᵥ w = 0 →
      |w ⬝ᵥ (A *ᵥ w)| ≤
        2 * Real.sqrt (q : ℝ) * (w ⬝ᵥ w))
    (w : Fin H → ℝ) :
    normalizedLaplacian A q *ᵥ w = 0 ↔
      photonProjector (unitPhoton m) *ᵥ w = w := by
  let u := unitPhoton m
  let L := normalizedLaplacian A q
  have hu : u ⬝ᵥ u = 1 := unitPhoton_dot_self m hm
  have hAu : A *ᵥ u = ((q : ℝ) + 1) • u := unitPhoton_eigen A m hAm
  have hLu : L *ᵥ u = 0 := normalizedLaplacian_photon A m hAm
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
    have hpz : m ⬝ᵥ z = 0 := by
      unfold u at huz
      unfold unitPhoton at huz
      have hc : 0 < 1 / Real.sqrt (m ⬝ᵥ m) := by
        have hh : 0 < m ⬝ᵥ m := dot_self_pos m hm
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
end RH.Thesis.RicciPhotonProjection
