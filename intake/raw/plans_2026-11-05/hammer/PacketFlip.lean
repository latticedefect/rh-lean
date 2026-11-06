import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

-- Intake (not built), 2026-11-05: scratch file work_hammer/PacketFlip.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.PacketFlip; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.PacketFlip

/-! # The Gaussian packet and the flip (Riemann's identity)

`θ(x) = Σ_{n ∈ ℤ} e^{−π n² x}` (Mathlib's `evenKernel 0`). The packet `P(u) = (θ(u²) − 1)/2 = Σ_{n ≥ 1} e^{−π n² u²}`.
Under the flip `u ↦ 1/u` the packet maps to itself up to the photon `1/(2u) − 1/2`:
`P(u) = P(1/u)/u + 1/(2u) − 1/2`. The photon is exactly what the flip does not preserve. -/

open HurwitzZeta

noncomputable def packet (u : ℝ) : ℝ := (evenKernel 0 (u ^ 2) - 1) / 2

/-- **The flip**: `θ(x) = x^{-1/2} θ(1/x)`. -/
lemma theta_flip {x : ℝ} : evenKernel 0 x = 1 / x ^ (1 / 2 : ℝ) * evenKernel 0 (1 / x) := by
  rw [evenKernel_functional_equation, evenKernel_eq_cosKernel_of_zero]

/-- **Riemann's packet identity**: the flip preserves the packet up to the photon. -/
theorem packet_flip {u : ℝ} (hu : 0 < u) :
    packet u = packet (1 / u) / u + 1 / (2 * u) - 1 / 2 := by
  unfold packet
  have h := theta_flip (x := u ^ 2)
  have hs : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]
  rw [hs, show 1 / u ^ 2 = (1 / u) ^ 2 by ring] at h
  rw [h]
  field_simp
  ring

/-- **The packet is positive**: `P(u) ≥ e^{−π u²} > 0`. -/
theorem packet_pos {u : ℝ} (hu : 0 < u) : 0 < packet u := by
  unfold packet
  have ht : 0 < u ^ 2 := by positivity
  have hs := hasSum_int_evenKernel 0 ht
  have hle := sum_le_hasSum ({0, 1} : Finset ℤ) (fun n _ => (Real.exp_pos _).le) hs
  rw [Finset.sum_pair (by norm_num)] at hle
  simp only [Int.cast_zero, add_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero,
    Int.cast_one] at hle
  have e0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [e0] at hle
  have := Real.exp_pos (-Real.pi * 1 ^ 2 * u ^ 2)
  linarith

end RH.Plans.Hammer.PacketFlip
