-- MOVED from intake/raw/plans_2026-11-21/kerr_doubling/KerrDoubling.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentLadder

/-!
# KerrDoubling: the doubling law on a Kerr black hole's two horizons

Tom, 2026-11-21: "build the doubling law in kerrs horizons it's already there". The pieces are in the record: the horizons
`r± = M ± √(M² − a²)` with `r₊ + r₋ = 2M` and `r₊ r₋ = a²` (`RH.KerrComplexTime.rp_add_rm`, `rp_mul_rm`), the doubling law
of a pair of fixed product (`RH.ExponentLadder.pw_double`, `pw_double_norm`), and each prime's Euler term as the Kerr black hole
of rung `p + 1`, `M = (p + 1)/4`, `a = √p/2`, `r₊ = p/2`, `r₋ = ½` (`RH.Bootstrap.Kerr.euler_term_kerr`, `rung_horizons`).

* `horizon_pw_double`: `r₊^{2k} + r₋^{2k} = (r₊^k + r₋^k)² − 2a^{2k}`.
* `horizon_pw_double_norm`: with `t_k = (r₊^k + r₋^k)/a^k`, `t_{2k} = t_k² − 2`: the ladder's doubling, exact, on the horizons.
* `horizon_pw_rec`, `horizon_pw_one`, `horizon_pw_two`: `t`'s recursion `p_{k+2} = 2M p_{k+1} − a² p_k`, `p₁ = 2M`,
  `p₂ = 4M² − 2a²`.
* `rung_horizon_ratio`, `rung_horizons_norm`: at the rung of a prime `p`, `r₊/r₋ = p` and `r±/a = √p^{±1}`: the normalised
  horizons are the photon's Satake pair `p^{±1/2}`.
* `rung_pw_norm`: there `t_k = √p^k + √p^{−k}`, the photon's normalised rung `k`, which doubles by `t ↦ t² − 2`.

On the proof path: the pair law of the exponent form read on the Kerr picture of each prime's Euler factor; one black hole per
prime, its two horizons the photon's pair.
-/

set_option autoImplicit false
noncomputable section

namespace RH.KerrDoubling

open RH.KerrComplexTime RH.ExponentLadder

variable {M a : ℝ}

/-- **The doubling law on the horizons.** `r₊^{2k} + r₋^{2k} = (r₊^k + r₋^k)² − 2a^{2k}`. -/
theorem horizon_pw_double (h : a ≤ M) (ha : 0 ≤ a) (k : ℕ) :
    pw (rp M a) (rm M a) (2 * k) = pw (rp M a) (rm M a) k ^ 2 - 2 * a ^ (2 * k) := by
  rw [pw_double, rp_mul_rm h ha, ← pow_mul, mul_comm 2 k]

/-- **Normalised by the spin, the ladder's doubling, exact.** `t_k = (r₊^k + r₋^k)/a^k` has `t_{2k} = t_k² − 2`. -/
theorem horizon_pw_double_norm (h : a ≤ M) (ha : 0 < a) (k : ℕ) :
    pw (rp M a) (rm M a) (2 * k) / a ^ (2 * k) = (pw (rp M a) (rm M a) k / a ^ k) ^ 2 - 2 :=
  pw_double_norm (rp M a) (rm M a) a (by rw [rp_mul_rm h ha.le]) ha.ne' k

/-- The horizons' power sums obey `p_{k+2} = 2M p_{k+1} − a² p_k`. -/
theorem horizon_pw_rec (h : a ≤ M) (ha : 0 ≤ a) (k : ℕ) :
    pw (rp M a) (rm M a) (k + 2) = 2 * M * pw (rp M a) (rm M a) (k + 1) - a ^ 2 * pw (rp M a) (rm M a) k := by
  have hs := rp_add_rm (M := M) (a := a)
  have hm := rp_mul_rm h ha
  unfold pw
  rw [← hs, ← hm]
  ring

/-- `r₊ + r₋ = 2M`. -/
theorem horizon_pw_one : pw (rp M a) (rm M a) 1 = 2 * M := by
  rw [pw_one]; exact rp_add_rm (M := M) (a := a)

/-- `r₊² + r₋² = 4M² − 2a²`. -/
theorem horizon_pw_two (h : a ≤ M) (ha : 0 ≤ a) : pw (rp M a) (rm M a) 2 = 4 * M ^ 2 - 2 * a ^ 2 := by
  rw [pw_two, rp_add_rm (M := M) (a := a), rp_mul_rm h ha]; ring

/-! ## At the rung of a prime -/

/-- At the rung of `p` (`M = (p + 1)/4`, `a = √p/2`) the horizons' ratio is `p`. -/
theorem rung_horizon_ratio {p : ℝ} (hp : 1 < p) :
    rp ((p + 1) / 4) (Real.sqrt p / 2) / rm ((p + 1) / 4) (Real.sqrt p / 2) = p := by
  rw [(RH.Bootstrap.Kerr.rung_horizons hp).1, (RH.Bootstrap.Kerr.rung_horizons hp).2]
  field_simp

/-- **The normalised horizons are the photon's Satake pair.** `r₊/a = √p`, `r₋/a = 1/√p`. -/
theorem rung_horizons_norm {p : ℝ} (hp : 1 < p) :
    rp ((p + 1) / 4) (Real.sqrt p / 2) / (Real.sqrt p / 2) = Real.sqrt p ∧
      rm ((p + 1) / 4) (Real.sqrt p / 2) / (Real.sqrt p / 2) = 1 / Real.sqrt p := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  rw [(RH.Bootstrap.Kerr.rung_horizons hp).1, (RH.Bootstrap.Kerr.rung_horizons hp).2]
  constructor
  · field_simp; nlinarith [hs]
  · field_simp

/-- **At the rung of a prime the horizons' normalised power sum is the photon's rung.** `t_k = √p^k + √p^{−k}`. -/
theorem rung_pw_norm {p : ℝ} (hp : 1 < p) (k : ℕ) :
    pw (rp ((p + 1) / 4) (Real.sqrt p / 2)) (rm ((p + 1) / 4) (Real.sqrt p / 2)) k / (Real.sqrt p / 2) ^ k =
      Real.sqrt p ^ k + (1 / Real.sqrt p) ^ k := by
  obtain ⟨h1, h2⟩ := rung_horizons_norm hp
  unfold pw
  rw [add_div, ← div_pow, ← div_pow, h1, h2]

end RH.KerrDoubling
