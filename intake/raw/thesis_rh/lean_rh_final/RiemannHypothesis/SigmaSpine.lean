import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# `SigmaSpine` — probe port of `SigmaTower` + `PhotonLine`'s Mathlib-only content

Verbatim port (v4.28 pin) of:
* `ClassicalRH.Confluence.SigmaTower` (full file, 103 ll) — the σ-tower
  localization `L(σ_k, s) = ζ(s)·ζ(s−k)` for every weight shift `k`, plus
  the three named instances (Brandt/photon `k=1`, E₈ `k=3`, Leech `k=11`).
* `ClassicalRH.Confluence.PhotonLine` — ONLY the Mathlib-only content:
  `LSeries_id_eq_riemannZeta_sub_one` (private → public) and
  `sigma_localization`. `ward_row_sums` is SKIPPED: it needs
  `ClassicalRH.BrandtData.B167`, which is not present in this tree.

Stands on Mathlib's `LSeries_convolution'`,
`ArithmeticFunction.LSeries_zeta_eq_riemannZeta`, `zeta_mul_pow_eq_sigma`
(searched and named per the rebuild rule — this is a pure-Mathlib
reduction, no Sphere-Packing-corpus material needed beyond Mathlib
itself, confirmed by the source file's own docstrings).
-/

namespace RiemannHypothesis.SigmaSpine

open ArithmeticFunction

/-! ## Ported from `SigmaTower.lean` (verbatim, full file) -/

/-- Auxiliary: `L(id^k, s) = ζ(s − k)` for `Re s > k + 1` — the shifted
zeta as the L-series of the k-th power function (generalizes
PhotonLine's k = 1 helper). -/
theorem LSeries_pow_eq_riemannZeta_sub {k : ℕ} {s : ℂ}
    (hs : (k : ℝ) + 1 < s.re) :
    LSeries (fun n => (n : ℂ) ^ k) s = riemannZeta (s - k) := by
  have hs1 : 1 < (s - (k : ℂ)).re := by
    rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_natCast]
    field_simp

/-- **The σ-tower localization**: for EVERY `k`, the divisor-power
L-series factors as the zeta pair — `L(σ_k, s) = ζ(s)·ζ(s − k)` on
`Re s > k + 1`. ζ is the common factor of the whole tower; `k` is the
weight shift (`k = weight − 1` on the theta side). -/
theorem sigma_localization_general (k : ℕ) {s : ℂ}
    (hs : (k : ℝ) + 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma k n : ℂ)) s =
      riemannZeta s * riemannZeta (s - k) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : 1 < s.re := by linarith
  have hsum_zeta : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1
  have hsum_pow : LSeriesSummable (fun n => (n : ℂ) ^ k) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := (k : ℝ) + 1) hs ⟨1, fun n _ => ?_⟩
    have hexp : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
    rw [hexp, norm_pow, Complex.norm_natCast, one_mul, Real.rpow_natCast]
  -- the `n = 0, k = 0` edge case makes the naive `funext` equality between
  -- `(fun n => (n : ℂ) ^ k)` and `⇑(pow k)` FALSE (`0^0 = 1 ≠ 0 = pow 0 0`);
  -- `convolution_congr`, which only needs agreement away from `n = 0`,
  -- sidesteps this since `LSeries.convolution` zeroes both factors at `0`.
  have hzc : ∀ {n : ℕ}, n ≠ 0 → (ArithmeticFunction.zeta n : ℂ)
      = (⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n := by
    intro n _; simp [ArithmeticFunction.natCoe_apply]
  have hpc : ∀ {n : ℕ}, n ≠ 0 → (n : ℂ) ^ k
      = (⇑(↑(ArithmeticFunction.pow k) : ArithmeticFunction ℂ)) n := by
    intro n hn; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply, hn]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n => (n : ℂ) ^ k) = (fun n => (ArithmeticFunction.sigma k n : ℂ)) := by
    rw [LSeries.convolution_congr hzc hpc, ArithmeticFunction.coe_mul,
        ← ArithmeticFunction.natCoe_mul, zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv, LSeries_convolution' hsum_zeta hsum_pow,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1,
      LSeries_pow_eq_riemannZeta_sub hs]

/-- The Brandt/photon line (`k = 1`, weight 2): `L(σ₁, s) = ζ(s)ζ(s−1)`. -/
theorem tower_line_brandt {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) := by
  have h := sigma_localization_general 1 (s := s) (by push_cast; linarith)
  simpa using h

/-- The E₈ line (`k = 3`, weight 4 — `Θ_{E₈} = E₄`, coefficients
`240·σ₃`): `L(σ₃, s) = ζ(s)ζ(s−3)`. -/
theorem tower_line_e8 {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 3) := by
  have h := sigma_localization_general 3 (s := s) (by push_cast; linarith)
  simpa using h

/-- The Leech/midpoint line (`k = 11`, weight 12 — `E₁₂`, the Δ-room,
the 691 lock): `L(σ₁₁, s) = ζ(s)ζ(s−11)`. -/
theorem tower_line_leech {s : ℂ} (hs : 12 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma 11 n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 11) := by
  have h := sigma_localization_general 11 (s := s) (by push_cast; linarith)
  simpa using h

/-! ## Ported from `PhotonLine.lean` (Mathlib-only content: `sigma_localization`
and its auxiliary; `ward_row_sums` SKIPPED — needs `ClassicalRH.BrandtData.B167`,
not present in this tree). -/

/-- Auxiliary: `L(id, s) = ζ(s − 1)` for `Re s > 2`. Twin of
`ClassicalRH.SigmaLocalization.LSeries_id_eq_riemannZeta_sub_one` in the YM
companion tree (`YMClay/SigmaLocalization.lean`) — reproduced here so this
tree stays self-contained; same Mathlib v4.28.0, same proof. -/
theorem LSeries_id_eq_riemannZeta_sub_one {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (n : ℂ)) s = riemannZeta (s - 1) := by
  have hs1 : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
    field_simp

/-- **The photon line's L-function**: `L(σ₁, s) = ζ(s)·ζ(s − 1)` for
`Re s > 2` — the Eisenstein direction's arithmetic is the zeta pair
(Dirichlet convolution `ζ ∗ id = σ₁`, pure Mathlib). Twin of
`ClassicalRH.SigmaLocalization.sigma_localization` in the YM companion tree
(`YMClay/SigmaLocalization.lean`, ~30 lines via `LSeries_convolution'` /
`ArithmeticFunction.LSeries_zeta_eq_riemannZeta` / `zeta_mul_pow_eq_sigma`) —
reproduced here (sanctioned twin, not re-derivation of package material) so
the RH tree is self-contained; concordant, independent compilations. -/
theorem sigma_localization {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) := by
  have hs1 : 1 < s.re := by linarith
  have hsum_zeta : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1
  have hsum_id : LSeriesSummable (fun n => (n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ))
      = ⇑(↑(ArithmeticFunction.pow 1) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n => (n : ℂ)) = (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv, LSeries_convolution' hsum_zeta hsum_id,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1,
      LSeries_id_eq_riemannZeta_sub_one hs]

end RiemannHypothesis.SigmaSpine
