import OAI.Bridge.PhotonRenorm
import OAI.Bridge.CMWindow

/-!
# GraphRH at every level, from Deligne (2026-10-20)

The mechanism in the machine that puts zeros on the line is `PhotonRenorm.heckePoly_ne_zero`. A Hecke
polynomial `1 − a ℓ^{−s} + ℓ ℓ^{−2s}` with `a² ≤ 4ℓ` has all its zeros on `Re s = ½`. It already handles the
photon target's factor `E` at 2 and 3. At every level the same holds for every cusp eigenvalue at every prime
`ℓ`, because Deligne gives `|λ_f(ℓ)| ≤ d(ℓ)√ℓ = 2√ℓ` (`CMWindow.Level.deligne`). This is the thesis' GraphRH: the
level's Brandt `ℓ`-graph is Ramanujan, so the cusp part of its Ihara zeta is zero-free on `Re s > ½`.

* `deligne_sq_le` (**proved**): `λ_f(ℓ)² ≤ 4ℓ` at every prime `ℓ`.
* `level_cusp_heckePoly_ne_zero` (**proved**): `1 − λ_f(ℓ) ℓ^{−s} + ℓ ℓ^{−2s} ≠ 0` on `Re s > ½`.
* `level_graphRH` (**proved**): the level's cusp Ihara determinant `∏_f (1 − λ_f(ℓ) ℓ^{−s} + ℓ ℓ^{−2s})` has no
  zeros on `Re s > ½`, at every level and every prime.

The photon factor `(1 − ℓ^{−s})(1 − ℓ^{1−s})` (`photonPoly_eq`) has its zeros on `Re s = 0` and `Re s = 1`,
and vanishes at `s = 1` (`ward_one`). The global step, from every prime to the level's visible window, is the
σ-localization in the thesis chain.
-/

namespace OAI

noncomputable section

namespace Bridge.GraphRH
open Bridge.PhotonRenorm Bridge.CMWindow

/-- **Deligne at a prime:** `λ_f(ℓ)² ≤ 4ℓ`. -/
theorem deligne_sq_le (L : Level) (f : L.ι) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (L.lam f ℓ) ^ 2 ≤ 4 * ℓ := by
  have hd := L.deligne f ℓ
  have hcard : (ℓ.divisors.card : ℝ) = 2 := by
    rw [Nat.Prime.divisors hℓ, Finset.card_pair hℓ.one_lt.ne]; norm_num
  rw [hcard] at hd
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (Nat.cast_nonneg ℓ)
  have h2 : |L.lam f ℓ| ^ 2 ≤ (2 * Real.sqrt ℓ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow, hs] at h2
  linarith

/-- **Every cusp eigenvalue's Hecke polynomial is zero-free on `Re s > ½`.** -/
theorem level_cusp_heckePoly_ne_zero (L : Level) (f : L.ι) {ℓ : ℕ} (hℓ : ℓ.Prime) {s : ℂ}
    (hs : 1 / 2 < s.re) : heckePoly (L.lam f ℓ) ℓ s ≠ 0 :=
  heckePoly_ne_zero hℓ.one_lt (deligne_sq_le L f hℓ) hs

/-- **GraphRH at every level:** the cusp Ihara determinant at any prime is zero-free on `Re s > ½`. -/
theorem level_graphRH (L : Level) {ℓ : ℕ} (hℓ : ℓ.Prime) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∏ f, heckePoly (L.lam f ℓ) ℓ s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun f _ => level_cusp_heckePoly_ne_zero L f hℓ hs

end Bridge.GraphRH

end

end OAI

#print axioms OAI.Bridge.GraphRH.level_graphRH
