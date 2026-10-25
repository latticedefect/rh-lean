import BrandtBridge.PhotonSector

/-!
# The renormalized photon tower lands on OpenAI's `L(η₀, s)` (2026-10-20)

Port of `openai-math/lean/OAI/Bridge/PhotonRenorm.lean` to the Mathlib-only tree (2026-10-25): `LFunction η₀` replaced
by `riemannZeta · L(χ₋₃)` (`PhotonSector.Leta0`), `regularizedL` by `PhotonSector.regularizedL`.

The trivial-character CM levels at `p ≡ 2 mod 3` (CM point of discriminant `−108`, `P₁` the all-ones
vector on the CM orbit). There `W` fixes `P₁`, so the dual equals the main sum, and the level's
Fricke identity holds exactly with `ε = −1` once the photon's constant term `S(0)` (the zero Hom, once
per CM pair) is kept: the split Mellin integral is then independent of the split point
(relative error `2.3e−16`, `3.8e−16`, `2.5e−16` at `p = 5003, 20021, 50021`).

**The pole cancellation (Chapter 9).** With `X = √p/2π` and `F = Λ/(6 X^s Γ(s))`, the renormalized level
`R(s) = F(s) + X^{2−2s} Γ(2−s)/Γ(s) · L_*(2−s)` removes the dual. The two `res·X^{1−s}/((s−1)Γ(s))`
terms of main and dual cancel exactly at `ε = −1`. The photon constant `S(0)/6 = 3/2 = −L_*(0)` cancels
the pole of `F` at `s = 2` against `Γ(2−s)`. What is left has one simple pole at `s = 1`, residue
`3π/√108` at every level. For `½ < Re s < 1` the correction only uses `L_*(2−s)` where its Dirichlet
series converges absolutely.

Measured `|R − L_*|` at `s = 0.55 + 0.5i`: `1.0e−4`, `1.9e−8`, `2.7e−12` (super-polynomial in `p`).

**The target is OpenAI's.** `L_*(s) = ½ Σ_c Z_c(s)`, the Epstein sum over the three classes of
discriminant `−108`. Its coefficients are multiplicative, `b(2^a) = 1, 0, 3, 0, 3, …` and
`b(3^a) = 1, 0, 3, 3, 3, …`, so
`L_*(s) = L(η₀, s) · (1 + 2·4^{−s}) · (1 − 3^{−s} + 3·9^{−s})`, where OpenAI's `L(η₀, s) = ζ(s) L(s, χ₋₃)` is
the Eisenstein-lattice zeta. Check: `25/24` at `s = 2`, `2585/2592` at `s = 3`. The two factors are Hecke
polynomials `1 − a_p p^{−s} + p·p^{−2s}` with `a_2 = 0`, `a_3 = 1`, both Ramanujan (`a_p² ≤ 4p`), so all
their zeros sit on `Re s = ½` (`heckePoly_ne_zero`). At `s = 0` the product is `3 · 3 = 9 = S(0)`.

* `heckePoly_ne_zero` (**proved**): a Ramanujan Hecke polynomial has no zeros on `Re s > ½`.
* `E_ne_zero`, `E_zero` (**proved**).
* `RenormalizedTower.toPhotonTower`, `riemannHypothesis_of_renormalized` (**proved**): renormalized
  levels converging to `(s − 1)·L_*` give a `PhotonSector.PhotonTower` by dividing by `E`. Their local
  zero-freeness gives Mathlib's `RiemannHypothesis`.
* `renormalizedTower_exists` (**open, `sorry`**): RH-strength, as for `photonTower_exists`. The content
  is the construction from the levels above.
-/

namespace BrandtBridge

noncomputable section
open Filter Topology

namespace Bridge.PhotonRenorm
open Bridge.Hurwitz Bridge.PhotonSector

/-- The local Hecke polynomial `1 − a p^{−s} + p (p^{−s})²`. -/
def heckePoly (a : ℝ) (p : ℕ) (s : ℂ) : ℂ :=
  1 - (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2

/-- A quadratic `1 − a T + p T²` with `a² ≤ 4p` has no root with `p |T|² < 1`. -/
theorem quad_ne_zero {a p : ℝ} (_hp : 0 < p) (ha : a ^ 2 ≤ 4 * p) {T : ℂ}
    (hT : p * ‖T‖ ^ 2 < 1) : 1 - (a : ℂ) * T + (p : ℂ) * T ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, pow_two, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.one_im,
    Complex.mul_im, Complex.zero_im] at hre him
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hT
  set x := T.re
  set y := T.im
  have him' : y * (2 * p * x - a) = 0 := by linarith
  rcases mul_eq_zero.mp him' with hy | hx
  · rw [hy] at hre hT
    have h1 : a * x = 1 + p * x ^ 2 := by nlinarith
    have h2 : (a * x) ^ 2 ≤ 4 * p * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg (1 - p * x ^ 2)]
  · have : a = 2 * p * x := by linarith
    subst this
    nlinarith

/-- **Ramanujan local factors are zero-free on `Re s > ½`.** -/
theorem heckePoly_ne_zero {a : ℝ} {p : ℕ} (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) {s : ℂ}
    (hs : 1 / 2 < s.re) : heckePoly a p s ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  apply quad_ne_zero hp0 ha
  rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hp), Complex.neg_re,
    ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  have : (p : ℝ) * (p : ℝ) ^ (-s.re * ((2 : ℕ) : ℝ)) = (p : ℝ) ^ (1 - 2 * s.re) := by
    rw [Real.rpow_sub hp0, Real.rpow_one]
    rw [show -s.re * ((2 : ℕ) : ℝ) = -(2 * s.re) by push_cast; ring, Real.rpow_neg hp0.le]
    rw [div_eq_mul_inv]
  rw [this]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

/-- The Euler factors at `2` and `3` of the CM(−108) photon target:
`E(s) = (1 + 2·4^{−s}) (1 − 3^{−s} + 3·9^{−s})`. -/
def E (s : ℂ) : ℂ := heckePoly 0 2 s * heckePoly 1 3 s

theorem E_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : E s ≠ 0 :=
  mul_ne_zero (heckePoly_ne_zero (by norm_num) (by norm_num) hs)
    (heckePoly_ne_zero (by norm_num) (by norm_num) hs)

/-- **The photon constant.** `E(0) = 3 · 3 = 9 = S(0)`, the zero Hom counted once per CM pair. -/
theorem E_zero : E 0 = 9 := by
  simp [E, heckePoly]; norm_num

theorem heckePoly_differentiable (a : ℝ) {p : ℕ} (hp : p ≠ 0) :
    Differentiable ℂ (heckePoly a p) := by
  have hc : Differentiable ℂ fun s : ℂ => (p : ℂ) ^ (-s) := fun s =>
    (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp))
  unfold heckePoly
  exact ((differentiable_const _).sub ((differentiable_const _).mul hc)).add
    ((differentiable_const _).mul (hc.pow 2))

theorem E_differentiable : Differentiable ℂ E :=
  (heckePoly_differentiable 0 (by norm_num)).mul (heckePoly_differentiable 1 (by norm_num))

/-! ### The Ward factor: the two photon flavours at the bad places

The Eisenstein photon (Hecke eigenvalue `σ₁(ℓ) = ℓ + 1`, `PhotonSector.photon_LSeries`) has the local
polynomial `(1 − ℓ^{−s})(1 − ℓ^{1−s}) = 1 − (ℓ+1)T + ℓT²`, the Euler factor of `1/(ζ(s) ζ(s−1))`. The CM photon's factor
`E_ℓ` is the same polynomial shifted by `3T` at both `ℓ = 2` and `ℓ = 3`. So their ratio is the Ward factor
`W_ℓ = 1 − 3u_ℓ` with `u_ℓ = T/E_ℓ`. At `ℓ = 2` this is the thesis' lepton-kernel Ward factor
`1 − 3u = (1 − 2^{−s})(1 − 2^{1−s})/(1 + 2^{1−2s})` (the Ihara zeta of the Brandt 2-graph, Jacobian `(1 + 2t²)^H`).
`W_ℓ(1) = 0` at both places: the photon is massless, sitting at the Perron point `x = 3`, `s = 1`. -/

/-- The Eisenstein photon's local polynomial `1 − (ℓ+1) ℓ^{−s} + ℓ ℓ^{−2s}`. -/
def photonPoly (p : ℕ) (s : ℂ) : ℂ := heckePoly ((p : ℝ) + 1) p s

/-- It factors as `(1 − ℓ^{−s})(1 − ℓ·ℓ^{−s})`: the Euler factor of `1/(ζ(s) ζ(s − 1))`. -/
theorem photonPoly_eq (p : ℕ) (s : ℂ) :
    photonPoly p s = (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) * (p : ℂ) ^ (-s)) := by
  simp only [photonPoly, heckePoly]; push_cast; ring

/-- **The CM factor at 2 is the photon shifted by the gap 3:** `1 + 2T² = (1 − T)(1 − 2T) + 3T`. -/
theorem heckePoly_two (s : ℂ) : heckePoly 0 2 s = photonPoly 2 s + 3 * (2 : ℂ) ^ (-s) := by
  simp only [photonPoly, heckePoly]; push_cast; ring

/-- **The CM factor at 3, with the same gap:** `1 − T + 3T² = (1 − T)(1 − 3T) + 3T`. -/
theorem heckePoly_three (s : ℂ) : heckePoly 1 3 s = photonPoly 3 s + 3 * (3 : ℂ) ^ (-s) := by
  simp only [photonPoly, heckePoly]; push_cast; ring

/-- The Ward factor at `ℓ`: Eisenstein photon over CM photon. -/
def ward (a : ℝ) (p : ℕ) (s : ℂ) : ℂ := photonPoly p s / heckePoly a p s

/-- **The Ward factor is `1 − 3u`** with `u = ℓ^{−s}/E_ℓ`, at both bad places. -/
theorem ward_two {s : ℂ} (hs : 1 / 2 < s.re) :
    ward 0 2 s = 1 - 3 * ((2 : ℂ) ^ (-s) / heckePoly 0 2 s) := by
  have h := heckePoly_ne_zero (a := 0) (p := 2) (by norm_num) (by norm_num) hs
  rw [ward, eq_sub_iff_add_eq, mul_div_assoc', ← add_div, ← heckePoly_two, div_self h]

theorem ward_three {s : ℂ} (hs : 1 / 2 < s.re) :
    ward 1 3 s = 1 - 3 * ((3 : ℂ) ^ (-s) / heckePoly 1 3 s) := by
  have h := heckePoly_ne_zero (a := 1) (p := 3) (by norm_num) (by norm_num) hs
  rw [ward, eq_sub_iff_add_eq, mul_div_assoc', ← add_div, ← heckePoly_three, div_self h]

/-- **The photon is massless:** the Ward factor vanishes at `s = 1` at every place. -/
theorem ward_one (a : ℝ) {p : ℕ} (hp : p ≠ 0) : ward a p 1 = 0 := by
  rw [ward, photonPoly_eq]
  have : (1 : ℂ) - (p : ℂ) * (p : ℂ) ^ (-(1 : ℂ)) = 0 := by
    rw [Complex.cpow_neg_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp), sub_self]
  rw [this, mul_zero, zero_div]

/-- **The photon target in Ward form:** `E(s) = (photon₂/W₂)(photon₃/W₃)`, so
`L_*(s) = L(η₀, s) · ∏_{ℓ = 2, 3} [ζ_ℓ(s) ζ_ℓ(s−1)]^{−1} / W_ℓ(s)`. -/
theorem E_eq_photon_div_ward {s : ℂ} (hs : 1 / 2 < s.re) (h2 : ward 0 2 s ≠ 0) (h3 : ward 1 3 s ≠ 0) :
    E s = photonPoly 2 s / ward 0 2 s * (photonPoly 3 s / ward 1 3 s) := by
  have e2 := heckePoly_ne_zero (a := 0) (p := 2) (by norm_num) (by norm_num) hs
  have e3 := heckePoly_ne_zero (a := 1) (p := 3) (by norm_num) (by norm_num) hs
  have p2 : photonPoly 2 s ≠ 0 := fun h => h2 (by rw [ward, h, zero_div])
  have p3 : photonPoly 3 s ≠ 0 := fun h => h3 (by rw [ward, h, zero_div])
  simp only [E, ward]
  field_simp

/-- The photon target `L_*(s) = L(η₀, s) · E(s)`: the Epstein sum over the classes of discriminant `−108`. -/
def Lstar (s : ℂ) : ℂ := Leta0 s * E s

/-- **Renormalized photon levels:** `R_k`, with the regularized level `R̃_k` as a field of its own. `R̃_k = (s − 1) R_k`
off the photon pole `s = 1`, and at `s = 1` it carries the residue (`PoleCheck`: the product `(s − 1) R_k` is `0` there,
while the limit `regularizedL 1 · E 1 = L(1, χ₋₃) · E 1 ≠ 0`). `R̃_k` is analytic on `Re s > ½` and converges locally
uniformly to `(s − 1) L_*(s) = regularizedL s · E s`. -/
structure RenormalizedTower where
  R : ℕ → ℂ → ℂ
  Rreg : ℕ → ℂ → ℂ
  reg_eq : ∀ k, ∀ s ∈ U, s ≠ 1 → Rreg k s = (s - 1) * R k s
  analytic : ∀ k, DifferentiableOn ℂ (Rreg k) U
  converges : TendstoLocallyUniformlyOn Rreg
    (fun s => regularizedL s * E s) atTop U

/-- Each compact part of the half-plane is eventually zero-free for the regularized levels `R̃_k`. -/
def RenormalizedTower.LocallyZeroFree (T : RenormalizedTower) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Rreg k z ≠ 0

/-- **Dividing by the Ramanujan factor gives a photon tower.** -/
def RenormalizedTower.toPhotonTower (T : RenormalizedTower) : PhotonTower where
  Φ k s := T.Rreg k s / E s
  analytic k := (T.analytic k).div E_differentiable.differentiableOn fun s hs => E_ne_zero hs
  converges := by
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hEinv : ContinuousOn (fun s => (E s)⁻¹) U :=
      E_differentiable.continuous.continuousOn.inv₀ fun s hs => E_ne_zero hs
    have hc0 := T.converges
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hc0 ⊢
    intro K hKU hK
    have hc := hc0 K hKU hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hEinv.mono hKU)
    rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
    intro ε hε
    have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    filter_upwards [hc (ε / max M 1) (div_pos hε hM1)] with k hk z hz
    have hEz := E_ne_zero (hKU hz)
    have hreg : regularizedL z * E z / E z = regularizedL z := by
      field_simp
    rw [← hreg, dist_eq_norm, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, norm_mul, ← dist_eq_norm]
    calc dist (regularizedL z * E z) (T.Rreg k z) * ‖(E z)⁻¹‖
        ≤ dist (regularizedL z * E z) (T.Rreg k z) * max M 1 :=
          mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left _ _)) dist_nonneg
      _ < ε / max M 1 * max M 1 := mul_lt_mul_of_pos_right (hk z hz) hM1
      _ = ε := div_mul_cancel₀ ε hM1.ne'

theorem RenormalizedTower.toPhotonTower_locallyZeroFree (T : RenormalizedTower)
    (hzf : T.LocallyZeroFree) : T.toPhotonTower.LocallyZeroFree := by
  intro K hKU hK
  filter_upwards [hzf K hKU hK] with k hk z hz
  exact div_ne_zero (hk z hz) (E_ne_zero (hKU hz))

/-- **Renormalized photon levels that are eventually zero-free give RH.** -/
theorem riemannHypothesis_of_renormalized (T : RenormalizedTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis :=
  riemannHypothesis_of_photonTower T.toPhotonTower (T.toPhotonTower_locallyZeroFree hzf)

/-- **The target (open).** Eventually zero-free renormalized photon levels. RH-strength as stated: the
constant tower `R_k = L_*` works if RH holds. The content is the construction from the CM(−108) levels. -/
theorem renormalizedTower_exists : ∃ T : RenormalizedTower, T.LocallyZeroFree := by
  -- OPEN INPUT (same as source)
  sorry

end Bridge.PhotonRenorm

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.PhotonRenorm.heckePoly_ne_zero
#print axioms BrandtBridge.Bridge.PhotonRenorm.E_zero
#print axioms BrandtBridge.Bridge.PhotonRenorm.riemannHypothesis_of_renormalized
#print axioms BrandtBridge.Bridge.PhotonRenorm.E_ne_zero
#print axioms BrandtBridge.Bridge.PhotonRenorm.E_differentiable
#print axioms BrandtBridge.Bridge.PhotonRenorm.ward_two
#print axioms BrandtBridge.Bridge.PhotonRenorm.ward_three
#print axioms BrandtBridge.Bridge.PhotonRenorm.ward_one
#print axioms BrandtBridge.Bridge.PhotonRenorm.E_eq_photon_div_ward
#print axioms BrandtBridge.Bridge.PhotonRenorm.RenormalizedTower.toPhotonTower
#print axioms BrandtBridge.Bridge.PhotonRenorm.RenormalizedTower.toPhotonTower_locallyZeroFree
#print axioms BrandtBridge.Bridge.PhotonRenorm.renormalizedTower_exists
