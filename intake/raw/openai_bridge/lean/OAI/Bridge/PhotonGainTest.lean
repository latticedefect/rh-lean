import OAI.Bridge.PoleCheck
import OAI.Bridge.Ceiling

/-!
# The theta-gain test: a detector with row series `L(·, z)` (gain `z₀ = 1`) against Ceiling's design (2026-10-24)

OpenAI's rows carry `N(L)^{−6z}`, so their row series is the photon `L(η₀, 6z)` (`PrincipalPhoton`), with its pole at
`z = 1/6`: that pole is the theta gain `z₀ = 1/6`. Rows built from `n`-th power symbols carry `L(η₀, n z)`, gain `1/n`
(`FieldWall`); the photon detector is `n = 1`, rows over all ideals, series `L(η₀, z)`, gain `1`.

The same `n` sets the Gram cost. OpenAI's exceptional Gram frequencies are the collisions `a₂ = a₁ e⁶` of two sextic
symbols, `P^{1/6}` of them in a range `P = Z^b` (`GramPhotonSplit`), which is the `b/12` in `1 − h/6 + b/12`. For `n`-th
power symbols the collisions are `a₂ = a₁ eⁿ`, at most `P^{1/n}` (`nthPower_count_le`); for the untwisted rows every
`a₂` collides (`untwisted_count`) and the rows have no cancellation at all: their large-sieve constant is the full
`|U|·|C|` (`untwisted_sieve`), against OpenAI's cubic large sieve `A + B + (AB)^{2/3}` (`CubicSieveTransport`).

`GainDesign n κ …` is `Ceiling.Design` with gain `1/n`, exceptional Gram cost `b/(2n)`, and the row length
`l_x + l_y + ℓ ≤ 1` (`X·Y·slots ≤ Z`; OpenAI's is `11997/12000`, `PhotonGeometry`'s is `1`). At `n = 6` it is
`Ceiling.Design (1/6)` plus the row length (`toCeiling`). Exact LP optima (Sage, reproduced and proved here):
* `sextic_floor`: OpenAI's rows (`n = 6`, `κ = 1`): `σ₀ ≥ 13/15`, attained.
* `sextic_sieve_floor`: with square-root cancellation across rows (`κ = ½`): `σ₀ ≥ 374/457`, attained.
* `quadratic_floor`: quadratic symbols (`n = 2`, `κ = 1`): `σ₀ ≥ 3/5`, attained.
* **`photon_free`**: the photon detector (`n = 1`, `κ = 1`, no cancellation, full Gram cost `b/2`) meets every constraint
  at `σ₀ = 0`.

So the design obstructs nothing at gain `1`: it even admits `σ₀ < ½`, which no detector can reach (zeros on the line
exist). The exponent bookkeeping is not what decides the photon detector. With untwisted rows every row is OpenAI's
principal row (`PrincipalPhoton.principalRowIntegral_eq_photon`), so such a probe has no non-principal part, and its low
bound is a bound on the signal itself (`HalfFill`). Whether a probe with gain `1` and a separate signal exists is the
question the design cannot see.
-/

namespace OAI

noncomputable section
open scoped BigOperators
open Complex

namespace Bridge.PhotonGainTest
open SevenEighths SevenEighths.HeckeFamily Bridge.Hurwitz

/-! ## The gain is the pole of the row series -/

/-- **The row series `L(η₀, n z)` has its pole at `z = 1/n`:** off it, `(n z − 1) L(η₀, n z)` is OpenAI's regularized
`L`, which is nonzero at `z = 1/n` (the residue `L(1, χ₋₃)`). -/
theorem gain_is_pole (n : ℕ) (hn : 0 < n) :
    (∀ z : ℂ, (n : ℂ) * z ≠ 0 → (n : ℂ) * z ≠ 1 →
      ((n : ℂ) * z - 1) * LFunction η₀ ((n : ℂ) * z) = HeckeReciprocal.regularizedL η₀ ((n : ℂ) * z)) ∧
    HeckeReciprocal.regularizedL η₀ ((n : ℂ) * (1 / n)) ≠ 0 := by
  refine ⟨fun z h0 h1 => (HeckeReciprocal.regularizedL_eq η₀ h0 h1).symm, ?_⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_one_div_cancel hn']
  exact PoleCheck.regularizedL_eta0_one_ne_zero

/-! ## The Gram cost: collisions of `n`-th power symbols, and untwisted rows -/

/-- **`n`-th power collisions:** at most `N^{1/n}` multipliers `e ≥ 1` with `eⁿ ≤ N`. -/
theorem nthPower_count_le (n N : ℕ) (hn : 0 < n) :
    (((Finset.Icc 1 N).filter (fun e => e ^ n ≤ N)).card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / n) := by
  set x : ℝ := (N : ℝ) ^ ((1 : ℝ) / n) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hsub : (Finset.Icc 1 N).filter (fun e => e ^ n ≤ N) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Icc] at he
    rw [Finset.mem_Icc]
    refine ⟨he.1.1, Nat.le_floor ?_⟩
    have hpow : ((e : ℝ) ^ n) ^ ((n : ℝ)⁻¹) = (e : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg e) hn.ne'
    rw [hx, one_div, ← hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast he.2) (by positivity)
  calc (((Finset.Icc 1 N).filter (fun e => e ^ n ≤ N)).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊x⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
    _ ≤ x := Nat.floor_le hx0

/-- **Untwisted rows: every multiplier collides** (`n = 1`): all `N` of them. -/
theorem untwisted_count (N : ℕ) : ((Finset.Icc 1 N).filter (fun e => e ^ 1 ≤ N)).card = N := by
  rw [Finset.filter_true_of_mem (fun e he => by rw [pow_one]; exact (Finset.mem_Icc.mp he).2), Nat.card_Icc]
  simp

/-- **Untwisted rows have no cancellation:** with every row equal to `1`, the large-sieve sum is `|U|·|∑ w|²`, and at
`w ≡ 1` it is the full `|U|·|C|` times `∑ |w|²` (the cubic large sieve has `A + B + (AB)^{2/3}` there). -/
theorem untwisted_sieve {U C : Type*} [Fintype U] [Fintype C] (w : C → ℂ) :
    (∑ _u : U, ‖∑ c, w c * 1‖ ^ 2) = (Fintype.card U : ℝ) * ‖∑ c, w c‖ ^ 2 ∧
      (∑ _u : U, ‖∑ _c : C, (1 : ℂ) * 1‖ ^ 2) =
        ((Fintype.card U : ℝ) * Fintype.card C) * ∑ _c : C, ‖(1 : ℂ)‖ ^ 2 := by
  constructor
  · simp
  · simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_one, one_pow, mul_one,
      Complex.norm_natCast]
    ring

/-! ## The design with gain `1/n` -/

/-- `Ceiling.Design` with theta gain `1/n`, the exceptional Gram cost `b/(2n)`, and the row length. -/
structure GainDesign (n κ zc σ0 lx ly ell b P h : ℝ) : Prop where
  nonneg : 0 ≤ lx ∧ 0 ≤ ly ∧ 0 ≤ ell ∧ 0 ≤ b ∧ 0 ≤ P ∧ 0 ≤ h
  ly_eq : ly = lx + b
  h_eq : h = 1 + ell - lx
  low : 1 - h / n + b / (2 * n) + P ≤ σ0
  penalty : (lx + ly - 1) / 2 ≤ P
  high : (1 - ly - ell) / 2 + h * (κ - 1 / n) ≤ σ0
  small_rows : h * (zc - 1 / n) ≤ ly / 2
  gram : 11 * b / 6 ≤ ly
  supply : 7 * h ≤ 37 * ell
  row_length : lx + ly + ell ≤ 1

/-- At `n = 6` the design is `Ceiling.Design (1/6)` with the row length added. -/
theorem toCeiling {κ zc σ0 lx ly ell b P h : ℝ} (D : GainDesign 6 κ zc σ0 lx ly ell b P h) :
    Ceiling.Design (1 / 6) κ zc σ0 lx ly ell b P h :=
  ⟨D.nonneg, D.ly_eq, D.h_eq, by have := D.low; linarith, D.penalty, D.high, D.small_rows, D.gram, D.supply⟩

/-- **OpenAI's sextic rows, bounded one by one: `σ₀ ≥ 13/15`.** -/
theorem sextic_floor {σ0 lx ly ell b P h : ℝ} (D : GainDesign 6 1 (17 / 50) σ0 lx ly ell b P h) :
    13 / 15 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hly, hh, hlow, hpen, hhigh, hsm, hgr, hsup, hrow⟩ := D
  nlinarith

theorem sextic_attained : GainDesign 6 1 (17 / 50) (13 / 15) (2 / 5) (2 / 5) (1 / 5) 0 0 (4 / 5) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Sextic rows with square-root cancellation across rows (`κ = ½`): `σ₀ ≥ 374/457`.** -/
theorem sextic_sieve_floor {σ0 lx ly ell b P h : ℝ} (D : GainDesign 6 (1 / 2) (17 / 50) σ0 lx ly ell b P h) :
    374 / 457 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hly, hh, hlow, hpen, hhigh, hsm, hgr, hsup, hrow⟩ := D
  nlinarith

theorem sextic_sieve_attained :
    GainDesign 6 (1 / 2) (17 / 50) (374 / 457) (260 / 1371) (572 / 1371) (539 / 1371) (104 / 457) 0 (550 / 457) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Quadratic symbols (`n = 2`, gain `½`), rows one by one: `σ₀ ≥ 3/5`.** -/
theorem quadratic_floor {σ0 lx ly ell b P h : ℝ} (D : GainDesign 2 1 (17 / 50) σ0 lx ly ell b P h) :
    3 / 5 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hly, hh, hlow, hpen, hhigh, hsm, hgr, hsup, hrow⟩ := D
  nlinarith

theorem quadratic_attained :
    GainDesign 2 1 (17 / 50) (3 / 5) (1 / 4) (11 / 20) (1 / 5) (3 / 10) 0 (19 / 20) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **The photon detector (`n = 1`, gain `1`, rows one by one, full Gram cost `b/2`) meets every constraint at
`σ₀ = 0`**: rows of completed length `h = 2` on slots `ℓ = 1`. -/
theorem photon_free : GainDesign 1 1 (17 / 50) 0 0 0 1 0 0 2 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- In particular the design admits the photon detector at `σ₀ = ½`. -/
theorem photon_half : GainDesign 1 1 (17 / 50) (1 / 2) 0 0 1 0 0 2 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Bridge.PhotonGainTest

end

end OAI

#print axioms OAI.Bridge.PhotonGainTest.gain_is_pole
#print axioms OAI.Bridge.PhotonGainTest.nthPower_count_le
#print axioms OAI.Bridge.PhotonGainTest.untwisted_sieve
#print axioms OAI.Bridge.PhotonGainTest.sextic_floor
#print axioms OAI.Bridge.PhotonGainTest.sextic_sieve_floor
#print axioms OAI.Bridge.PhotonGainTest.quadratic_floor
#print axioms OAI.Bridge.PhotonGainTest.photon_free
