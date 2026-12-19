import Vendor.Dec12.E8Holonomy
import Vendor.Whole.Dec18.TurokCmHartnollMp.RungHoles

/-!
# The global holonomy of the rank-8 genus is a family of black holes

The rank-8 genus (`E8`, the octavian rung) has global holonomy (`RH.GluedGenus.globalHolonomy_rank8_vendored`): its
gluing eigen-system `e8Neighbours p = 1 + p + ⋯ + p⁶ + p³` is the system of Frobenius traces of the 8-dimensional
representation `diagCyc ℓ e8Exps`, the diagonal of the cyclotomic powers `χ^e`, `e ∈ {0, 1, 2, 3, 4, 5, 6, 3}`.

* **The Frobenius at `p ≠ ℓ` is diagonal** with entries `p^e`.
* **The involution.** `e ↦ 6 − e` permutes the exponents (the self-duality `ρ ≅ ρ^∨ ⊗ χ⁶`). It pairs the Frobenius
  eigenvalues `(p^k, p^{6−k})` with product `q = p⁶`: the horizon swap of the hole of `λₖ = p^k + p^{6−k}` at `q = p⁶`,
  spin `a = p³/2`, horizons `p^k/2` and `p^{6−k}/2`.
* **Four holes.** `k = 0, 1, 2` are sub-extremal (two distinct real horizons) and `k = 3`, the photon centre, is
  extremal, `λ₃ = 2p³ = 2√q`, its double horizon `p³/2`. The global trace is their sum:
  `e8Neighbours p = λ₀ + λ₁ + λ₂ + λ₃`.
* **The extremal centre is the octavian rung's planes.** Its exponent `3 = rotationPlanes 8`, the three planes of the
  `D = 8` hole, whose equal-spin cell is extremal at `a = √5 r₀` (`RH.RungHoles`).

Rank 8 has only the photon: none of its holes is over-extremal. The tempered (over-extremal) eigen-systems start at rank
16, where the tree's global holonomy is open.
-/

namespace RH.GlobalHoles

open RH.GluedGenus

/-! ## 1. The Frobenius of the rank-8 holonomy -/

/-- **At a Frobenius element at `p ≠ ℓ` the rank-8 representation is `diag(p^e)`.** -/
theorem frob_e8_diagonal (ℓ : ℕ) [Fact ℓ.Prime] {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime)
    (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) :
    (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ)) =
      Matrix.diagonal fun i => (p : PadicAlgCl ℓ) ^ e8Exps i := by
  rw [diagCyc_val_vendored]
  have h : ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = p := by
    change toPadicAlgCl ℓ ((cycChar ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = _
    rw [cycChar_frob_vendored ℓ hp hpl hσ, map_natCast]
  rw [h]

/-- The exponents `e8Exps = (0, 1, 2, 3, 4, 5, 6, 3)`. -/
theorem e8Exps_values : List.ofFn e8Exps = [0, 1, 2, 3, 4, 5, 6, 3] := by decide

/-! ## 2. The involution -/

/-- The pairing of the eight eigenvalues: `0 ↔ 6`, `1 ↔ 5`, `2 ↔ 4`, `3 ↔ 3`. -/
def pairing : Equiv.Perm (Fin 8) := Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 2 4 * Equiv.swap 3 7

/-- **The involution `e ↦ 6 − e`** on the exponents: an involution of the eight slots. -/
theorem pairing_dual : (∀ i, e8Exps (pairing i) = 6 - e8Exps i) ∧ pairing * pairing = 1 := by
  constructor <;> decide

/-- **The paired Frobenius eigenvalues multiply to `p⁶`**: `p^e · p^{6−e} = p⁶` for every slot. -/
theorem pairing_product (p : ℕ) (i : Fin 8) : p ^ e8Exps i * p ^ e8Exps (pairing i) = p ^ 6 := by
  have h := pairing_dual.1 i
  have hle : e8Exps i ≤ 6 := by revert i; decide
  rw [h, ← pow_add, Nat.add_sub_cancel' hle]

/-! ## 3. Four holes at `q = p⁶` -/

/-- The trace of the `k`-th pair, `λₖ = p^k + p^{6−k}`. -/
def pairTrace (p : ℝ) (k : ℕ) : ℝ := p ^ k + p ^ (6 - k)

/-- **The global trace is the sum of the four pair traces**: `e8Neighbours p = λ₀ + λ₁ + λ₂ + λ₃`. -/
theorem e8Neighbours_eq_pairs (p : ℕ) :
    (e8Neighbours p : ℝ) = pairTrace p 0 + pairTrace p 1 + pairTrace p 2 + pairTrace p 3 := by
  unfold e8Neighbours pairTrace
  push_cast
  simp [Finset.sum_range_succ]
  ring

/-- **The horizons of the `k`-th hole are `p^k/2` and `p^{6−k}/2`**: the hole of `λₖ` at `q = p⁶` (spin `a = p³/2`). -/
theorem pair_horizons (p : ℝ) (k : ℕ) (hk : k ≤ 6) :
    RH.HeckeHoles.kerrDelta (pairTrace p k / 4) (√(p ^ 6) / 2) (p ^ k / 2) = 0 ∧
      RH.HeckeHoles.kerrDelta (pairTrace p k / 4) (√(p ^ 6) / 2) (p ^ (6 - k) / 2) = 0 := by
  have hq : (0 : ℝ) ≤ p ^ 6 := by positivity
  have hprod : p ^ k * p ^ (6 - k) = p ^ 6 := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [RH.HeckeHoles.kerrDelta_hole hq, RH.HeckeHoles.kerrDelta_hole hq]
  unfold pairTrace
  constructor <;> linear_combination (-1 / 4 : ℝ) * hprod

/-- The spin of every hole is `a = √(p⁶)/2 = p³/2`. -/
theorem spin_eq {p : ℝ} (hp : 0 ≤ p) : √(p ^ 6) / 2 = p ^ 3 / 2 := by
  rw [show p ^ 6 = (p ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- **`k = 0, 1, 2` are sub-extremal**: for `p > 1` the two horizons differ (`λₖ² > 4q`). -/
theorem pair_sub_extremal {p : ℝ} (hp : 1 < p) (k : ℕ) (hk : k < 3) :
    4 * p ^ 6 < pairTrace p k ^ 2 := by
  have hk6 : k ≤ 6 := by omega
  have hprod : p ^ k * p ^ (6 - k) = p ^ 6 := by rw [← pow_add, Nat.add_sub_cancel' hk6]
  have hlt : p ^ k < p ^ (6 - k) := pow_lt_pow_right₀ hp (by omega)
  unfold pairTrace
  nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]

/-- **`k = 3`, the photon centre, is extremal**: `λ₃ = 2p³ = 2√q`, the horizon function `(r − p³/2)²`. -/
theorem centre_extremal {p : ℝ} (hp : 0 ≤ p) (r : ℝ) :
    pairTrace p 3 = 2 * p ^ 3 ∧
      RH.HeckeHoles.kerrDelta (pairTrace p 3 / 4) (√(p ^ 6) / 2) r = (r - p ^ 3 / 2) ^ 2 := by
  have h3 : pairTrace p 3 = 2 * p ^ 3 := by unfold pairTrace; norm_num; ring
  refine ⟨h3, ?_⟩
  rw [spin_eq hp, h3]
  unfold RH.HeckeHoles.kerrDelta
  ring

/-! ## 4. The join -/

/-- **The global holonomy of the rank-8 genus is a family of black holes.** The holonomy holds (Galois representation
for the gluing eigen-system); at a Frobenius at `p ≠ ℓ` it is `diag(p^e)`, `e ∈ {0, …, 6, 3}`; the involution `e ↦ 6 − e`
pairs the eigenvalues into four holes at `q = p⁶` with spin `p³/2`, horizons `p^k/2`, `p^{6−k}/2`; their traces sum
to `e8Neighbours p`; `k = 0, 1, 2` are sub-extremal and the centre `k = 3` is extremal, at exponent
`3 = rotationPlanes 8`, the octavian rung's planes. -/
theorem global_holes :
    GlobalHolonomy rank8 ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup ℚ) (p : ℕ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
        (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ)) =
          Matrix.diagonal fun i => (p : PadicAlgCl ℓ) ^ e8Exps i) ∧
      ((∀ i, e8Exps (pairing i) = 6 - e8Exps i) ∧ pairing * pairing = 1) ∧
      (∀ p : ℕ, (e8Neighbours p : ℝ) = pairTrace p 0 + pairTrace p 1 + pairTrace p 2 + pairTrace p 3) ∧
      (∀ p : ℝ, 1 < p → ∀ k, k < 3 → 4 * p ^ 6 < pairTrace p k ^ 2) ∧
      (∀ p : ℝ, 0 ≤ p → ∀ r, RH.HeckeHoles.kerrDelta (pairTrace p 3 / 4) (√(p ^ 6) / 2) r = (r - p ^ 3 / 2) ^ 2) ∧
      rotationPlanes 8 = 3 :=
  ⟨globalHolonomy_rank8_vendored, fun ℓ _ _ _ hp hpl hσ => frob_e8_diagonal ℓ hp hpl hσ, pairing_dual,
    e8Neighbours_eq_pairs, fun _ hp k hk => pair_sub_extremal hp k hk, fun _ hp r => (centre_extremal hp r).2, rfl⟩

end RH.GlobalHoles
