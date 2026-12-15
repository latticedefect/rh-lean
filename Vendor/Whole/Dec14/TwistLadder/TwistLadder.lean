import Mathlib
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine
import Vendor.Whole.Dec12.OpenaiErh.CodeTensor

/-!
# The twist ladder: inversion on `𝔽_{2ⁿ}`, dimension by dimension

Tom, 2026-12-14: "or hamming, we seem to have a match and see how it changes in dimension or projection", then
"Yes, build it".

The Hamming / Reed–Muller code at dimension `n` lives on `𝔽₂ⁿ = 𝔽_{2ⁿ}`; OpenAI's code tensor
(`RH.OpenAIERH.Tensor.code`, `code_eq_tpow`) is its table of additive characters, and its code transform is the Walsh
transform. The twist is field inversion `π(x) = x⁻¹` (`0 ↦ 0`, Lean's convention). This file follows `π` up the
dimensions and down the trace.

* **§1–2, every finite field of characteristic 2** (`Fintype.card F = 2ⁿ`, no other hypothesis):
  - `card_as`: `z² + z = c` has `1 + χ(c)` solutions (Artin–Schreier), `χ = (−1)^{Tr}`, `Tr = absTr n`;
  - `walsh_eq_kloosterman`: `W(u, v) = K(uv)` for `u ≠ 0`, `K(a) = Σ_x χ(x⁻¹ + ax)` (the `x = 0` term included);
    `kloosterman_sq`, `kloosterman_zero`, `sum_kloosterman`, Parseval `sum_kloosterman_sq`;
  - `curve_count`: **`#E_a(𝔽_q) = q + K(a)`** for `E_a : y² + xy = x³ + a` (point at infinity counted), so the trace of
    Frobenius is `t = 1 − K(a)`: the Walsh coefficient is a Frobenius trace;
  - `apn_iff` (Nyberg): inversion is APN exactly for odd `n`; `diffUniformity_even`: uniformity `4` for even `n`.
* **§3, a concrete `𝔽_{2ⁿ}`** (`BinField n R`): bit vectors modulo a primitive `Xⁿ + R(X)`, a `Field` proved from a
  kernel certificate (`Cert`: the order of `α` and the inverse step), the trace one bit (`traceOK`, `chi_eq`), and
  `spectrum_eq`: the multiset of all `K(a)` equals a list computed by a register loop.
* **§4, `n = 3, …, 8`, in the kernel**: `spectrum_n` (every value of `K` with its multiplicity), `almostBent_3`,
  `walsh_max_n` (`max |W| = 4, 8, 12, 16, 20, 32`), `not_almostBent_n` (`n ≥ 4`), `weil_3_to_8`
  (`(W − 1)² ≤ 4q`), `diffUniformity_3_to_8`.
* **§5, the tower**: `kloosterman_lucas` (from the curve's zeta function, an input: `K_k = 1 − V_k(1 − K₁, q)`),
  `kloosterman_lucas_succ`, the spin circle `kloosterman_rotation`, `exists_angle` (Hasse puts `t` on the circle);
  projection: `absTr_mul` (`Tr_{2^{nk}} = Tr_{2ⁿ} ∘ Tr_rel`), `kloosterman_tower`, `walsh_tower`.
* **§6, the tower in the kernel** at `n = 3`: `lucas_tower_2/3/4` over `𝔽₆₄`, `𝔽₅₁₂`, `𝔽₄₀₉₆`, through checked ring
  maps `emb : 𝔽₈ →+* 𝔽_{8^k}`; `tower_fails_at_zero` (the node `a = 0`).
* **§7, the match**: `chi_mul_eq_code` (the characters of `𝔽_{2ⁿ}` are the rows of OpenAI's code tensor, through the
  trace-dual coordinates) and `walsh_eq_code_walsh` (`W(u, v)` is OpenAI's code transform of `x ↦ χ(u x⁻¹)`).

Cited, not proved here: the zeta function of `E_a` (`#E(𝔽_{q^k}) = q^k + 1 − α^k − β^k`, `|α| = |β| = √q`), which is
`WeilConjectures.hasse_elliptic_curve` in the P2M port (not on `main` when this was written, so not imported), and
Lachaud–Wolfmann's description of the value set of `K` for general `n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TwistLadder

open Finset

/-! ## 1. The trace and its sign character, in any finite field of characteristic 2 -/

section Trace

variable {A : Type*} [CommRing A]

/-- The absolute trace formula `x + x² + x⁴ + ⋯ + x^{2^{n−1}}`. -/
def absTr (n : ℕ) (x : A) : A := ∑ i ∈ range n, x ^ 2 ^ i

/-- The relative trace formula `x + x^q + x^{q²} + ⋯ + x^{q^{k−1}}`, `q = 2ⁿ`. -/
def relTr (n k : ℕ) (x : A) : A := ∑ l ∈ range k, x ^ (2 ^ n) ^ l

variable [CharP A 2]

theorem absTr_add (n : ℕ) (x y : A) : absTr n (x + y) = absTr n x + absTr n y := by
  simp only [absTr, ← sum_add_distrib, add_pow_char_pow]

theorem absTr_pow_two (n : ℕ) (x : A) : absTr n x ^ 2 = absTr n (x ^ 2) := by
  simp only [absTr, sum_pow_char, ← pow_mul, mul_comm]

end Trace

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

theorem absTr_sq (hF : Fintype.card F = 2 ^ n) (x : F) : absTr n (x ^ 2) = absTr n x := by
  have h1 := sum_range_succ' (fun i => x ^ 2 ^ i) n
  have h2 := sum_range_succ (fun i => x ^ 2 ^ i) n
  have h3 : x ^ 2 ^ n = x := by rw [← hF]; exact FiniteField.pow_card x
  have h4 : ∀ i : ℕ, (x ^ 2) ^ 2 ^ i = x ^ 2 ^ (i + 1) := fun i => by rw [← pow_mul, pow_succ, mul_comm]
  simp only [absTr, h4]
  simp only [h3, pow_zero, pow_one] at h1 h2
  linear_combination h2 - h1

theorem absTr_eq_zero_or_one (hF : Fintype.card F = 2 ^ n) (x : F) : absTr n x = 0 ∨ absTr n x = 1 := by
  have h : absTr n x * (absTr n x - 1) = 0 := by
    have := absTr_pow_two n x
    rw [absTr_sq hF] at this
    linear_combination this
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

/-- The sign character `χ(x) = (−1)^{Tr x}`. -/
def chi (n : ℕ) (x : F) : ℤ := if absTr n x = 0 then 1 else -1

theorem chi_add (hF : Fintype.card F = 2 ^ n) (x y : F) : chi n (x + y) = chi n x * chi n y := by
  unfold chi
  rw [absTr_add]
  rcases absTr_eq_zero_or_one hF x with hx | hx <;> rcases absTr_eq_zero_or_one hF y with hy | hy <;>
    simp [hx, hy, CharTwo.add_self_eq_zero]

theorem chi_sq (hF : Fintype.card F = 2 ^ n) (x : F) : chi n (x ^ 2) = chi n x := by
  simp only [chi, absTr_sq hF]

theorem chi_zero : chi n (0 : F) = 1 := by
  simp [chi, absTr]

theorem chi_mul_self (hF : Fintype.card F = 2 ^ n) (x : F) : chi n x * chi n x = 1 := by
  rw [← chi_add hF, CharTwo.add_self_eq_zero, chi_zero]

theorem exists_absTr_ne_zero (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) : ∃ c : F, absTr n c ≠ 0 := by
  by_contra h
  push Not at h
  set p : Polynomial F := ∑ i ∈ range n, Polynomial.X ^ 2 ^ i with hp
  have hcoeff : p.coeff 1 = 1 := by
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_X_pow]
      have : (1 : ℕ) ≠ 2 ^ i := by
        intro h1
        exact hi ((Nat.pow_eq_one.1 h1.symm).resolve_left (by norm_num))
      simp [this]
    · intro h0
      exact absurd (mem_range.2 hn) h0
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hdeg : p.natDegree ≤ 2 ^ (n - 1) := by
    rw [hp]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right two_pos (Nat.le_sub_one_of_lt (mem_range.1 hi))
  have hroots : (Finset.univ : Finset F).val ⊆ p.roots := by
    intro x _
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hp, Polynomial.eval_finsetSum]
    simpa [absTr] using h x
  have := Polynomial.card_le_degree_of_subset_roots hroots
  rw [Finset.card_univ, hF] at this
  have h2 : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem sum_chi (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) : ∑ x : F, chi n x = 0 := by
  obtain ⟨c, hc⟩ := exists_absTr_ne_zero hF hn
  have hc' : chi n c = -1 := by simp [chi, hc]
  have h1 : ∑ x : F, chi n (x + c) = ∑ x : F, chi n x :=
    Fintype.sum_equiv (Equiv.addRight c) _ _ (fun x => rfl)
  simp only [chi_add hF, hc', mul_neg_one, sum_neg_distrib] at h1
  linarith

theorem sum_chi_mul (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    ∑ x : F, chi n (a * x) = 0 := by
  rw [← sum_chi hF hn]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun x => rfl)

/-- `Σ_a χ(c + a d)` is `q χ(c)` at `d = 0` and `0` otherwise. -/
theorem sum_chi_affine (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (c d : F) :
    ∑ a : F, chi n (c + a * d) = if d = 0 then 2 ^ n * chi n c else 0 := by
  split_ifs with hd
  · simp [hd, hF]
  · have h0 : ∑ a : F, chi n (a * d) = 0 := by simpa [mul_comm] using sum_chi_mul hF hn hd
    simp only [chi_add hF, ← mul_sum, h0, mul_zero]

/-- The kernel of the trace is half the field. -/
theorem card_absTr_eq_zero (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) :
    2 * (univ.filter fun c : F => absTr n c = 0).card = 2 ^ n := by
  have h := sum_chi hF hn
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset F)) (fun c : F => absTr n c = 0)
  rw [card_univ, hF] at h2
  simp only [chi] at h
  rw [sum_ite, sum_const, sum_const] at h
  simp only [nsmul_eq_mul, mul_one, mul_neg] at h
  omega

/-- The solutions of `z² + z = c` form a coset of `{0, 1}`. -/
theorem filter_as_eq {c z₀ : F} (hz : z₀ ^ 2 + z₀ = c) :
    (univ.filter fun z : F => z ^ 2 + z = c) = {z₀, z₀ + 1} := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hw
    have h : (w + z₀) * (w + z₀ + 1) = 0 := by
      linear_combination hw + hz + (w * z₀ + c) * CharTwo.two_eq_zero (R := F)
    rcases mul_eq_zero.1 h with h | h
    · left
      linear_combination h - z₀ * CharTwo.two_eq_zero (R := F)
    · right
      linear_combination h - (z₀ + 1) * CharTwo.two_eq_zero (R := F)
  · rintro (rfl | rfl)
    · exact hz
    · linear_combination hz + (z₀ + 1) * CharTwo.two_eq_zero (R := F)

/-- Artin–Schreier: `z² + z = c` has `1 + χ(c)` solutions, two when `Tr c = 0` and none otherwise. -/
theorem card_as (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (c : F) :
    ((univ.filter fun z : F => z ^ 2 + z = c).card : ℤ) = 1 + chi n c := by
  set φ : F → F := fun z => z ^ 2 + z with hφ
  have hfib : ∀ b ∈ univ.image φ, (univ.filter fun z => φ z = b).card = 2 := by
    intro b hb
    obtain ⟨z₀, -, hz₀⟩ := mem_image.1 hb
    rw [hφ, filter_as_eq hz₀]
    exact card_pair (fun h => one_ne_zero (by linear_combination -h))
  have hcard : 2 ^ n = 2 * (univ.image φ).card := by
    rw [← hF, ← card_univ, card_eq_sum_card_image φ univ, sum_congr rfl hfib, sum_const, smul_eq_mul,
      mul_comm]
  have hsub : univ.image φ ⊆ univ.filter (fun c : F => absTr n c = 0) := by
    intro b hb
    obtain ⟨z, -, rfl⟩ := mem_image.1 hb
    simp only [mem_filter, mem_univ, true_and, hφ, absTr_add, absTr_sq hF, CharTwo.add_self_eq_zero]
  have heq : univ.image φ = univ.filter (fun c : F => absTr n c = 0) :=
    eq_of_subset_of_card_le hsub (by have := card_absTr_eq_zero hF hn; omega)
  by_cases hc : absTr n c = 0
  · have hmem : c ∈ univ.image φ := by rw [heq]; simp [hc]
    have := hfib c hmem
    simp only [hφ] at this
    rw [this]
    simp [chi, hc]
  · have hempty : (univ.filter fun z : F => z ^ 2 + z = c) = ∅ := by
      rw [filter_eq_empty_iff]
      intro z _ hz
      apply hc
      have : c ∈ univ.image φ := mem_image.2 ⟨z, mem_univ _, hz⟩
      rw [heq] at this
      simpa using this
    rw [hempty]
    simp [chi, hc]

end Field

/-! ## 2. Walsh, Kloosterman, the curve `y² + xy = x³ + a`, and the differential count -/

section Kloosterman

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- The Walsh coefficient of the twist `π(x) = x⁻¹` (`0⁻¹ = 0`): `W(u, v) = Σ_x χ(u π(x) + v x)`. -/
def walsh (n : ℕ) (u v : F) : ℤ := ∑ x : F, chi n (u * x⁻¹ + v * x)

/-- The Kloosterman sum `K(a) = Σ_x χ(x⁻¹ + a x)`, the term `x = 0` included. -/
def kloosterman (n : ℕ) (a : F) : ℤ := ∑ x : F, chi n (x⁻¹ + a * x)

theorem squaring_bijective : Function.Bijective (fun y : F => y ^ 2) := by
  have hinj : Function.Injective (fun y : F => y ^ 2) := fun x y h =>
    frobenius_inj F 2 (by simpa [frobenius_def] using h)
  exact ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩

/-- Every Walsh coefficient with `u ≠ 0` is a Kloosterman sum: `W(u, v) = K(uv)`. -/
theorem walsh_eq_kloosterman {u : F} (hu : u ≠ 0) (v : F) : walsh n u v = kloosterman n (u * v) := by
  unfold walsh kloosterman
  refine Fintype.sum_bijective (u⁻¹ * ·) (mulLeft_bijective₀ u⁻¹ (inv_ne_zero hu)) _ _ (fun x => ?_)
  congr 1
  rw [mul_inv, inv_inv, mul_comm u v, mul_assoc, ← mul_assoc u, mul_inv_cancel₀ hu, one_mul]

theorem kloosterman_zero (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) : kloosterman n (0 : F) = 0 := by
  simp only [kloosterman, zero_mul, add_zero]
  rw [← sum_chi hF hn]
  exact Fintype.sum_equiv (Equiv.inv F) _ _ (fun x => rfl)

/-- `K(a²) = K(a)`: the Kloosterman sum is constant on Frobenius orbits. -/
theorem kloosterman_sq (hF : Fintype.card F = 2 ^ n) (a : F) : kloosterman n (a ^ 2) = kloosterman n a := by
  unfold kloosterman
  symm
  refine Fintype.sum_bijective _ squaring_bijective _ _ (fun y => ?_)
  rw [← chi_sq hF]
  congr 1
  rw [← inv_pow]
  linear_combination (a * y⁻¹ * y) * CharTwo.two_eq_zero (R := F)

/-- `Σ_a K(a) = q`. -/
theorem sum_kloosterman (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) : ∑ a : F, kloosterman n a = 2 ^ n := by
  unfold kloosterman
  rw [sum_comm]
  have : ∀ x : F, ∑ a : F, chi n (x⁻¹ + a * x) = if x = 0 then 2 ^ n * chi n x⁻¹ else 0 :=
    fun x => sum_chi_affine hF hn _ _
  simp only [this, sum_ite_eq', mem_univ, if_true, inv_zero, chi_zero, mul_one]

/-- Parseval: `Σ_a K(a)² = q²`. -/
theorem sum_kloosterman_sq (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) :
    ∑ a : F, kloosterman n a ^ 2 = (2 ^ n) ^ 2 := by
  have h1 : ∀ a : F, kloosterman n a ^ 2 = ∑ x : F, ∑ y : F, chi n ((x⁻¹ + y⁻¹) + a * (x + y)) := by
    intro a
    rw [kloosterman, sq, sum_mul_sum]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    rw [← chi_add hF]
    congr 1
    ring
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ x y : F, (x + y = 0 ↔ y = x) := fun x y => by
    constructor
    · intro h; linear_combination h - x * CharTwo.two_eq_zero (R := F)
    · intro h; rw [h]; exact CharTwo.add_self_eq_zero x
  have h3 : ∀ x : F, ∑ a : F, ∑ y : F, chi n (x⁻¹ + y⁻¹ + a * (x + y)) = 2 ^ n := by
    intro x
    rw [sum_comm]
    simp only [sum_chi_affine hF hn, h2, sum_ite_eq', mem_univ, if_true, CharTwo.add_self_eq_zero, chi_zero,
      mul_one]
  simp only [h3, sum_const, card_univ, hF, nsmul_eq_mul]
  push_cast
  ring

/-- The affine points of `E_a : y² + xy = x³ + a`. -/
def curveAffine (a : F) : Finset (F × F) := univ.filter fun p => p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 + a

theorem card_sq_eq (a : F) : (univ.filter fun y : F => y ^ 2 = a).card = 1 := by
  obtain ⟨s, hs⟩ := (squaring_bijective (F := F)).2 a
  rw [card_eq_one]
  refine ⟨s, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => squaring_bijective.1 (h.trans hs.symm), fun h => h ▸ hs⟩

theorem card_curve_fiber (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {x : F} (hx : x ≠ 0) (a : F) :
    ((univ.filter fun y : F => y ^ 2 + x * y = x ^ 3 + a).card : ℤ) = 1 + chi n (x + a * x⁻¹ ^ 2) := by
  rw [← card_as hF hn]
  congr 1
  apply card_equiv (Equiv.mulLeft₀ x⁻¹ (inv_ne_zero hx))
  intro y
  simp only [mem_filter, mem_univ, true_and]
  show y ^ 2 + x * y = x ^ 3 + a ↔ (x⁻¹ * y) ^ 2 + x⁻¹ * y = x + a * x⁻¹ ^ 2
  have key : y ^ 2 + x * y - (x ^ 3 + a) = x ^ 2 * ((x⁻¹ * y) ^ 2 + x⁻¹ * y - (x + a * x⁻¹ ^ 2)) := by
    field_simp
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  constructor
  · intro h
    have : x ^ 2 * ((x⁻¹ * y) ^ 2 + x⁻¹ * y - (x + a * x⁻¹ ^ 2)) = 0 := by rw [← key, h, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx2)
  · intro h
    rw [← sub_eq_zero, key, h, sub_self, mul_zero]

theorem sum_chi_curve (hF : Fintype.card F = 2 ^ n) (a : F) :
    ∑ x : F, chi n (x + a * x⁻¹ ^ 2) = kloosterman n a := by
  obtain ⟨s, rfl⟩ := (squaring_bijective (F := F)).2 a
  simp only
  rw [kloosterman_sq hF]
  have h1 : ∀ x : F, chi n (x + s ^ 2 * x⁻¹ ^ 2) = chi n (x + s * x⁻¹) := fun x => by
    rw [chi_add hF, chi_add hF, ← mul_pow, chi_sq hF]
  simp only [h1]
  unfold kloosterman
  exact Fintype.sum_equiv (Equiv.inv F) _ _ (fun x => by simp)

/-- The affine count: `#E_a(𝔽_q)_aff = q − 1 + K(a)`. -/
theorem card_curveAffine (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (a : F) :
    ((curveAffine a).card : ℤ) = 2 ^ n - 1 + kloosterman n a := by
  have h1 : (curveAffine a).card = ∑ x : F, (univ.filter fun y : F => y ^ 2 + x * y = x ^ 3 + a).card := by
    simp only [curveAffine, card_filter]
    exact Fintype.sum_prod_type _
  have h2 : ∀ x : F, ((univ.filter fun y : F => y ^ 2 + x * y = x ^ 3 + a).card : ℤ) =
      1 + chi n (x + a * x⁻¹ ^ 2) - if x = 0 then 1 else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        inv_zero, mul_zero, chi_zero, if_true]
      rw [card_sq_eq]
      norm_num
    · rw [card_curve_fiber hF hn hx, if_neg hx, sub_zero]
  rw [h1, Nat.cast_sum]
  simp only [h2, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, hF,
    sum_chi_curve hF]
  ring

/-- **The twist's Walsh coefficients are Frobenius traces.** `#E_a(𝔽_q) = q + K(a)` for
`E_a : y² + xy = x³ + a` (the point at infinity counted), so the trace of Frobenius is `1 − K(a)`. -/
theorem curve_count (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (a : F) :
    ((curveAffine a).card + 1 : ℤ) = 2 ^ n + kloosterman n a := by
  rw [card_curveAffine hF hn]
  ring

/-- The number of solutions of `π(x + a) + π(x) = b`. -/
def diffCount (a b : F) : ℕ := (univ.filter fun x : F => (x + a)⁻¹ + x⁻¹ = b).card

theorem diffCount_scale {a : F} (ha : a ≠ 0) (b : F) : diffCount a b = diffCount 1 (a * b) := by
  unfold diffCount
  apply card_equiv (Equiv.mulLeft₀ a⁻¹ (inv_ne_zero ha))
  intro x
  simp only [mem_filter, mem_univ, true_and]
  show (x + a)⁻¹ + x⁻¹ = b ↔ (a⁻¹ * x + 1)⁻¹ + (a⁻¹ * x)⁻¹ = a * b
  have h1 : a⁻¹ * x + 1 = a⁻¹ * (x + a) := by rw [mul_add, inv_mul_cancel₀ ha]
  have h2 : (a⁻¹ * x + 1)⁻¹ + (a⁻¹ * x)⁻¹ = a * ((x + a)⁻¹ + x⁻¹) := by
    rw [h1, mul_inv, mul_inv, inv_inv]
    ring
  rw [h2]
  exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ ha h⟩

theorem diff_inv_eq (x : F) : (x + 1)⁻¹ + x⁻¹ = if x = 0 ∨ x = 1 then 1 else (x ^ 2 + x)⁻¹ := by
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : x = 1
  · simp [h1, CharTwo.add_self_eq_zero]
  rw [if_neg (by tauto)]
  have h1' : x + 1 ≠ 0 := fun h => h1 (by linear_combination h - CharTwo.two_eq_zero (R := F))
  have h2 : x ^ 2 + x = x * (x + 1) := by ring
  rw [h2]
  field_simp
  linear_combination x * CharTwo.two_eq_zero (R := F)

theorem diffCount_one_zero : diffCount (1 : F) 0 = 0 := by
  unfold diffCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x _
  rw [diff_inv_eq]
  split_ifs with h
  · exact one_ne_zero
  · push Not at h
    have : x ^ 2 + x ≠ 0 := by
      rw [show x ^ 2 + x = x * (x + 1) by ring]
      exact mul_ne_zero h.1 (fun h' => h.2 (by linear_combination h' - CharTwo.two_eq_zero (R := F)))
    exact inv_ne_zero this

theorem diffCount_one (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {c : F} (hc : c ≠ 0) :
    (diffCount (1 : F) c : ℤ) = 1 + chi n c⁻¹ + if c = 1 then 2 else 0 := by
  rw [← card_as hF hn]
  have hpt : ∀ x : F, (if (x + 1)⁻¹ + x⁻¹ = c then (1 : ℤ) else 0) =
      (if x ^ 2 + x = c⁻¹ then 1 else 0) +
        if c = 1 then ((if x = 0 then 1 else 0) + if x = 1 then 1 else 0) else 0 := by
    intro x
    rw [diff_inv_eq]
    have hci : c⁻¹ ≠ 0 := inv_ne_zero hc
    by_cases h0 : x = 0
    · subst h0
      by_cases hc1 : c = 1
      · subst hc1; simp
      · simp [Ne.symm hc1, hc1, hci.symm]
    by_cases h1 : x = 1
    · subst h1
      by_cases hc1 : c = 1
      · subst hc1; simp [CharTwo.add_self_eq_zero]
      · simp [Ne.symm hc1, hc1, CharTwo.add_self_eq_zero, hci.symm]
    simp [h0, h1, inv_eq_iff_eq_inv]
  unfold diffCount
  rw [natCast_card_filter, sum_congr rfl (fun x _ => hpt x), sum_add_distrib, sum_boole]
  congr 1
  by_cases hc1 : c = 1
  · simp only [hc1, if_true, sum_add_distrib, sum_ite_eq', mem_univ]
    norm_num
  · simp [hc1]

theorem chi_one : chi n (1 : F) = if Even n then 1 else -1 := by
  have h : absTr n (1 : F) = (n : F) := by simp [absTr]
  simp only [chi, h, CharP.cast_eq_zero_iff F 2, even_iff_two_dvd]

theorem diffCount_one_one (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) :
    diffCount (1 : F) 1 = if Even n then 4 else 2 := by
  have h := diffCount_one hF hn (one_ne_zero (α := F))
  rw [inv_one, chi_one, if_pos rfl] at h
  split_ifs at h ⊢ <;> omega

/-- Every differential count is at most `4`. -/
theorem diffCount_le_four (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (b : F) :
    diffCount a b ≤ 4 := by
  rw [diffCount_scale ha]
  by_cases hab : a * b = 0
  · rw [hab, diffCount_one_zero]; omega
  have h := diffCount_one hF hn hab
  have hchi : chi n (a * b)⁻¹ ≤ 1 := by unfold chi; split_ifs <;> norm_num
  split_ifs at h <;> omega

/-- **Nyberg.** Inversion is almost perfect nonlinear (every differential count `≤ 2`) exactly when `n` is odd. -/
theorem apn_iff (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) :
    (∀ a b : F, a ≠ 0 → diffCount a b ≤ 2) ↔ Odd n := by
  constructor
  · intro h
    have h1 := h 1 1 one_ne_zero
    rw [diffCount_one_one hF hn] at h1
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    rw [if_pos hodd] at h1
    omega
  · intro hodd a b ha
    rw [diffCount_scale ha]
    by_cases hab : a * b = 0
    · rw [hab, diffCount_one_zero]; omega
    by_cases h1 : a * b = 1
    · rw [h1, diffCount_one_one hF hn, if_neg (Nat.not_even_iff_odd.2 hodd)]
    have h := diffCount_one hF hn hab
    have hchi : chi n (a * b)⁻¹ ≤ 1 := by unfold chi; split_ifs <;> norm_num
    rw [if_neg h1] at h
    omega

/-- For even `n` the differential uniformity of inversion is exactly `4`. -/
theorem diffUniformity_even (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (he : Even n) :
    (∀ a b : F, a ≠ 0 → diffCount a b ≤ 4) ∧ diffCount (1 : F) 1 = 4 :=
  ⟨fun _ b ha => diffCount_le_four hF hn ha b, by rw [diffCount_one_one hF hn, if_pos he]⟩

/-- For odd `n` the differential uniformity of inversion is exactly `2`. -/
theorem diffUniformity_odd (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (ho : Odd n) :
    (∀ a b : F, a ≠ 0 → diffCount a b ≤ 2) ∧ diffCount (1 : F) 1 = 2 :=
  ⟨(apn_iff hF hn).2 ho, by rw [diffCount_one_one hF hn, if_neg (Nat.not_even_iff_odd.2 ho)]⟩

end Kloosterman

/-! ## 3. A concrete `𝔽_{2ⁿ}`: bit vectors modulo a primitive polynomial -/

section Bits

/-- Multiplication by `α`, a root of `Xⁿ + R(X)`, on bit vectors (bit `i` is the coefficient of `αⁱ`). -/
def step (n R x : ℕ) : ℕ := ((x <<< 1) % 2 ^ n) ^^^ (if x.testBit (n - 1) then R else 0)

/-- Multiplication by `α⁻¹` on bit vectors (that it inverts `step` is checked by `invOK`). -/
def stepInv (n R y : ℕ) : ℕ := if y.testBit 0 then ((y ^^^ R) >>> 1) ||| 2 ^ (n - 1) else y >>> 1

/-- `αⁱ` as a bit vector. -/
def expo (n R i : ℕ) : ℕ := (step n R)^[i] 1

/-- The order check: `α^k ≠ 1` along the next `k` steps from `x`, then `1`. -/
def orbitOK (n R : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == 1
  | k + 1, x => x != 1 && orbitOK n R k (step n R x)

/-- The check that `stepInv` undoes `step` below `k`. -/
def invOK (n R : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepInv n R (step n R k) == k && invOK n R k

/-- XOR of `g 0, …, g (k − 1)`. -/
def xorFold (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => xorFold g k ^^^ g k

theorem step_xor (n R x y : ℕ) : step n R (x ^^^ y) = step n R x ^^^ step n R y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [step, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  cases hx : x.testBit (n - 1) <;> cases hy : y.testBit (n - 1) <;> cases x.testBit (i - 1) <;>
    cases y.testBit (i - 1) <;> cases R.testBit i <;> cases decide (i < n) <;> cases decide (i ≥ 1) <;> simp

theorem step_zero (n R : ℕ) : step n R 0 = 0 := by simp [step]

theorem iterate_step_zero (n R k : ℕ) : (step n R)^[k] 0 = 0 := Function.iterate_fixed (step_zero n R) k

theorem iterate_step_xor (n R k x y : ℕ) :
    (step n R)^[k] (x ^^^ y) = (step n R)^[k] x ^^^ (step n R)^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, step_xor, ih]

theorem step_lt {n R : ℕ} (hR : R < 2 ^ n) (x : ℕ) : step n R x < 2 ^ n := by
  unfold step
  apply Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos n))
  split_ifs
  · exact hR
  · exact Nat.two_pow_pos n

theorem orbitOK_spec {n R : ℕ} :
    ∀ (k x : ℕ), orbitOK n R k x = true → (∀ i < k, (step n R)^[i] x ≠ 1) ∧ (step n R)^[k] x = 1
  | 0, x, h => by
    simp only [orbitOK, beq_iff_eq] at h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), h⟩
  | k + 1, x, h => by
    simp only [orbitOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := orbitOK_spec k _ h.2
    refine ⟨fun i hi => ?_, by rw [Function.iterate_succ_apply]; exact h2⟩
    cases i with
    | zero => simpa using h.1
    | succ i => rw [Function.iterate_succ_apply]; exact h1 i (by omega)

theorem invOK_spec {n R : ℕ} : ∀ k, invOK n R k = true → ∀ x < k, stepInv n R (step n R x) = x
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero _)
  | k + 1, h, x, hx => by
    simp only [invOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · exact invOK_spec k h.2 x hx
    · exact h.1

theorem mod_two_pow_succ (z k : ℕ) : z % 2 ^ (k + 1) = z % 2 ^ k ^^^ (if z.testBit k then 2 ^ k else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  split_ifs with h
  · rw [Nat.testBit_two_pow]
    rcases lt_trichotomy i k with hik | rfl | hik
    · simp [hik, Nat.lt_succ_of_lt hik, hik.ne']
    · simp [h]
    · simp [hik.ne, show ¬ i < k + 1 by omega, show ¬ i < k by omega]
  · simp only [Nat.zero_testBit, Bool.xor_false]
    rcases lt_trichotomy i k with hik | rfl | hik
    · simp [hik, Nat.lt_succ_of_lt hik]
    · simp [h]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega]

theorem xorFold_bits (z k : ℕ) : xorFold (fun i => if z.testBit i then 2 ^ i else 0) k = z % 2 ^ k := by
  induction k with
  | zero => simp [xorFold, Nat.mod_one]
  | succ k ih => rw [xorFold, ih, mod_two_pow_succ]

theorem xorFold_congr {g h : ℕ → ℕ} : ∀ {k : ℕ}, (∀ i < k, g i = h i) → xorFold g k = xorFold h k
  | 0, _ => rfl
  | k + 1, hgh => by
    rw [xorFold, xorFold, xorFold_congr (fun i hi => hgh i (by omega)), hgh k (by omega)]

end Bits

/-- The certificate that `Xⁿ + R(X)` is primitive: `α` has order exactly `2ⁿ − 1`. -/
class Cert (n R : ℕ) : Prop where
  two_le : 2 ≤ n
  R_lt : R < 2 ^ n
  orbit : orbitOK n R (2 ^ n - 2) (step n R 1) = true
  inv : invOK n R (2 ^ n) = true

section Expo

variable {n R : ℕ} [hC : Cert n R]

theorem Cert.one_lt (n R : ℕ) [hC : Cert n R] : 1 < 2 ^ n := Nat.one_lt_two_pow (by have := hC.two_le; omega)

theorem expo_lt (i : ℕ) : expo n R i < 2 ^ n := by
  cases i with
  | zero => exact Cert.one_lt n R
  | succ i => rw [expo, Function.iterate_succ_apply']; exact step_lt hC.R_lt _

theorem expo_add (i j : ℕ) : expo n R (i + j) = (step n R)^[i] (expo n R j) := by
  rw [expo, expo, Function.iterate_add_apply]

theorem expo_succ (i : ℕ) : expo n R (i + 1) = step n R (expo n R i) := by
  rw [expo, expo, Function.iterate_succ_apply']

theorem expo_period : expo n R (2 ^ n - 1) = 1 := by
  have h := (orbitOK_spec _ _ hC.orbit).2
  rw [← Function.iterate_succ_apply] at h
  have h2 : (2 ^ n - 2).succ = 2 ^ n - 1 := by have := (Cert.one_lt n R); omega
  rwa [h2] at h

theorem expo_ne_one {i : ℕ} (h0 : 0 < i) (h1 : i < 2 ^ n - 1) : expo n R i ≠ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h := (orbitOK_spec _ _ hC.orbit).1 j (by omega)
  rwa [← Function.iterate_succ_apply] at h

theorem expo_mul_period (q : ℕ) : expo n R ((2 ^ n - 1) * q) = 1 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, add_comm, expo_add, ih]; exact expo_period

theorem expo_mod (i : ℕ) : expo n R (i % (2 ^ n - 1)) = expo n R i := by
  conv_rhs => rw [← Nat.mod_add_div i (2 ^ n - 1)]
  rw [expo_add, expo_mul_period]
  rfl

theorem expo_ne_zero (i : ℕ) : expo n R i ≠ 0 := by
  intro h
  have h1 := expo_mul_period (n := n) (R := R) i
  have h2 : (2 ^ n - 1) * i = (2 ^ n - 2) * i + i := by
    have := (Cert.one_lt n R)
    rw [show 2 ^ n - 1 = (2 ^ n - 2) + 1 by omega, Nat.succ_mul]
  rw [h2, expo_add, h, iterate_step_zero] at h1
  exact zero_ne_one h1

theorem expo_inj {i j : ℕ} (hi : i < 2 ^ n - 1) (hj : j < 2 ^ n - 1) (h : expo n R i = expo n R j) : i = j := by
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi h.symm (Ne.symm hne) (by omega)
  have h1 : expo n R (2 ^ n - 1 - j + i) = 1 := by
    rw [expo_add, h, ← expo_add, show 2 ^ n - 1 - j + j = 2 ^ n - 1 by omega, expo_period]
  exact expo_ne_one (by omega) (by omega) h1

theorem expo_surj {x : ℕ} (h0 : 0 < x) (hx : x < 2 ^ n) : ∃ i < 2 ^ n - 1, expo n R i = x := by
  have hsub : (range (2 ^ n - 1)).image (expo n R) ⊆ (range (2 ^ n)).erase 0 := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    exact mem_erase.2 ⟨expo_ne_zero i, mem_range.2 (expo_lt i)⟩
  have hcard : ((range (2 ^ n)).erase 0).card ≤ ((range (2 ^ n - 1)).image (expo n R)).card := by
    rw [card_erase_of_mem (mem_range.2 (Nat.two_pow_pos n)), card_range,
      card_image_of_injOn (fun i hi j hj h => expo_inj (mem_range.1 hi) (mem_range.1 hj) h), card_range]
  have heq := eq_of_subset_of_card_le hsub hcard
  have hmem : x ∈ (range (2 ^ n)).erase 0 := mem_erase.2 ⟨by omega, mem_range.2 hx⟩
  rw [← heq] at hmem
  obtain ⟨i, hi, hix⟩ := mem_image.1 hmem
  exact ⟨i, mem_range.1 hi, hix⟩

theorem stepInv_step {x : ℕ} (hx : x < 2 ^ n) : stepInv n R (step n R x) = x :=
  invOK_spec _ hC.inv x hx

theorem stepInv_expo {i : ℕ} (hi : i < 2 ^ n - 1) : (stepInv n R)^[i] 1 = expo n R (2 ^ n - 1 - i) := by
  induction i with
  | zero => simp [expo_period]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [show 2 ^ n - 1 - i = (2 ^ n - 1 - (i + 1)) + 1 by omega, expo_succ, stepInv_step (expo_lt _)]

theorem expo_eq_two_pow {i : ℕ} (hi : i < n) : expo n R i = 2 ^ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [expo_succ, ih (by omega)]
    unfold step
    have h1 : (2 ^ i).testBit (n - 1) = false := by
      rw [Nat.testBit_two_pow]; simp; omega
    rw [h1, if_neg (by simp), Nat.xor_zero, Nat.shiftLeft_eq, pow_one, ← pow_succ,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hi)]

end Expo

/-- `𝔽_{2ⁿ}` as bit vectors below `2ⁿ`, multiplied modulo `Xⁿ + R(X)`. -/
@[ext] structure BinField (n R : ℕ) where
  val : ℕ
  isLt : val < 2 ^ n
deriving DecidableEq

namespace BinField

variable {n R : ℕ}

def equivFin : BinField n R ≃ Fin (2 ^ n) :=
  ⟨fun x => ⟨x.1, x.2⟩, fun i => ⟨i.1, i.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (BinField n R) := Fintype.ofEquiv _ equivFin.symm

theorem card_eq : Fintype.card (BinField n R) = 2 ^ n := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

variable [hC : Cert n R]

instance : Zero (BinField n R) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
instance : One (BinField n R) := ⟨⟨1, Cert.one_lt n R⟩⟩
instance : Add (BinField n R) := ⟨fun x y => ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩⟩
instance : Neg (BinField n R) := ⟨fun x => x⟩
instance : Sub (BinField n R) := ⟨fun x y => x + y⟩

/-- `αⁱ`. -/
def ex (i : ℕ) : BinField n R := ⟨expo n R i, expo_lt i⟩

/-- The discrete logarithm to base `α` (`0` at `0`). -/
noncomputable def lg (x : BinField n R) : ℕ :=
  if h : x.val = 0 then 0 else Classical.choose (expo_surj (R := R) (Nat.pos_of_ne_zero h) x.isLt)

noncomputable instance : Mul (BinField n R) :=
  ⟨fun x y => if x.val = 0 ∨ y.val = 0 then 0 else ex (lg x + lg y)⟩

@[simp] theorem val_zero : (0 : BinField n R).val = 0 := rfl
@[simp] theorem val_one : (1 : BinField n R).val = 1 := rfl
@[simp] theorem val_add (x y : BinField n R) : (x + y).val = x.val ^^^ y.val := rfl
@[simp] theorem val_ex (i : ℕ) : (ex i : BinField n R).val = expo n R i := rfl

theorem mul_def (x y : BinField n R) : x * y = if x.val = 0 ∨ y.val = 0 then 0 else ex (lg x + lg y) := rfl

theorem lg_spec {x : BinField n R} (h : x.val ≠ 0) : lg x < 2 ^ n - 1 ∧ expo n R (lg x) = x.val := by
  unfold lg
  rw [dif_neg h]
  exact Classical.choose_spec (expo_surj (R := R) (Nat.pos_of_ne_zero h) x.isLt)

theorem ex_lg {x : BinField n R} (h : x.val ≠ 0) : ex (lg x) = x := BinField.ext (lg_spec h).2

theorem ex_mod (i : ℕ) : (ex (i % (2 ^ n - 1)) : BinField n R) = ex i := BinField.ext (expo_mod i)

theorem ex_lg_add (k c : ℕ) : (ex (lg (ex k : BinField n R) + c) : BinField n R) = ex (k + c) := by
  apply BinField.ext
  simp only [val_ex]
  rw [add_comm, expo_add, (lg_spec (x := (ex k : BinField n R)) (expo_ne_zero k)).2, val_ex, ← expo_add, add_comm]

theorem val_mul {x : BinField n R} (hx : x.val ≠ 0) (y : BinField n R) :
    (x * y).val = (step n R)^[lg x] y.val := by
  rw [mul_def]
  by_cases hy : y.val = 0
  · rw [if_pos (Or.inr hy), hy, iterate_step_zero]; rfl
  · rw [if_neg (by tauto), val_ex, expo_add, (lg_spec hy).2]

theorem ex_ne_zero (i : ℕ) : (ex i : BinField n R).val ≠ 0 := expo_ne_zero i

theorem ex_add_lg (k c : ℕ) : (ex (c + lg (ex k : BinField n R)) : BinField n R) = ex (c + k) := by
  rw [add_comm c, ex_lg_add, add_comm]

theorem mul_of_left {x : BinField n R} (hx : x.val = 0) (y : BinField n R) : x * y = 0 := by
  rw [mul_def, if_pos (Or.inl hx)]

theorem mul_of_right {y : BinField n R} (hy : y.val = 0) (x : BinField n R) : x * y = 0 := by
  rw [mul_def, if_pos (Or.inr hy)]

theorem mul_of_ne {x y : BinField n R} (hx : x.val ≠ 0) (hy : y.val ≠ 0) : x * y = ex (lg x + lg y) := by
  rw [mul_def, if_neg (by tauto)]

theorem mul_comm' (x y : BinField n R) : x * y = y * x := by
  by_cases hx : x.val = 0
  · rw [mul_of_left hx, mul_of_right hx]
  by_cases hy : y.val = 0
  · rw [mul_of_right hy, mul_of_left hy]
  rw [mul_of_ne hx hy, mul_of_ne hy hx, add_comm]

theorem lg_one : lg (1 : BinField n R) = 0 := by
  have h := lg_spec (x := (1 : BinField n R)) one_ne_zero
  exact expo_inj h.1 (by have := Cert.one_lt n R; omega) h.2

noncomputable instance commRing : CommRing (BinField n R) where
  add_assoc x y z := BinField.ext (Nat.xor_assoc _ _ _)
  zero_add x := BinField.ext (Nat.zero_xor _)
  add_zero x := BinField.ext (Nat.xor_zero _)
  add_comm x y := BinField.ext (Nat.xor_comm _ _)
  neg_add_cancel x := BinField.ext (Nat.xor_self _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := rfl
  mul_comm := mul_comm'
  mul_assoc x y z := by
    by_cases hx : x.val = 0
    · rw [mul_of_left hx y, mul_of_left rfl z, mul_of_left hx]
    by_cases hy : y.val = 0
    · rw [mul_of_right hy x, mul_of_left rfl z, mul_of_left hy z, mul_of_right rfl x]
    by_cases hz : z.val = 0
    · rw [mul_of_right hz (x * y), mul_of_right hz y, mul_of_right rfl x]
    rw [mul_of_ne hx hy, mul_of_ne hy hz, mul_of_ne (ex_ne_zero _) hz, mul_of_ne hx (ex_ne_zero _), ex_lg_add,
      ex_add_lg, add_assoc]
  one_mul x := by
    apply BinField.ext
    rw [val_mul one_ne_zero, lg_one]
    rfl
  mul_one x := by
    by_cases hx : x.val = 0
    · rw [mul_of_left hx]; exact (BinField.ext hx.symm)
    rw [mul_of_ne hx one_ne_zero, lg_one, add_zero, ex_lg hx]
  left_distrib x y z := by
    apply BinField.ext
    by_cases hx : x.val = 0
    · simp only [mul_of_left hx, val_add, val_zero, Nat.xor_self]
    · simp only [val_add, val_mul hx, iterate_step_xor]
  right_distrib x y z := by
    apply BinField.ext
    by_cases hz : z.val = 0
    · simp only [mul_of_right hz, val_add, val_zero, Nat.xor_self]
    · simp only [fun w => mul_comm' w z, val_add, val_mul hz, iterate_step_xor]
  zero_mul x := mul_of_left rfl x
  mul_zero x := mul_of_right rfl x

noncomputable instance field : Field (BinField n R) where
  __ := commRing
  inv x := if x.val = 0 then 0 else ex (2 ^ n - 1 - lg x)
  mul_inv_cancel x hx := by
    have hx' : x.val ≠ 0 := fun h => hx (BinField.ext h)
    show x * (if x.val = 0 then 0 else ex (2 ^ n - 1 - lg x)) = 1
    rw [if_neg hx', mul_of_ne hx' (ex_ne_zero _), ex_add_lg,
      show lg x + (2 ^ n - 1 - lg x) = 2 ^ n - 1 by have := (lg_spec hx').1; omega]
    exact BinField.ext expo_period
  inv_zero := by
    show (if (0 : BinField n R).val = 0 then 0 else ex (2 ^ n - 1 - lg (0 : BinField n R))) = 0
    exact if_pos rfl
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg BinField.val h)⟩
  nnqsmul := _
  qsmul := _

instance charP : CharP (BinField n R) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
    (by rw [← one_add_one_eq_two]; exact BinField.ext (Nat.xor_self 1))

theorem ex_zero : (ex 0 : BinField n R) = 1 := rfl

theorem ex_period : (ex (2 ^ n - 1) : BinField n R) = 1 := BinField.ext expo_period

theorem ex_ne_zero' (i : ℕ) : (ex i : BinField n R) ≠ 0 := fun h => ex_ne_zero i (congrArg val h)

theorem ex_mul (i j : ℕ) : (ex i : BinField n R) * ex j = ex (i + j) := by
  rw [mul_of_ne (ex_ne_zero i) (ex_ne_zero j), ex_lg_add, ex_add_lg]

theorem ex_pow (i k : ℕ) : (ex i : BinField n R) ^ k = ex (i * k) := by
  induction k with
  | zero => rw [pow_zero, Nat.mul_zero, ex_zero]
  | succ k ih => rw [pow_succ, ih, ex_mul, Nat.mul_succ]

theorem ex_inv {i : ℕ} (hi : i < 2 ^ n - 1) : (ex i : BinField n R)⁻¹ = ex (2 ^ n - 1 - i) := by
  apply inv_eq_of_mul_eq_one_right
  rw [ex_mul, show i + (2 ^ n - 1 - i) = 2 ^ n - 1 by omega, ex_period]

theorem univ_eq : (univ : Finset (BinField n R)) = insert 0 ((range (2 ^ n - 1)).image ex) := by
  ext x
  simp only [mem_univ, true_iff, mem_insert, mem_image, mem_range]
  by_cases hx : x.val = 0
  · exact Or.inl (BinField.ext hx)
  · obtain ⟨i, hi, hix⟩ := expo_surj (R := R) (Nat.pos_of_ne_zero hx) x.isLt
    exact Or.inr ⟨i, hi, BinField.ext hix⟩

theorem ex_injOn : Set.InjOn (ex : ℕ → BinField n R) (range (2 ^ n - 1) : Set ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact expo_inj hi hj (congrArg val h)

theorem zero_notMem : (0 : BinField n R) ∉ (range (2 ^ n - 1)).image ex := by
  simp only [mem_image, not_exists, not_and]
  intro i _ h
  exact ex_ne_zero i (congrArg val h)

/-- A sum over the field is the value at `0` plus the sum over the powers of `α`. -/
theorem sum_univ_eq {M : Type*} [AddCommMonoid M] (f : BinField n R → M) :
    ∑ x, f x = f 0 + ∑ i ∈ range (2 ^ n - 1), f (ex i) := by
  rw [univ_eq, sum_insert zero_notMem, sum_image ex_injOn]

theorem univ_val : (univ : Finset (BinField n R)).val = 0 ::ₘ (range (2 ^ n - 1)).val.map ex := by
  rw [univ_eq, insert_val_of_notMem zero_notMem, image_val_of_injOn ex_injOn]

theorem val_sum (f : ℕ → BinField n R) (k : ℕ) :
    (∑ i ∈ range k, f i).val = xorFold (fun i => (f i).val) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, val_add, ih, xorFold]

theorem eq_sum_bits (x : BinField n R) : x = ∑ i ∈ range n, if x.val.testBit i then ex i else 0 := by
  apply BinField.ext
  rw [val_sum, xorFold_congr (h := fun i => if x.val.testBit i then 2 ^ i else 0), xorFold_bits,
    Nat.mod_eq_of_lt x.isLt]
  intro i hi
  split_ifs <;> simp [expo_eq_two_pow hi]

end BinField

/-! ### The trace on the model: one bit -/

/-- Squaring on bit vectors, through the squares `α^{2i}` of the basis. -/
def sqN (n R z : ℕ) : ℕ := xorFold (fun i => if z.testBit i then expo n R (2 * i) else 0) n

/-- `z ⊕ z² ⊕ z⁴ ⊕ ⋯` (`j` terms) by bit-vector squaring. -/
def trAux (n R : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, z => z ^^^ trAux n R j (sqN n R z)

/-- The trace of `αᵏ`, computed by iterated bit-vector squaring. -/
def trN (n R k : ℕ) : ℕ := trAux n R n (2 ^ k)

theorem xorFold_succ' (g : ℕ → ℕ) : ∀ j, xorFold g (j + 1) = g 0 ^^^ xorFold (fun i => g (i + 1)) j
  | 0 => by simp [xorFold]
  | j + 1 => by rw [xorFold, xorFold_succ' g j, xorFold, Nat.xor_assoc]

theorem trAux_eq (n R : ℕ) : ∀ j z, trAux n R j z = xorFold (fun i => (sqN n R)^[i] z) j
  | 0, _ => rfl
  | j + 1, z => by
    rw [trAux, trAux_eq n R j, xorFold_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

/-- The trace certificate: `Tr(αᵏ) = [k = b]` for `k < n`, so the trace reads bit `b`. -/
def traceOK (n R b : ℕ) : Bool :=
  decide (b < n) && (List.range n).all (fun k => trN n R k == if k = b then 1 else 0)

theorem traceOK_spec {n R b : ℕ} (h : traceOK n R b = true) :
    b < n ∧ ∀ k < n, trN n R k = if k = b then 1 else 0 := by
  simp only [traceOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨h.1, fun k hk => h.2 k hk⟩

theorem absTr_zero' {A : Type*} [CommRing A] (n : ℕ) : absTr n (0 : A) = 0 := by
  simp [absTr]

theorem absTr_sum {A ι : Type*} [CommRing A] [CharP A 2] (n : ℕ) (s : Finset ι) (f : ι → A) :
    absTr n (∑ i ∈ s, f i) = ∑ i ∈ s, absTr n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absTr_zero']
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, absTr_add, ih]

namespace BinField

variable {n R : ℕ} [hC : Cert n R]

theorem val_sq (x : BinField n R) : (x ^ 2).val = sqN n R x.val := by
  conv_lhs => rw [eq_sum_bits x]
  rw [sum_pow_char, val_sum]
  apply xorFold_congr
  intro i _
  split_ifs <;> simp [ex_pow, mul_comm]

theorem val_pow_two_pow (x : BinField n R) (j : ℕ) : (x ^ 2 ^ j).val = (sqN n R)^[j] x.val := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, val_sq, ih, Function.iterate_succ_apply']

theorem absTr_ex {b k : ℕ} (ht : traceOK n R b = true) (hk : k < n) :
    absTr n (ex k : BinField n R) = if k = b then 1 else 0 := by
  apply BinField.ext
  rw [absTr, val_sum]
  simp only [val_pow_two_pow, val_ex, expo_eq_two_pow hk]
  rw [← trAux_eq, ← trN, (traceOK_spec ht).2 k hk]
  split_ifs <;> rfl

theorem absTr_eq {b : ℕ} (ht : traceOK n R b = true) (x : BinField n R) :
    absTr n x = if x.val.testBit b then 1 else 0 := by
  conv_lhs => rw [eq_sum_bits x]
  rw [absTr_sum]
  have h : ∀ i ∈ range n, absTr n (if x.val.testBit i then ex i else (0 : BinField n R)) =
      if i = b then (if x.val.testBit b then 1 else 0) else 0 := by
    intro i hi
    have hi' := mem_range.1 hi
    by_cases h1 : x.val.testBit i
    · rw [if_pos h1, absTr_ex ht hi']
      by_cases h2 : i = b
      · subst h2; rw [if_pos rfl, if_pos rfl, if_pos h1]
      · rw [if_neg h2, if_neg h2]
    · rw [if_neg h1, absTr_zero']
      by_cases h2 : i = b
      · subst h2; rw [if_pos rfl, if_neg h1]
      · rw [if_neg h2]
  rw [sum_congr rfl h, sum_ite_eq', if_pos (mem_range.2 (traceOK_spec ht).1)]

/-- On the model the sign character reads one bit. -/
theorem chi_eq {b : ℕ} (ht : traceOK n R b = true) (x : BinField n R) :
    chi n x = if x.val.testBit b then -1 else 1 := by
  unfold chi
  rw [absTr_eq ht]
  split_ifs <;> simp_all

end BinField

/-! ### Kloosterman sums on the model, by a register loop -/

/-- Counts `i < k` with bit `b` of `αⁱu ⊕ α⁻ⁱw` set. -/
def kcount (n R b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | k + 1, u, w, c => if (u ^^^ w).testBit b then kcount n R b k (step n R u) (stepInv n R w) (c + 1)
      else kcount n R b k (step n R u) (stepInv n R w) c

/-- The counts for `a = α⁰, α¹, …`. -/
def allC (n R b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, a => kcount n R b (2 ^ n - 1) a 1 0 :: allC n R b j (step n R a)

/-- `K(αʲ)` for `j < 2ⁿ − 1`. -/
def kTable (n R b : ℕ) : List ℤ := (allC n R b (2 ^ n - 1) 1).map (fun c : ℕ => (2 : ℤ) ^ n - 2 * (c : ℤ))

theorem kcount_eq (n R b : ℕ) : ∀ (k u w c : ℕ), (kcount n R b k u w c : ℤ) =
    c + ∑ i ∈ range k, (((step n R)^[i] u ^^^ (stepInv n R)^[i] w).testBit b).toNat
  | 0, u, w, c => by simp [kcount]
  | k + 1, u, w, c => by
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    unfold kcount
    by_cases h : (u ^^^ w).testBit b
    · rw [if_pos h, kcount_eq n R b k, h, Bool.toNat_true]; push_cast; ring
    · rw [if_neg h, kcount_eq n R b k, Bool.eq_false_iff.2 h, Bool.toNat_false]; push_cast; ring

theorem allC_length (n R b : ℕ) : ∀ k a, (allC n R b k a).length = k
  | 0, _ => rfl
  | k + 1, a => by simp [allC, allC_length n R b k]

theorem allC_get (n R b : ℕ) : ∀ k a i (hi : i < (allC n R b k a).length),
    (allC n R b k a)[i] = kcount n R b (2 ^ n - 1) ((step n R)^[i] a) 1 0
  | 0, _, i, hi => by simp [allC] at hi
  | k + 1, a, 0, _ => rfl
  | k + 1, a, i + 1, hi => by
    simp only [allC, List.getElem_cons_succ]
    rw [allC_get n R b k, Function.iterate_succ_apply]

namespace BinField

variable {n R : ℕ} [hC : Cert n R]

theorem kloosterman_ex {b : ℕ} (ht : traceOK n R b = true) {j : ℕ} (_hj : j < 2 ^ n - 1) :
    kloosterman n (ex j : BinField n R) = 2 ^ n - 2 * (kcount n R b (2 ^ n - 1) (expo n R j) 1 0 : ℤ) := by
  unfold kloosterman
  rw [sum_univ_eq, inv_zero, mul_zero, add_zero, chi_zero, kcount_eq, Nat.cast_zero, zero_add, Nat.cast_sum,
    mul_sum]
  have h : ∀ i ∈ range (2 ^ n - 1), chi n ((ex i : BinField n R)⁻¹ + ex j * ex i) =
      1 - 2 * ((((step n R)^[i] (expo n R j) ^^^ (stepInv n R)^[i] 1).testBit b).toNat : ℤ) := by
    intro i hi
    rw [ex_inv (mem_range.1 hi), ex_mul, chi_eq ht, val_add, val_ex, val_ex, stepInv_expo (mem_range.1 hi),
      add_comm j i, expo_add, Nat.xor_comm]
    cases ((step n R)^[i] (expo n R j) ^^^ expo n R (2 ^ n - 1 - i)).testBit b <;> simp
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, card_range]
  have h2 : (1 : ℤ) + ((2 ^ n - 1 : ℕ) : ℤ) = 2 ^ n := by
    have := Cert.one_lt n R
    push_cast [Nat.cast_sub this.le]
    ring
  simp only [nsmul_eq_mul, mul_one]
  linarith

/-- **The Kloosterman spectrum of the model**: the multiset of `K(a)`, `a ∈ 𝔽_{2ⁿ}`, is `0` (at `a = 0`) together
with the table `kTable` computed by the register loop. -/
theorem spectrum_eq {b : ℕ} (ht : traceOK n R b = true) :
    (univ : Finset (BinField n R)).val.map (kloosterman n) = ((0 : ℤ) :: kTable n R b : List ℤ) := by
  rw [univ_val, Multiset.map_cons, kloosterman_zero card_eq (by have := hC.two_le; omega), Multiset.map_map]
  rw [← Multiset.cons_coe]
  congr 1
  rw [Finset.range_val, Multiset.range, Multiset.map_coe]
  congr 1
  apply List.ext_getElem
  · simp [kTable, allC_length]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, kTable]
    rw [kloosterman_ex ht (by simpa using h1), allC_get]
    rfl

theorem card_kloosterman_eq {b : ℕ} (ht : traceOK n R b = true) (s : ℤ) :
    (univ.filter fun a : BinField n R => kloosterman n a = s).card = ((0 : ℤ) :: kTable n R b).count s := by
  rw [← Multiset.coe_count, ← spectrum_eq ht, Multiset.count_map]
  change Multiset.card (Finset.filter _ univ).val = _
  rw [filter_val]
  congr 1
  apply Multiset.filter_congr
  intro a _
  exact eq_comm

theorem kloosterman_mem {b : ℕ} (ht : traceOK n R b = true) (a : BinField n R) :
    kloosterman n a ∈ ((0 : ℤ) :: kTable n R b) := by
  have h : kloosterman n a ∈ (univ : Finset (BinField n R)).val.map (kloosterman n) :=
    Multiset.mem_map_of_mem _ (mem_univ a)
  rw [spectrum_eq ht] at h
  exact Multiset.mem_coe.1 h

end BinField

/-- The spectrum check: every value of `L` is in `tab`, and each `tab` value occurs as often as `tab` says. -/
def specOK (L : List ℤ) (tab : List (ℤ × ℕ)) : Bool :=
  L.all (fun s => (tab.map Prod.fst).contains s) && tab.all (fun p => L.count p.1 == p.2)

theorem spectrum_of_specOK {n R b : ℕ} [Cert n R] (ht : traceOK n R b = true) {tab : List (ℤ × ℕ)}
    (h : specOK ((0 : ℤ) :: kTable n R b) tab = true) :
    (∀ a : BinField n R, kloosterman n a ∈ tab.map Prod.fst) ∧
      ∀ p ∈ tab, (univ.filter fun a : BinField n R => kloosterman n a = p.1).card = p.2 := by
  simp only [specOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  refine ⟨fun a => h.1 _ (BinField.kloosterman_mem ht a), fun p hp => ?_⟩
  rw [BinField.card_kloosterman_eq ht]
  exact h.2 p hp

/-! ## 4. The twist at `n = 3, …, 8` -/

instance cert3 : Cert 3 3 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
instance cert4 : Cert 4 3 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
instance cert5 : Cert 5 9 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
instance cert6 : Cert 6 3 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
instance cert7 : Cert 7 3 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
instance cert8 : Cert 8 29 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩

/-- `𝔽₈ = 𝔽₂[α]/(α³ + α + 1)`. -/
abbrev F8 := BinField 3 3
/-- `𝔽₁₆ = 𝔽₂[α]/(α⁴ + α + 1)`. -/
abbrev F16 := BinField 4 3
/-- `𝔽₃₂ = 𝔽₂[α]/(α⁵ + α³ + 1)`. -/
abbrev F32 := BinField 5 9
/-- `𝔽₆₄ = 𝔽₂[α]/(α⁶ + α + 1)`. -/
abbrev F64 := BinField 6 3
/-- `𝔽₁₂₈ = 𝔽₂[α]/(α⁷ + α + 1)`. -/
abbrev F128 := BinField 7 3
/-- `𝔽₂₅₆ = 𝔽₂[α]/(α⁸ + α⁴ + α³ + α² + 1)`. -/
abbrev F256 := BinField 8 29

theorem trace3 : traceOK 3 3 0 = true := by decide +kernel
theorem trace4 : traceOK 4 3 3 = true := by decide +kernel
theorem trace5 : traceOK 5 9 0 = true := by decide +kernel
theorem trace6 : traceOK 6 3 5 = true := by decide +kernel
theorem trace7 : traceOK 7 3 0 = true := by decide +kernel
theorem trace8 : traceOK 8 29 5 = true := by decide +kernel

/-- A Walsh value of `π` with `u ≠ 0` that some Kloosterman sum takes. -/
theorem exists_walsh_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} {s : ℤ}
    (h : 0 < (univ.filter fun a : F => kloosterman n a = s).card) : ∃ u v : F, u ≠ 0 ∧ walsh n u v = s := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 h
  refine ⟨1, a, one_ne_zero, ?_⟩
  simp only [walsh, one_mul]
  simpa [kloosterman] using (Finset.mem_filter.1 ha).2

theorem walsh_mem {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ} {S : List ℤ}
    (hK : ∀ a : F, kloosterman n a ∈ S) {u : F} (hu : u ≠ 0) (v : F) : walsh n u v ∈ S := by
  rw [walsh_eq_kloosterman hu]
  exact hK _

/-- **n = 3.** The Kloosterman sums over `𝔽₈`: `−4` once, `0` four times, `4` three times. -/
theorem spectrum_3 : (∀ a : F8, kloosterman 3 a ∈ [-4, 0, 4]) ∧
    ∀ p ∈ ([(-4, 1), (0, 4), (4, 3)] : List (ℤ × ℕ)),
      (univ.filter fun a : F8 => kloosterman 3 a = p.1).card = p.2 :=
  spectrum_of_specOK (tab := [(-4, 1), (0, 4), (4, 3)]) trace3 (by decide +kernel)

/-- **n = 4.** Over `𝔽₁₆`: `−4` (4), `0` (6), `4` (4), `8` (2). -/
theorem spectrum_4 : (∀ a : F16, kloosterman 4 a ∈ [-4, 0, 4, 8]) ∧
    ∀ p ∈ ([(-4, 4), (0, 6), (4, 4), (8, 2)] : List (ℤ × ℕ)),
      (univ.filter fun a : F16 => kloosterman 4 a = p.1).card = p.2 :=
  spectrum_of_specOK (tab := [(-4, 4), (0, 6), (4, 4), (8, 2)]) trace4 (by decide +kernel)

/-- **n = 5.** Over `𝔽₃₂`: `−8` (5), `−4` (5), `0` (6), `4` (10), `8` (5), `12` (1). -/
theorem spectrum_5 : (∀ a : F32, kloosterman 5 a ∈ [-8, -4, 0, 4, 8, 12]) ∧
    ∀ p ∈ ([(-8, 5), (-4, 5), (0, 6), (4, 10), (8, 5), (12, 1)] : List (ℤ × ℕ)),
      (univ.filter fun a : F32 => kloosterman 5 a = p.1).card = p.2 :=
  spectrum_of_specOK (tab := [(-8, 5), (-4, 5), (0, 6), (4, 10), (8, 5), (12, 1)]) trace5 (by decide +kernel)

/-- **n = 6.** Over `𝔽₆₄`: `−12` (6), `−8` (7), `−4` (12), `0` (13), `4` (6), `8` (9), `12` (8), `16` (3). -/
theorem spectrum_6 : (∀ a : F64, kloosterman 6 a ∈ [-12, -8, -4, 0, 4, 8, 12, 16]) ∧
    ∀ p ∈ ([(-12, 6), (-8, 7), (-4, 12), (0, 13), (4, 6), (8, 9), (12, 8), (16, 3)] : List (ℤ × ℕ)),
      (univ.filter fun a : F64 => kloosterman 6 a = p.1).card = p.2 :=
  spectrum_of_specOK (tab := [(-12, 6), (-8, 7), (-4, 12), (0, 13), (4, 6), (8, 9), (12, 8), (16, 3)]) trace6 (by decide +kernel)

/-- **n = 7.** Over `𝔽₁₂₈`: every multiple of `4` from `−20` to `20`. -/
theorem spectrum_7 : (∀ a : F128, kloosterman 7 a ∈ [-20, -16, -12, -8, -4, 0, 4, 8, 12, 16, 20]) ∧
    ∀ p ∈ ([(-20, 7), (-16, 7), (-12, 8), (-8, 21), (-4, 7), (0, 15), (4, 21), (8, 7), (12, 14), (16, 14),
      (20, 7)] : List (ℤ × ℕ)), (univ.filter fun a : F128 => kloosterman 7 a = p.1).card = p.2 :=
  spectrum_of_specOK (tab := [(-20, 7), (-16, 7), (-12, 8), (-8, 21), (-4, 7), (0, 15), (4, 21), (8, 7), (12, 14), (16, 14),
      (20, 7)]) trace7 (by decide +kernel)

/-- **n = 8.** Over `𝔽₂₅₆`: every multiple of `4` from `−28` to `32`. -/
theorem spectrum_8 :
    (∀ a : F256, kloosterman 8 a ∈ [-28, -24, -20, -16, -12, -8, -4, 0, 4, 8, 12, 16, 20, 24, 28, 32]) ∧
    ∀ p ∈ ([(-28, 8), (-24, 16), (-20, 8), (-16, 18), (-12, 24), (-8, 16), (-4, 32), (0, 17), (4, 16), (8, 20),
      (12, 16), (16, 16), (20, 16), (24, 20), (28, 8), (32, 5)] : List (ℤ × ℕ)),
      (univ.filter fun a : F256 => kloosterman 8 a = p.1).card = p.2 :=
  spectrum_of_specOK (tab := [(-28, 8), (-24, 16), (-20, 8), (-16, 18), (-12, 24), (-8, 16), (-4, 32), (0, 17), (4, 16), (8, 20),
      (12, 16), (16, 16), (20, 16), (24, 20), (28, 8), (32, 5)]) trace8 (by decide +kernel)

/-- **Almost bent at n = 3.** Every Walsh value of inversion on `𝔽₈` with `u ≠ 0` is `0` or `±4 = ±2^{(n+1)/2}`. -/
theorem almostBent_3 : ∀ u v : F8, u ≠ 0 → walsh 3 u v = 0 ∨ |walsh 3 u v| = 4 := by
  intro u v hu
  have h := walsh_mem spectrum_3.1 hu v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> rw [h] <;> norm_num

/-- The largest Walsh value, attained: `max |W| = 4, 8, 12, 16, 20, 32` for `n = 3, …, 8`. -/
theorem walsh_max_3 : (∀ u v : F8, u ≠ 0 → |walsh 3 u v| ≤ 4) ∧ ∃ u v : F8, u ≠ 0 ∧ walsh 3 u v = 4 := by
  refine ⟨fun u v hu => ?_, exists_walsh_eq (by rw [spectrum_3.2 (4, 3) (by simp)]; norm_num)⟩
  have h := walsh_mem spectrum_3.1 hu v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem walsh_max_4 : (∀ u v : F16, u ≠ 0 → |walsh 4 u v| ≤ 8) ∧ ∃ u v : F16, u ≠ 0 ∧ walsh 4 u v = 8 := by
  refine ⟨fun u v hu => ?_, exists_walsh_eq (by rw [spectrum_4.2 (8, 2) (by simp)]; norm_num)⟩
  have h := walsh_mem spectrum_4.1 hu v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> rw [h] <;> norm_num

theorem walsh_max_5 : (∀ u v : F32, u ≠ 0 → |walsh 5 u v| ≤ 12) ∧ ∃ u v : F32, u ≠ 0 ∧ walsh 5 u v = 12 := by
  refine ⟨fun u v hu => ?_, exists_walsh_eq (by rw [spectrum_5.2 (12, 1) (by simp)]; norm_num)⟩
  have h := walsh_mem spectrum_5.1 hu v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem walsh_max_6 : (∀ u v : F64, u ≠ 0 → |walsh 6 u v| ≤ 16) ∧ ∃ u v : F64, u ≠ 0 ∧ walsh 6 u v = 16 := by
  refine ⟨fun u v hu => ?_, exists_walsh_eq (by rw [spectrum_6.2 (16, 3) (by simp)]; norm_num)⟩
  have h := walsh_mem spectrum_6.1 hu v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem walsh_max_7 : (∀ u v : F128, u ≠ 0 → |walsh 7 u v| ≤ 20) ∧
    ∃ u v : F128, u ≠ 0 ∧ walsh 7 u v = 20 := by
  refine ⟨fun u v hu => ?_, exists_walsh_eq (by rw [spectrum_7.2 (20, 7) (by simp)]; norm_num)⟩
  have h := walsh_mem spectrum_7.1 hu v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem walsh_max_8 : (∀ u v : F256, u ≠ 0 → |walsh 8 u v| ≤ 32) ∧
    ∃ u v : F256, u ≠ 0 ∧ walsh 8 u v = 32 := by
  refine ⟨fun u v hu => ?_, exists_walsh_eq (by rw [spectrum_8.2 (32, 5) (by simp)]; norm_num)⟩
  have h := walsh_mem spectrum_8.1 hu v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- **Not almost bent for n ≥ 4**: the Walsh spectrum has two different nonzero magnitudes, `4` and the maximum. -/
theorem not_almostBent_4 : ∃ u v u' v' : F16, u ≠ 0 ∧ u' ≠ 0 ∧ walsh 4 u v = 4 ∧ walsh 4 u' v' = 8 := by
  obtain ⟨u, v, hu, h⟩ := exists_walsh_eq (F := F16) (n := 4) (s := 4)
    (by rw [spectrum_4.2 (4, 4) (by simp)]; norm_num)
  obtain ⟨u', v', hu', h'⟩ := walsh_max_4.2
  exact ⟨u, v, u', v', hu, hu', h, h'⟩

theorem not_almostBent_5 : ∃ u v u' v' : F32, u ≠ 0 ∧ u' ≠ 0 ∧ walsh 5 u v = 4 ∧ walsh 5 u' v' = 12 := by
  obtain ⟨u, v, hu, h⟩ := exists_walsh_eq (F := F32) (n := 5) (s := 4)
    (by rw [spectrum_5.2 (4, 10) (by simp)]; norm_num)
  obtain ⟨u', v', hu', h'⟩ := walsh_max_5.2
  exact ⟨u, v, u', v', hu, hu', h, h'⟩

theorem not_almostBent_6 : ∃ u v u' v' : F64, u ≠ 0 ∧ u' ≠ 0 ∧ walsh 6 u v = 4 ∧ walsh 6 u' v' = 16 := by
  obtain ⟨u, v, hu, h⟩ := exists_walsh_eq (F := F64) (n := 6) (s := 4)
    (by rw [spectrum_6.2 (4, 6) (by simp)]; norm_num)
  obtain ⟨u', v', hu', h'⟩ := walsh_max_6.2
  exact ⟨u, v, u', v', hu, hu', h, h'⟩

theorem not_almostBent_7 : ∃ u v u' v' : F128, u ≠ 0 ∧ u' ≠ 0 ∧ walsh 7 u v = 4 ∧ walsh 7 u' v' = 20 := by
  obtain ⟨u, v, hu, h⟩ := exists_walsh_eq (F := F128) (n := 7) (s := 4)
    (by rw [spectrum_7.2 (4, 21) (by simp)]; norm_num)
  obtain ⟨u', v', hu', h'⟩ := walsh_max_7.2
  exact ⟨u, v, u', v', hu, hu', h, h'⟩

theorem not_almostBent_8 : ∃ u v u' v' : F256, u ≠ 0 ∧ u' ≠ 0 ∧ walsh 8 u v = 4 ∧ walsh 8 u' v' = 32 := by
  obtain ⟨u, v, hu, h⟩ := exists_walsh_eq (F := F256) (n := 8) (s := 4)
    (by rw [spectrum_8.2 (4, 16) (by simp)]; norm_num)
  obtain ⟨u', v', hu', h'⟩ := walsh_max_8.2
  exact ⟨u, v, u', v', hu, hu', h, h'⟩

/-- **The Weil bound, checked** at `n = 3, …, 8`: `(W − 1)² ≤ 4q`, i.e. `|K(a) − 1| ≤ 2√q`. -/
theorem weil_3_to_8 :
    (∀ u v : F8, u ≠ 0 → (walsh 3 u v - 1) ^ 2 ≤ 4 * 2 ^ 3) ∧
    (∀ u v : F16, u ≠ 0 → (walsh 4 u v - 1) ^ 2 ≤ 4 * 2 ^ 4) ∧
    (∀ u v : F32, u ≠ 0 → (walsh 5 u v - 1) ^ 2 ≤ 4 * 2 ^ 5) ∧
    (∀ u v : F64, u ≠ 0 → (walsh 6 u v - 1) ^ 2 ≤ 4 * 2 ^ 6) ∧
    (∀ u v : F128, u ≠ 0 → (walsh 7 u v - 1) ^ 2 ≤ 4 * 2 ^ 7) ∧
    (∀ u v : F256, u ≠ 0 → (walsh 8 u v - 1) ^ 2 ≤ 4 * 2 ^ 8) := by
  refine ⟨fun u v hu => ?_, fun u v hu => ?_, fun u v hu => ?_, fun u v hu => ?_, fun u v hu => ?_,
    fun u v hu => ?_⟩
  · exact (by decide : ∀ s ∈ ([-4, 0, 4] : List ℤ), (s - 1) ^ 2 ≤ 4 * 2 ^ 3) _ (walsh_mem spectrum_3.1 hu v)
  · exact (by decide : ∀ s ∈ ([-4, 0, 4, 8] : List ℤ), (s - 1) ^ 2 ≤ 4 * 2 ^ 4) _ (walsh_mem spectrum_4.1 hu v)
  · exact (by decide : ∀ s ∈ ([-8, -4, 0, 4, 8, 12] : List ℤ), (s - 1) ^ 2 ≤ 4 * 2 ^ 5) _
      (walsh_mem spectrum_5.1 hu v)
  · exact (by decide : ∀ s ∈ ([-12, -8, -4, 0, 4, 8, 12, 16] : List ℤ), (s - 1) ^ 2 ≤ 4 * 2 ^ 6) _
      (walsh_mem spectrum_6.1 hu v)
  · exact (by decide : ∀ s ∈ ([-20, -16, -12, -8, -4, 0, 4, 8, 12, 16, 20] : List ℤ),
      (s - 1) ^ 2 ≤ 4 * 2 ^ 7) _ (walsh_mem spectrum_7.1 hu v)
  · exact (by decide : ∀ s ∈ ([-28, -24, -20, -16, -12, -8, -4, 0, 4, 8, 12, 16, 20, 24, 28, 32] : List ℤ),
      (s - 1) ^ 2 ≤ 4 * 2 ^ 8) _ (walsh_mem spectrum_8.1 hu v)

/-- **APN by dimension**, from Nyberg's theorem on the models: differential uniformity `2` at `n = 3, 5, 7`,
`4` at `n = 4, 6, 8`. -/
theorem diffUniformity_3_to_8 :
    ((∀ a b : F8, a ≠ 0 → diffCount a b ≤ 2) ∧ diffCount (1 : F8) 1 = 2) ∧
    ((∀ a b : F16, a ≠ 0 → diffCount a b ≤ 4) ∧ diffCount (1 : F16) 1 = 4) ∧
    ((∀ a b : F32, a ≠ 0 → diffCount a b ≤ 2) ∧ diffCount (1 : F32) 1 = 2) ∧
    ((∀ a b : F64, a ≠ 0 → diffCount a b ≤ 4) ∧ diffCount (1 : F64) 1 = 4) ∧
    ((∀ a b : F128, a ≠ 0 → diffCount a b ≤ 2) ∧ diffCount (1 : F128) 1 = 2) ∧
    ((∀ a b : F256, a ≠ 0 → diffCount a b ≤ 4) ∧ diffCount (1 : F256) 1 = 4) :=
  ⟨diffUniformity_odd BinField.card_eq (by norm_num) (by decide),
    diffUniformity_even BinField.card_eq (by norm_num) (by decide),
    diffUniformity_odd BinField.card_eq (by norm_num) (by decide),
    diffUniformity_even BinField.card_eq (by norm_num) (by decide),
    diffUniformity_odd BinField.card_eq (by norm_num) (by decide),
    diffUniformity_even BinField.card_eq (by norm_num) (by decide)⟩

/-- The curve count on the models: `#E_a(𝔽_{2ⁿ}) = 2ⁿ + K(a)`, so `#E_a` takes the values `2ⁿ + s` for `s` in the
spectra above (for example `#E_a(𝔽₈) ∈ {4, 8, 12}`). -/
theorem curve_count_3 (a : F8) : ((curveAffine a).card + 1 : ℤ) ∈ [4, 8, 12] := by
  rw [curve_count BinField.card_eq (by norm_num)]
  have h := spectrum_3.1 a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h <;> rw [h] <;> norm_num

/-! ## 5. Going up in dimension: the Lucas tower. Coming down: the trace -/

section Tower

open RH.LucasDiophantine

/-- **The Lucas tower.** Let `N k` be the number of points of `E_a` over `𝔽_{q^k}` and `K k` the Kloosterman sum of
`a` there. If `N k = q^k + 1 − V_k(t, q)` for all `k` (the zeta function of `E_a`: the input, cited) and
`N k = q^k + K k` (`curve_count`, proved), then `K k = 1 − V_k(1 − K 1, q)`. -/
theorem kloosterman_lucas {q t : ℤ} {N K : ℕ → ℤ} (hN : ∀ k, N k = q ^ k + 1 - lucasV t q k)
    (hK : ∀ k, N k = q ^ k + K k) (k : ℕ) : K k = 1 - lucasV (1 - K 1) q k := by
  have ht : t = 1 - K 1 := by
    have h1 := hN 1
    rw [hK 1, lucasV_one, pow_one] at h1
    linarith
  rw [← ht]
  linarith [hN k, hK k]

/-- The Lucas recurrence carrying `K` up: `1 − K_{k+2} = t (1 − K_{k+1}) − q (1 − K_k)`, `t = 1 − K₁`. -/
theorem kloosterman_lucas_succ {q t : ℤ} {N K : ℕ → ℤ} (hN : ∀ k, N k = q ^ k + 1 - lucasV t q k)
    (hK : ∀ k, N k = q ^ k + K k) (k : ℕ) :
    1 - K (k + 2) = (1 - K 1) * (1 - K (k + 1)) - q * (1 - K k) := by
  have h2 := kloosterman_lucas hN hK (k + 2)
  have h1 := kloosterman_lucas hN hK (k + 1)
  have h0 := kloosterman_lucas hN hK k
  rw [lucasV_add_two] at h2
  linear_combination -h2 + (1 - K 1) * h1 - q * h0

/-- **The spin circle.** If `1 − K₁ = 2√q cos θ` then `K_k = 1 − 2 q^{k/2} cos kθ`: going up the tower turns the
angle. -/
theorem kloosterman_rotation {q : ℕ} {K : ℕ → ℤ} (hK : ∀ k, K k = 1 - lucasV (1 - K 1) (q : ℤ) k) {θ : ℝ}
    (hθ : 1 - (K 1 : ℝ) = 2 * √(q : ℝ) * Real.cos θ) (k : ℕ) :
    (K k : ℝ) = 1 - 2 * √(q : ℝ) ^ k * Real.cos (k * θ) := by
  have h := congrArg (Int.castRingHom ℝ) (hK k)
  rw [map_sub, map_one, map_lucasV] at h
  simp only [eq_intCast, Int.cast_sub, Int.cast_one, Int.cast_natCast] at h
  rw [h, hθ, lucasV_rotation (Nat.cast_nonneg q)]

/-- Hasse's bound `|t| ≤ 2√q` is exactly what puts the trace on the circle: `t = 2√q cos θ` for a real `θ`. -/
theorem exists_angle {q t : ℝ} (hq : 0 < q) (ht : |t| ≤ 2 * √q) : ∃ θ : ℝ, t = 2 * √q * Real.cos θ := by
  have hs : 0 < 2 * √q := by positivity
  refine ⟨Real.arccos (t / (2 * √q)), ?_⟩
  rw [Real.cos_arccos, mul_div_cancel₀ _ hs.ne']
  · rw [le_div_iff₀ hs]; linarith [neg_abs_le t]
  · rw [div_le_iff₀ hs]; linarith [le_abs_self t]

end Tower

section TraceTower

variable {A : Type*} [CommRing A] [CharP A 2]

/-- **Projection is the trace**: `Tr_{𝔽_{2^{nk}}/𝔽₂} = Tr_{𝔽_{2ⁿ}/𝔽₂} ∘ Tr_{𝔽_{2^{nk}}/𝔽_{2ⁿ}}`, as formulas in any
ring of characteristic `2`. -/
theorem absTr_mul (n k : ℕ) (x : A) : absTr (n * k) x = absTr n (relTr n k x) := by
  induction k with
  | zero => simp [absTr, relTr]
  | succ k ih =>
    have e1 : relTr n (k + 1) x = relTr n k x + x ^ (2 ^ n) ^ k := by rw [relTr, sum_range_succ, ← relTr]
    rw [e1, absTr_add, ← ih, Nat.mul_succ, absTr, sum_range_add, ← absTr]
    congr 1
    unfold absTr
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul x, pow_mul 2 n k]

theorem pow_pow_of_fixed {a : A} {n : ℕ} (ha : a ^ 2 ^ n = a) (l : ℕ) : a ^ (2 ^ n) ^ l = a := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ, pow_mul, ih, ha]

theorem relTr_add (n k : ℕ) (x y : A) : relTr n k (x + y) = relTr n k x + relTr n k y := by
  simp only [relTr, ← sum_add_distrib, ← pow_mul, add_pow_char_pow]

/-- The relative trace is `𝔽_{2ⁿ}`-linear. -/
theorem relTr_smul {n k : ℕ} {a : A} (ha : a ^ 2 ^ n = a) (x : A) : relTr n k (a * x) = a * relTr n k x := by
  simp only [relTr, mul_pow, pow_pow_of_fixed ha, mul_sum]

/-- The relative trace lands in `𝔽_{2ⁿ}`. -/
theorem relTr_pow {n k : ℕ} {x : A} (hx : x ^ (2 ^ n) ^ k = x) : relTr n k x ^ 2 ^ n = relTr n k x := by
  have h1 := sum_range_succ' (fun l => x ^ (2 ^ n) ^ l) k
  have h2 := sum_range_succ (fun l => x ^ (2 ^ n) ^ l) k
  simp only [hx, pow_zero, pow_one] at h1 h2
  have h3 : ∀ l : ℕ, (x ^ (2 ^ n) ^ l) ^ 2 ^ n = x ^ (2 ^ n) ^ (l + 1) := fun l => by rw [← pow_mul, pow_succ]
  unfold relTr
  rw [sum_pow_char_pow]
  simp only [h3]
  linear_combination h2 - h1

/-- **Kloosterman down the tower.** For `a ∈ 𝔽_{2ⁿ}` (`a^{2ⁿ} = a`), the Kloosterman sum over `𝔽_{2^{nk}}` is the
`𝔽_{2ⁿ}` character of `T(x⁻¹) + a T(x)`, `T` the relative trace. -/
theorem kloosterman_tower {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n k : ℕ} {a : F}
    (ha : a ^ 2 ^ n = a) :
    kloosterman (n * k) a = ∑ x : F, chi n (relTr n k x⁻¹ + a * relTr n k x) := by
  unfold kloosterman chi
  refine sum_congr rfl fun x _ => ?_
  rw [absTr_mul, relTr_add, relTr_smul ha]

/-- **Walsh down the tower.** For `u, v ∈ 𝔽_{2ⁿ}`: `W_{2^{nk}}(u, v) = Σ_x χ_{2ⁿ}(u T(x⁻¹) + v T(x))`. -/
theorem walsh_tower {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n k : ℕ} {u v : F}
    (hu : u ^ 2 ^ n = u) (hv : v ^ 2 ^ n = v) :
    walsh (n * k) u v = ∑ x : F, chi n (u * relTr n k x⁻¹ + v * relTr n k x) := by
  unfold walsh chi
  refine sum_congr rfl fun x _ => ?_
  rw [absTr_mul, relTr_add, relTr_smul hu, relTr_smul hv]

end TraceTower

/-! ## 6. The tower, checked in the kernel: `n = 3`, `k = 2, 3, 4` -/

/-- The table check for a field embedding `𝔽₈ → 𝔽_{2^N}`, `αʲ ↦ β^{je}`: the table is additive, sends `αʲ` to
`β^{je}`, and `7e ≡ 0 (mod 2^N − 1)`. -/
def embOK (N RN e : ℕ) (tab : List ℕ) : Bool :=
  tab.getD 0 0 == 0 &&
  (List.range 7).all (fun j => tab.getD (expo 3 3 j) 0 == expo N RN (j * e)) &&
  (List.range 8).all (fun u => (List.range 8).all (fun v =>
    tab.getD (u ^^^ v) 0 == (tab.getD u 0 ^^^ tab.getD v 0))) &&
  (List.range 8).all (fun u => decide (tab.getD u 0 < 2 ^ N)) &&
  (7 * e) % (2 ^ N - 1) == 0

theorem embOK_spec {N RN e : ℕ} {tab : List ℕ} (h : embOK N RN e tab = true) :
    tab.getD 0 0 = 0 ∧ (∀ j < 7, tab.getD (expo 3 3 j) 0 = expo N RN (j * e)) ∧
      (∀ u < 8, ∀ v < 8, tab.getD (u ^^^ v) 0 = tab.getD u 0 ^^^ tab.getD v 0) ∧
      (∀ u < 8, tab.getD u 0 < 2 ^ N) ∧ (7 * e) % (2 ^ N - 1) = 0 := by
  simp only [embOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem expo_mul_mod {N RN : ℕ} [Cert N RN] {e : ℕ} (he : (7 * e) % (2 ^ N - 1) = 0) (i : ℕ) :
    expo N RN ((i % 7) * e) = expo N RN (i * e) := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero he
  have h1 : i * e = (i % 7) * e + (2 ^ N - 1) * (t * (i / 7)) := by
    have := Nat.mod_add_div i 7
    calc i * e = ((i % 7) + 7 * (i / 7)) * e := by rw [this]
      _ = (i % 7) * e + (7 * e) * (i / 7) := by ring
      _ = _ := by rw [ht]; ring
  rw [h1, ← expo_mod (n := N) (R := RN) (i % 7 * e + (2 ^ N - 1) * (t * (i / 7))), Nat.add_mul_mod_self_left,
    expo_mod]

theorem F8_lt (x : F8) : x.val < 8 := x.isLt

/-- The table map `𝔽₈ → 𝔽_{2^N}`. -/
def embFun {N RN e : ℕ} [Cert N RN] {tab : List ℕ} (h : embOK N RN e tab = true) (x : F8) : BinField N RN :=
  ⟨tab.getD x.val 0, (embOK_spec h).2.2.2.1 _ (F8_lt x)⟩

section Emb

variable {N RN e : ℕ} [Cert N RN] {tab : List ℕ} (h : embOK N RN e tab = true)

theorem embFun_zero : embFun h 0 = 0 := BinField.ext (embOK_spec h).1

theorem embFun_ex' (j : ℕ) : embFun h (BinField.ex j) = BinField.ex (j * e) := by
  apply BinField.ext
  show tab.getD (expo 3 3 j) 0 = expo N RN (j * e)
  have h7 : (2 : ℕ) ^ 3 - 1 = 7 := by norm_num
  rw [← expo_mod (n := 3) (R := 3) j, h7, (embOK_spec h).2.1 _ (Nat.mod_lt _ (by norm_num))]
  exact expo_mul_mod (embOK_spec h).2.2.2.2 j

/-- The embedding `𝔽₈ → 𝔽_{2^N}` given by a checked table is a ring map. -/
def emb : F8 →+* BinField N RN where
  toFun := embFun h
  map_one' := by rw [← BinField.ex_zero, embFun_ex' h, zero_mul]; rfl
  map_zero' := embFun_zero h
  map_add' x y := BinField.ext ((embOK_spec h).2.2.1 _ (F8_lt x) _ (F8_lt y))
  map_mul' x y := by
    by_cases hx : x = 0
    · rw [hx, zero_mul, embFun_zero, zero_mul]
    by_cases hy : y = 0
    · rw [hy, mul_zero, embFun_zero, mul_zero]
    obtain ⟨i, rfl⟩ : ∃ i, x = BinField.ex i :=
      ⟨_, (BinField.ex_lg (fun h0 => hx (BinField.ext h0))).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = BinField.ex j :=
      ⟨_, (BinField.ex_lg (fun h0 => hy (BinField.ext h0))).symm⟩
    rw [BinField.ex_mul, embFun_ex', embFun_ex', embFun_ex', BinField.ex_mul, add_mul]

theorem emb_ex (j : ℕ) : emb h (BinField.ex j) = BinField.ex (j * e) := embFun_ex' h j

end Emb

/-- The tower check: `K_{2^N}(β^{je}) = 1 − V_k(1 − K₈(αʲ), 8)` for `j < 7`, by the register loops. -/
def towerOK (N RN bN e k : ℕ) : Bool :=
  (List.range 7).all fun j =>
    ((2 : ℤ) ^ N - 2 * (kcount N RN bN (2 ^ N - 1) (expo N RN ((j * e) % (2 ^ N - 1))) 1 0 : ℤ)) ==
      1 - RH.LucasDiophantine.lucasV (1 - ((2 : ℤ) ^ 3 - 2 * (kcount 3 3 0 (2 ^ 3 - 1) (expo 3 3 j) 1 0 : ℤ))) 8 k

theorem tower_of_check {N RN bN e k : ℕ} [Cert N RN] {tab : List ℕ} (h : embOK N RN e tab = true)
    (ht : traceOK N RN bN = true) (hc : towerOK N RN bN e k = true) :
    ∀ a : F8, a ≠ 0 → kloosterman N (emb h a) = 1 - RH.LucasDiophantine.lucasV (1 - kloosterman 3 a) 8 k := by
  intro a ha
  have ha' : a.val ≠ 0 := fun h0 => ha (BinField.ext h0)
  obtain ⟨hj, hja⟩ := BinField.lg_spec ha'
  set j := BinField.lg a
  have hm : (2 : ℕ) ^ N - 1 > 0 := by have := Cert.one_lt N RN; omega
  have hemb : emb h a = BinField.ex ((j * e) % (2 ^ N - 1)) := by
    rw [← BinField.ex_lg ha', emb_ex, BinField.ex_mod]
  have ha2 : a = BinField.ex j := (BinField.ex_lg ha').symm
  rw [hemb, BinField.kloosterman_ex ht (Nat.mod_lt _ hm), ha2, BinField.kloosterman_ex trace3 hj]
  simp only [towerOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  exact hc j hj

instance cert9 : Cert 9 33 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
instance cert12 : Cert 12 83 := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩

/-- `𝔽₅₁₂ = 𝔽₂[β]/(β⁹ + β⁵ + 1)`. -/
abbrev F512 := BinField 9 33
/-- `𝔽₄₀₉₆ = 𝔽₂[β]/(β¹² + β⁶ + β⁴ + β + 1)`. -/
abbrev F4096 := BinField 12 83

theorem trace9 : traceOK 9 33 0 = true := by decide +kernel
theorem trace12 : traceOK 12 83 11 = true := by decide +kernel

theorem emb6_ok : embOK 6 3 27 [0, 1, 14, 15, 23, 22, 25, 24] = true := by decide +kernel
theorem emb9_ok : embOK 9 33 219 [0, 1, 238, 239, 380, 381, 402, 403] = true := by decide +kernel
theorem emb12_ok : embOK 12 83 585 [0, 1, 937, 936, 1198, 1199, 1799, 1798] = true := by decide +kernel

/-- **The Lucas tower at `k = 1`** (trivially): `V₁ = t`. -/
theorem lucas_tower_1 (a : F8) : kloosterman 3 a = 1 - RH.LucasDiophantine.lucasV (1 - kloosterman 3 a) 8 1 := by
  simp

/-- **The Lucas tower at `k = 2`**, in the kernel: for `a ∈ 𝔽₈ˣ` inside `𝔽₆₄`, `K₆₄(a) = 1 − V₂(1 − K₈(a), 8)`. -/
theorem lucas_tower_2 : ∀ a : F8, a ≠ 0 →
    kloosterman 6 (emb emb6_ok a) = 1 - RH.LucasDiophantine.lucasV (1 - kloosterman 3 a) 8 2 :=
  tower_of_check emb6_ok trace6 (by decide +kernel)

/-- **The Lucas tower at `k = 3`**: `K₅₁₂(a) = 1 − V₃(1 − K₈(a), 8)` for `a ∈ 𝔽₈ˣ`. -/
theorem lucas_tower_3 : ∀ a : F8, a ≠ 0 →
    kloosterman 9 (emb emb9_ok a) = 1 - RH.LucasDiophantine.lucasV (1 - kloosterman 3 a) 8 3 :=
  tower_of_check emb9_ok trace9 (by decide +kernel)

/-- **The Lucas tower at `k = 4`**: `K₄₀₉₆(a) = 1 − V₄(1 − K₈(a), 8)` for `a ∈ 𝔽₈ˣ`. -/
theorem lucas_tower_4 : ∀ a : F8, a ≠ 0 →
    kloosterman 12 (emb emb12_ok a) = 1 - RH.LucasDiophantine.lucasV (1 - kloosterman 3 a) 8 4 :=
  tower_of_check emb12_ok trace12 (by decide +kernel)

/-- At `a = 0` the cubic `y² + xy = x³` is singular (a node) and the tower does not hold there: `K(0) = 0` at every
level (`kloosterman_zero`), while `1 − V₄(1 − 0, 8) = −96`. -/
theorem tower_fails_at_zero : kloosterman 12 (0 : F4096) = 0 ∧ kloosterman 3 (0 : F8) = 0 ∧
    1 - RH.LucasDiophantine.lucasV (1 - (0 : ℤ)) 8 4 = -96 :=
  ⟨kloosterman_zero BinField.card_eq (by norm_num), kloosterman_zero BinField.card_eq (by norm_num), by decide⟩

/-! ## 7. The match with OpenAI's code tensor: the Walsh coefficients of the twist are its code transform -/

section CodeMatch

/-- The sign character of a sum is the product of the signs. -/
theorem chi_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}
    (hF : Fintype.card F = 2 ^ n) {ι : Type*} (s : Finset ι) (f : ι → F) :
    chi n (∑ i ∈ s, f i) = ∏ i ∈ s, chi n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, chi_add hF, ih]

namespace BinField

variable {n R : ℕ} [Cert n R]

/-- The bits of `x`: a point of OpenAI's cube `Fin n → Fin 2`. -/
def bits (x : BinField n R) : RH.OpenAIERH.Tensor.Cube n := fun i => if x.val.testBit i then 1 else 0

/-- The trace-dual coordinates of `u`: `i ↦ Tr(u αⁱ)`. -/
noncomputable def dualBits (u : BinField n R) : RH.OpenAIERH.Tensor.Cube n :=
  fun i => if absTr n (u * ex i) = 0 then 0 else 1

theorem bits_injective : Function.Injective (bits : BinField n R → RH.OpenAIERH.Tensor.Cube n) := by
  intro x y h
  apply BinField.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrFun h ⟨i, hi⟩
    simp only [bits] at this
    cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right two_pos (by omega)))]

theorem bits_bijective : Function.Bijective (bits : BinField n R → RH.OpenAIERH.Tensor.Cube n) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨bits_injective, by simp [card_eq]⟩

/-- The field `𝔽_{2ⁿ}` as OpenAI's cube, by bits. -/
noncomputable def bitsEquiv : BinField n R ≃ RH.OpenAIERH.Tensor.Cube n := Equiv.ofBijective bits bits_bijective

/-- **The additive characters of `𝔽_{2ⁿ}` are the rows of OpenAI's code tensor**: `χ(ux) = code(u*, x)`, `u*` the
trace-dual coordinates of `u`, `x` read in bits. -/
theorem chi_mul_eq_code (u x : BinField n R) :
    ((chi n (u * x) : ℤ) : ℚ) = RH.OpenAIERH.Tensor.code ℚ n (dualBits u, bits x) := by
  conv_lhs => rw [eq_sum_bits x]
  rw [mul_sum, chi_sum card_eq, Finset.prod_range (fun i => chi n (u * if x.val.testBit i then ex i else 0)),
    Int.cast_prod]
  simp only [RH.OpenAIERH.Tensor.code, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [dualBits, bits]
  by_cases hx : x.val.testBit i
  · simp only [hx, if_true, chi]
    split_ifs <;> simp
  · simp [hx, chi_zero]

theorem code_comm (a x : RH.OpenAIERH.Tensor.Cube n) :
    RH.OpenAIERH.Tensor.code ℚ n (a, x) = RH.OpenAIERH.Tensor.code ℚ n (x, a) := by
  simp only [RH.OpenAIERH.Tensor.code, mul_comm]

/-- **The match.** The Walsh coefficient `W(u, v)` of the twist `π(x) = x⁻¹` is OpenAI's code transform
(`RH.OpenAIERH.Tensor.walsh`, the transform by `code_eq_tpow`'s tensor) of the twisted character `x ↦ χ(u x⁻¹)`,
read at the trace-dual point of `v`. -/
theorem walsh_eq_code_walsh (u v : BinField n R) :
    (walsh n u v : ℚ) = RH.OpenAIERH.Tensor.walsh ℚ (fun c => ((chi n (u * (bitsEquiv.symm c)⁻¹) : ℤ) : ℚ))
      (dualBits v) := by
  unfold walsh RH.OpenAIERH.Tensor.walsh
  rw [Int.cast_sum]
  refine Fintype.sum_equiv bitsEquiv _ _ (fun x => ?_)
  simp only [Equiv.symm_apply_apply]
  rw [chi_add card_eq, Int.cast_mul, chi_mul_eq_code v x, code_comm]
  rfl

end BinField

end CodeMatch

end RH.TwistLadder
