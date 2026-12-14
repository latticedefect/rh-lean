import Mathlib
import Vendor.Whole.Dec12.OpenaiErh.ConstructionA
import Vendor.Whole.Dec12.OpenaiErh.ConstructionE8
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke

/-!
# The code ladder: the shtuka's rungs at every dimension `8k`, from binary codes

Tom, 2026-12-14: "Yes, build both" (the code ladder in the tree). `RH.ShtukaFamily` is the genus of even unimodular
lattices of rank `8k`, one rung for every `k`. Here every rung gets a member built from a binary code by Construction A
(`RH.OpenAIERH.Tensor.constrA`: the integer vectors whose reduction mod 2 is a word, with the form `½ x · y`), and the code
side of the ladder (weight enumerators, Duursma's zeta) is set against the lattice side (theta series, the `ε⁴` step,
the photon at the touch). Source: thesis Ch 4 (`04_substrate/chapter.md`) l.1034–1044 (the Leech lattice from the
extended Golay code `[24, 12, 8]`, `|Aut| = |M₂₄| = 244823040`) and l.1352 (the Golay code as the length-24 count).

**1. A rung at every dimension `8k`** (§3, §4). Construction A of a direct sum of codes is the orthogonal sum of their
lattices (`constrA_blockGen_iff`, `dotProduct_blk`), for any `k` blocks. The Hamming code `[8, 4, 4]` is the tree's
`RM(1, 3)` (`rowCode_hamGen`), so its Construction A is `cA`, the E8 of `constructionA_e8` (`constrA_hamGen`). For every
`k`, `k` Hamming blocks give `E8^k` (`constrA_hamPow_iff`): with half the dot product it is isometric to `ℤ^{8k}` with
the block-diagonal form `e8Pow k = E₈ ⊕ ⋯ ⊕ E₈`, even, of determinant `1` (`e8Pow_lattice`), proved for general `k` from
the block identities (`blockGen_mul`, `det_blockGen`, …), not case by case. It is a member of every rung of the shtuka
family (`rung_on_family`). Rung 16: `rung16` (`E8 ⊕ E8`) and the second class from `d₁₆⁺` (`d16_even_unimodular`).

**2. The general criterion** (§1, §2). Norm is weight mod 4 (`dot_self_sub_wt`); orthogonal words add weights mod 4
(`wt_add_mod_four`), so pairwise orthogonal generators of weight `≡ 0 (mod 4)` give a doubly-even code
(`doublyEven_of_rows`) and an even lattice (`constrA_even_of_doublyEven`). With a right inverse `gen R = 1` and `n = 2k`
the code is its own dual (`rowCode_eq_ker`, by dimension), Construction A is its own dual under `½ x · y`
(`constrA_dual_eq`: `L^# = L`, unimodular), and `[ℤⁿ : L] = 2^{n−k}` (`constrA_index`); with the scaling by `½` the
discriminant is `2^{−n}·(2^{n−k})² = 1` exactly at `n = 2k`. Together: `even_unimodular_of_code`, applied to Hamming^k
for every `k` (`hamPow_even_unimodular`), Golay and `d₁₆⁺`.

**3. Rung 24 from Golay** (§5, §6). Twelve generator rows (`golayGen`, systematic). Self-orthogonal, doubly even,
`4096` words (`golay_card`), minimum weight 8 (`golay_minWeight`), weight distribution `1, 759, 2576, 759, 1` at
`0, 8, 12, 16, 24` (`golay_wcount`), by counting all `4096` words in the kernel with bit masks (`card_filter_maskGen`
links the masks to the words). Construction A is even unimodular by the criterion (`golay_even_unimodular`) and by a
certified basis (`golay_lattice`, as `RH.OpenAIERH.Tensor.rm_lattice`); its norm-2 vectors are exactly the `48`
vectors `±2eᵢ` (`norm4_iff`, `golay_roots`): the root system `A₁²⁴`, the Niemeier class `RH.Rank24Ladder.a1Class`.

**4. Weight enumerators and the `ε⁴` step** (§7). `W(x, y) = Σ x^{#zeros} y^{weight}` (`wEnum`).
`W(Hamming) = W₈ = x⁸ + 14x⁴y⁴ + y⁸` (`wEnum_ham`), `W(Golay) = x²⁴ + 759x¹⁶y⁸ + 2576x¹²y¹² + 759x⁸y¹⁶ + y²⁴`
(`wEnum_golay`), from the words. The enumerator of a direct sum is the product (`wEnum_blockGen`), so `W(H^k) = W₈^k`
and adding a Hamming block multiplies by `W₈` (`wEnum_hamPow`, `wEnum_hamPow_succ`). Gleason at 16 and 24:
`W(H²) = W(d₁₆⁺) = W₈²` (`gleason_16`), `W(H³) = W₈³`, `W(Golay) = W₈³ − 42 φ₂₄` with `φ₂₄ = x⁴y⁴(x⁴ − y⁴)⁴`
(`gleason_24`). `eps4_step` puts the code step next to the family's: `photonCount_compress` and `matterBlock_boost`.

The correspondence with theta series (stated, not proved here): for `L = constrA C` with `½ x · y`,
`Θ_L(τ) = W_C(θ₃(2τ), θ₂(2τ))` (Broué–Enguehard). Then `W₈ ↦ Θ_{E8} = E₄` (the tree has `Θ_{E8}` in Jacobi form,
`theta_E8_eq_jacobi`, used in `Vendor/Whole/Nov16/HawkingPage.lean`), `φ₂₄ ↦ 16Δ` (from `θ₂θ₃θ₄ = 2η³`), so
`W(Golay) ↦ E₄³ − 672Δ = 1 + 48q + ⋯`, whose `48 = 720 − 672` is `golay_roots`; the Leech theta is
`E₄³ − 720Δ = E₁₂ − (65520/691)Δ` (`RH.LeechLock.ThetaLeech`; `RH.LeechLock.tau` are the coefficients of `Δ`). Gleason's theorem, `ℂ[W₈, φ₂₄]` = the ring of enumerators of
doubly-even self-dual codes, maps to `ℂ[E₄, Δ]`, the level-one forms of weight divisible by 4. On the family: a Hamming
block raises the length by 8 and the weight by 4, the `ε⁴` twist that carries rung `8k` to `8(k + 1)`.

**5. The code zeta** (§8, §9). Duursma's zeta polynomial `P` (`IsDuursma`: the weight counts are `Σ pᵢ M_{n, d+i}`,
`M` the formal MDS counts `mdsA`), unique (`duursma_unique`), `Z(T) = P(T)/((1 − T)(1 − 2T))`. Re-derived in Sage
(receipt `compute/receipts/2026-12-14_code_ladder/`) and certified against the counted weights: Hamming
`(1 + 2T + 2T²)/5`, `Hamming ⊕ Hamming` over `65`, Golay over `12597`, `Hamming³` over `3187041` (`ham_duursma`, …).
The code RH, all zeros on `|T|² = 1/2` (`CodeRH`; on `T = 2^{−s}` this is `Re s = ½`, `circle_iff_line`): proved for
Hamming, `Hamming ⊕ Hamming` and Golay (`ham_codeRH`, `ham2_codeRH`, `golay_codeRH`), through the Hecke factor
`2T² − λT + 1` with real `λ = 1/T + 2T`, `λ² ≤ 8` (`circle_of_hecke`); false for `Hamming³` (`not_ham3_codeRH`), which
has a zero at `T = 2^{−σ}`, `½ < σ < 1` (`ham3_zero_in_band`). The photon `(1 − T)(1 − 2T)` sits at the touch, the
rapidity `½ log 2`, with Hecke value `3`, the Hawking–Page point of the `AdS₅` hole of `RH.HorizonHecke`
(`code_photon_touch`); Golay's matter is at or below the coldest hole `2√2 = hecke 4 (1/√2)` (`hecke_min`,
`golay_matter_below_coldest`); `Hamming³`'s mode lies in the window between them (`ham3_mode_in_window`).

Cited, not proved: that Construction A of `d₁₆⁺` is the lattice `D₁₆⁺` and of Golay the Niemeier lattice `N(A₁²⁴)`
(the norm-2 count is proved); `|Aut(Golay)| = |M₂₄|`; the theta map `Θ_L = W(θ₃(2τ), θ₂(2τ))`, `Θ_{E8} = E₄` as used
here, `φ₂₄ ↦ 16Δ`; Gleason's theorem; Duursma's theory beyond the decomposition used as the definition. The Leech
lattice from Golay with the twist (l.1034) is not built here.
-/

set_option autoImplicit false

namespace RH.CodeLadder

open Matrix Finset RH.OpenAIERH.Tensor

variable {k m n : ℕ}

/-! ## 1. Words, weights and norms -/

/-- The weight of a binary word: its number of nonzero coordinates. -/
def wt (w : Fin n → ZMod 2) : ℕ := #{i | w i ≠ 0}

theorem val_eq_ite (a : ZMod 2) : a.val = if a ≠ 0 then 1 else 0 := by
  fin_cases a <;> rfl

theorem wt_eq_sum_val (w : Fin n → ZMod 2) : wt w = ∑ i, (w i).val := by
  rw [wt, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => (val_eq_ite (w i)).symm

theorem wt_le (w : Fin n → ZMod 2) : wt w ≤ n := by
  unfold wt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem redN_apply (y : Fin n → ℤ) (i : Fin n) : redN n y i = ((y i : ℤ) : ZMod 2) := rfl

/-- The lift of a word to an integer vector with entries `0` and `1`. -/
def lift (w : Fin n → ZMod 2) : Fin n → ℤ := fun i => ((w i).val : ℤ)

theorem redN_lift (w : Fin n → ZMod 2) : redN n (lift w) = w := by
  funext i
  simp [redN_apply, lift]

theorem lift_mem {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {w : Fin n → ZMod 2} (hw : w ∈ rowCode gen) :
    lift w ∈ constrA gen := by
  show redN n (lift w) ∈ rowCode gen
  rw [redN_lift]
  exact hw

/-- **The norm is the weight mod 4.** For every integer vector `y`, `y · y ≡ wt (y mod 2) (mod 4)`: an even coordinate
contributes `0` mod 4, an odd one `1`. -/
theorem dot_self_sub_wt (y : Fin n → ℤ) : (4 : ℤ) ∣ y ⬝ᵥ y - wt (redN n y) := by
  rw [wt, Finset.card_filter, dotProduct]
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [redN_apply]
  rcases Int.even_or_odd (y i) with ⟨a, ha⟩ | ⟨a, ha⟩
  · have h0 : ((y i : ℤ) : ZMod 2) = 0 := ZMod.intCast_eq_zero_iff_even.2 ⟨a, ha⟩
    rw [if_neg (not_not.2 h0), ha]
    exact ⟨a * a, by ring⟩
  · have h0 : ((y i : ℤ) : ZMod 2) ≠ 0 := fun h =>
      (Int.not_even_iff_odd.2 ⟨a, ha⟩) (ZMod.intCast_eq_zero_iff_even.1 h)
    rw [if_pos h0, ha]
    exact ⟨a * a + a, by push_cast; ring⟩

/-- Over `ZMod 2`: `val (a + b) + 2 val a val b = val a + val b`. -/
theorem val_add_two (a b : ZMod 2) : ((a + b).val : ℤ) + 2 * (a.val * b.val : ℤ) = a.val + b.val := by
  fin_cases a <;> fin_cases b <;> rfl

/-- **Weights add mod 4 on orthogonal words**: `u · v = 0` gives `wt (u + v) ≡ wt u + wt v (mod 4)`. -/
theorem wt_add_mod_four {u v : Fin n → ZMod 2} (h : u ⬝ᵥ v = 0) :
    (4 : ℤ) ∣ (wt (u + v) : ℤ) - wt u - wt v := by
  have hsum : ((wt (u + v) : ℕ) : ℤ) + 2 * ∑ i, ((u i).val * (v i).val : ℤ) = wt u + wt v := by
    simp only [wt_eq_sum_val, Nat.cast_sum, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => val_add_two (u i) (v i)
  have hev : (2 : ℤ) ∣ ∑ i, ((u i).val * (v i).val : ℤ) := by
    have hc : ((∑ i, ((u i).val * (v i).val : ℤ) : ℤ) : ZMod 2) = u ⬝ᵥ v := by
      simp [dotProduct]
    rw [h] at hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hc
  obtain ⟨c, hc⟩ := hev
  exact ⟨-c, by linarith⟩

/-- **Doubly even from the generators.** If the generators are pairwise orthogonal and each has weight divisible by 4,
every word has weight divisible by 4. -/
theorem doublyEven_of_rows (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0)
    (hrows : ∀ i, 4 ∣ wt (gen i)) {w : Fin n → ZMod 2} (hw : w ∈ rowCode gen) : 4 ∣ wt w := by
  have hspan : rowCode gen = Submodule.span (ZMod 2) (Set.range gen.row) := range_vecMulLinear gen
  rw [hspan] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hrows i
  | zero => simp [wt]
  | add x y hx hy ihx ihy =>
    have hxy : x ⬝ᵥ y = 0 := rowCode_orth gen horth (hspan ▸ hx) (hspan ▸ hy)
    have h := wt_add_mod_four hxy
    have hx4 : (4 : ℤ) ∣ (wt x : ℤ) := by exact_mod_cast ihx
    have hy4 : (4 : ℤ) ∣ (wt y : ℤ) := by exact_mod_cast ihy
    have : (4 : ℤ) ∣ (wt (x + y) : ℤ) := by
      have e : (wt (x + y) : ℤ) = ((wt (x + y) : ℤ) - wt x - wt y) + wt x + wt y := by ring
      rw [e]
      exact dvd_add (dvd_add h hx4) hy4
    exact_mod_cast this
  | smul a x hx ih =>
    rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · rw [zero_smul]
      simp [wt]
    · rwa [one_smul]

/-- **Construction A of a doubly-even code is even**: `4 ∣ y · y`, so the norm `½ y · y` is even. -/
theorem constrA_even_of_doublyEven (gen : Matrix (Fin k) (Fin n) (ZMod 2))
    (hdbl : ∀ w ∈ rowCode gen, 4 ∣ wt w) {y : Fin n → ℤ} (hy : y ∈ constrA gen) : (4 : ℤ) ∣ y ⬝ᵥ y := by
  have h1 := dot_self_sub_wt y
  have h2 : (4 : ℤ) ∣ (wt (redN n y) : ℤ) := by exact_mod_cast hdbl _ hy
  have e : y ⬝ᵥ y = (y ⬝ᵥ y - wt (redN n y)) + wt (redN n y) := by ring
  rw [e]
  exact dvd_add h1 h2

/-! ## 2. The general criterion: doubly-even self-dual codes give even unimodular lattices -/

/-- With pairwise orthogonal generators, every word is in the kernel of `gen`: the code is inside its dual. -/
theorem rowCode_le_ker (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0) :
    rowCode gen ≤ LinearMap.ker (Matrix.mulVecLin gen) := by
  rintro w ⟨a, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]

/-- A right inverse `gen R = 1` makes the generators independent: `a ↦ a gen` is injective. -/
theorem vecMul_injective (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : gen * R = 1) : Function.Injective (Matrix.vecMulLinear gen) := by
  intro a b h
  have := congrArg (· ᵥ* R) h
  simpa [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hR] using this

/-- With independent generators the code has dimension `k`. -/
theorem finrank_rowCode (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : gen * R = 1) : Module.finrank (ZMod 2) (rowCode gen) = k := by
  rw [rowCode, LinearMap.finrank_range_of_inj (vecMul_injective gen R hR), Module.finrank_fin_fun]

/-- With independent generators the dual code (the kernel of `gen`) has dimension `n − k`. -/
theorem finrank_ker (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : gen * R = 1) : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin gen)) = n - k := by
  have htop : LinearMap.range (Matrix.mulVecLin gen) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun x => ⟨R *ᵥ x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin gen)
  rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  omega

/-- **Self-dual.** Pairwise orthogonal, independent generators, `n = 2k`: the code is its own dual. -/
theorem rowCode_eq_ker (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (horth : gen * genᵀ = 0) (hR : gen * R = 1) (hn : n = 2 * k) :
    rowCode gen = LinearMap.ker (Matrix.mulVecLin gen) :=
  Submodule.eq_of_le_of_finrank_eq (rowCode_le_ker gen horth)
    (by rw [finrank_rowCode gen R hR, finrank_ker gen R hR]; omega)

theorem two_single_mem (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (i : Fin n) :
    (Pi.single i 2 : Fin n → ℤ) ∈ constrA gen := by
  show redN n (Pi.single i 2) ∈ rowCode gen
  have h0 : redN n (Pi.single i 2) = 0 := by
    funext j
    rw [redN_apply]
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same, Pi.zero_apply]
      decide
    · simp [h]
  rw [h0]
  exact Submodule.zero_mem _

/-- **Unimodular: the lattice is its own dual.** For a self-dual code (`gen genᵀ = 0`, a right inverse `gen R = 1`,
`n = 2k`), a rational vector `v` pairs integrally with Construction A under the form `½ x · y` exactly when `v` is in
Construction A. With `rowCode_orth` this is `L^# = L` for `L = constrA gen`. -/
theorem constrA_dual_eq (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (horth : gen * genᵀ = 0) (hR : gen * R = 1) (hn : n = 2 * k) (v : Fin n → ℚ) :
    (∀ y ∈ constrA gen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ constrA gen, v = fun i => (y i : ℚ) := by
  constructor
  · intro hv
    have hint : ∀ i, ∃ z : ℤ, v i = z := by
      intro i
      obtain ⟨t, ht⟩ := hv _ (two_single_mem gen i)
      refine ⟨t, ?_⟩
      have h2 : v ⬝ᵥ (fun j => (((Pi.single i 2 : Fin n → ℤ) j : ℤ) : ℚ)) = 2 * v i := by
        rw [dotProduct, Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hj
          simp [hj]
        · simp
      linarith
    choose z hz using hint
    refine ⟨z, ?_, funext hz⟩
    have hker : redN n z ∈ LinearMap.ker (Matrix.mulVecLin gen) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      have hw : gen i ∈ rowCode gen := ⟨Pi.single i 1, by simp; rfl⟩
      obtain ⟨t, ht⟩ := hv _ (lift_mem hw)
      have h1 : ((z ⬝ᵥ lift (gen i) : ℤ) : ℚ) = 2 * t := by
        rw [← ht]
        simp [dotProduct, hz]
      have h2 : z ⬝ᵥ lift (gen i) = 2 * t := by exact_mod_cast h1
      have h3 : ((z ⬝ᵥ lift (gen i) : ℤ) : ZMod 2) = (gen *ᵥ redN n z) i := by
        simp [dotProduct, Matrix.mulVec, lift, redN_apply, mul_comm]
      rw [← h3, h2]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rfl
    rw [← rowCode_eq_ker gen R horth hR hn] at hker
    exact hker
  · rintro ⟨y, hy, rfl⟩ y' hy'
    obtain ⟨t, ht⟩ := constrA_even_dot gen horth hy hy'
    refine ⟨t, ?_⟩
    have : ((y ⬝ᵥ y' : ℤ) : ℚ) = (fun i => (y i : ℚ)) ⬝ᵥ (fun i => (y' i : ℚ)) := by
      simp [dotProduct]
    rw [← this, ht]
    push_cast
    ring

/-- **The index count.** With independent generators, `[ℤⁿ : constrA gen] = 2^{n − k}`. -/
theorem constrA_index (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : gen * R = 1) : (constrA gen).index = 2 ^ (n - k) := by
  have hsurj : Function.Surjective (redN n) := fun w => ⟨lift w, redN_lift w⟩
  rw [constrA, AddSubgroup.index_comap_of_surjective _ hsurj]
  have h1 := (rowCode gen).toAddSubgroup.index_mul_card
  have h2 : Nat.card (rowCode gen).toAddSubgroup = 2 ^ k := by
    have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := rowCode gen)
    rw [finrank_rowCode gen R hR, Nat.card_zmod] at this
    exact this
  have h3 : Nat.card (Fin n → ZMod 2) = 2 ^ n := by simp
  have hk : k ≤ n := by
    have := Submodule.finrank_le (rowCode gen)
    rwa [finrank_rowCode gen R hR, Module.finrank_fin_fun] at this
  rw [h2, h3] at h1
  have h4 : 2 ^ (n - k) * 2 ^ k = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (h1.trans h4.symm)

/-- **The general criterion.** A doubly-even self-dual code of length `n = 2k`, given by `k` pairwise orthogonal
generators of weight divisible by 4 with a right inverse, gives Construction A with: even dot products (integral form
`½ x · y`), `4 ∣ y · y` (even form), self-duality `L^# = L` (unimodular), and index `2^{n−k} = 2^k` in `ℤⁿ`. -/
theorem even_unimodular_of_code (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (horth : gen * genᵀ = 0) (hR : gen * R = 1) (hn : n = 2 * k) (hrows : ∀ i, 4 ∣ wt (gen i)) :
    (∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') ∧
    (∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) ∧
    (∀ v : Fin n → ℚ, (∀ y ∈ constrA gen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ constrA gen, v = fun i => (y i : ℚ)) ∧
    (constrA gen).index = 2 ^ k := by
  refine ⟨fun y hy y' hy' => constrA_even_dot gen horth hy hy',
    fun y hy => constrA_even_of_doublyEven gen (fun w hw => doublyEven_of_rows gen horth hrows hw) hy,
    constrA_dual_eq gen R horth hR hn, ?_⟩
  rw [constrA_index gen R hR]
  congr 1
  omega

/-! ## 3. Direct sums: block-diagonal generators -/

/-- The coordinates of `k` blocks of length `m`: `(i, j) ↦ i + m j`, block `j` being `m j, …, m j + m − 1`. -/
def blockEquiv (m k : ℕ) : Fin m × Fin k ≃ Fin (k * m) := (Equiv.prodComm _ _).trans finProdFinEquiv

/-- The direct sum of `k` blocks: the block-diagonal matrix of `g 0, …, g (k − 1)`, on contiguous coordinates. -/
def blockGen {R : Type} [Zero R] (g : Fin k → Matrix (Fin m) (Fin n) R) : Matrix (Fin (k * m)) (Fin (k * n)) R :=
  Matrix.reindex (blockEquiv m k) (blockEquiv n k) (Matrix.blockDiagonal g)

theorem blockGen_apply {R : Type} [Zero R] (g : Fin k → Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin k)
    (r : Fin n) (l : Fin k) :
    blockGen g (blockEquiv m k (i, j)) (blockEquiv n k (r, l)) = if j = l then g j i r else 0 := by
  simp [blockGen, Matrix.blockDiagonal_apply]

theorem blockGen_mul {R : Type} [NonUnitalNonAssocSemiring R] {p : ℕ} (g : Fin k → Matrix (Fin m) (Fin n) R)
    (h : Fin k → Matrix (Fin n) (Fin p) R) : blockGen g * blockGen h = blockGen fun j => g j * h j := by
  simp only [blockGen, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

theorem blockGen_transpose {R : Type} [Zero R] (g : Fin k → Matrix (Fin m) (Fin n) R) :
    (blockGen g)ᵀ = blockGen fun j => (g j)ᵀ := by
  rw [blockGen, Matrix.transpose_reindex, Matrix.blockDiagonal_transpose]
  rfl

theorem blockGen_smul {R : Type} [Semiring R] (c : R) (g : Fin k → Matrix (Fin m) (Fin n) R) :
    blockGen (fun j => c • g j) = c • blockGen g := by
  have : (fun j => c • g j) = c • g := rfl
  rw [this, blockGen, Matrix.blockDiagonal_smul]
  rfl

theorem blockGen_one {R : Type} [Zero R] [One R] : blockGen (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) R)) = 1 := by
  have : (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) R)) = 1 := rfl
  rw [this, blockGen, Matrix.blockDiagonal_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem blockGen_zero {R : Type} [Zero R] : blockGen (fun _ : Fin k => (0 : Matrix (Fin m) (Fin n) R)) = 0 := by
  have : (fun _ : Fin k => (0 : Matrix (Fin m) (Fin n) R)) = 0 := rfl
  rw [this, blockGen, Matrix.blockDiagonal_zero]
  rfl

theorem blockGen_add {R : Type} [AddZeroClass R] (g h : Fin k → Matrix (Fin m) (Fin n) R) :
    blockGen (fun j => g j + h j) = blockGen g + blockGen h := by
  have : (fun j => g j + h j) = g + h := rfl
  rw [this, blockGen, Matrix.blockDiagonal_add]
  rfl

theorem blockGen_map {R S : Type} [Zero R] [Zero S] (g : Fin k → Matrix (Fin m) (Fin n) R) (f : R → S)
    (hf : f 0 = 0) : (blockGen g).map f = blockGen fun j => (g j).map f := by
  rw [blockGen, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.blockDiagonal_map _ _ hf]
  rfl

/-- The determinant of a block-diagonal matrix is the product of the blocks' determinants. -/
theorem det_blockGen {R : Type} [CommRing R] (g : Fin k → Matrix (Fin m) (Fin m) R) :
    (blockGen g).det = ∏ j, (g j).det := by
  rw [blockGen, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- The vector-matrix product with a block-diagonal matrix works block by block. -/
theorem vecMul_blockGen {R : Type} [NonUnitalNonAssocSemiring R] (g : Fin k → Matrix (Fin m) (Fin n) R)
    (v : Fin (k * m) → R) (i : Fin n) (j : Fin k) :
    (v ᵥ* blockGen g) (blockEquiv n k (i, j)) = ((fun r => v (blockEquiv m k (r, j))) ᵥ* g j) i := by
  rw [blockGen, Matrix.reindex_apply, Matrix.submatrix_vecMul_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

/-- Block `j` of a vector on `k` blocks. -/
def blk {R : Type} (j : Fin k) (y : Fin (k * n) → R) : Fin n → R := fun i => y (blockEquiv n k (i, j))

/-- **Construction A of a direct sum is the sum of the Construction A's**: `y` is in Construction A of the
block-diagonal code exactly when every block `blk j y` is in Construction A of `g j`. -/
theorem constrA_blockGen_iff (g : Fin k → Matrix (Fin m) (Fin n) (ZMod 2)) (y : Fin (k * n) → ℤ) :
    y ∈ constrA (blockGen g) ↔ ∀ j, blk j y ∈ constrA (g j) := by
  constructor
  · rintro ⟨v, hv⟩ j
    refine ⟨fun r => v (blockEquiv m k (r, j)), ?_⟩
    funext i
    rw [Matrix.vecMulLinear_apply, ← vecMul_blockGen]
    exact congrFun hv _
  · intro h
    choose v hv using h
    refine ⟨fun c => v ((blockEquiv m k).symm c).2 ((blockEquiv m k).symm c).1, ?_⟩
    funext c
    obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n k).surjective c
    rw [Matrix.vecMulLinear_apply, vecMul_blockGen]
    have := congrFun (hv j) i
    rw [Matrix.vecMulLinear_apply] at this
    simp only [Equiv.symm_apply_apply]
    exact this

/-- **The sum is orthogonal**: the dot product of two vectors on `k` blocks is the sum of the blocks' dot products. -/
theorem dotProduct_blk {R : Type} [CommRing R] (y y' : Fin (k * n) → R) :
    y ⬝ᵥ y' = ∑ j, blk j y ⬝ᵥ blk j y' := by
  rw [dotProduct, ← (blockEquiv n k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The weight of a row of a block-diagonal matrix is the weight of the row of its block. -/
theorem wt_blockGen_row (g : Fin k → Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) (j : Fin k) :
    wt (blockGen g (blockEquiv m k (i, j))) = wt (g j i) := by
  rw [wt_eq_sum_val, wt_eq_sum_val, ← (blockEquiv n k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun r _ => by rw [blockGen_apply, if_pos rfl]
  · intro l _ hl
    exact Finset.sum_eq_zero fun r _ => by rw [blockGen_apply, if_neg (Ne.symm hl)]; rfl
  · simp

/-! ## 4. The Hamming code, E8, and a rung at every dimension `8k` -/

/-- The extended Hamming code `[8, 4, 4]` on the points `x` of the cube `F₂³` (bits of `x`): the all-ones word and the
three coordinate functions. It is `RM(1, 3)`, the code of `RH.OpenAIERH.Tensor.rmCode` (`rowCode_hamGen`). -/
def hamGen : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1;
     0, 1, 0, 1, 0, 1, 0, 1;
     0, 0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1]

/-- A right inverse of `hamGen`: its columns are `e₀`, `e₀ + e₁`, `e₀ + e₂`, `e₀ + e₄`. -/
def hamR : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  !![1, 1, 1, 1;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The reduction of each of the eight vectors `rootB` (of `RH.OpenAIERH.Tensor`) as a combination of the generators. -/
def hamW : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  !![1, 1, 1, 1;
     0, 0, 0, 0;
     0, 0, 0, 0;
     1, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 1, 1;
     0, 0, 0, 0;
     0, 0, 0, 1]

/-- The upper half of the Cartan form of E8: `E₈ = e8U + e8Uᵀ`. -/
def e8U : Matrix (Fin 8) (Fin 8) ℤ := fun i j => if i = j then 1 else if i < j then CartanMatrix.E₈ i j else 0

theorem ham_orth : hamGen * hamGenᵀ = 0 := by decide +kernel
theorem ham_R : hamGen * hamR = 1 := by decide +kernel
theorem ham_W : rootB.map (Int.cast : ℤ → ZMod 2) = hamW * hamGen := by decide +kernel
theorem e8_U : CartanMatrix.E₈ = e8U + e8Uᵀ := by decide +kernel
theorem ham_rows : ∀ i, 4 ∣ wt (hamGen i) := by decide +kernel

/-- The Hamming code is the rung-3 code `RM(1, 3)` of the tree: `a ᵥ* hamGen` is the word `x ↦ a₁x₀ + a₂x₁ + a₃x₂ + a₀`. -/
theorem rowCode_hamGen : rowCode hamGen = rmCode := by
  have h1 : ∀ a : Fin 4 → ZMod 2, a ᵥ* hamGen = rmWord (![a 1, a 2, a 3], a 0) := by decide +kernel
  have h2 : ∀ p : (Fin 3 → ZMod 2) × ZMod 2, rmWord p = ![p.2, p.1 0, p.1 1, p.1 2] ᵥ* hamGen := by
    decide +kernel
  apply le_antisymm
  · rintro w ⟨a, rfl⟩
    exact ⟨_, (h1 a).symm⟩
  · rintro w ⟨p, rfl⟩
    exact ⟨_, (h2 p).symm⟩

/-- **The rung `k = 1` is the tree's E8.** Construction A of the Hamming code is `cA`, which with half the dot product
is E8 (`RH.OpenAIERH.Tensor.constructionA_e8`), the class of `RH.GluedGenus.rank8` (`RH.ShtukaRungs.e8_rung_on_genus`). -/
theorem constrA_hamGen : constrA hamGen = cA := by
  rw [constrA, rowCode_hamGen]
  rfl

/-- The code of the rung `8k`: `k` Hamming blocks, `[8k, 4k, 4]`. -/
def hamPow (k : ℕ) : Matrix (Fin (k * 4)) (Fin (k * 8)) (ZMod 2) := blockGen fun _ : Fin k => hamGen

/-- The form of the rung `8k`: `k` copies of the Cartan form of E8 on the diagonal. -/
def e8Pow (k : ℕ) : Matrix (Fin (k * 8)) (Fin (k * 8)) ℤ := blockGen fun _ : Fin k => CartanMatrix.E₈

theorem hamPow_orth (k : ℕ) : hamPow k * (hamPow k)ᵀ = 0 := by
  rw [hamPow, blockGen_transpose, blockGen_mul]
  simp only [ham_orth]
  exact blockGen_zero

theorem hamPow_R (k : ℕ) : hamPow k * blockGen (fun _ : Fin k => hamR) = 1 := by
  rw [hamPow, blockGen_mul]
  simp only [ham_R]
  exact blockGen_one

/-- **Construction A of `k` Hamming blocks is `E8^k`**: `y` lies in it exactly when each of its `k` blocks of eight
coordinates lies in `cA` (E8), and the dot product is the sum over the blocks. -/
theorem constrA_hamPow_iff (k : ℕ) (y : Fin (k * 8) → ℤ) : y ∈ constrA (hamPow k) ↔ ∀ j, blk j y ∈ cA := by
  rw [hamPow, constrA_blockGen_iff, constrA_hamGen]

/-- **A rung at every dimension `8k`.** For every `k`, Construction A of `k` Hamming blocks, with half the dot product,
is isometric to `ℤ^{8k}` with the block-diagonal form `e8Pow k = E₈ ⊕ ⋯ ⊕ E₈`, which is even and has determinant `1`: an
even unimodular lattice of rank `8k`. Proved for general `k` from the blocks, not case by case. -/
theorem e8Pow_lattice (k : ℕ) :
    (∃ e : (Fin (k * 8) → ℤ) ≃+ constrA (hamPow k),
      ∀ c c', (e c : Fin (k * 8) → ℤ) ⬝ᵥ (e c' : Fin (k * 8) → ℤ) = 2 * (c ⬝ᵥ (e8Pow k *ᵥ c'))) ∧
    (∀ c : Fin (k * 8) → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (e8Pow k *ᵥ c)) ∧ (e8Pow k).det = 1 := by
  have hW : (blockGen fun _ : Fin k => rootB).map (Int.cast : ℤ → ZMod 2) =
      blockGen (fun _ : Fin k => hamW) * hamPow k := by
    rw [blockGen_map _ _ (Int.cast_zero), hamPow, blockGen_mul]
    simp only [ham_W]
  have hgram : (blockGen fun _ : Fin k => rootB) * (blockGen fun _ : Fin k => rootB)ᵀ = (2 : ℤ) • e8Pow k := by
    rw [blockGen_transpose, blockGen_mul, e8Pow, ← blockGen_smul]
    simp only [gram_rootB]
  have hinv : (blockGen fun _ : Fin k => e8Inv) * e8Pow k = 1 := by
    rw [e8Pow, blockGen_mul]
    simp only [e8Inv_mul]
    exact blockGen_one
  have hrecon : (blockGen fun _ : Fin k => rootB)ᵀ * (blockGen fun _ : Fin k => e8Inv) *
      (blockGen fun _ : Fin k => rootB) = (2 : ℤ) • (1 : Matrix (Fin (k * 8)) (Fin (k * 8)) ℤ) := by
    rw [blockGen_transpose, blockGen_mul, blockGen_mul]
    simp only [rootB_recon]
    rw [blockGen_smul, blockGen_one]
  have hU : e8Pow k = blockGen (fun _ : Fin k => e8U) + (blockGen fun _ : Fin k => e8U)ᵀ := by
    rw [blockGen_transpose, ← blockGen_add, e8Pow]
    simp only [← e8_U]
  refine ⟨constrA_iso (hamPow k) _ (e8Pow k) _ _ (hamPow_orth k) hW hgram hinv hrecon,
    gram_even (e8Pow k) _ hU, ?_⟩
  rw [e8Pow, det_blockGen]
  simp [CartanMatrix.E₈_det]

/-- **Self-dual at every rung.** For every `k`, `k` Hamming blocks form a doubly-even self-dual code of length `8k`, and
the general criterion applies: Construction A is integral, even, its own dual, of index `2^{4k}` in `ℤ^{8k}`. -/
theorem hamPow_even_unimodular (k : ℕ) :
    (∀ y ∈ constrA (hamPow k), ∀ y' ∈ constrA (hamPow k), (2 : ℤ) ∣ y ⬝ᵥ y') ∧
    (∀ y ∈ constrA (hamPow k), (4 : ℤ) ∣ y ⬝ᵥ y) ∧
    (∀ v : Fin (k * 8) → ℚ, (∀ y ∈ constrA (hamPow k), ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ constrA (hamPow k), v = fun i => (y i : ℚ)) ∧
    (constrA (hamPow k)).index = 2 ^ (k * 4) := by
  refine even_unimodular_of_code (hamPow k) _ (hamPow_orth k) (hamPow_R k) (by ring) fun r => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv 4 k).surjective r
  rw [hamPow, wt_blockGen_row]
  exact ham_rows i

/-- **Rung 16: `E8 ⊕ E8` from `Hamming ⊕ Hamming`.** -/
theorem rung16 :
    (∃ e : (Fin (2 * 8) → ℤ) ≃+ constrA (hamPow 2),
      ∀ c c', (e c : Fin (2 * 8) → ℤ) ⬝ᵥ (e c' : Fin (2 * 8) → ℤ) = 2 * (c ⬝ᵥ (e8Pow 2 *ᵥ c'))) ∧
    (∀ c : Fin (2 * 8) → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (e8Pow 2 *ᵥ c)) ∧ (e8Pow 2).det = 1 ∧
    ∀ y : Fin (2 * 8) → ℤ, y ∈ constrA (hamPow 2) ↔ blk 0 y ∈ cA ∧ blk 1 y ∈ cA := by
  refine ⟨(e8Pow_lattice 2).1, (e8Pow_lattice 2).2.1, (e8Pow_lattice 2).2.2, fun y => ?_⟩
  rw [constrA_hamPow_iff]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exacts [h.1, h.2]⟩

/-! ## 5. Counting words by bit masks -/

/-- Bit `j` of the number `a`, in `ZMod 2`. -/
def bitZ (a j : ℕ) : ZMod 2 := if a.testBit j then 1 else 0

/-- The word of length `n` whose bit mask is `a`. -/
def maskWord (n a : ℕ) : Fin n → ZMod 2 := fun j => bitZ a j

/-- The generator matrix whose row `i` has bit mask `g i`. -/
def maskGen (n : ℕ) (g : Fin k → ℕ) : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun i j => bitZ (g i) j

/-- The word with coefficient mask `c`, as a bit mask: the xor of the rows `g i` for which bit `i` of `c` is set. -/
def spanMask : (k : ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, g, c => (if c % 2 = 1 then g 0 else 0) ^^^ spanMask k (fun i => g i.succ) (c / 2)

/-- The number of set bits among the first `n` bits of `a`. -/
def popCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => a % 2 + popCount n (a / 2)

theorem bitZ_xor (a b j : ℕ) : bitZ (a ^^^ b) j = bitZ a j + bitZ b j := by
  unfold bitZ
  rw [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

theorem bitZ_zero_left (j : ℕ) : bitZ 0 j = 0 := by simp [bitZ]

theorem bitZ_zero_right (a : ℕ) : bitZ a 0 = if a % 2 = 1 then 1 else 0 := by
  simp [bitZ, Nat.testBit_zero]

theorem bitZ_succ (a j : ℕ) : bitZ a (j + 1) = bitZ (a / 2) j := by
  simp [bitZ, Nat.testBit_succ]

/-- The xor of masks is the sum of words: `spanMask` computes `c ᵥ* maskGen n g`. -/
theorem maskWord_spanMask (n : ℕ) (g : Fin k → ℕ) (c : ℕ) :
    maskWord n (spanMask k g c) = maskWord k c ᵥ* maskGen n g := by
  induction k generalizing c with
  | zero =>
    funext j
    simp [spanMask, maskWord, bitZ_zero_left, Matrix.vecMul, dotProduct]
  | succ k ih =>
    funext j
    have h := congrFun (ih (fun i => g i.succ) (c / 2)) j
    have e1 : maskWord n (spanMask (k + 1) g c) j =
        bitZ (if c % 2 = 1 then g 0 else 0) j + maskWord n (spanMask k (fun i => g i.succ) (c / 2)) j := by
      simp only [maskWord, spanMask, bitZ_xor]
    rw [e1, h]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, maskGen, Matrix.of_apply, maskWord]
    rw [Fin.val_zero, bitZ_zero_right]
    congr 1
    · split_ifs <;> simp [bitZ_zero_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, bitZ_succ]

/-- The weight of a mask word is its number of set bits. -/
theorem wt_maskWord (n a : ℕ) : wt (maskWord n a) = popCount n a := by
  induction n generalizing a with
  | zero => simp [wt, popCount]
  | succ n ih =>
    rw [wt_eq_sum_val, Fin.sum_univ_succ, popCount, ← ih (a / 2), wt_eq_sum_val]
    congr 1
    · simp only [maskWord, Fin.val_zero, bitZ_zero_right]
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · simp [h]
      · simp [h]
        rfl
    · exact Finset.sum_congr rfl fun i _ => by simp [maskWord, bitZ_succ]

/-- The coefficient vectors over `ZMod 2` are the masks below `2^k`. -/
theorem finFunctionFinEquiv_symm_eq (c : Fin (2 ^ k)) :
    ((finFunctionFinEquiv.symm c : Fin k → Fin 2) : Fin k → ZMod 2) = maskWord k c := by
  funext i
  apply Fin.ext
  show (c : ℕ) / 2 ^ (i : ℕ) % 2 = (bitZ c i).val
  rw [bitZ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one ((c : ℕ) / 2 ^ (i : ℕ)) with h | h
  · simp [h]
  · simp [h]
    rfl

/-- **Counting by masks.** The number of coefficient vectors whose word satisfies `P` is the number of masks
`c < 2^k` whose span mask does. -/
theorem card_filter_maskGen (n : ℕ) (g : Fin k → ℕ) (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] :
    #{v : Fin k → ZMod 2 | P (v ᵥ* maskGen n g)} = #{c ∈ range (2 ^ k) | P (maskWord n (spanMask k g c))} := by
  rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (finFunctionFinEquiv.symm : Fin (2 ^ k) ≃ (Fin k → Fin 2)) _ _ fun c => ?_
  rw [maskWord_spanMask]
  show _ = if P (((finFunctionFinEquiv.symm c : Fin k → Fin 2) : Fin k → ZMod 2) ᵥ* maskGen n g) then 1 else 0
  rw [finFunctionFinEquiv_symm_eq]

/-- The number of coefficient vectors whose word has weight `t`; with independent generators, the number of words of
weight `t`. -/
def wcount (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (t : ℕ) : ℕ := #{v : Fin k → ZMod 2 | wt (v ᵥ* gen) = t}

theorem wcount_maskGen (n : ℕ) (g : Fin k → ℕ) (t : ℕ) :
    wcount (maskGen n g) t = #{c ∈ range (2 ^ k) | popCount n (spanMask k g c) = t} := by
  have h := card_filter_maskGen n g (fun w => wt w = t)
  simp only [wt_maskWord] at h
  exact h

/-! ## 6. The extended Golay code and rung 24 -/

/-- The extended Golay code `[24, 12, 8]` in systematic form `[I₁₂ | A]`: twelve generator rows, each of weight 8. -/
def golayGen : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1]

/-- The twelve generator rows as bit masks (coordinate `j` is bit `j`). -/
def golayMask : Fin 12 → ℕ :=
  ![13062145, 4845570, 13938692, 7221256, 10170384, 11952160, 15515712, 2019456, 4038912, 8077824, 11654144,
    14919680]

theorem golayGen_eq : golayGen = maskGen 24 golayMask := by decide +kernel


/-- Every coefficient vector is a mask below `2^k`. -/
theorem exists_mask (v : Fin k → ZMod 2) : ∃ c < 2 ^ k, v = maskWord k c := by
  let e : (Fin k → Fin 2) ≃ Fin (2 ^ k) := finFunctionFinEquiv
  refine ⟨e v, (e v).isLt, ?_⟩
  rw [← finFunctionFinEquiv_symm_eq]
  exact (e.symm_apply_apply v).symm

/-- A property of the weights checked on all masks holds for every word. -/
theorem forall_wt_of_masks (n : ℕ) (g : Fin k → ℕ) (P : ℕ → Prop)
    (h : ∀ c ∈ range (2 ^ k), P (popCount n (spanMask k g c))) (v : Fin k → ZMod 2) : P (wt (v ᵥ* maskGen n g)) := by
  obtain ⟨c, hc, rfl⟩ := exists_mask v
  rw [← maskWord_spanMask, wt_maskWord]
  exact h c (Finset.mem_range.2 hc)

/-- Only the zero word has weight 0. -/
theorem eq_zero_of_wt (w : Fin n → ZMod 2) (h : wt w = 0) : w = 0 := by
  funext i
  by_contra hi
  rw [Pi.zero_apply] at hi
  have : i ∈ ({j | w j ≠ 0} : Finset (Fin n)) := by simp [hi]
  rw [wt, Finset.card_eq_zero] at h
  rw [h] at this
  simp at this

/-- A property of all masks below `2^k`, read from a count. -/
theorem forall_of_count (P : ℕ → Prop) [DecidablePred P] (h : #{c ∈ range (2 ^ k) | P c} = 2 ^ k) :
    ∀ c ∈ range (2 ^ k), P c :=
  Finset.filter_card_eq (by rw [h, Finset.card_range])

/-- A weight distribution read from the masks: if every mask word's weight lies in `S` and the counts on `S` are `A`,
then `wcount` is `A` (and `0` off `S`). -/
theorem wcount_eq_of_masks (n : ℕ) (g : Fin k → ℕ) (S : Finset ℕ) (A : ℕ → ℕ)
    (hS : ∀ c ∈ range (2 ^ k), popCount n (spanMask k g c) ∈ S)
    (hA : ∀ t ∈ S, #{c ∈ range (2 ^ k) | popCount n (spanMask k g c) = t} = A t) (hA0 : ∀ t ∉ S, A t = 0)
    (t : ℕ) : wcount (maskGen n g) t = A t := by
  rw [wcount_maskGen]
  by_cases ht : t ∈ S
  · exact hA t ht
  · rw [hA0 t ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hct
    exact ht (hct ▸ hS c hc)

/-- `golayGen` has the right inverse `[I₁₂; 0]`; the same matrix writes the basis `golayB` in terms of the generators. -/
def golayR : Matrix (Fin 24) (Fin 12) (ZMod 2) := Matrix.of fun j i => if (j : ℕ) = i then 1 else 0

/-- The weight distribution of the Golay code: `1, 759, 2576, 759, 1` at weights `0, 8, 12, 16, 24`. -/
def golayA (t : ℕ) : ℕ :=
  if t = 0 ∨ t = 24 then 1 else if t = 8 ∨ t = 16 then 759 else if t = 12 then 2576 else 0

theorem golay_orth : golayGen * golayGenᵀ = 0 := by decide +kernel
theorem golay_R : golayGen * golayR = 1 := by decide +kernel
theorem golay_rows : ∀ i, 4 ∣ wt (golayGen i) := by decide +kernel

/-- Every Golay word has weight `0, 8, 12, 16` or `24`: checked on all `4096` masks. -/
theorem golay_support : ∀ c ∈ range (2 ^ 12), popCount 24 (spanMask 12 golayMask c) ∈ ({0, 8, 12, 16, 24} : Finset ℕ) :=
  forall_of_count _ (by decide +kernel)

theorem golay_counts : ∀ t ∈ ({0, 8, 12, 16, 24} : Finset ℕ),
    #{c ∈ range (2 ^ 12) | popCount 24 (spanMask 12 golayMask c) = t} = golayA t := by
  decide +kernel

/-- **The Golay weight distribution**, by counting all `4096` words: `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24`, and
no other weight. -/
theorem golay_wcount (t : ℕ) : wcount golayGen t = golayA t := by
  rw [golayGen_eq]
  refine wcount_eq_of_masks 24 golayMask _ golayA golay_support golay_counts (fun t ht => ?_) t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  simp [golayA, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]

/-- **The Golay code has `4096 = 2¹²` words.** -/
theorem golay_card : Nat.card (rowCode golayGen) = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_rowCode golayGen golayR golay_R, Nat.card_zmod]
  norm_num

/-- **The Golay code is doubly even**: every word has weight divisible by 4. -/
theorem golay_doublyEven : ∀ w ∈ rowCode golayGen, 4 ∣ wt w :=
  fun _ hw => doublyEven_of_rows golayGen golay_orth golay_rows hw

/-- **The Golay code has minimum weight 8.** -/
theorem golay_minWeight : ∀ w ∈ rowCode golayGen, w ≠ 0 → 8 ≤ wt w := by
  rintro w ⟨v, rfl⟩ hw
  have h := forall_wt_of_masks 24 golayMask (· ∈ ({0, 8, 12, 16, 24} : Finset ℕ)) golay_support v
  rw [← golayGen_eq] at h
  have h0 : wt (Matrix.vecMulLinear golayGen v) ≠ 0 := fun h0 => hw (eq_zero_of_wt _ h0)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rw [Matrix.vecMulLinear_apply] at h0 ⊢
  omega

/-- **The Golay code is self-dual and Construction A is even unimodular** (the general criterion). -/
theorem golay_even_unimodular :
    (∀ y ∈ constrA golayGen, ∀ y' ∈ constrA golayGen, (2 : ℤ) ∣ y ⬝ᵥ y') ∧
    (∀ y ∈ constrA golayGen, (4 : ℤ) ∣ y ⬝ᵥ y) ∧
    (∀ v : Fin 24 → ℚ, (∀ y ∈ constrA golayGen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ constrA golayGen, v = fun i => (y i : ℚ)) ∧
    (constrA golayGen).index = 2 ^ 12 :=
  even_unimodular_of_code golayGen golayR golay_orth golay_R rfl golay_rows

/-- A basis of Construction A of the Golay code: the rows `(eᵢ | aᵢ)` of `[I | A]` and `2e_j` for `j ≥ 12`. -/
def golayB : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The Gram form of the basis, half its dot products. -/
def golayG : Matrix (Fin 24) (Fin 24) ℤ :=
  !![4, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1;
     2, 4, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0;
     2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1;
     2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0;
     2, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1;
     2, 1, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1;
     2, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1;
     2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0;
     1, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0;
     2, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0;
     2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1;
     2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 4, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1;
     1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
     0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
     0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
     0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
     1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
     1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The inverse of the Gram form, which is integral. -/
def golayGinv : Matrix (Fin 24) (Fin 24) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, -1, -1, 0, 0, 0, -1, -1;
     0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, 0;
     0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, -1;
     0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, -1, -1, -1, 0, -1, -1, 0;
     0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, -1, -1, 0, 0, -1;
     0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, -1, -1, 0, -1;
     0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, -1, -1, -1;
     0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, -1, -1, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, -1, -1, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, -1, -1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, -1, -1, -1, 0, 0, 0, -1, -1, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1;
     -1, -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, 0, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2;
     0, -1, -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, 2, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2;
     -1, -1, 0, 0, 0, -1, -1, -1, 0, -1, -1, 0, 2, 1, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2;
     0, -1, -1, 0, 0, 0, -1, -1, -1, 0, -1, -1, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 2, 2;
     -1, -1, 0, 0, -1, 0, 0, 0, -1, -1, -1, -1, 2, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 2;
     -1, 0, 0, -1, -1, -1, 0, -1, 0, -1, 0, -1, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 2, 2;
     -1, 0, -1, -1, 0, -1, -1, -1, -1, 0, 0, 0, 2, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 2;
     0, -1, 0, -1, -1, 0, -1, -1, -1, -1, 0, 0, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 1;
     0, 0, -1, 0, -1, -1, 0, -1, -1, -1, -1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 1, 2;
     0, 0, 0, -1, 0, -1, -1, 0, -1, -1, -1, -1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2;
     -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, 0, -1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 4, 2;
     -1, 0, -1, 0, -1, -1, -1, 0, 0, 0, -1, -1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 4]

/-- The upper half of the Gram form. -/
def golayU : Matrix (Fin 24) (Fin 24) ℤ :=
  !![2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1;
     0, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0;
     0, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1;
     0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1;
     0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem golay_W : golayB.map (Int.cast : ℤ → ZMod 2) = golayR * golayGen := by decide +kernel
theorem golay_gram : golayB * golayBᵀ = (2 : ℤ) • golayG := by decide +kernel
theorem golay_inv : golayGinv * golayG = 1 := by decide +kernel
theorem golay_recon : golayBᵀ * golayGinv * golayB = (2 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by decide +kernel
theorem golay_U : golayG = golayU + golayUᵀ := by decide +kernel

/-- **Rung 24 from Golay, by a certified basis.** Construction A of the Golay code, with half the dot product, is
isometric to `ℤ²⁴` with an even form of determinant `±1`: an even unimodular lattice of rank 24. -/
theorem golay_lattice :
    (∃ e : (Fin 24 → ℤ) ≃+ constrA golayGen,
      ∀ c c', (e c : Fin 24 → ℤ) ⬝ᵥ (e c' : Fin 24 → ℤ) = 2 * (c ⬝ᵥ (golayG *ᵥ c'))) ∧
    (∀ c : Fin 24 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (golayG *ᵥ c)) ∧ IsUnit golayG.det :=
  ⟨constrA_iso golayGen golayB golayG golayGinv golayR golay_orth golay_W golay_gram golay_inv golay_recon,
    gram_even golayG golayU golay_U, det_isUnit golayG golayGinv golay_inv⟩

/-- `y · y` is at least the weight of `y mod 2`: every odd coordinate contributes at least `1`. -/
theorem wt_le_dot_self (y : Fin n → ℤ) : (wt (redN n y) : ℤ) ≤ y ⬝ᵥ y := by
  rw [wt, Finset.card_filter, dotProduct, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [redN_apply]
  split_ifs with h
  · have hne : y i ≠ 0 := fun h0 => h (by rw [h0]; rfl)
    have := mul_self_pos.2 hne
    push_cast
    linarith
  · push_cast
    exact mul_self_nonneg (y i)

/-- **Norm-2 vectors of Construction A of a code of minimum weight at least 5.** In the form `½ x · y` the vectors of
norm 2 (`y · y = 4`) are exactly the `2n` vectors `±2eᵢ`. -/
theorem norm4_iff (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hmin : ∀ w ∈ rowCode gen, w ≠ 0 → 5 ≤ wt w)
    (y : Fin n → ℤ) : (y ∈ constrA gen ∧ y ⬝ᵥ y = 4) ↔ ∃ i, y = Pi.single i 2 ∨ y = Pi.single i (-2) := by
  constructor
  · rintro ⟨hy, h4⟩
    have hred : redN n y = 0 := by
      by_contra hne
      have h5 := hmin _ hy hne
      have h6 := wt_le_dot_self y
      have h7 : (5 : ℤ) ≤ wt (redN n y) := by exact_mod_cast h5
      linarith
    have hev : ∀ i, Even (y i) := fun i =>
      ZMod.intCast_eq_zero_iff_even.1 (by rw [← redN_apply, hred]; rfl)
    choose z hz using hev
    have hz1 : ∑ i, z i * z i = 1 := by
      have e : y ⬝ᵥ y = 4 * ∑ i, z i * z i := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hz i]; ring
      linarith
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hz1
    have hsplit := Finset.add_sum_erase univ (fun j => z j * z j) (mem_univ i)
    have h1 : 0 < z i * z i := mul_self_pos.2 hi
    have h2 : 0 ≤ ∑ j ∈ univ.erase i, z j * z j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hrest : ∑ j ∈ univ.erase i, z j * z j = 0 := by linarith
    have hzero : ∀ j, j ≠ i → z j = 0 := fun j hj =>
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (z j)).1 hrest j
        (Finset.mem_erase.2 ⟨hj, mem_univ _⟩))
    have hzi : z i * z i = 1 := by linarith
    refine ⟨i, ?_⟩
    rcases mul_self_eq_one_iff.1 hzi with h | h
    · left
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hz, h, Pi.single_eq_same]
        rfl
      · rw [hz, hzero j hj, Pi.single_eq_of_ne hj]
        rfl
    · right
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hz, h, Pi.single_eq_same]
        rfl
      · rw [hz, hzero j hj, Pi.single_eq_of_ne hj]
        rfl
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨two_single_mem gen i, by simp [dotProduct_single]⟩
    · refine ⟨?_, by simp [dotProduct_single]⟩
      have : (Pi.single i (-2) : Fin n → ℤ) = -Pi.single i 2 := by rw [Pi.single_neg]
      rw [this]
      exact neg_mem (two_single_mem gen i)

/-- The norm-2 vectors of Construction A of the Golay code are the `48` vectors `±2eᵢ`. -/
theorem golay_norm4_iff (y : Fin 24 → ℤ) :
    (y ∈ constrA golayGen ∧ y ⬝ᵥ y = 4) ↔ ∃ i, y = Pi.single i 2 ∨ y = Pi.single i (-2) :=
  norm4_iff golayGen (fun w hw hne => le_trans (by norm_num) (golay_minWeight w hw hne)) y

/-- **The roots of rung 24 from Golay are `A₁²⁴`**: exactly `48` vectors of norm 2 in the form `½ x · y`, the `±2eᵢ`,
pairwise orthogonal up to sign (`(2eᵢ) · (2eⱼ) = 0` for `i ≠ j`). The lattice is the Niemeier lattice `N(A₁²⁴)`, the class
`RH.Rank24Ladder.a1Class` (glue code: the Golay code; `|M₂₄| = 244823040`, cited). -/
theorem golay_roots : {y : Fin 24 → ℤ | y ∈ constrA golayGen ∧ y ⬝ᵥ y = 4}.ncard = 48 := by
  let f : Fin 24 × Bool → (Fin 24 → ℤ) := fun p => Pi.single p.1 (if p.2 then 2 else -2)
  have hset : {y : Fin 24 → ℤ | y ∈ constrA golayGen ∧ y ⬝ᵥ y = 4} = Set.range f := by
    ext y
    rw [Set.mem_ofPred_eq, golay_norm4_iff]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨(i, true), rfl⟩
      · exact ⟨(i, false), rfl⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have hval : ∀ b : Bool, (if b then (2 : ℤ) else -2) ≠ 0 := fun b => by cases b <;> decide
    have hi : i = i' := by
      by_contra hne
      have := congrFun h i
      simp only [f, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      exact hval b this
    subst hi
    have := congrFun h i
    simp only [f, Pi.single_eq_same] at this
    cases b <;> cases b' <;> simp_all
  rw [hset, Set.ncard_range_of_injective hinj]
  simp

/-! ## 7. Weight enumerators, and the ε⁴ step -/

/-- The weight enumerator `W(x, y) = Σ x^{#zeros} y^{weight}` over the words `v gen` (each word once when the generators
are independent). -/
def wEnum {R : Type} [CommRing R] (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (x y : R) : R :=
  ∑ v : Fin k → ZMod 2, ∏ i, if (v ᵥ* gen) i = 0 then x else y

theorem prod_ite_wt {R : Type} [CommRing R] (w : Fin n → ZMod 2) (x y : R) :
    ∏ i, (if w i = 0 then x else y) = x ^ (n - wt w) * y ^ wt w := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => w i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hw : wt w = #{i | ¬ w i = 0} := rfl
  rw [hw]
  congr 2
  omega

/-- The enumerator from the weight counts: `W = Σ_t A_t x^{n−t} y^t`. -/
theorem wEnum_eq_sum {R : Type} [CommRing R] (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (x y : R) :
    wEnum gen x y = ∑ t ∈ range (n + 1), (wcount gen t : R) * (x ^ (n - t) * y ^ t) := by
  rw [wEnum]
  simp only [prod_ite_wt]
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun v : Fin k → ZMod 2 => wt (v ᵥ* gen)) (t := range (n + 1))
    (fun v _ => Finset.mem_range.2 (Nat.lt_succ_of_le (wt_le _))) (fun t => x ^ (n - t) * y ^ t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, wcount]

/-- The coefficient vectors of `k` blocks are `k` coefficient vectors. -/
def blkEquiv (m k : ℕ) : (Fin (k * m) → ZMod 2) ≃ (Fin k → Fin m → ZMod 2) where
  toFun v j r := v (blockEquiv m k (r, j))
  invFun u c := u ((blockEquiv m k).symm c).2 ((blockEquiv m k).symm c).1
  left_inv v := by
    funext c
    simp
  right_inv u := by
    funext j r
    simp

/-- **The enumerator of a direct sum is the product of the enumerators.** -/
theorem wEnum_blockGen {R : Type} [CommRing R] (g : Fin k → Matrix (Fin m) (Fin n) (ZMod 2)) (x y : R) :
    wEnum (blockGen g) x y = ∏ j, wEnum (g j) x y := by
  have hterm : ∀ v : Fin (k * m) → ZMod 2, (∏ c, if (v ᵥ* blockGen g) c = 0 then x else y) =
      ∏ j, ∏ i, if ((blkEquiv m k v j) ᵥ* g j) i = 0 then x else y := by
    intro v
    rw [← (blockEquiv n k).prod_comp, Fintype.prod_prod_type, Finset.prod_comm]
    simp only [vecMul_blockGen]
    rfl
  rw [wEnum]
  simp only [hterm]
  rw [Fintype.sum_equiv (blkEquiv m k) _ (fun u => ∏ j, ∏ i, if (u j ᵥ* g j) i = 0 then x else y) (fun v => rfl)]
  simp only [wEnum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The Hamming enumerator `W₈ = x⁸ + 14x⁴y⁴ + y⁸`. Under `x, y ↦ θ₃(2τ), θ₂(2τ)` it is `Θ_{E8} = E₄`. -/
def W8 {R : Type} [CommRing R] (x y : R) : R := x ^ 8 + 14 * x ^ 4 * y ^ 4 + y ^ 8

/-- Gleason's degree-24 invariant `φ₂₄ = x⁴y⁴(x⁴ − y⁴)⁴`. Under the theta map it is `16Δ`. -/
def phi24 {R : Type} [CommRing R] (x y : R) : R := x ^ 4 * y ^ 4 * (x ^ 4 - y ^ 4) ^ 4

/-- The bit masks of the Hamming generators. -/
def hamMask : Fin 4 → ℕ := ![255, 170, 204, 240]

theorem hamGen_eq : hamGen = maskGen 8 hamMask := by decide +kernel

/-- The Hamming weight distribution `1, 14, 1` at `0, 4, 8`. -/
def hamA (t : ℕ) : ℕ := if t = 0 ∨ t = 8 then 1 else if t = 4 then 14 else 0

theorem ham_wcount (t : ℕ) : wcount hamGen t = hamA t := by
  rw [hamGen_eq]
  refine wcount_eq_of_masks 8 hamMask {0, 4, 8} hamA (forall_of_count _ (by decide +kernel)) (by decide +kernel)
    (fun t ht => ?_) t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  simp [hamA, ht.1, ht.2.1, ht.2.2]

/-- **The Hamming enumerator**, from its sixteen words: `W = x⁸ + 14x⁴y⁴ + y⁸`. -/
theorem wEnum_ham {R : Type} [CommRing R] (x y : R) : wEnum hamGen x y = W8 x y := by
  rw [wEnum_eq_sum]
  simp only [ham_wcount, Finset.sum_range_succ, Finset.sum_range_zero, hamA, W8]
  norm_num
  ring

/-- **Adding a Hamming block multiplies the enumerator by `W₈`**: `W(H^k) = W₈^k`. -/
theorem wEnum_hamPow {R : Type} [CommRing R] (k : ℕ) (x y : R) : wEnum (hamPow k) x y = W8 x y ^ k := by
  rw [hamPow, wEnum_blockGen]
  simp [wEnum_ham]

theorem wEnum_hamPow_succ {R : Type} [CommRing R] (k : ℕ) (x y : R) :
    wEnum (hamPow (k + 1)) x y = W8 x y * wEnum (hamPow k) x y := by
  rw [wEnum_hamPow, wEnum_hamPow, pow_succ']

/-- **The Golay enumerator**, from its `4096` words: `x²⁴ + 759x¹⁶y⁸ + 2576x¹²y¹² + 759x⁸y¹⁶ + y²⁴`. -/
theorem wEnum_golay {R : Type} [CommRing R] (x y : R) :
    wEnum golayGen x y = x ^ 24 + 759 * x ^ 16 * y ^ 8 + 2576 * x ^ 12 * y ^ 12 + 759 * x ^ 8 * y ^ 16 + y ^ 24 := by
  rw [wEnum_eq_sum]
  simp only [golay_wcount, Finset.sum_range_succ, Finset.sum_range_zero, golayA]
  norm_num
  ring

/-- **Gleason at length 24.** The two doubly-even self-dual codes of length 24 here lie in `ℤ[W₈, φ₂₄]`:
`W(H³) = W₈³` and `W(Golay) = W₈³ − 42 φ₂₄`. Under the theta map: `E₄³` and `E₄³ − 672Δ`. -/
theorem gleason_24 {R : Type} [CommRing R] (x y : R) :
    wEnum (hamPow 3) x y = W8 x y ^ 3 ∧ wEnum golayGen x y = W8 x y ^ 3 - 42 * phi24 x y := by
  refine ⟨wEnum_hamPow 3 x y, ?_⟩
  rw [wEnum_golay, W8, phi24]
  ring

/-- The masks of `Hamming ⊕ Hamming` and `Hamming³`. -/
def ham2Mask : Fin 8 → ℕ := ![255, 170, 204, 240, 65280, 43520, 52224, 61440]
def ham3Mask : Fin 12 → ℕ :=
  ![255, 170, 204, 240, 65280, 43520, 52224, 61440, 16711680, 11141120, 13369344, 15728640]

theorem hamPow2_eq : hamPow 2 = maskGen 16 ham2Mask := by decide +kernel
theorem hamPow3_eq : hamPow 3 = maskGen 24 ham3Mask := by decide +kernel

/-- `Hamming ⊕ Hamming`: `1, 28, 198, 28, 1` at `0, 4, 8, 12, 16`. -/
def ham2A (t : ℕ) : ℕ :=
  if t = 0 ∨ t = 16 then 1 else if t = 4 ∨ t = 12 then 28 else if t = 8 then 198 else 0

/-- `Hamming³`: `1, 42, 591, 2828, 591, 42, 1` at `0, 4, …, 24`. -/
def ham3A (t : ℕ) : ℕ :=
  if t = 0 ∨ t = 24 then 1 else if t = 4 ∨ t = 20 then 42 else if t = 8 ∨ t = 16 then 591 else
    if t = 12 then 2828 else 0

theorem ham2_wcount (t : ℕ) : wcount (hamPow 2) t = ham2A t := by
  rw [hamPow2_eq]
  refine wcount_eq_of_masks 16 ham2Mask {0, 4, 8, 12, 16} ham2A (forall_of_count _ (by decide +kernel))
    (by decide +kernel) (fun t ht => ?_) t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  simp [ham2A, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]

theorem ham3_wcount (t : ℕ) : wcount (hamPow 3) t = ham3A t := by
  rw [hamPow3_eq]
  refine wcount_eq_of_masks 24 ham3Mask {0, 4, 8, 12, 16, 20, 24} ham3A (forall_of_count _ (by decide +kernel))
    (by decide +kernel) (fun t ht => ?_) t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  simp [ham3A, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2]

/-- The code `d₁₆⁺` `[16, 8, 4]`: the seven tetrads `{2i, …, 2i + 3}` (the code `d₁₆`) and the glue word on the odd
coordinates. -/
def d16Gen : Matrix (Fin 8) (Fin 16) (ZMod 2) :=
  !![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

/-- A right inverse of `d16Gen`. -/
def d16R : Matrix (Fin 16) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 1;
     0, 1, 1, 1, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

def d16Mask : Fin 8 → ℕ := ![15, 60, 240, 960, 3840, 15360, 61440, 43690]

theorem d16Gen_eq : d16Gen = maskGen 16 d16Mask := by decide +kernel
theorem d16_orth : d16Gen * d16Genᵀ = 0 := by decide +kernel
theorem d16_R : d16Gen * d16R = 1 := by decide +kernel
theorem d16_rows : ∀ i, 4 ∣ wt (d16Gen i) := by decide +kernel

/-- **Rung 16, the other class.** `d₁₆⁺` is doubly even and self-dual; its Construction A (the lattice `D₁₆⁺`, cited) is
even unimodular by the general criterion. -/
theorem d16_even_unimodular :
    (∀ y ∈ constrA d16Gen, ∀ y' ∈ constrA d16Gen, (2 : ℤ) ∣ y ⬝ᵥ y') ∧
    (∀ y ∈ constrA d16Gen, (4 : ℤ) ∣ y ⬝ᵥ y) ∧
    (∀ v : Fin 16 → ℚ, (∀ y ∈ constrA d16Gen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ constrA d16Gen, v = fun i => (y i : ℚ)) ∧
    (constrA d16Gen).index = 2 ^ 8 :=
  even_unimodular_of_code d16Gen d16R d16_orth d16_R rfl d16_rows

theorem d16_wcount (t : ℕ) : wcount d16Gen t = ham2A t := by
  rw [d16Gen_eq]
  refine wcount_eq_of_masks 16 d16Mask {0, 4, 8, 12, 16} ham2A (forall_of_count _ (by decide +kernel))
    (by decide +kernel) (fun t ht => ?_) t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  simp [ham2A, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]

/-- **Gleason at length 16**: both doubly-even self-dual codes of length 16, `Hamming ⊕ Hamming` and `d₁₆⁺`, have the
enumerator `W₈²`. Under the theta map both lattices `E8 ⊕ E8` and `D₁₆⁺` have theta series `E₄² = E₈`. -/
theorem gleason_16 {R : Type} [CommRing R] (x y : R) :
    wEnum (hamPow 2) x y = W8 x y ^ 2 ∧ wEnum d16Gen x y = W8 x y ^ 2 := by
  refine ⟨wEnum_hamPow 2 x y, ?_⟩
  rw [← wEnum_hamPow 2 x y, wEnum_eq_sum, wEnum_eq_sum]
  simp only [d16_wcount, ham2_wcount]

/-! ## 8. The code zeta: Duursma's polynomial and the code Riemann hypothesis -/

/-- `n choose r` by factorials (quick in the kernel); it is `Nat.choose` (`binom_eq_choose`). -/
def binom (n r : ℕ) : ℕ := if r ≤ n then n.factorial / (r.factorial * (n - r).factorial) else 0

theorem binom_eq_choose (n r : ℕ) : binom n r = n.choose r := by
  unfold binom
  split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (not_le.1 h)).symm

/-- The formal number of words of weight `w` in a binary MDS code of length `n` and minimum distance `s`: `1` at
`w = 0`, `0` for `0 < w < s`, and `C(n, w) Σ_{j ≤ w − s} (−1)ʲ C(w − 1, j) 2^{w − s − j}` for `w ≥ s`. -/
def mdsA (n s w : ℕ) : ℤ :=
  if w = 0 then 1 else if w < s then 0 else
    (binom n w : ℤ) * ∑ j ∈ range (w - s + 1), (-1) ^ j * (binom (w - 1) j : ℤ) * 2 ^ (w - s - j)

/-- **Duursma's zeta polynomial.** `P(T) = (Σ cᵢ Tⁱ)/D` is the zeta polynomial of a code of length `n` and minimum
distance `d` when the weight counts are the combination `Σᵢ pᵢ M_{n, d+i}` of the formal MDS counts
(Duursma 1999/2001); `P(1) = 1` is the row `w = 0`. Its zeta function is `Z(T) = P(T)/((1 − T)(1 − 2T))`. -/
def IsDuursma (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ) (D : ℤ) (c : List ℤ) : Prop :=
  ∀ w ∈ range (n + 1), D * (wcount gen w : ℤ) = ∑ i ∈ range c.length, c.getD i 0 * mdsA n (d + i) w

theorem isDuursma_of (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ) (D : ℤ) (c : List ℤ) (A : ℕ → ℕ)
    (hA : ∀ t, wcount gen t = A t)
    (h : ∀ w ∈ range (n + 1), D * (A w : ℤ) = ∑ i ∈ range c.length, c.getD i 0 * mdsA n (d + i) w) :
    IsDuursma gen d D c := fun w hw => by rw [hA]; exact h w hw

theorem mdsA_self (n s : ℕ) (hs : 1 ≤ s) : mdsA n s s = n.choose s := by
  rw [mdsA, if_neg (by omega), if_neg (lt_irrefl s), Nat.sub_self, binom_eq_choose]
  simp [binom_eq_choose]

theorem mdsA_lt (n s w : ℕ) (hw : 1 ≤ w) (h : w < s) : mdsA n s w = 0 := by
  rw [mdsA, if_neg (by omega), if_pos h]

/-- **Duursma's polynomial is unique.** Two coefficient lists of the same length, with `d ≥ 1` and `d + length ≤ n + 1`
(degree at most `n − d`), that both decompose the weight counts are equal: the system is triangular, the row `w = d + i`
reading off `cᵢ` against `C(n, d + i) ≠ 0`. -/
theorem duursma_unique (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ) (D : ℤ) (c c' : List ℤ) (hd : 1 ≤ d)
    (hlen : c.length = c'.length) (hn : d + c.length ≤ n + 1) (h : IsDuursma gen d D c)
    (h' : IsDuursma gen d D c') : c = c' := by
  have key : ∀ i, i < c.length → c.getD i 0 = c'.getD i 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hw : d + i ∈ range (n + 1) := Finset.mem_range.2 (by omega)
      have e := (h (d + i) hw).symm.trans (h' (d + i) hw)
      rw [← hlen, ← sub_eq_zero, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)] at e
      · rw [← sub_mul, mdsA_self n (d + i) (by omega)] at e
        have hc : (n.choose (d + i) : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
        exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hc)
      · intro j hj hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [ih j hlt (by have := Finset.mem_range.1 hj; omega)]
          ring
        · rw [mdsA_lt n (d + j) (d + i) (by omega) (by omega)]
          ring
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have := key i h1
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

/-- The Hamming code's zeta polynomial: `P = (1 + 2T + 2T²)/5`. -/
theorem ham_duursma : IsDuursma hamGen 4 5 [1, 2, 2] :=
  isDuursma_of _ _ _ _ hamA ham_wcount (by decide +kernel)

/-- `Hamming ⊕ Hamming`: `P = (1 + 2T + 2T² − 4T⁴ − 8T⁵ − 8T⁶ + 16T⁸ + 32T⁹ + 32T¹⁰)/65`. -/
theorem ham2_duursma : IsDuursma (hamPow 2) 4 65 [1, 2, 2, 0, -4, -8, -8, 0, 16, 32, 32] :=
  isDuursma_of _ _ _ _ ham2A ham2_wcount (by decide +kernel)

/-- The Golay code: `P = (13 + 78T + 260T² + 624T³ + 1182T⁴ + 1836T⁵ + 2364T⁶ + 2496T⁷ + 2080T⁸ + 1248T⁹ + 416T¹⁰)/12597`. -/
theorem golay_duursma :
    IsDuursma golayGen 8 12597 [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416] :=
  isDuursma_of _ _ _ _ golayA golay_wcount (by decide +kernel)

/-- The coefficients of `Hamming³`'s zeta polynomial over `3187041`. -/
def ham3Coeffs : List ℤ :=
  [12597, 25194, 25194, 0, -60424, -160992, -301496, -481728, -710952, -1014288, -1421904, -1926912, -2411968,
    -2575872, -1933568, 0, 3224832, 6449664, 6449664]

/-- `Hamming³`: `P = (Σ ham3Coeffs_i Tⁱ)/3187041`, of degree 18. -/
theorem ham3_duursma : IsDuursma (hamPow 3) 4 3187041 ham3Coeffs :=
  isDuursma_of _ _ _ _ ham3A ham3_wcount (by decide +kernel)

/-- The zeta polynomial from integer coefficients over a common denominator. -/
noncomputable def zetaP (D : ℤ) (c : List ℤ) (T : ℂ) : ℂ := (∑ i ∈ range c.length, (c.getD i 0 : ℂ) * T ^ i) / D

theorem zetaP_eq_zero {D : ℤ} (hD : D ≠ 0) {c : List ℤ} {T : ℂ} (h : zetaP D c T = 0) :
    ∑ i ∈ range c.length, (c.getD i 0 : ℂ) * T ^ i = 0 := by
  rw [zetaP, div_eq_zero_iff] at h
  exact h.resolve_right (by exact_mod_cast hD)

/-- **The code Riemann hypothesis**: every zero of `P` lies on the circle `|T|² = 1/2`, that is `|T| = 1/√q` at `q = 2`. -/
def CodeRH (P : ℂ → ℂ) : Prop := ∀ T : ℂ, P T = 0 → ‖T‖ ^ 2 = 1 / 2

theorem norm_two_cpow (s : ℂ) : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (-s)
  simpa using h

theorem two_rpow_eq_one {x : ℝ} : (2 : ℝ) ^ x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by norm_num), Real.log_one] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (Real.log_pos (by norm_num)).ne'
  · rintro rfl
    simp

/-- **On the circle is on the line**: at `T = 2^{−s}`, `|T|² = 1/2` exactly when `Re s = 1/2`. -/
theorem circle_iff_line (s : ℂ) : ‖(2 : ℂ) ^ (-s)‖ ^ 2 = 1 / 2 ↔ s.re = 1 / 2 := by
  rw [norm_two_cpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have e : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  constructor
  · intro h
    have h2 : (2 : ℝ) ^ (-s.re * ((2 : ℕ) : ℝ) - (-1)) = 1 := by
      rw [Real.rpow_sub (by norm_num), h, e]
      norm_num
    have := two_rpow_eq_one.1 h2
    push_cast at this
    linarith
  · intro h
    rw [h, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, e]

theorem codeRH_line {P : ℂ → ℂ} (h : CodeRH P) (s : ℂ) (hs : P ((2 : ℂ) ^ (-s)) = 0) : s.re = 1 / 2 :=
  (circle_iff_line s).1 (h _ hs)

/-- **A root of a Hecke factor at `q = 2` with real `λ`, `λ² ≤ 8`, is on the circle**: `2T² − λT + 1 = 0` gives
`|T|² = 1/2`. -/
theorem circle_of_hecke {T : ℂ} {lam : ℝ} (hlam : lam ^ 2 ≤ 8) (h : 2 * T ^ 2 - (lam : ℂ) * T + 1 = 0) :
    ‖T‖ ^ 2 = 1 / 2 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
    Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases eq_or_ne T.im 0 with hb | hb
  · rw [hb] at hre ⊢
    have h4 : (4 * T.re - lam) ^ 2 = lam ^ 2 - 8 := by nlinarith
    have h5 : 4 * T.re - lam = 0 := by
      have : (4 * T.re - lam) ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
    have h6 : lam = 4 * T.re := by linarith
    subst h6
    nlinarith
  · have h4 : lam = 4 * T.re := by
      have : T.im * (4 * T.re - lam) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hb
      · linarith
    subst h4
    nlinarith

/-- **The Hamming code satisfies the code RH**: `2T² + 2T + 1 = 0` is the Hecke factor at `λ = −2`. -/
theorem ham_codeRH : CodeRH (zetaP 5 [1, 2, 2]) := by
  intro T hT
  have h := zetaP_eq_zero (by norm_num) hT
  simp [Finset.sum_range_succ] at h
  exact circle_of_hecke (lam := -2) (by norm_num) (by push_cast; linear_combination h)

/-- **`Hamming ⊕ Hamming` satisfies the code RH**: with `μ = 1/T + 2T`, `65 P(T) = T⁵ (μ + 2)(μ² − 2μ − 2)(μ² + 2μ − 2)`,
so `μ ∈ {−2, 1 ± √3, −1 ± √3}`, each real with `μ² ≤ 8`. -/
theorem ham2_codeRH : CodeRH (zetaP 65 [1, 2, 2, 0, -4, -8, -8, 0, 16, 32, 32]) := by
  intro T hT
  have h := zetaP_eq_zero (by norm_num) hT
  simp [Finset.sum_range_succ] at h
  have hT0 : T ≠ 0 := by
    rintro rfl
    simp at h
  have hq : ∀ lam : ℝ, 1 / T + 2 * T = lam → lam ^ 2 ≤ 8 → ‖T‖ ^ 2 = 1 / 2 := by
    intro lam hl h8
    refine circle_of_hecke h8 ?_
    rw [← hl]
    field_simp
    ring
  set μ : ℂ := 1 / T + 2 * T with hμ
  have hid : T ^ 5 * ((μ + 2) * (μ ^ 2 - 2 * μ - 2) * (μ ^ 2 + 2 * μ - 2)) =
      1 + 2 * T + 2 * T ^ 2 - 4 * T ^ 4 - 8 * T ^ 5 - 8 * T ^ 6 + 16 * T ^ 8 + 32 * T ^ 9 + 32 * T ^ 10 := by
    rw [hμ]
    field_simp
    ring
  have hR : (μ + 2) * (μ ^ 2 - 2 * μ - 2) * (μ ^ 2 + 2 * μ - 2) = 0 := by
    have h0 : T ^ 5 * ((μ + 2) * (μ ^ 2 - 2 * μ - 2) * (μ ^ 2 + 2 * μ - 2)) = 0 := by
      rw [hid]
      linear_combination h
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 5 hT0)
  set r : ℝ := √3 with hrdef
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 3
  have hrc : (r : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, hr2]; norm_num
  rcases mul_eq_zero.1 hR with h1 | h3
  · rcases mul_eq_zero.1 h1 with h1 | h2
    · exact hq (-2) (by push_cast; linear_combination h1) (by norm_num)
    · have hf : (μ - ((1 + r : ℝ) : ℂ)) * (μ - ((1 - r : ℝ) : ℂ)) = 0 := by
        push_cast
        linear_combination h2 - hrc
      rcases mul_eq_zero.1 hf with h | h
      · exact hq (1 + r) (by linear_combination h) (by nlinarith)
      · exact hq (1 - r) (by linear_combination h) (by nlinarith)
  · have hf : (μ - ((-1 + r : ℝ) : ℂ)) * (μ - ((-1 - r : ℝ) : ℂ)) = 0 := by
      push_cast
      linear_combination h3 - hrc
    rcases mul_eq_zero.1 hf with h | h
    · exact hq (-1 + r) (by linear_combination h) (by nlinarith)
    · exact hq (-1 - r) (by linear_combination h) (by nlinarith)

/-- A continuous real function that changes sign on `[a, b]` has a zero inside. -/
theorem root_of_sign_change {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (h : f a * f b < 0) :
    ∃ r, a < r ∧ r < b ∧ f r = 0 := by
  have ha0 : f a ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · have hb : 0 < f b := by nlinarith
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := intermediate_value_Ioo hab hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f a) (f b) from ⟨ha, hb⟩)
    exact ⟨r, h1, h2, hr⟩
  · have hb : f b < 0 := by nlinarith
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := intermediate_value_Ioo' hab hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f b) (f a) from ⟨hb, ha⟩)
    exact ⟨r, h1, h2, hr⟩

/-- The Golay code's zeta coefficients over `12597`. -/
def golayCoeffs : List ℤ := [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416]

/-- `R(μ) = 13μ⁵ + 78μ⁴ + 130μ³ − 118μ − 36`, with `12597 P(T) = T⁵ R(1/T + 2T)` for the Golay code. -/
noncomputable def golayRpoly : Polynomial ℂ :=
  Polynomial.C 13 * Polynomial.X ^ 5 + Polynomial.C 78 * Polynomial.X ^ 4 + Polynomial.C 130 * Polynomial.X ^ 3 -
    Polynomial.C 118 * Polynomial.X - Polynomial.C 36

theorem golayRpoly_eval (z : ℂ) : golayRpoly.eval z = 13 * z ^ 5 + 78 * z ^ 4 + 130 * z ^ 3 - 118 * z - 36 := by
  simp [golayRpoly]

theorem golayRpoly_natDegree : golayRpoly.natDegree = 5 := by
  unfold golayRpoly
  compute_degree!

theorem golayRpoly_ne_zero : golayRpoly ≠ 0 := by
  intro h
  have := golayRpoly_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  exact absurd this (by norm_num)

/-- `R` on the reals. -/
def golayRreal (x : ℝ) : ℝ := 13 * x ^ 5 + 78 * x ^ 4 + 130 * x ^ 3 - 118 * x - 36

theorem golayRreal_cast (x : ℝ) : golayRpoly.eval (x : ℂ) = ((golayRreal x : ℝ) : ℂ) := by
  rw [golayRpoly_eval, golayRreal]
  push_cast
  ring

/-- **The Golay code's Hecke values are real.** Every zero `T` of its zeta polynomial has `λ = 1/T + 2T` real, in
`(−14/5, 1)`: `R` has five real roots, one in each of `(−14/5, −5/2)`, `(−5/2, −2)`, `(−2, −1)`, `(−1, 0)`, `(0, 1)`, so
no other complex root. -/
theorem golay_hecke_real (T : ℂ) (hT : zetaP 12597 golayCoeffs T = 0) :
    ∃ lam : ℝ, 1 / T + 2 * T = lam ∧ -14 / 5 < lam ∧ lam < 1 := by
  have h := zetaP_eq_zero (by norm_num) hT
  simp [golayCoeffs, Finset.sum_range_succ] at h
  have hT0 : T ≠ 0 := by
    rintro rfl
    simp at h
  set μ : ℂ := 1 / T + 2 * T with hμ
  have hid : T ^ 5 * golayRpoly.eval μ = 13 + 78 * T + 260 * T ^ 2 + 624 * T ^ 3 + 1182 * T ^ 4 + 1836 * T ^ 5 +
      2364 * T ^ 6 + 2496 * T ^ 7 + 2080 * T ^ 8 + 1248 * T ^ 9 + 416 * T ^ 10 := by
    rw [golayRpoly_eval, hμ]
    field_simp
    ring
  have hR : golayRpoly.eval μ = 0 := by
    have h0 : T ^ 5 * golayRpoly.eval μ = 0 := by
      rw [hid]
      linear_combination h
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 5 hT0)
  have hc : Continuous golayRreal := by unfold golayRreal; fun_prop
  obtain ⟨r1, a1, b1, h1⟩ := root_of_sign_change hc (by norm_num : (-14 / 5 : ℝ) ≤ -5 / 2) (by norm_num [golayRreal])
  obtain ⟨r2, a2, b2, h2⟩ := root_of_sign_change hc (by norm_num : (-5 / 2 : ℝ) ≤ -2) (by norm_num [golayRreal])
  obtain ⟨r3, a3, b3, h3⟩ := root_of_sign_change hc (by norm_num : (-2 : ℝ) ≤ -1) (by norm_num [golayRreal])
  obtain ⟨r4, a4, b4, h4⟩ := root_of_sign_change hc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num [golayRreal])
  obtain ⟨r5, a5, b5, h5⟩ := root_of_sign_change hc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [golayRreal])
  have hroot : ∀ r : ℝ, golayRreal r = 0 → golayRpoly.eval (r : ℂ) = 0 := fun r hr => by
    rw [golayRreal_cast, hr, Complex.ofReal_zero]
  have hmem : μ = r1 ∨ μ = r2 ∨ μ = r3 ∨ μ = r4 ∨ μ = r5 := by
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨n1, n2, n3, n4, n5⟩ := hne
    have hne' : ∀ x y : ℝ, x < y → (x : ℂ) ≠ (y : ℂ) := fun x y hxy h => by
      rw [Complex.ofReal_inj] at h
      exact absurd h hxy.ne
    let Z : Finset ℂ := {μ, (r1 : ℂ), (r2 : ℂ), (r3 : ℂ), (r4 : ℂ), (r5 : ℂ)}
    have hZ : Z.card = 6 := by
      simp only [Z]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact hne' _ _ (by linarith)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne' _ _ (by linarith), hne' _ _ (by linarith)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne' _ _ (by linarith), hne' _ _ (by linarith), hne' _ _ (by linarith)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne' _ _ (by linarith), hne' _ _ (by linarith), hne' _ _ (by linarith), hne' _ _ (by linarith)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨n1, n2, n3, n4, n5⟩
    have hsub : Z.val ⊆ golayRpoly.roots := by
      intro z hz
      rw [Polynomial.mem_roots golayRpoly_ne_zero, Polynomial.IsRoot]
      have hz' : z ∈ Z := hz
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hR
      · exact hroot _ h1
      · exact hroot _ h2
      · exact hroot _ h3
      · exact hroot _ h4
      · exact hroot _ h5
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [hZ, golayRpoly_natDegree] at this
    exact absurd this (by norm_num)
  rcases hmem with h | h | h | h | h
  · exact ⟨r1, h, a1, by linarith⟩
  · exact ⟨r2, h, by linarith, by linarith⟩
  · exact ⟨r3, h, by linarith, by linarith⟩
  · exact ⟨r4, h, by linarith, by linarith⟩
  · exact ⟨r5, h, by linarith, b5⟩

/-- **The Golay code satisfies the code RH.** -/
theorem golay_codeRH : CodeRH (zetaP 12597 golayCoeffs) := by
  intro T hT
  obtain ⟨lam, hl, h1, h2⟩ := golay_hecke_real T hT
  have hT0 : T ≠ 0 := by
    rintro rfl
    have := zetaP_eq_zero (by norm_num) hT
    simp [golayCoeffs, Finset.sum_range_succ] at this
  refine circle_of_hecke (lam := lam) (by nlinarith) ?_
  rw [← hl]
  field_simp
  ring

/-- The real polynomial `Σ cᵢ tⁱ` of `Hamming³`'s zeta, times `3187041`. -/
def ham3Real (t : ℝ) : ℝ :=
  12597 + 25194 * t + 25194 * t ^ 2 - 60424 * t ^ 4 - 160992 * t ^ 5 - 301496 * t ^ 6 - 481728 * t ^ 7 -
    710952 * t ^ 8 - 1014288 * t ^ 9 - 1421904 * t ^ 10 - 1926912 * t ^ 11 - 2411968 * t ^ 12 - 2575872 * t ^ 13 -
    1933568 * t ^ 14 + 3224832 * t ^ 16 + 6449664 * t ^ 17 + 6449664 * t ^ 18

theorem zetaP_ham3_real (t : ℝ) : zetaP 3187041 ham3Coeffs (t : ℂ) = ((ham3Real t / 3187041 : ℝ) : ℂ) := by
  simp only [zetaP, ham3Coeffs, ham3Real]
  simp [Finset.sum_range_succ]
  ring

/-- `Hamming³`'s zeta polynomial has a real zero `t` with `0.518 < t < 0.519`. -/
theorem ham3_root : ∃ t : ℝ, 518 / 1000 < t ∧ t < 519 / 1000 ∧ ham3Real t = 0 :=
  root_of_sign_change (by unfold ham3Real; fun_prop) (by norm_num) (by norm_num [ham3Real])

/-- **`Hamming³` breaks the code RH**: a real zero with `t² < 1/2`. -/
theorem not_ham3_codeRH : ¬ CodeRH (zetaP 3187041 ham3Coeffs) := by
  intro h
  obtain ⟨t, h1, h2, ht⟩ := ham3_root
  have h0 : zetaP 3187041 ham3Coeffs (t : ℂ) = 0 := by rw [zetaP_ham3_real, ht]; simp
  have := h _ h0
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  nlinarith

/-- **A zero of `Hamming³` in the band**: some `1/2 < σ < 1` has `P(2^{−σ}) = 0`, off the line `Re s = 1/2`. -/
theorem ham3_zero_in_band : ∃ σ : ℝ, 1 / 2 < σ ∧ σ < 1 ∧ zetaP 3187041 ham3Coeffs ((2 : ℂ) ^ (-(σ : ℂ))) = 0 := by
  obtain ⟨t, h1, h2, ht⟩ := ham3_root
  have htp : 0 < t := by linarith
  refine ⟨-Real.logb 2 t, ?_, ?_, ?_⟩
  · have hu : (0 : ℝ) < (2 : ℝ) ^ (-1 / 2 : ℝ) := by positivity
    have hu2 : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have hlt : t < (2 : ℝ) ^ (-1 / 2 : ℝ) := by nlinarith
    have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) htp).2 hlt
    linarith
  · have hlt : (2 : ℝ) ^ (-1 : ℝ) < t := by rw [Real.rpow_neg_one]; linarith
    have := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) htp).2 hlt
    linarith
  · have e : (2 : ℂ) ^ (-((-Real.logb 2 t : ℝ) : ℂ)) = (t : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show -((-Real.logb 2 t : ℝ) : ℂ) = ((Real.logb 2 t : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cpow (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) htp]
    rw [e, zetaP_ham3_real, ht]
    simp

/-! ## 9. Joins: the photon at the touch, the coldest black hole, and the shtuka family -/

open RH.HorizonHecke in
/-- **The code's photon sits at the touch, the Hawking–Page point of `AdS₅`.** The pole factor `(1 − T)(1 − 2T)` of
`Z(T) = P(T)/((1 − T)(1 − 2T))` vanishes at `T = 2^{−σ}` exactly when `|(σ − 1/2) log 2|` is the rapidity `½ log 2` of
`q = 2` (`σ = 0, 1`); its Hecke value `2 + 1 = 3` is the Hawking–Page value `hecke 4 1 = q + 1 = 2√2 cosh η` of the
`AdS₅` black hole (boundary dimension 4, degree `q = 2`), and the coldest hole is at `2√2`. -/
theorem code_photon_touch :
    (∀ σ : ℝ, (1 - (2 : ℝ) ^ (-σ)) * (1 - 2 * (2 : ℝ) ^ (-σ)) = 0 ↔
      |(σ - 1 / 2) * Real.log 2| = RH.BoostRotation.rapidity 2) ∧
    hecke 4 1 = 2 + 1 ∧ hecke 4 1 = 2 * √2 * Real.cosh (RH.BoostRotation.rapidity 2) ∧
    hecke 4 (1 / √(degree 4)) = 2 * √2 := by
  have hd : (2 : ℝ) < 4 := by norm_num
  refine ⟨fun σ => ?_, ?_, ?_, ?_⟩
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e2 : 2 * (2 : ℝ) ^ (-σ) = (2 : ℝ) ^ (1 + -σ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, e2, eq_comm, two_rpow_eq_one, eq_comm (a := (1 : ℝ)),
      two_rpow_eq_one, RH.BoostRotation.rapidity, abs_mul, abs_of_pos hl]
    constructor
    · rintro (h | h)
      · have : σ = 0 := by linarith
        subst this
        norm_num
        ring
      · have : σ = 1 := by linarith
        subst this
        norm_num
        ring
    · intro h
      have h' : |σ - 1 / 2| = 1 / 2 := mul_right_cancel₀ hl.ne' (by rw [h]; ring)
      rcases (abs_eq (by norm_num)).1 h' with h'' | h''
      · right
        linarith
      · left
        linarith
  · rw [hecke_one hd, degree_four]
  · rw [hawkingPage_is_vacuum_boost hd, degree_four]
  · rw [hecke_min hd, degree_four]

open RH.HorizonHecke in
/-- **The Golay code's matter sits at or below the coldest `AdS₅` black hole**: every zero of its zeta polynomial has a
real Hecke value `λ = 1/T + 2T` with `|λ| ≤ 2√2 = hecke 4 (1/√q)`. -/
theorem golay_matter_below_coldest (T : ℂ) (hT : zetaP 12597 golayCoeffs T = 0) :
    ∃ lam : ℝ, 1 / T + 2 * T = lam ∧ |lam| ≤ hecke 4 (1 / √(degree 4)) := by
  obtain ⟨lam, hl, h1, h2⟩ := golay_hecke_real T hT
  refine ⟨lam, hl, ?_⟩
  rw [hecke_min (by norm_num), degree_four]
  have hs : (14 / 5 : ℝ) ≤ 2 * √2 := by
    have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [abs_le]
  constructor <;> linarith

open RH.HorizonHecke in
/-- **`Hamming³` has a mode in the window**: a real zero `t` of its zeta polynomial whose Hecke value `1/t + 2t` lies
strictly between the coldest `AdS₅` black hole `2√2` and the Hawking–Page point `3`, where a counterexample to RH would
sit. -/
theorem ham3_mode_in_window :
    ∃ t : ℝ, zetaP 3187041 ham3Coeffs (t : ℂ) = 0 ∧ hecke 4 (1 / √(degree 4)) < 1 / t + 2 * t ∧
      1 / t + 2 * t < hecke 4 1 := by
  obtain ⟨t, h1, h2, ht⟩ := ham3_root
  have htp : 0 < t := by linarith
  refine ⟨t, by rw [zetaP_ham3_real, ht]; simp, ?_, ?_⟩
  · rw [hecke_min (by norm_num), degree_four]
    have hs : 2 * √2 < 2962 / 1000 := by
      have h0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hinv : 1000 / 519 < 1 / t := by
      rw [div_lt_div_iff₀ (by norm_num) htp]
      linarith
    linarith
  · rw [hecke_one (by norm_num), degree_four]
    have hinv : 1 / t < 1000 / 518 := by
      rw [div_lt_div_iff₀ htp (by norm_num)]
      linarith
    linarith

/-- **The ε⁴ step, on both sides.** Adding a Hamming block multiplies the weight enumerator by `W₈` (under the theta
map: by `E₄`, weight `+4`); on the shtuka family (`RH.ShtukaFamily`) the move from rung `8k` to `8(k + 1)` multiplies
the photon by `p⁴` and adds four modes at each end (`photonCount_compress`), and the `ε⁴` boost moves a matter block up
by `4` (`matterBlock_boost`). -/
theorem eps4_step {R : Type} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (x y : R) (p : ℕ) {S : Type*} [CommSemiring S]
    (t z : S) (a : ℕ) :
    wEnum (hamPow (k + 1)) x y = W8 x y * wEnum (hamPow k) x y ∧
    RH.ShtukaFamily.photonCount (8 * (k + 1)) p =
      p ^ 4 * RH.ShtukaFamily.photonCount (8 * k) p + ∑ j ∈ range 4, p ^ j + ∑ j ∈ range 4, p ^ (8 * k + 3 + j) ∧
    z ^ 4 * RH.ShtukaFamily.matterBlock t z a = RH.ShtukaFamily.matterBlock t z (a + 4) :=
  ⟨wEnum_hamPow_succ k x y, RH.ShtukaFamily.photonCount_compress hk p, RH.ShtukaFamily.matterBlock_boost t z a⟩

/-- **A member of the genus at every rung of the family.** For every member `S` of the shtuka family at rung `k`
(a genus of rank `8k`), Construction A of `k` Hamming blocks is an even unimodular lattice of that rank, `E8^k`. -/
theorem rung_on_family (S : RH.ShtukaFamily.Shtuka k) :
    S.G.rank = k * 8 ∧
    (∃ e : (Fin (k * 8) → ℤ) ≃+ constrA (hamPow k),
      ∀ c c', (e c : Fin (k * 8) → ℤ) ⬝ᵥ (e c' : Fin (k * 8) → ℤ) = 2 * (c ⬝ᵥ (e8Pow k *ᵥ c'))) ∧
    (∀ c : Fin (k * 8) → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (e8Pow k *ᵥ c)) ∧ (e8Pow k).det = 1 :=
  ⟨by rw [S.rank_eq, mul_comm], e8Pow_lattice k⟩

end RH.CodeLadder
