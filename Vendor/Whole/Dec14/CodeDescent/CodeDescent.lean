import Mathlib
import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Vendor.Whole.Dec14.E8Anisotropy.E8Anisotropy
import Vendor.Whole.Dec12.OpenaiErh.Rung32
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# Code descent: from E8 down to the single `ℤ/2` hole, up again, and from codes to `Δ`

Tom, 2026-12-14: "build it can you go down from e8 to z2"; "this is the sthuka"; "and it should go up from there".
The single hole is the character table of `ℤ/2`, `hole (a, x) = (−1)^{ax}` (`RH.OpenAIERH.Tensor.hole`); its `m`-fold
tensor power is the code tensor (`code_eq_tpow`). Everything below is proved for general `m`, `r`, `k` unless a number
is named.

**1. The Reed–Muller codes of the cube** (§1–§3). `RM(r, m)` is spanned by the monomials `x_S`, `|S| ≤ r`, on the
`2^m` points of `F₂^m` (`monGen`, `RMc`). Over the cube `∑_x x_S χ_T(x) = [S = T]` (`sum_mono_mul_chi`) and
`∑_x x_S x_T = [S ∪ T = all]` (`sum_mono_mul_mono`), so the monomials are independent (`monGen_mul_monR`),
`RM(r, m) ⊥ RM(s, m)` for `r + s < m` (`monGen_mul_transpose`), and with the count `nMon r m + nMon (m−r−1) m = 2^m`
(`nMon_add`) Reed–Muller duality `RM(r, m)^⊥ = RM(m − r − 1, m)` (`rm_dual`). The middle code `RM(r, 2r + 1)` is
self-dual (`rm_middle_selfDual`), doubly even for `r ≥ 1` (`rm_middle_doublyEven`), and its Construction A is even and
unimodular of rank `2^{2r+1}` (`rm_middle_even_unimodular`); among all `RM(r, m)` the determinant of Construction A is
`1` exactly when `m = 2r + 1` (`rm_unimodular_iff`). Plotkin's doubling `RM(r + 1, m + 1) = {(u | u + v) : u ∈ RM(r + 1,
m), v ∈ RM(r, m)}` (`RMc_succ`, `plotkin`) gives the minimum weight `2^{m − r}` (`RMc_minWeight`, `rm_minWeight`).

**2. One hole at a time** (§4–§6). `RM(1, m)` is the affine functions (`mem_RMc_one`); its words are exactly the sign
patterns `±` of the rows of the code tensor (`code_rows`), and adding a hole multiplies the code tensor by one more
factor `hole(s, t)` (`code_succ`, `code_succ_halves`: the halves `(u | u ± …)` of Plotkin with `v = s` constant).
`Λ_m = constrA (affGen m)` with `½ x · y` (`lam`): `Λ₃` is the tree's E8 (`affGen_three`, `lam_three`). Index
`[ℤ^{2^m} : Λ_m] = 2^{2^m − m − 1}` (`lam_index`); determinant `[ℤⁿ : Λ]²/2ⁿ = 1/2, 1/4, 1/4, 1` for `m = 0..3` and `64`
at `m = 4` (`latDet_values`), `1` exactly at `m = 3` (`latDet_eq_one_iff`). `Λ_m` is integral and even for `m ≥ 3`
(`lam_even`); for `m ≤ 2`, `½ x · y` is not integral (`lam_not_integral`). Minimal norm `y · y ≥ min(2^{m−1}, 4)`
(`lam_norm_ge`); minimal vectors `2, 4, 24, 240` for `m = 0, 1, 2, 3` (`units_tower`, kernel count over the shells),
the 24 of `Λ₂` all of shape `(±1, ±1, 0, 0)` (`lam_two_shell`), and only the `2^{m+1}` vectors `±2eᵢ` for `m ≥ 4`
(`lam_roots`). Weight enumerators: `W_{m+1}(x, y) = W_m(x², y²) + 2^{m+1}(xy)^{2^m}` (`affEnum_succ`), closed form
(`affEnum_closed`), and down the tower `x + y`, `(x + y)²`, `x⁴ + 6x²y² + y⁴`, `W₈` (`wEnum_tower`). `Λ₁ = ℤ²` is the
Gaussian integers with norm `y · y`, units = minimal vectors, four of them (`gauss_norm`, `gauss_units`,
`gaussian_units_card`).

**3. Designs and harmonics** (§7–§8). General: minimum words with `d < 2t` and `A_d C(d, t) = C(n, t)` form a Steiner
system (`steiner_of_minWeight`); Hamming's 14 weight-4 words are `S(3, 4, 8)` (`ham_steiner`), Golay's 759 octads are
`S(5, 8, 24)` (`golay_steiner`). Harmonics of degree `j` (`IsHarmonic`, `tilde`); a `t`-design is a `j`-design for
`j ≤ t` (`lower_design`); a design kills every harmonic of degree `1..t` (`design_tilde_zero`,
`harm_vanish_of_steiner`): Hamming's weight-4 coefficient of `W_{C,f}` vanishes for degree `1, 2, 3`
(`ham_harm_vanish`), Golay's weight-8 coefficient for `1, …, 5` (`golay_harm_vanish`). The pair functions
`∏ᵢ (1_{aᵢ} − 1_{bᵢ})` are harmonic (`pairF_harmonic`) with `f̃ = f` (`tilde_pairF`); one of degree 4 gives Hamming
the coefficient `8` (`ham_harm_four`), one of degree 6 gives Golay `6` (`golay_harm_six`): the first nonvanishing
degrees are 4 and 6.

**4. The code's matter is `Δ`** (§9–§10). With `x = θ₃(2τ)`, `y = θ₂(2τ)` as power series in `s = q^{1/4}` (`Xs`, `Ys`),
to `q^{11}`: `W₈(x, y)` has the coefficients of Mathlib's `E₄`, `φ₂₄ = x⁴y⁴(x⁴ − y⁴)⁴` those of `16Δ`, and Golay's
`W₈³ − 42φ₂₄` those of `E₄³ − 672Δ` (cube of `E₄`'s `q`-expansion), with only powers of `q` occurring (`theta_map`);
its `q¹` coefficient `48` is the number of norm-2 vectors of Construction A of Golay, and `W₈`'s `240` the units of
`Λ₃` (`theta_roots`). Ramanujan's circle `τ(p)² ≤ 4p¹¹` at `p = 2, 3, 5, 7, 11` (every prime where `RH.LeechLock.tau`
is evaluated), and the angles `τ(p) = 2p^{11/2} cos θ_p`, `θ_p ∈ [0, π]` (`delta_angles`).

**5. Up and the capstone** (§11–§12). Five holes: `RM(2, 5)` is the code of the tree's `rmGenF`, so
`rm_middle_even_unimodular 2` and `rm_lattice` describe one lattice (`constrA_monGen_two_five`, `rung32_both`).
`shtuka_from_one_hole` puts it together: the hole tensored three times gives Hamming and E8, `k` copies give the
member of rung `k` of the shtuka family (`rung_on_family`), fewer holes give `ℤ, ℤ², D₄` (`2, 4, 24` units, not
integral, determinant `≠ 1`), and the middle codes at `3, 5, 7, …` holes give even unimodular lattices of rank
`8, 32, 128, …`.

Cited, not proved here: Bachoc's converse (a vanishing harmonic enumerator makes a design) and her invariant theory of
`W_{C,f}`; Gleason's theorem; the theta map `Θ_{constrA C} = W_C(θ₃(2τ), θ₂(2τ))` (Broué–Enguehard) as an identity of
functions, and `Θ_{E8} = E₄`, `φ₂₄ ↦ 16Δ` beyond the coefficients checked; Deligne's bound at all primes; that every
even unimodular lattice has rank divisible by 8; the Barnes–Wall tower by Construction D; the classical names of the
minimal shells (the 24-cell; the integral octonions). Readings, not theorems: the Cayley–Dickson names `ℤ, ℤ[i]`,
Hurwitz quaternions, integral octonions for `Λ₀, …, Λ₃` (only `Λ₁ ≅ ℤ[i]` is proved; Mathlib has no Hurwitz order or
octonions), "hole", "matter", "this is the shtuka".
-/

set_option autoImplicit false

namespace RH.CodeDescent

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder

/-! ## 1. The cube `F₂^m`, its points and its monomials -/

/-- The point `x : Fin (2^m)` as its `m` binary digits: a point of the cube `F₂^m`. -/
def pt (m : ℕ) (x : Fin (2 ^ m)) : Fin m → ZMod 2 := fun i => ((x.val / 2 ^ i.val % 2 : ℕ) : ZMod 2)

/-- The binary digits as an equivalence `Fin (2^m) ≃ F₂^m` (Mathlib's `finFunctionFinEquiv`). -/
def ptEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) := (@finFunctionFinEquiv 2 m).symm

theorem ptEquiv_apply (m : ℕ) (x : Fin (2 ^ m)) : ptEquiv m x = pt m x := by
  funext i
  apply Fin.ext
  show x.val / 2 ^ i.val % 2 = (((x.val / 2 ^ i.val % 2 : ℕ) : ZMod 2)).val
  rw [ZMod.val_natCast, Nat.mod_mod]

theorem sum_pt {M : Type*} [AddCommMonoid M] (m : ℕ) (f : (Fin m → ZMod 2) → M) :
    ∑ x : Fin (2 ^ m), f (pt m x) = ∑ p, f p := by
  refine Fintype.sum_equiv (ptEquiv m) _ _ fun x => ?_
  rw [ptEquiv_apply]

theorem card_pt (m : ℕ) (P : (Fin m → ZMod 2) → Prop) [DecidablePred P] :
    #{x : Fin (2 ^ m) | P (pt m x)} = #{p | P p} := by
  rw [Finset.card_filter, Finset.card_filter, sum_pt m (fun p => if P p then 1 else 0)]

/-- The monomial `x_S = ∏_{i ∈ S} x_i`, a function on the cube. -/
def mono {m : ℕ} (S : Finset (Fin m)) (p : Fin m → ZMod 2) : ZMod 2 := ∏ i ∈ S, p i

/-- The indicator of the points supported in `T`: `∏_{i ∉ T} (1 + x_i)`. -/
def chi {m : ℕ} (T : Finset (Fin m)) (p : Fin m → ZMod 2) : ZMod 2 := ∏ i ∈ Tᶜ, (1 + p i)

theorem mono_eq {m : ℕ} (S : Finset (Fin m)) (p : Fin m → ZMod 2) :
    mono S p = ∏ i, if i ∈ S then p i else 1 :=
  (Fintype.prod_ite_mem S p).symm

theorem chi_eq {m : ℕ} (T : Finset (Fin m)) (p : Fin m → ZMod 2) :
    chi T p = ∏ i, if i ∈ T then 1 else 1 + p i := by
  rw [chi, ← Fintype.prod_ite_mem]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ T <;> simp [h]

theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- A sum over the cube of a product of one-coordinate factors is the product of the one-coordinate sums. -/
theorem sum_cube_prod {m : ℕ} (g : Fin m → ZMod 2 → ZMod 2) :
    ∑ p : Fin m → ZMod 2, ∏ i, g i (p i) = ∏ i, ∑ a, g i a :=
  (Fintype.prod_sum g).symm

/-- **Monomials against the indicators**: `∑_x x_S · χ_T(x) = [S = T]` over `F₂`. -/
theorem sum_mono_mul_chi {m : ℕ} (S T : Finset (Fin m)) :
    ∑ p, mono S p * chi T p = if S = T then 1 else 0 := by
  have h : ∀ p, mono S p * chi T p = ∏ i, (if i ∈ S then p i else 1) * (if i ∈ T then 1 else 1 + p i) := by
    intro p
    rw [mono_eq, chi_eq, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [sum_cube_prod (fun i a => (if i ∈ S then a else 1) * (if i ∈ T then 1 else 1 + a))]
  have h2 : ∀ i, ∑ a : ZMod 2, (if i ∈ S then a else 1) * (if i ∈ T then 1 else 1 + a) =
      if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
    intro i
    rw [sum_zmod2]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] <;> decide
  simp_rw [h2]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => Finset.ext h, fun h i => by rw [h]⟩

/-- **Two monomials**: `∑_x x_S x_T = [S ∪ T = everything]` over `F₂`. -/
theorem sum_mono_mul_mono {m : ℕ} (S T : Finset (Fin m)) :
    ∑ p, mono S p * mono T p = if S ∪ T = univ then 1 else 0 := by
  have h : ∀ p, mono S p * mono T p = ∏ i, (if i ∈ S then p i else 1) * (if i ∈ T then p i else 1) := by
    intro p
    rw [mono_eq, mono_eq, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [sum_cube_prod (fun i a => (if i ∈ S then a else 1) * (if i ∈ T then a else 1))]
  have h2 : ∀ i, ∑ a : ZMod 2, (if i ∈ S then a else 1) * (if i ∈ T then a else 1) =
      if (i ∈ S ∨ i ∈ T) then 1 else 0 := by
    intro i
    rw [sum_zmod2]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]; all_goals decide
  simp_rw [h2]
  rw [Fintype.prod_boole]
  congr 1
  refine propext ⟨fun h => ?_, fun h i => ?_⟩
  · exact Finset.eq_univ_of_forall fun i => Finset.mem_union.2 (h i)
  · exact Finset.mem_union.1 (h ▸ Finset.mem_univ i)

/-- The weight of a function on the cube: its number of nonzero values. -/
def cwt {m : ℕ} (w : (Fin m → ZMod 2) → ZMod 2) : ℕ := #{p | w p ≠ 0}

theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

/-- **The weight of a monomial**: `x_S` is `1` on `2^{m − |S|}` points. -/
theorem cwt_mono {m : ℕ} (S : Finset (Fin m)) : cwt (mono S) = 2 ^ (m - S.card) := by
  have hset : ({p | mono S p ≠ 0} : Finset (Fin m → ZMod 2)) =
      Fintype.piFinset fun i => if i ∈ S then {1} else univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, mono,
      Finset.prod_ne_zero_iff, zmod2_ne_zero_iff]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · rw [if_pos hi, Finset.mem_singleton]
        exact h i hi
      · rw [if_neg hi]
        exact Finset.mem_univ _
    · intro h i hi
      have := h i
      rwa [if_pos hi, Finset.mem_singleton] at this
  rw [cwt, hset, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ S then ({1} : Finset (ZMod 2)) else univ).card = if i ∈ S then 1 else 2 := by
    intro i
    split_ifs <;> rfl
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
  congr 1
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    Fintype.card_fin]
  congr 2
  ext i
  simp

/-! ## 2. Reed–Muller codes `RM(r, m)`: generators, duality, the middle code -/

/-- The monomials of degree at most `r` in `m` variables. -/
abbrev Mon (r m : ℕ) := {S : Finset (Fin m) // S.card ≤ r}

/-- Their number, `∑_{i ≤ r} C(m, i)`: the dimension of `RM(r, m)`. -/
def nMon (r m : ℕ) : ℕ := Fintype.card (Mon r m)

/-- An enumeration of the monomials. -/
noncomputable def monEquiv (r m : ℕ) : Mon r m ≃ Fin (nMon r m) := Fintype.equivFin _

/-- The monomial of row `j`. -/
noncomputable def monOf (r m : ℕ) (j : Fin (nMon r m)) : Finset (Fin m) := ((monEquiv r m).symm j).1

theorem monOf_card (r m : ℕ) (j : Fin (nMon r m)) : (monOf r m j).card ≤ r := ((monEquiv r m).symm j).2

theorem monOf_inj (r m : ℕ) {j j' : Fin (nMon r m)} (h : monOf r m j = monOf r m j') : j = j' :=
  (monEquiv r m).symm.injective (Subtype.ext h)

theorem exists_monOf (r m : ℕ) (S : Finset (Fin m)) (hS : S.card ≤ r) : ∃ j, monOf r m j = S :=
  ⟨monEquiv r m ⟨S, hS⟩, by simp [monOf]⟩

/-- **The generator matrix of `RM(r, m)`**: one row per monomial `x_S`, `|S| ≤ r`, evaluated at the `2^m` points. -/
noncomputable def monGen (r m : ℕ) : Matrix (Fin (nMon r m)) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun j x => mono (monOf r m j) (pt m x)

/-- Its right inverse: the column of `x_T` is the indicator of the points supported in `T`. -/
noncomputable def monR (r m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (nMon r m)) (ZMod 2) :=
  Matrix.of fun x j => chi (monOf r m j) (pt m x)

/-- `monGen · monR = 1`: the monomials are independent, and `RM(r, m)` has dimension `nMon r m`. -/
theorem monGen_mul_monR (r m : ℕ) : monGen r m * monR r m = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, monGen, monR, Matrix.of_apply]
  rw [sum_pt m (fun p => mono (monOf r m j) p * chi (monOf r m j') p), sum_mono_mul_chi, Matrix.one_apply]
  by_cases h : j = j'
  · simp [h]
  · rw [if_neg (fun h' => h (monOf_inj r m h')), if_neg h]

/-- **Orthogonality**: `RM(r, m) ⊥ RM(s, m)` when `r + s < m`. -/
theorem monGen_mul_transpose {r s m : ℕ} (h : r + s < m) : monGen r m * (monGen s m)ᵀ = 0 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, monGen, Matrix.of_apply, Matrix.zero_apply]
  rw [sum_pt m (fun p => mono (monOf r m j) p * mono (monOf s m j') p), sum_mono_mul_mono, if_neg]
  intro hU
  have h1 := Finset.card_union_le (monOf r m j) (monOf s m j')
  rw [hU, Finset.card_univ, Fintype.card_fin] at h1
  have := monOf_card r m j
  have := monOf_card s m j'
  omega

/-- The weight of row `j`: `2^{m − |S|}`. -/
theorem wt_monGen_row (r m : ℕ) (j : Fin (nMon r m)) : wt (monGen r m j) = 2 ^ (m - (monOf r m j).card) := by
  rw [← cwt_mono, cwt, wt]
  exact card_pt m (fun p => mono (monOf r m j) p ≠ 0)

/-- The number of monomials of degree at most `r`: `∑_{i ≤ r} C(m, i)`. -/
theorem nMon_eq (r m : ℕ) : nMon r m = ∑ i ∈ range (r + 1), m.choose i := by
  rw [nMon, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (r + 1)) (fun S hS => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS
    simp only [Finset.coe_range, Set.mem_Iio]
    omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ({S ∈ ({S | S.card ≤ r} : Finset (Finset (Fin m))) | S.card = i}) = powersetCard i univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
    rw [Finset.mem_range] at hi
    omega
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Complementary dimensions**: `nMon r m + nMon (m − r − 1) m = 2^m` for `r < m` (complement `S ↦ Sᶜ`). -/
theorem nMon_add {r m : ℕ} (h : r < m) : nMon r m + nMon (m - r - 1) m = 2 ^ m := by
  rw [nMon, nMon, Fintype.card_subtype, Fintype.card_subtype]
  have hc : #({S | S.card ≤ m - r - 1} : Finset (Finset (Fin m))) = #({S | ¬ S.card ≤ r} : Finset (Finset (Fin m))) := by
    refine Finset.card_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [Finset.card_compl, Fintype.card_fin]
      have := S.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    · intro S _
      simp
    · intro S _
      simp
  rw [hc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- With a right inverse the code of `gen` has dimension `k`; this is CodeLadder's `finrank_rowCode`. -/
theorem rowCode_le_ker_of {k k' n : ℕ} (g : Matrix (Fin k) (Fin n) (ZMod 2)) (g' : Matrix (Fin k') (Fin n) (ZMod 2))
    (h : g * g'ᵀ = 0) : rowCode g' ≤ LinearMap.ker (Matrix.mulVecLin g) := by
  rintro w ⟨a, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

/-- **Reed–Muller duality**: `RM(r, m)^⊥ = RM(m − r − 1, m)` for `r < m`: a word is orthogonal to every monomial of
degree at most `r` exactly when it is in `RM(m − r − 1, m)`. By orthogonality of monomials and the dimension count. -/
theorem rm_dual {r m : ℕ} (h : r < m) :
    rowCode (monGen (m - r - 1) m) = LinearMap.ker (Matrix.mulVecLin (monGen r m)) :=
  Submodule.eq_of_le_of_finrank_eq (rowCode_le_ker_of _ _ (monGen_mul_transpose (by omega)))
    (by
      rw [finrank_rowCode _ _ (monGen_mul_monR _ _), finrank_ker _ _ (monGen_mul_monR _ _)]
      have := nMon_add h
      omega)

/-- **The middle code at every odd `m` is self-dual**: `RM(r, 2r + 1)^⊥ = RM(r, 2r + 1)`. -/
theorem rm_middle_selfDual (r : ℕ) :
    rowCode (monGen r (2 * r + 1)) = LinearMap.ker (Matrix.mulVecLin (monGen r (2 * r + 1))) := by
  have h := rm_dual (r := r) (m := 2 * r + 1) (by omega)
  rwa [show 2 * r + 1 - r - 1 = r by omega] at h

theorem nMon_middle (r : ℕ) : 2 ^ (2 * r + 1) = 2 * nMon r (2 * r + 1) := by
  have := nMon_add (r := r) (m := 2 * r + 1) (by omega)
  rw [show 2 * r + 1 - r - 1 = r by omega] at this
  omega

theorem nMon_middle_eq (r : ℕ) : nMon r (2 * r + 1) = 4 ^ r := by
  rw [nMon_eq, Nat.sum_range_choose_halfway]

/-- The rows of the middle code have weight divisible by 4 when `r ≥ 1`. -/
theorem four_dvd_wt_middle_row (r : ℕ) (hr : 1 ≤ r) (j : Fin (nMon r (2 * r + 1))) :
    4 ∣ wt (monGen r (2 * r + 1) j) := by
  rw [wt_monGen_row]
  have := monOf_card r (2 * r + 1) j
  obtain ⟨e, he⟩ : ∃ e, 2 * r + 1 - (monOf r (2 * r + 1) j).card = e + 2 :=
    ⟨_, (Nat.sub_add_cancel (show 2 ≤ 2 * r + 1 - (monOf r (2 * r + 1) j).card by omega)).symm⟩
  rw [he, pow_add]
  exact Dvd.intro_left _ rfl

/-- **The middle Reed–Muller code is doubly even** for `r ≥ 1`: every word of `RM(r, 2r + 1)` has weight divisible
by 4 (pairwise orthogonal rows of weight `2^{2r+1−|S|}`, `|S| ≤ r`). -/
theorem rm_middle_doublyEven (r : ℕ) (hr : 1 ≤ r) :
    ∀ w ∈ rowCode (monGen r (2 * r + 1)), 4 ∣ wt w :=
  fun _ hw => doublyEven_of_rows _ (monGen_mul_transpose (by omega)) (four_dvd_wt_middle_row r hr) hw

/-- **Going up by holes: an even unimodular lattice at every odd number of holes.** For every `r ≥ 1`, Construction A
of the middle Reed–Muller code `RM(r, 2r + 1)` (rank `2^{2r+1}`: 8, 32, 128, …), with the form `½ x · y`, is integral,
even, its own dual, and of index `2^{4^r}` in `ℤ^{2^{2r+1}}`. -/
theorem rm_middle_even_unimodular (r : ℕ) (hr : 1 ≤ r) :
    (∀ y ∈ constrA (monGen r (2 * r + 1)), ∀ y' ∈ constrA (monGen r (2 * r + 1)), (2 : ℤ) ∣ y ⬝ᵥ y') ∧
    (∀ y ∈ constrA (monGen r (2 * r + 1)), (4 : ℤ) ∣ y ⬝ᵥ y) ∧
    (∀ v : Fin (2 ^ (2 * r + 1)) → ℚ, (∀ y ∈ constrA (monGen r (2 * r + 1)), ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
      ∃ y ∈ constrA (monGen r (2 * r + 1)), v = fun i => (y i : ℚ)) ∧
    (constrA (monGen r (2 * r + 1))).index = 2 ^ (4 ^ r) := by
  have h := even_unimodular_of_code (monGen r (2 * r + 1)) (monR r (2 * r + 1)) (monGen_mul_transpose (by omega))
    (monGen_mul_monR _ _) (nMon_middle r) (four_dvd_wt_middle_row r hr)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by rw [nMon_middle_eq])⟩

/-- `nMon r m` grows strictly with `r` up to `m`. -/
theorem nMon_lt {a b m : ℕ} (hab : a < b) (hbm : b ≤ m) : nMon a m < nMon b m := by
  rw [nMon_eq, nMon_eq]
  exact Finset.sum_lt_sum_of_subset (Finset.range_mono (by omega : a + 1 ≤ b + 1)) (Finset.mem_range.2 (by omega))
    (by simp only [Finset.mem_range]; omega) (Nat.choose_pos hbm) (fun _ _ _ => Nat.zero_le _)

theorem nMon_of_le {r m : ℕ} (h : m ≤ r) : nMon r m = 2 ^ m := by
  rw [nMon, Fintype.card_subtype]
  rw [Finset.filter_true_of_mem fun S _ => (S.card_le_univ.trans (by rw [Fintype.card_fin])).trans h,
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- **Unimodular exactly at the middle of an odd number of holes.** Construction A of `RM(r, m)` with `½ x · y` has
determinant `[ℤⁿ : L]² / 2ⁿ` (`n = 2^m`) equal to `1` if and only if `m = 2r + 1`. So among the Reed–Muller lattices of
the hole tower the unimodular ones are the middle codes at `m = 1, 3, 5, 7, …`: every second hole. At `m = 1` (`r = 0`,
the repetition code of length 2) the lattice is `ℤ²`, odd; from `m = 3` on (`r ≥ 1`) it is also even
(`rm_middle_even_unimodular`). -/
theorem rm_unimodular_iff (r m : ℕ) :
    ((constrA (monGen r m)).index) ^ 2 = 2 ^ (2 ^ m) ↔ m = 2 * r + 1 := by
  rw [constrA_index (monGen r m) (monR r m) (monGen_mul_monR r m), ← pow_mul]
  constructor
  · intro h
    have h2 := Nat.pow_right_injective (le_refl 2) h
    rcases Nat.lt_or_ge r m with hrm | hrm
    · have hadd := nMon_add hrm
      have hle : nMon r m ≤ 2 ^ m := by omega
      have heq : nMon r m = nMon (m - r - 1) m := by omega
      by_contra hne
      rcases Nat.lt_or_ge r (m - r - 1) with hlt | hge
      · have := nMon_lt (m := m) hlt (by omega)
        omega
      · have hlt : m - r - 1 < r := by omega
        have := nMon_lt (m := m) hlt (by omega)
        omega
    · rw [nMon_of_le hrm, Nat.sub_self, zero_mul] at h2
      exact absurd h2.symm (by positivity)
  · rintro rfl
    congr 1
    have h := nMon_middle r
    generalize 2 ^ (2 * r + 1) = N at h ⊢
    omega

/-! ## 3. The doubling: Plotkin's `(u | u + v)`, and the minimum weight `2^{m−r}` -/

/-- `RM(r, m)` as functions on the cube: the span of the monomials of degree at most `r`. -/
def RMc (r m : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ S : Finset (Fin m), S.card ≤ r ∧ f = mono S}

theorem mono_mem_RMc {r m : ℕ} (S : Finset (Fin m)) (h : S.card ≤ r) : mono S ∈ RMc r m :=
  Submodule.subset_span ⟨S, h, rfl⟩

/-- A function on the cube read as a word on `Fin (2^m)`. -/
def toWord (m : ℕ) : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ m) → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (pt m)

theorem toWord_apply (m : ℕ) (g : (Fin m → ZMod 2) → ZMod 2) (x : Fin (2 ^ m)) : toWord m g x = g (pt m x) := rfl

theorem toWord_injective (m : ℕ) : Function.Injective (toWord m) := by
  intro g g' h
  funext p
  have := congrFun h ((ptEquiv m).symm p)
  rwa [toWord_apply, toWord_apply, ← ptEquiv_apply, Equiv.apply_symm_apply] at this

theorem wt_toWord (m : ℕ) (g : (Fin m → ZMod 2) → ZMod 2) : wt (toWord m g) = cwt g :=
  card_pt m (fun p => g p ≠ 0)

/-- The code of `monGen r m` is `RM(r, m)` read on `Fin (2^m)`. -/
theorem rowCode_monGen (r m : ℕ) : rowCode (monGen r m) = (RMc r m).map (toWord m) := by
  rw [rowCode, range_vecMulLinear, RMc, Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨mono (monOf r m j), ⟨_, monOf_card r m j, rfl⟩, rfl⟩
  · rintro ⟨g, ⟨S, hS, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := exists_monOf r m S hS
    exact ⟨j, by rw [← hj]; rfl⟩

theorem mem_rowCode_monGen {r m : ℕ} {w : Fin (2 ^ m) → ZMod 2} :
    w ∈ rowCode (monGen r m) ↔ ∃ g ∈ RMc r m, toWord m g = w := by
  rw [rowCode_monGen, Submodule.mem_map]

/-- The doubling of the cube along the new coordinate `0`: `(u, v) ↦ (x₀, x) ↦ u(x) + x₀ v(x)`. On the two halves
`x₀ = 0, 1` this is the word `(u | u + v)`. -/
def plot (m : ℕ) :
    (((Fin m → ZMod 2) → ZMod 2) × ((Fin m → ZMod 2) → ZMod 2)) →ₗ[ZMod 2] ((Fin (m + 1) → ZMod 2) → ZMod 2) where
  toFun uv q := uv.1 (Fin.tail q) + q 0 * uv.2 (Fin.tail q)
  map_add' a b := by
    funext q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c a := by
    funext q
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem plot_cons (m : ℕ) (u v : (Fin m → ZMod 2) → ZMod 2) (b : ZMod 2) (p : Fin m → ZMod 2) :
    plot m (u, v) (Fin.cons b p) = u p + b * v p := by
  simp [plot]

/-- The coordinates of `S ⊆ {0, …, m}` other than `0`, shifted down. -/
def tailSet {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) := univ.filter fun i => i.succ ∈ S

theorem mono_succ {m : ℕ} (S : Finset (Fin (m + 1))) (q : Fin (m + 1) → ZMod 2) :
    mono S q = (if 0 ∈ S then q 0 else 1) * mono (tailSet S) (Fin.tail q) := by
  rw [mono_eq, mono_eq, Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [tailSet, Fin.tail]

theorem card_tailSet {m : ℕ} (S : Finset (Fin (m + 1))) :
    S.card = (if 0 ∈ S then 1 else 0) + (tailSet S).card := by
  have h := Fin.card_filter_univ_succ (fun i : Fin (m + 1) => i ∈ S)
  have hS : ({x | x ∈ S} : Finset (Fin (m + 1))) = S := by
    ext
    simp
  rw [hS] at h
  rw [h, tailSet]
  split_ifs <;> omega

theorem mono_map_succ {m : ℕ} (S : Finset (Fin m)) (q : Fin (m + 1) → ZMod 2) :
    mono (S.map (Fin.succEmb m)) q = mono S (Fin.tail q) := by
  simp [mono, Finset.prod_map, Fin.tail]

theorem mono_insert_zero {m : ℕ} (S : Finset (Fin m)) (q : Fin (m + 1) → ZMod 2) :
    mono (insert 0 (S.map (Fin.succEmb m))) q = q 0 * mono S (Fin.tail q) := by
  rw [mono, Finset.prod_insert (by simp [Fin.succ_ne_zero]), ← mono, mono_map_succ]

/-- **Plotkin's doubling for every `r`**: `RM(r + 1, m + 1) = {(u | u + v) : u ∈ RM(r + 1, m), v ∈ RM(r, m)}`, the two
halves being the two values of the new coordinate. -/
theorem RMc_succ (r m : ℕ) : RMc (r + 1) (m + 1) = ((RMc (r + 1) m).prod (RMc r m)).map (plot m) := by
  apply le_antisymm
  · rw [RMc, Submodule.span_le]
    rintro f ⟨S, hS, rfl⟩
    have hc := card_tailSet S
    by_cases h0 : 0 ∈ S
    · have hc' : (tailSet S).card ≤ r := by
        simp only [h0, if_true] at hc
        omega
      refine ⟨(0, mono (tailSet S)), ⟨Submodule.zero_mem _, mono_mem_RMc _ hc'⟩, ?_⟩
      funext q
      rw [mono_succ, if_pos h0]
      simp [plot]
    · have hc' : (tailSet S).card ≤ r + 1 := by
        simp only [h0, if_false] at hc
        omega
      refine ⟨(mono (tailSet S), 0), ⟨mono_mem_RMc _ hc', Submodule.zero_mem _⟩, ?_⟩
      funext q
      rw [mono_succ, if_neg h0]
      simp [plot]
  · rw [Submodule.map_le_iff_le_comap]
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hsplit : plot m (u, v) = plot m (u, 0) + plot m (0, v) := by
      rw [← map_add]
      simp
    rw [Submodule.mem_comap, hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · have hle : RMc (r + 1) m ≤ (RMc (r + 1) (m + 1)).comap ((plot m).comp (LinearMap.inl (ZMod 2) _ _)) := by
        rw [RMc, Submodule.span_le]
        rintro f ⟨S, hS, rfl⟩
        show plot m (mono S, 0) ∈ RMc (r + 1) (m + 1)
        have : plot m (mono S, 0) = mono (S.map (Fin.succEmb m)) := by
          funext q
          rw [mono_map_succ]
          simp [plot]
        rw [this]
        exact mono_mem_RMc _ (by rw [Finset.card_map]; exact hS)
      exact hle hu
    · have hle : RMc r m ≤ (RMc (r + 1) (m + 1)).comap ((plot m).comp (LinearMap.inr (ZMod 2) _ _)) := by
        rw [RMc, Submodule.span_le]
        rintro f ⟨S, hS, rfl⟩
        show plot m (0, mono S) ∈ RMc (r + 1) (m + 1)
        have : plot m (0, mono S) = mono (insert 0 (S.map (Fin.succEmb m))) := by
          funext q
          rw [mono_insert_zero]
          simp [plot]
        rw [this]
        refine mono_mem_RMc _ ?_
        rw [Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_map]
        omega
      exact hle hv

theorem cons_cases {m : ℕ} {f g : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (h0 : ∀ p, f (Fin.cons 0 p) = g (Fin.cons 0 p)) (h1 : ∀ p, f (Fin.cons 1 p) = g (Fin.cons 1 p)) : f = g := by
  funext q
  rw [← Fin.cons_self_tail q]
  have : q 0 = 0 ∨ q 0 = 1 := by
    have := q 0
    revert this
    generalize q 0 = a
    intro _
    revert a
    decide
  rcases this with h | h <;> rw [h]
  exacts [h0 _, h1 _]

/-- **Plotkin's `(u | u + v)`**, as a statement about words: `w ∈ RM(r + 1, m + 1)` exactly when its half at `x₀ = 0`
is a word `u` of `RM(r + 1, m)` and its half at `x₀ = 1` is `u + v` with `v ∈ RM(r, m)`. -/
theorem plotkin (r m : ℕ) (w : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    w ∈ RMc (r + 1) (m + 1) ↔
      ∃ u ∈ RMc (r + 1) m, ∃ v ∈ RMc r m, ∀ p, w (Fin.cons 0 p) = u p ∧ w (Fin.cons 1 p) = u p + v p := by
  rw [RMc_succ, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨u, hu, v, hv, fun p => by simp [plot_cons]⟩
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨(u, v), ⟨hu, hv⟩, cons_cases (fun p => ?_) (fun p => ?_)⟩
    · rw [plot_cons, (h p).1]
      ring
    · rw [plot_cons, (h p).2]
      ring

/-- `RM(0, m)` is the repetition code: the constants. -/
theorem mem_RMc_zero {m : ℕ} (w : (Fin m → ZMod 2) → ZMod 2) : w ∈ RMc 0 m ↔ ∃ c : ZMod 2, w = fun _ => c := by
  have h : {f | ∃ S : Finset (Fin m), S.card ≤ 0 ∧ f = mono S} = {fun _ => (1 : ZMod 2)} := by
    ext f
    simp only [Nat.le_zero, Finset.card_eq_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, rfl, rfl⟩
      funext p
      simp [mono]
    · rintro rfl
      exact ⟨∅, rfl, by funext p; simp [mono]⟩
  rw [RMc, h, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by funext p; simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by funext p; simp⟩

/-- The weight splits over the two halves. -/
theorem cwt_cons {m : ℕ} (w : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    cwt w = cwt (fun p => w (Fin.cons 0 p)) + cwt (fun p => w (Fin.cons 1 p)) := by
  rw [cwt, cwt, cwt, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 2) (fun bp => if w (Fin.cons bp.1 bp.2) ≠ 0 then 1 else 0)
    _ (fun bp => rfl), Fintype.sum_prod_type, sum_zmod2]

theorem cwt_le_add {m : ℕ} (u v : (Fin m → ZMod 2) → ZMod 2) : cwt v ≤ cwt u + cwt (u + v) := by
  rw [cwt, cwt, cwt]
  refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hp ⊢
  by_cases hu : u p = 0
  · right
    rwa [hu, zero_add]
  · left
    exact hu

theorem one_le_cwt {m : ℕ} {w : (Fin m → ZMod 2) → ZMod 2} (h : w ≠ 0) : 1 ≤ cwt w := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  exact Finset.card_pos.2 ⟨p, by simpa using hp⟩

/-- **The minimum weight of `RM(r, m)` is at least `2^{m − r}`**, for every `r` and `m`, by Plotkin's doubling:
`wt (u | u + v) = wt u + wt (u + v)`, which is `2 wt u` if `v = 0` and at least `wt v` otherwise. -/
theorem RMc_minWeight : ∀ (m r : ℕ) (w : (Fin m → ZMod 2) → ZMod 2), w ∈ RMc r m → w ≠ 0 → 2 ^ (m - r) ≤ cwt w
  | 0, r, w, _, hw => by
    rw [Nat.zero_sub, pow_zero]
    exact one_le_cwt hw
  | m + 1, 0, w, h, hw => by
    obtain ⟨c, rfl⟩ := (mem_RMc_zero w).1 h
    have hc : c ≠ 0 := fun hc => hw (by funext p; simp [hc])
    rw [Nat.sub_zero, cwt]
    simp [hc]
  | m + 1, r + 1, w, h, hw => by
    obtain ⟨u, hu, v, hv, huv⟩ := (plotkin r m w).1 h
    have hsplit : cwt w = cwt u + cwt (u + v) := by
      rw [cwt_cons]
      congr 2 <;> funext p
      · exact (huv p).1
      · exact (huv p).2
    by_cases hv0 : v = 0
    · subst hv0
      have hu0 : u ≠ 0 := by
        rintro rfl
        exact hw (cons_cases (fun p => by simp [(huv p).1]) (fun p => by simp [(huv p).2]))
      have := RMc_minWeight m (r + 1) u hu hu0
      have hp : 0 < 2 ^ (m - (r + 1)) := by positivity
      simp only [add_zero] at hsplit
      rw [hsplit]
      rcases Nat.lt_or_ge m (r + 1) with hlt | hge
      · rw [show m + 1 - (r + 1) = 0 by omega, pow_zero]
        omega
      · rw [show m + 1 - (r + 1) = (m - (r + 1)) + 1 by omega, pow_succ]
        omega
    · have := RMc_minWeight m r v hv hv0
      have := cwt_le_add u v
      rw [hsplit, show m + 1 - (r + 1) = m - r by omega]
      omega

/-- The minimum weight on `Fin (2^m)`: every nonzero word of `RM(r, m)` has weight at least `2^{m − r}`. -/
theorem rm_minWeight (r m : ℕ) : ∀ w ∈ rowCode (monGen r m), w ≠ 0 → 2 ^ (m - r) ≤ wt w := by
  intro w hw hne
  obtain ⟨g, hg, rfl⟩ := mem_rowCode_monGen.1 hw
  rw [wt_toWord]
  exact RMc_minWeight m r g hg (fun h => hne (by rw [h, map_zero]))

/-! ## 4. One hole at a time: `RM(1, m)`, the code tensor, and the lattices `Λ_m` -/

/-- The affine function `x ↦ s + a · x` on the cube. -/
def aff {m : ℕ} (a : Fin m → ZMod 2) (s : ZMod 2) (p : Fin m → ZMod 2) : ZMod 2 := s + ∑ i, a i * p i

/-- `RM(1, m)` is the affine functions. -/
theorem mem_RMc_one {m : ℕ} (w : (Fin m → ZMod 2) → ZMod 2) : w ∈ RMc 1 m ↔ ∃ a s, w = aff a s := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h0 | h1
      · rw [Finset.card_eq_zero] at h0
        subst h0
        exact ⟨0, 1, by funext p; simp [mono, aff]⟩
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
        exact ⟨Pi.single i 1, 0, by funext p; simp [mono, aff, Pi.single_apply]⟩
    | zero => exact ⟨0, 0, by funext p; simp [aff]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, s, rfl⟩ := hx
      obtain ⟨b, t, rfl⟩ := hy
      refine ⟨a + b, s + t, ?_⟩
      funext p
      simp only [aff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    | smul c x _ hx =>
      obtain ⟨a, s, rfl⟩ := hx
      refine ⟨c • a, c * s, ?_⟩
      funext p
      simp only [aff, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
  · rintro ⟨a, s, rfl⟩
    have : aff a s = s • mono ∅ + ∑ i, a i • mono {i} := by
      funext p
      simp [aff, mono]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mono_mem_RMc _ (by simp)))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mono_mem_RMc _ (by simp)))

/-- The sign `(−1)^u` of a bit. -/
def sgn (K : Type) [Field K] (u : ZMod 2) : K := (-1) ^ u.val

theorem sgn_add (K : Type) [Field K] (u v : ZMod 2) : sgn K (u + v) = sgn K u * sgn K v := by
  simp only [sgn]
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem sgn_natCast (K : Type) [Field K] (n : ℕ) : sgn K (n : ZMod 2) = (-1) ^ n := by
  rw [sgn, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u
  decide

theorem sgn_zero (K : Type) [Field K] : sgn K 0 = 1 := by simp [sgn]

theorem sgn_one (K : Type) [Field K] : sgn K 1 = -1 := by
  show (-1 : K) ^ (1 : ZMod 2).val = -1
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

theorem sgn_injective (K : Type) [Field K] [CharZero K] {u v : ZMod 2} (h : sgn K u = sgn K v) : u = v := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · rfl
  · rw [sgn_zero, sgn_one] at h
    norm_num at h
  · rw [sgn_zero, sgn_one] at h
    norm_num at h
  · rfl

/-- A point of the code tensor's cube `Fin m → Fin 2`, read in `F₂^m`. -/
def toZ {m : ℕ} (x : Cube m) : Fin m → ZMod 2 := fun i => ((x i).val : ZMod 2)

/-- A point of `F₂^m` as a point of the code tensor's cube. -/
def ofZ {m : ℕ} (p : Fin m → ZMod 2) : Cube m := fun i => ⟨(p i).val, ZMod.val_lt (p i)⟩

theorem toZ_ofZ {m : ℕ} (p : Fin m → ZMod 2) : toZ (ofZ p) = p := by
  funext i
  simp [toZ, ofZ]

/-- The exponent of the code tensor, read mod 2, is the dot product over `F₂`. -/
theorem code_eq_sgn (K : Type) [Field K] (m : ℕ) (a x : Cube m) :
    code K m (a, x) = sgn K (∑ i, toZ a i * toZ x i) := by
  have h : ((∑ i, (a i).val * (x i).val : ℕ) : ZMod 2) = ∑ i, toZ a i * toZ x i := by
    push_cast [toZ]
    rfl
  rw [← h, sgn_natCast]
  rfl

/-- **The rows of the code tensor, with their negatives, are `RM(1, m)`**, for every `m`: a function `w` on the cube is
a word of `RM(1, m)` exactly when its sign pattern `(−1)^{w(x)}` is `±` a row `x ↦ (−1)^{a · x}` of the code tensor
(`RH.OpenAIERH.Tensor.code`, the `m`-fold tensor power of the hole, `code_eq_tpow`). -/
theorem code_rows (K : Type) [Field K] [CharZero K] (m : ℕ) (w : (Fin m → ZMod 2) → ZMod 2) :
    w ∈ RMc 1 m ↔ ∃ (a : Cube m) (s : ZMod 2), ∀ x : Cube m, sgn K (w (toZ x)) = sgn K s * code K m (a, x) := by
  rw [mem_RMc_one]
  constructor
  · rintro ⟨a, s, rfl⟩
    refine ⟨ofZ a, s, fun x => ?_⟩
    rw [code_eq_sgn, toZ_ofZ, aff, sgn_add]
  · rintro ⟨a, s, h⟩
    refine ⟨toZ a, s, funext fun p => sgn_injective K ?_⟩
    have := h (ofZ p)
    rwa [toZ_ofZ, code_eq_sgn, toZ_ofZ, ← sgn_add] at this

/-- **Adding a hole doubles the code tensor**: `code_{m+1}((s, a), (t, x)) = hole(s, t) · code_m(a, x)`, the
`(m + 1)`-th tensor factor of `code_eq_tpow`. On words: row `(s, a)` is row `a` on the half `t = 0` and `(−1)^s` row `a`
on the half `t = 1`, Plotkin's `(u | u + v)` with `v = s` constant (`v ∈ RM(0, m)`). -/
theorem code_succ (K : Type) [Field K] (m : ℕ) (s t : Fin 2) (a x : Cube m) :
    code K (m + 1) (Fin.cons s a, Fin.cons t x) = hole K (s, t) * code K m (a, x) := by
  rw [code_eq_tpow, code_eq_tpow, OAI.NumberTheory.Transcendence.Tensor.tpow_apply,
    OAI.NumberTheory.Transcendence.Tensor.tpow_apply, Fin.prod_univ_succ]
  simp

theorem code_succ_halves (K : Type) [Field K] (m : ℕ) (s : Fin 2) (a x : Cube m) :
    code K (m + 1) (Fin.cons s a, Fin.cons 0 x) = code K m (a, x) ∧
      code K (m + 1) (Fin.cons s a, Fin.cons 1 x) = (-1) ^ s.val * code K m (a, x) := by
  rw [code_succ, code_succ]
  simp [hole]

/-- **The generator matrix of `RM(1, m)`**: row `0` the all-ones word, row `i + 1` the `i`-th coordinate. At `m = 3`
it is the Hamming generator matrix of CodeLadder (`affGen_three`). -/
def affGen (m : ℕ) : Matrix (Fin (m + 1)) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun j x => Fin.cases 1 (fun i => pt m x i) j

theorem vecMul_affGen (m : ℕ) (v : Fin (m + 1) → ZMod 2) (x : Fin (2 ^ m)) :
    (v ᵥ* affGen m) x = aff (Fin.tail v) (v 0) (pt m x) := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, affGen, aff, Fin.tail]

theorem mem_rowCode_affGen {m : ℕ} {w : Fin (2 ^ m) → ZMod 2} :
    w ∈ rowCode (affGen m) ↔ ∃ g ∈ RMc 1 m, toWord m g = w := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨aff (Fin.tail v) (v 0), (mem_RMc_one _).2 ⟨_, _, rfl⟩, ?_⟩
    funext x
    rw [toWord_apply, Matrix.vecMulLinear_apply, vecMul_affGen]
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, s, rfl⟩ := (mem_RMc_one g).1 hg
    refine ⟨Fin.cons s a, ?_⟩
    funext x
    rw [Matrix.vecMulLinear_apply, vecMul_affGen, toWord_apply]
    simp

/-- The code of `affGen m` is `RM(1, m)`, the code of `monGen 1 m`. -/
theorem rowCode_affGen (m : ℕ) : rowCode (affGen m) = rowCode (monGen 1 m) := by
  ext w
  rw [mem_rowCode_affGen, mem_rowCode_monGen]

/-- **The lattice of `m` holes**: `Λ_m`, Construction A of `RM(1, m)`, the code of the `m`-fold tensor power of the hole,
with the form `½ x · y`. -/
def lam (m : ℕ) : AddSubgroup (Fin (2 ^ m) → ℤ) := constrA (affGen m)

theorem lam_eq (m : ℕ) : lam m = constrA (monGen 1 m) := by
  rw [lam, constrA, constrA, rowCode_affGen]

/-- The Hamming generator matrix is `affGen 3`. -/
theorem affGen_three : affGen 3 = hamGen := by decide +kernel

/-- **Three holes give E8**: `Λ₃` is the tree's E8 (`RH.OpenAIERH.Tensor.cA`, `constructionA_e8`). -/
theorem lam_three : lam 3 = cA := by
  rw [lam, affGen_three, constrA_hamGen]

theorem nMon_one (m : ℕ) : nMon 1 m = m + 1 := by
  rw [nMon_eq]
  simp [Finset.sum_range_succ]
  ring

/-- **The index of `Λ_m`**: `[ℤ^{2^m} : Λ_m] = 2^{2^m − m − 1}`, for every `m`. -/
theorem lam_index (m : ℕ) : (lam m).index = 2 ^ (2 ^ m - (m + 1)) := by
  rw [lam_eq, constrA_index (monGen 1 m) (monR 1 m) (monGen_mul_monR 1 m), nMon_one]

/-- The determinant of `Λ_m` with the form `½ x · y`: `[ℤⁿ : Λ_m]² · det(½ I_n) = [ℤⁿ : Λ_m]² / 2ⁿ`, `n = 2^m`. -/
noncomputable def latDet (m : ℕ) : ℚ := ((lam m).index : ℚ) ^ 2 / 2 ^ (2 ^ m)

/-- `latDet m = 2^{2(2^m − m − 1)} / 2^{2^m}`. -/
theorem latDet_eq (m : ℕ) : latDet m = (2 : ℚ) ^ (2 * (2 ^ m - (m + 1))) / 2 ^ (2 ^ m) := by
  rw [latDet, lam_index]
  push_cast
  rw [← pow_mul, mul_comm]

/-- **Determinants down the tower**: `1/2, 1/4, 1/4, 1` for `m = 0, 1, 2, 3`, and `64` at `m = 4`. -/
theorem latDet_values : latDet 0 = 1 / 2 ∧ latDet 1 = 1 / 4 ∧ latDet 2 = 1 / 4 ∧ latDet 3 = 1 ∧ latDet 4 = 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [latDet_eq] <;> norm_num

theorem two_pow_gt (m : ℕ) (hm : 4 ≤ m) : 2 * m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-- **Unimodular exactly at three holes**: `latDet m = 1` if and only if `m = 3`. -/
theorem latDet_eq_one_iff (m : ℕ) : latDet m = 1 ↔ m = 3 := by
  rw [latDet, div_eq_one_iff_eq (by positivity), lam_index]
  have hle : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  constructor
  · intro h
    have h' : (2 ^ (2 ^ m - (m + 1))) ^ 2 = 2 ^ (2 ^ m) := by exact_mod_cast h
    rw [← pow_mul] at h'
    have := Nat.pow_right_injective (le_refl 2) h'
    by_contra hm
    rcases Nat.lt_or_ge m 4 with h4 | h4
    · interval_cases m <;> simp_all
    · have := two_pow_gt m h4
      omega
  · rintro rfl
    norm_num

/-- **Even from three holes on**: for `m ≥ 3` the code `RM(1, m)` is doubly even and self-orthogonal, so `Λ_m` is integral
(`½ x · y ∈ ℤ`) and even (`½ x · x ∈ 2ℤ`). -/
theorem lam_even (m : ℕ) (hm : 3 ≤ m) :
    (∀ y ∈ lam m, ∀ y' ∈ lam m, (2 : ℤ) ∣ y ⬝ᵥ y') ∧ ∀ y ∈ lam m, (4 : ℤ) ∣ y ⬝ᵥ y := by
  rw [lam_eq]
  have horth := monGen_mul_transpose (r := 1) (s := 1) (m := m) (by omega)
  refine ⟨fun y hy y' hy' => constrA_even_dot _ horth hy hy', fun y hy =>
    constrA_even_of_doublyEven _ (fun w hw => doublyEven_of_rows _ horth (fun j => ?_) hw) hy⟩
  rw [wt_monGen_row]
  have := monOf_card 1 m j
  obtain ⟨e, he⟩ : ∃ e, m - (monOf 1 m j).card = e + 2 := ⟨_, (Nat.sub_add_cancel (show 2 ≤ m - (monOf 1 m j).card by omega)).symm⟩
  rw [he, pow_add]
  exact Dvd.intro_left _ rfl

theorem mem_lam_iff {m : ℕ} (y : Fin (2 ^ m) → ℤ) : y ∈ lam m ↔ ∃ v, v ᵥ* affGen m = redN (2 ^ m) y := by
  show redN (2 ^ m) y ∈ rowCode (affGen m) ↔ _
  rfl

/-- **Below three holes nothing is integral**: for `m ≤ 2` two vectors of `Λ_m` have an odd dot product, so `½ x · y` is
not integral on `Λ_m` (in particular `Λ_m` is not even, and not unimodular as an integral lattice). -/
theorem lam_not_integral (m : ℕ) (hm : m ≤ 2) : ∃ y ∈ lam m, ∃ y' ∈ lam m, ¬ (2 : ℤ) ∣ y ⬝ᵥ y' := by
  interval_cases m
  · exact ⟨![1], (mem_lam_iff _).2 ⟨![1], by decide⟩, ![1], (mem_lam_iff _).2 ⟨![1], by decide⟩, by decide⟩
  · exact ⟨![1, 0], (mem_lam_iff _).2 ⟨![1, 1], by decide⟩, ![1, 0], (mem_lam_iff _).2 ⟨![1, 1], by decide⟩,
      by decide⟩
  · exact ⟨![1, 1, 0, 0], (mem_lam_iff _).2 ⟨![1, 0, 1], by decide⟩, ![1, 0, 1, 0],
      (mem_lam_iff _).2 ⟨![1, 1, 0], by decide⟩, by decide⟩

/-! ## 5. Weight enumerators down the tower: `W_{m+1}(x, y) = W_m(x², y²) + 2^{m+1}(xy)^{2^m}` -/

/-- `x` on a zero bit, `y` on a one bit. -/
def fxy {R : Type} [CommRing R] (x y : R) (a : ZMod 2) : R := if a = 0 then x else y

/-- The weight enumerator of `RM(1, m)` over its affine parametrisation `(a, s) ↦ s + a · x`. -/
def affEnum {R : Type} [CommRing R] (m : ℕ) (x y : R) : R :=
  ∑ a : Fin m → ZMod 2, ∑ s : ZMod 2, ∏ p : Fin m → ZMod 2, fxy x y (aff a s p)

theorem sum_cube_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (G : (Fin (m + 1) → ZMod 2) → M) :
    ∑ q, G q = ∑ p, G (Fin.cons 0 p) + ∑ p, G (Fin.cons 1 p) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 2) (fun bp => G (Fin.cons bp.1 bp.2)) G (fun _ => rfl),
    Fintype.sum_prod_type, sum_zmod2]

theorem prod_zmod2 {M : Type*} [CommMonoid M] (f : ZMod 2 → M) : ∏ a, f a = f 0 * f 1 :=
  Fin.prod_univ_two f

theorem prod_cube_succ {M : Type*} [CommMonoid M] {m : ℕ} (G : (Fin (m + 1) → ZMod 2) → M) :
    ∏ q, G q = (∏ p, G (Fin.cons 0 p)) * ∏ p, G (Fin.cons 1 p) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => ZMod 2) (fun bp => G (Fin.cons bp.1 bp.2)) G (fun _ => rfl),
    Fintype.prod_prod_type, prod_zmod2]

theorem aff_cons {m : ℕ} (a0 : ZMod 2) (a : Fin m → ZMod 2) (s b : ZMod 2) (p : Fin m → ZMod 2) :
    aff (Fin.cons a0 a) s (Fin.cons b p) = a0 * b + aff a s p := by
  simp only [aff, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem fxy_sq {R : Type} [CommRing R] (x y : R) (a : ZMod 2) : fxy x y a * fxy x y a = fxy (x ^ 2) (y ^ 2) a := by
  unfold fxy
  split_ifs <;> ring

theorem fxy_flip {R : Type} [CommRing R] (x y : R) (a : ZMod 2) : fxy x y a * fxy x y (1 + a) = x * y := by
  rcases zmod2_cases a with rfl | rfl
  · simp [fxy]
  · simp [fxy, show (1 + 1 : ZMod 2) = 0 from rfl, mul_comm]

/-- The enumerator of `affGen m` (CodeLadder's `wEnum`) is `affEnum m`. -/
theorem wEnum_affGen_eq {R : Type} [CommRing R] (m : ℕ) (x y : R) : wEnum (affGen m) x y = affEnum m x y := by
  rw [wEnum, affEnum, ← Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 2)
    (fun sa => ∏ i, if (Fin.cons sa.1 sa.2 ᵥ* affGen m) i = 0 then x else y) _ (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← Fintype.prod_equiv (ptEquiv m) (fun i => fxy x y (aff a s (pt m i))) _ (fun i => by rw [ptEquiv_apply])]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [vecMul_affGen, Fin.tail_cons, Fin.cons_zero]
  rfl

theorem affEnum_zero {R : Type} [CommRing R] (x y : R) : affEnum 0 x y = x + y := by
  rw [affEnum, Fintype.sum_unique, sum_zmod2]
  simp [fxy, aff, show (1 : ZMod 2) ≠ 0 from by decide]

/-- **The doubling on enumerators**: `W_{m+1}(x, y) = W_m(x², y²) + 2^{m+1} (xy)^{2^m}`. The words `(u | u)` square the
enumerator, the words `(u | u + 1)` all have weight `2^m`. -/
theorem affEnum_succ {R : Type} [CommRing R] (m : ℕ) (x y : R) :
    affEnum (m + 1) x y = affEnum m (x ^ 2) (y ^ 2) + 2 ^ (m + 1) * (x * y) ^ (2 ^ m) := by
  rw [affEnum, sum_cube_succ]
  simp only [prod_cube_succ, aff_cons, mul_zero, mul_one, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => fxy_sq x y _
  · have h : ∀ (a : Fin m → ZMod 2) (s : ZMod 2),
        (∏ p, fxy x y (aff a s p)) * ∏ p, fxy x y (1 + aff a s p) = (x * y) ^ (2 ^ m) := by
      intro a s
      rw [← Finset.prod_mul_distrib]
      simp only [fxy_flip, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The enumerator of `RM(1, k + 1)` in closed form**: `x^{2^{k+1}} + (2^{k+2} − 2)(xy)^{2^k} + y^{2^{k+1}}`: the zero
word, the all-ones word, and `2^{k+2} − 2` words of weight `2^k`. -/
theorem affEnum_closed {R : Type} [CommRing R] (k : ℕ) (x y : R) :
    affEnum (k + 1) x y = x ^ (2 ^ (k + 1)) + ((2 ^ (k + 2) - 2 : ℕ) : R) * (x * y) ^ (2 ^ k) + y ^ (2 ^ (k + 1)) := by
  induction k generalizing x y with
  | zero =>
    rw [affEnum_succ, affEnum_zero]
    norm_num
    ring
  | succ k ih =>
    rw [affEnum_succ, ih]
    have hc : ((2 ^ (k + 2) - 2 : ℕ) : R) + 2 ^ (k + 2) = ((2 ^ (k + 1 + 2) - 2 : ℕ) : R) := by
      have h4 : 2 ≤ 2 ^ (k + 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.cast_sub h4, Nat.cast_sub (h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      push_cast
      ring
    rw [← hc]
    simp only [← pow_mul, mul_pow]
    ring_nf

/-- **The weight enumerators down the tower**: `x + y` (one point), `(x + y)²` (`RM(1, 1) = F₂²`), `x⁴ + 6x²y² + y⁴`
(`RM(1, 2)`, the even-weight code), `x⁸ + 14x⁴y⁴ + y⁸ = W₈` (`RM(1, 3)`, Hamming). -/
theorem wEnum_tower {R : Type} [CommRing R] (x y : R) :
    wEnum (affGen 0) x y = x + y ∧ wEnum (affGen 1) x y = (x + y) ^ 2 ∧
      wEnum (affGen 2) x y = x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4 ∧ wEnum (affGen 3) x y = W8 x y := by
  simp only [wEnum_affGen_eq]
  refine ⟨affEnum_zero x y, ?_, ?_, ?_⟩
  · rw [affEnum_closed 0]
    norm_num
    ring
  · rw [affEnum_closed 1]
    norm_num
    ring
  · rw [affEnum_closed 2, W8]
    norm_num
    ring

/-! ## 6. The units: `2, 4, 24, 240`, then only the `±2eᵢ` -/

/-- Candidates for one coordinate of a vector of norm `N`: `|a| ≤ N`, `a² ≤ N`. -/
def candN (N : ℤ) : Finset ℤ := (RH.E8Anisotropy.coordRange N.toNat).filter fun a => a ^ 2 ≤ N

/-- All `x : Fin k → ℤ` with `∑ xᵢ² = N`, built coordinate by coordinate. -/
def ball : (k : ℕ) → ℤ → Finset (Fin k → ℤ)
  | 0, N => if N = 0 then {0} else ∅
  | k + 1, N => (candN N).disjiUnion (fun a => (ball k (N - a ^ 2)).map (RH.E8Anisotropy.consEmb a))
      (RH.E8Anisotropy.consEmb_pairwiseDisjoint _ fun a => ball k (N - a ^ 2))

theorem mem_ball : ∀ (k : ℕ) (N : ℤ) (x : Fin k → ℤ), x ∈ ball k N ↔ ∑ i, x i ^ 2 = N
  | 0, N, x => by
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    by_cases h : N = 0
    · subst h
      simp [ball]
    · rw [ball, if_neg h]
      simp only [Finset.notMem_empty, false_iff, Finset.univ_eq_empty, Finset.sum_empty]
      exact fun h' => h h'.symm
  | k + 1, N, x => by
    rw [ball, Finset.mem_disjiUnion]
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hx
      rw [mem_ball k] at ht
      simp only [RH.E8Anisotropy.consEmb, Function.Embedding.coeFn_mk, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      linarith
    · intro hs
      rw [Fin.sum_univ_succ] at hs
      have h0 : 0 ≤ ∑ i : Fin k, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hN : x 0 ^ 2 ≤ N := by linarith
      refine ⟨x 0, ?_, Finset.mem_map.2 ⟨Fin.tail x, (mem_ball k _ _).2 ?_, ?_⟩⟩
      · rw [candN, Finset.mem_filter, RH.E8Anisotropy.mem_coordRange]
        have hN0 : 0 ≤ N := le_trans (sq_nonneg _) hN
        have hab : |x 0| ≤ x 0 ^ 2 := by
          rcases eq_or_ne (x 0) 0 with h | h
          · rw [h]; simp
          · have : 1 ≤ |x 0| := Int.one_le_abs h
            rw [← sq_abs]
            nlinarith
        rw [Int.toNat_of_nonneg hN0]
        refine ⟨⟨?_, ?_⟩, hN⟩ <;> [linarith [neg_abs_le (x 0)]; linarith [le_abs_self (x 0)]]
      · simp only [Fin.tail]
        linarith
      · simp [RH.E8Anisotropy.consEmb, Fin.cons_self_tail]

theorem dot_self_eq (n : ℕ) (y : Fin n → ℤ) : y ⬝ᵥ y = ∑ i, y i ^ 2 := by
  simp [dotProduct, sq]

/-- **Minimal norm of Construction A**: if every nonzero word has weight at least `d`, every nonzero vector `y` has
`y · y ≥ min(d, 4)`. -/
theorem constrA_norm_ge {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ)
    (hmin : ∀ w ∈ rowCode gen, w ≠ 0 → d ≤ wt w) {y : Fin n → ℤ} (hy : y ∈ constrA gen) (hy0 : y ≠ 0) :
    ((min d 4 : ℕ) : ℤ) ≤ y ⬝ᵥ y := by
  by_cases h : redN n y = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    have hev : Even (y i) := ZMod.intCast_eq_zero_iff_even.1 (by rw [← redN_apply, h]; rfl)
    obtain ⟨z, hz⟩ := hev
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hi (by simpa using hz)
    have h4 : 4 ≤ y i ^ 2 := by
      rw [hz]
      have : 1 ≤ z ^ 2 := by
        have := Int.one_le_abs hz0
        nlinarith [sq_abs z]
      nlinarith
    have hle : y i ^ 2 ≤ ∑ j, y j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    rw [dot_self_eq]
    have : ((min d 4 : ℕ) : ℤ) ≤ 4 := by exact_mod_cast min_le_right d 4
    linarith
  · have h1 := hmin _ hy h
    have h2 := wt_le_dot_self y
    have : ((min d 4 : ℕ) : ℤ) ≤ wt (redN n y) := by exact_mod_cast (min_le_left d 4).trans h1
    linarith

/-- **The minimal norm down and up the tower**: every nonzero `y ∈ Λ_m` has `y · y ≥ min(2^{m−1}, 4)`: `1, 1, 2, 4` for
`m = 0, 1, 2, 3`, and `4` from then on. -/
theorem lam_norm_ge (m : ℕ) {y : Fin (2 ^ m) → ℤ} (hy : y ∈ lam m) (hy0 : y ≠ 0) :
    ((min (2 ^ (m - 1)) 4 : ℕ) : ℤ) ≤ y ⬝ᵥ y := by
  rw [lam_eq] at hy
  exact constrA_norm_ge _ _ (rm_minWeight 1 m) hy hy0

theorem lam_zero_top (y : Fin (2 ^ 0) → ℤ) : y ∈ lam 0 := by
  rw [mem_lam_iff]
  revert y
  intro y
  generalize redN (2 ^ 0) y = w
  revert w
  decide

theorem lam_one_top (y : Fin (2 ^ 1) → ℤ) : y ∈ lam 1 := by
  rw [mem_lam_iff]
  generalize redN (2 ^ 1) y = w
  revert w
  decide

theorem mem_lam_two (y : Fin (2 ^ 2) → ℤ) : y ∈ lam 2 ↔ ∑ i, redN (2 ^ 2) y i = 0 := by
  rw [mem_lam_iff]
  generalize redN (2 ^ 2) y = w
  revert w
  decide

theorem mem_lam_three (y : Fin (2 ^ 3) → ℤ) : y ∈ lam 3 ↔ hamGen *ᵥ redN (2 ^ 3) y = 0 := by
  rw [lam_three, ← constrA_hamGen]
  show redN (2 ^ 3) y ∈ rowCode hamGen ↔ _
  rw [rowCode_eq_ker hamGen hamR ham_orth ham_R (by norm_num), LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem shell_eq {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (P : (Fin n → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ y, y ∈ L ↔ P y) (N : ℤ) :
    {y : Fin n → ℤ | y ∈ L ∧ y ⬝ᵥ y = N} = ↑((ball n N).filter P) := by
  ext y
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_ball, hP, dot_self_eq]
  tauto

/-- **The units of the four rungs: `2, 4, 24, 240`.** The minimal vectors of `Λ₀ = ℤ` (`y · y = 1`), `Λ₁ = ℤ²`
(`y · y = 1`), `Λ₂ = D₄` (`y · y = 2`: the 24 vectors `(±1, ±1, 0, 0)`, the 24-cell) and `Λ₃ = E8` (`y · y = 4`: the 240
roots). Counted by the kernel over the shells. -/
theorem units_tower :
    {y | y ∈ lam 0 ∧ y ⬝ᵥ y = 1}.ncard = 2 ∧ {y | y ∈ lam 1 ∧ y ⬝ᵥ y = 1}.ncard = 4 ∧
    {y | y ∈ lam 2 ∧ y ⬝ᵥ y = 2}.ncard = 24 ∧ {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard = 240 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shell_eq _ (fun _ => True) (fun y => iff_true_intro (lam_zero_top y)), Set.ncard_coe_finset]
    decide +kernel
  · rw [shell_eq _ (fun _ => True) (fun y => iff_true_intro (lam_one_top y)), Set.ncard_coe_finset]
    decide +kernel
  · rw [shell_eq _ _ mem_lam_two, Set.ncard_coe_finset]
    decide +kernel
  · rw [shell_eq _ _ mem_lam_three, Set.ncard_coe_finset]
    decide +kernel

/-- **Beyond three holes the minimal vectors are only the `±2eᵢ`**: for `m ≥ 4`, `RM(1, m)` has minimum weight
`2^{m−1} ≥ 8`, so the vectors of `Λ_m` with `y · y = 4` are the `2^{m+1}` vectors `±2eᵢ`. -/
theorem roots_count {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hmin : ∀ w ∈ rowCode gen, w ≠ 0 → 5 ≤ wt w) :
    {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4}.ncard = 2 * n := by
  let f : Fin n × Bool → (Fin n → ℤ) := fun p => Pi.single p.1 (if p.2 then 2 else -2)
  have hset : {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4} = Set.range f := by
    ext y
    rw [Set.mem_ofPred_eq, norm4_iff gen hmin]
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
  simp [mul_comm]

theorem lam_roots (m : ℕ) (hm : 4 ≤ m) : {y | y ∈ lam m ∧ y ⬝ᵥ y = 4}.ncard = 2 ^ (m + 1) := by
  rw [lam_eq, roots_count, pow_succ, mul_comm]
  intro w hw hne
  have h := rm_minWeight 1 m w hw hne
  have : 2 ^ 3 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **`Λ₂` is `D₄`, its minimal shell is the 24-cell**: every vector of `ℤ⁴` with `y · y = 2` lies in `Λ₂`, and it has
exactly two coordinates `±1` and two `0`. -/
theorem lam_two_shell (y : Fin (2 ^ 2) → ℤ) (hy : y ⬝ᵥ y = 2) :
    y ∈ lam 2 ∧ #{i | y i ≠ 0} = 2 ∧ ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1 := by
  rw [mem_lam_two]
  have hb : y ∈ ball (2 ^ 2) 2 := (mem_ball _ _ _).2 (by rw [← dot_self_eq]; exact hy)
  have key : ∀ y ∈ ball (2 ^ 2) 2, ∑ i, redN (2 ^ 2) y i = 0 ∧ #{i | y i ≠ 0} = 2 ∧
      ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1 := by
    decide +kernel
  exact key y hb

/-! ### The Cayley–Dickson reading at `m = 1`: `Λ₁ = ℤ²` is the Gaussian integers -/

/-- `ℤ² → ℤ[i]`, `(a, b) ↦ a + bi`. -/
def gauss (y : Fin (2 ^ 1) → ℤ) : GaussianInt := ⟨y ⟨0, by norm_num⟩, y ⟨1, by norm_num⟩⟩

theorem gauss_injective : Function.Injective gauss := by
  intro y y' h
  have h0 := congrArg Zsqrtd.re h
  have h1 := congrArg Zsqrtd.im h
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

theorem gauss_surjective : Function.Surjective gauss := fun z => ⟨fun i => if i.val = 0 then z.re else z.im, by
  ext <;> simp [gauss]⟩

theorem gauss_add (y y' : Fin (2 ^ 1) → ℤ) : gauss (y + y') = gauss y + gauss y' := by
  ext <;> simp [gauss]

/-- The norm of `ℤ[i]` is the dot product: `N(a + bi) = a² + b² = y · y = 2 · (½ y · y)`. -/
theorem gauss_norm (y : Fin (2 ^ 1) → ℤ) : (gauss y).norm = y ⬝ᵥ y := by
  rw [Zsqrtd.norm_def]
  simp [gauss, dotProduct, Fin.sum_univ_two]

/-- **The units of `ℤ[i]` are the minimal vectors of `Λ₁`**, and there are four. -/
theorem gauss_units (y : Fin (2 ^ 1) → ℤ) : IsUnit (gauss y) ↔ y ∈ lam 1 ∧ y ⬝ᵥ y = 1 := by
  rw [← Zsqrtd.norm_eq_one_iff' (by norm_num), gauss_norm]
  exact ⟨fun h => ⟨lam_one_top y, h⟩, fun h => h.2⟩

theorem gaussian_units_card : {z : GaussianInt | IsUnit z}.ncard = 4 := by
  have h : {z : GaussianInt | IsUnit z} = gauss '' {y | y ∈ lam 1 ∧ y ⬝ᵥ y = 1} := by
    ext z
    obtain ⟨y, rfl⟩ := gauss_surjective z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hz
      exact ⟨y, (gauss_units y).1 hz, rfl⟩
    · rintro ⟨y', hy', hyy⟩
      rw [← hyy]
      exact (gauss_units y').2 hy'
  rw [h, Set.ncard_image_of_injective _ gauss_injective]
  exact units_tower.2.1

/-! ## 7. Designs: the minimum words of Hamming and Golay are Steiner systems -/

/-- The support of a word. -/
def supp {n : ℕ} (w : Fin n → ZMod 2) : Finset (Fin n) := univ.filter fun i => w i ≠ 0

theorem wt_eq_card_supp {n : ℕ} (w : Fin n → ZMod 2) : wt w = (supp w).card := rfl

theorem supp_injective {n : ℕ} : Function.Injective (supp (n := n)) := by
  intro w w' h
  funext i
  have := congrArg (i ∈ ·) h
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
  rcases zmod2_cases (w i) with h1 | h1 <;> rcases zmod2_cases (w' i) with h2 | h2 <;> simp_all

theorem card_supp_inter {n : ℕ} (u v : Fin n → ZMod 2) :
    (supp u ∩ supp v).card = ∑ i, (u i).val * (v i).val := by
  rw [supp, supp, ← Finset.filter_and, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (v i) with h2 | h2 <;> simp [h1, h2] <;> rfl

/-- `wt (u + v) + 2 |supp u ∩ supp v| = wt u + wt v`. -/
theorem wt_add_inter {n : ℕ} (u v : Fin n → ZMod 2) :
    wt (u + v) + 2 * (supp u ∩ supp v).card = wt u + wt v := by
  rw [card_supp_inter, wt_eq_sum_val, wt_eq_sum_val, wt_eq_sum_val, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ a b : ZMod 2, (a + b).val + 2 * (a.val * b.val) = a.val + b.val := by decide
  exact key (u i) (v i)

theorem zmod2_add_self {n : ℕ} {u v : Fin n → ZMod 2} (h : u + v = 0) : u = v := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (v i) with h2 | h2 <;> simp_all

/-- Two minimum words through a common `t`-set, `2t > d`, are equal. -/
theorem minWord_unique {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) {d t : ℕ}
    (hmin : ∀ w ∈ rowCode gen, w ≠ 0 → d ≤ wt w) (hdt : d < 2 * t) {T : Finset (Fin n)} (hT : T.card = t)
    {w w' : Fin n → ZMod 2} (hw : w ∈ rowCode gen) (hw' : w' ∈ rowCode gen) (hd : wt w = d) (hd' : wt w' = d)
    (hT1 : T ⊆ supp w) (hT2 : T ⊆ supp w') : w = w' := by
  by_contra hne
  have hsum : w + w' ∈ rowCode gen := Submodule.add_mem _ hw hw'
  have h0 : w + w' ≠ 0 := fun h => hne (zmod2_add_self h)
  have h1 := hmin _ hsum h0
  have h2 := wt_add_inter w w'
  have h3 : t ≤ (supp w ∩ supp w').card := hT ▸ Finset.card_le_card (Finset.subset_inter hT1 hT2)
  omega

/-- **Minimum words are a Steiner system** (general). If a code with independent generators has minimum weight `d`,
`d < 2t ≤ 2d`, and `A_d · C(d, t) = C(n, t)`, then every `t`-set of coordinates lies in exactly one word of weight `d`:
the supports of the minimum words form a Steiner system `S(t, d, n)`. (At most one by `minWord_unique`; at least one
because the `t`-subsets of minimum words are `A_d C(d, t) = C(n, t)` distinct `t`-sets, all of them.) -/
theorem steiner_of_minWeight {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : gen * R = 1) (d t : ℕ) (hmin : ∀ w ∈ rowCode gen, w ≠ 0 → d ≤ wt w) (hdt : d < 2 * t)
    (hcount : wcount gen d * d.choose t = n.choose t) (T : Finset (Fin n)) (hT : T.card = t) :
    ∃! w, w ∈ rowCode gen ∧ wt w = d ∧ T ⊆ supp w := by
  have hinj := vecMul_injective gen R hR
  let M : Finset (Fin k → ZMod 2) := univ.filter fun v => wt (v ᵥ* gen) = d
  let P := M.sigma fun v => powersetCard t (supp (v ᵥ* gen))
  have hcard : (P.image fun q => q.2).card = n.choose t := by
    rw [Finset.card_image_of_injOn, Finset.card_sigma]
    · have : ∀ v ∈ M, (powersetCard t (supp (v ᵥ* gen))).card = d.choose t := by
        intro v hv
        rw [Finset.card_powersetCard, ← wt_eq_card_supp, (Finset.mem_filter.1 hv).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, ← hcount]
      rfl
    · rintro ⟨v, U⟩ hq ⟨v', U'⟩ hq' (hUU : U = U')
      subst hUU
      simp only [P, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_powersetCard, M] at hq hq'
      have := minWord_unique gen hmin hdt hq.2.2 ⟨v, rfl⟩ ⟨v', rfl⟩ hq.1 hq'.1 hq.2.1 hq'.2.1
      have hv : v = v' := hinj this
      subst hv
      rfl
  have hsub : (P.image fun q => q.2) ⊆ powersetCard t univ := by
    intro U hU
    obtain ⟨⟨v, U⟩, hq, rfl⟩ := Finset.mem_image.1 hU
    simp only [P, Finset.mem_sigma, Finset.mem_powersetCard] at hq
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hq.2.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
  have hT' : T ∈ P.image fun q => q.2 := heq ▸ Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT⟩
  obtain ⟨⟨v, U⟩, hq, hU⟩ := Finset.mem_image.1 hT'
  simp only at hU
  subst hU
  simp only [P, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hq
  refine ⟨v ᵥ* gen, ⟨⟨v, rfl⟩, hq.1, hq.2.1⟩, fun w' hw' => ?_⟩
  exact minWord_unique gen hmin hdt hT hw'.1 ⟨v, rfl⟩ hw'.2.1 hq.1 hw'.2.2 hq.2.1

theorem ham_minWeight : ∀ w ∈ rowCode hamGen, w ≠ 0 → 4 ≤ wt w := by
  have h := rm_minWeight 1 3
  rw [← rowCode_affGen, affGen_three] at h
  exact h

/-- **The Hamming code's 14 words of weight 4 are the Steiner system `S(3, 4, 8)`**: every 3 of the 8 points lie in
exactly one of them (a 3-(8, 4, 1) design). -/
theorem ham_steiner (T : Finset (Fin 8)) (hT : T.card = 3) : ∃! w, w ∈ rowCode hamGen ∧ wt w = 4 ∧ T ⊆ supp w :=
  steiner_of_minWeight hamGen hamR ham_R 4 3 ham_minWeight (by norm_num) (by rw [ham_wcount]; decide) T hT

/-- **The Golay code's 759 octads are the Steiner system `S(5, 8, 24)`**: every 5 of the 24 points lie in exactly one
octad (a 5-(24, 8, 1) design). -/
theorem golay_steiner (T : Finset (Fin 24)) (hT : T.card = 5) :
    ∃! w, w ∈ rowCode golayGen ∧ wt w = 8 ∧ T ⊆ supp w :=
  steiner_of_minWeight golayGen golayR golay_R 8 5 golay_minWeight (by norm_num)
    (by rw [golay_wcount]; decide) T hT

/-! ## 8. Harmonics (Bachoc): a `t`-design kills the harmonic enumerators of degree `1, …, t` -/

/-- **Discrete harmonic of degree `j`** (Delsarte, Bachoc): a function `f` on the `j`-subsets with
`∑_{x ∉ U} f(U ∪ {x}) = 0` for every `(j − 1)`-subset `U`. -/
def IsHarmonic {n : ℕ} (j : ℕ) (f : Finset (Fin n) → ℚ) : Prop :=
  ∀ U : Finset (Fin n), U.card + 1 = j → ∑ x ∈ Uᶜ, f (insert x U) = 0

/-- Its extension to all subsets: `f̃(S) = ∑_{J ⊆ S, |J| = j} f(J)`. Bachoc's harmonic weight enumerator of a code `C`
is `W_{C,f}(x, y) = ∑_{c ∈ C} f̃(supp c) x^{n − wt c} y^{wt c}`. -/
def tilde {n : ℕ} (j : ℕ) (f : Finset (Fin n) → ℚ) (S : Finset (Fin n)) : ℚ := ∑ J ∈ powersetCard j S, f J

/-- A harmonic of degree `j ≥ 1` sums to zero over all `j`-subsets. -/
theorem sum_harmonic {n j : ℕ} (hj : 1 ≤ j) {f : Finset (Fin n) → ℚ} (hf : IsHarmonic j f) :
    ∑ J ∈ powersetCard j (univ : Finset (Fin n)), f J = 0 := by
  have hL : ∑ U ∈ powersetCard (j - 1) (univ : Finset (Fin n)), ∑ x ∈ Uᶜ, f (insert x U) = 0 :=
    Finset.sum_eq_zero fun U hU => hf U (by rw [Finset.mem_powersetCard] at hU; omega)
  have hswap : ∑ U ∈ powersetCard (j - 1) (univ : Finset (Fin n)), ∑ x ∈ Uᶜ, f (insert x U) =
      ∑ J ∈ powersetCard j (univ : Finset (Fin n)), ∑ x ∈ J, f J := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun q => ⟨q.1.erase q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨U, x⟩ h
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl, Finset.subset_univ, true_and] at h ⊢
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem h.2]
      omega
    · rintro ⟨J, x⟩ h
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl, Finset.subset_univ, true_and] at h ⊢
      refine ⟨?_, Finset.notMem_erase _ _⟩
      rw [Finset.card_erase_of_mem h.2]
      omega
    · rintro ⟨U, x⟩ h
      simp only [Finset.mem_sigma, Finset.mem_compl] at h
      simp [Finset.erase_insert h.2]
    · rintro ⟨J, x⟩ h
      simp only [Finset.mem_sigma] at h
      simp [Finset.insert_erase h.2]
    · rintro ⟨U, x⟩ _
      rfl
  rw [hswap] at hL
  have h2 : ∑ J ∈ powersetCard j (univ : Finset (Fin n)), ∑ x ∈ J, f J =
      (j : ℚ) * ∑ J ∈ powersetCard j (univ : Finset (Fin n)), f J := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.1 hJ).2]
  rw [h2] at hL
  exact (mul_eq_zero.1 hL).resolve_left (by exact_mod_cast (show j ≠ 0 by omega))

/-- The `t`-sets between `J` and `B`: `C(|B| − |J|, t − |J|)`. -/
theorem count_between {n : ℕ} {J B : Finset (Fin n)} (hJB : J ⊆ B) {t : ℕ} (hjt : J.card ≤ t) :
    #{T ∈ powersetCard t (univ : Finset (Fin n)) | J ⊆ T ∧ T ⊆ B} = (B.card - J.card).choose (t - J.card) := by
  rw [← Finset.card_sdiff_of_subset hJB, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun T => T \ J) (fun U => U ∪ J) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_coe] at hT ⊢
    exact ⟨Finset.sdiff_subset_sdiff hT.2.2 le_rfl, by rw [Finset.card_sdiff_of_subset hT.2.1, hT.1]⟩
  · intro U hU
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_coe] at hU ⊢
    have hdisj : Disjoint U J := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
    refine ⟨?_, Finset.subset_union_right, Finset.union_subset (hU.1.trans Finset.sdiff_subset) hJB⟩
    rw [Finset.card_union_of_disjoint hdisj, hU.2]
    omega
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hT
    exact Finset.sdiff_union_of_subset hT.2.1
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
    exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint)

/-- **A `t`-design is a `j`-design for `j ≤ t`** (double counting the flags `J ⊆ T ⊆ B`): if every `t`-set lies in `c`
blocks of size `w`, then every `j`-set `J` lies in `#{B ⊇ J}` blocks with
`#{B ⊇ J} · C(w − j, t − j) = c · C(n − j, t − j)`. -/
theorem lower_design {n : ℕ} (blocks : Finset (Finset (Fin n))) {w t c : ℕ} (hw : ∀ B ∈ blocks, B.card = w)
    (hc : ∀ T : Finset (Fin n), T.card = t → #{B ∈ blocks | T ⊆ B} = c) (J : Finset (Fin n)) (hJ : J.card ≤ t) :
    #{B ∈ blocks | J ⊆ B} * (w - J.card).choose (t - J.card) = c * (n - J.card).choose (t - J.card) := by
  have h1 : ∑ B ∈ blocks, #{T ∈ powersetCard t (univ : Finset (Fin n)) | J ⊆ T ∧ T ⊆ B} =
      #{B ∈ blocks | J ⊆ B} * (w - J.card).choose (t - J.card) := by
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B hB => ?_
    by_cases hJB : J ⊆ B
    · rw [if_pos hJB, one_mul, count_between hJB hJ, hw B hB]
    · rw [if_neg hJB, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun T _ hT => hJB (hT.1.trans hT.2)
  have h2 : ∑ B ∈ blocks, #{T ∈ powersetCard t (univ : Finset (Fin n)) | J ⊆ T ∧ T ⊆ B} =
      c * (n - J.card).choose (t - J.card) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hT : ∀ T ∈ powersetCard t (univ : Finset (Fin n)),
        ∑ B ∈ blocks, (if J ⊆ T ∧ T ⊆ B then 1 else 0) = if J ⊆ T then c else 0 := by
      intro T hT
      by_cases hJT : J ⊆ T
      · rw [if_pos hJT, ← hc T (Finset.mem_powersetCard.1 hT).2, Finset.card_filter]
        exact Finset.sum_congr rfl fun B _ => by simp [hJT]
      · rw [if_neg hJT]
        exact Finset.sum_eq_zero fun B _ => by simp [hJT]
    rw [Finset.sum_congr rfl hT, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have := count_between (Finset.subset_univ J) hJ
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext T
    simp
  rw [← h1, h2]

/-- **Bachoc's vanishing, the easy direction** (general): if the blocks (all of size `w`) form a `t`-design, then for
every harmonic `f` of degree `1 ≤ j ≤ t`, `∑_B f̃(B) = 0`. -/
theorem design_tilde_zero {n : ℕ} (blocks : Finset (Finset (Fin n))) {w t c : ℕ} (hw : ∀ B ∈ blocks, B.card = w)
    (hc : ∀ T : Finset (Fin n), T.card = t → #{B ∈ blocks | T ⊆ B} = c) (htw : t ≤ w) {j : ℕ} (hj1 : 1 ≤ j)
    (hjt : j ≤ t) {f : Finset (Fin n) → ℚ} (hf : IsHarmonic j f) : ∑ B ∈ blocks, tilde j f B = 0 := by
  have hconst : ∀ J : Finset (Fin n), J.card = j →
      #{B ∈ blocks | J ⊆ B} = c * (n - j).choose (t - j) / (w - j).choose (t - j) := by
    intro J hJ
    have h := lower_design blocks hw hc J (hJ ▸ hjt)
    rw [hJ] at h
    have hpos : 0 < (w - j).choose (t - j) := Nat.choose_pos (by omega)
    rw [← h, Nat.mul_div_cancel _ hpos]
  have hswap : ∑ B ∈ blocks, tilde j f B =
      ∑ J ∈ powersetCard j (univ : Finset (Fin n)), (#{B ∈ blocks | J ⊆ B} : ℚ) * f J := by
    simp only [tilde]
    have hB : ∀ B : Finset (Fin n), ∑ J ∈ powersetCard j B, f J =
        ∑ J ∈ powersetCard j (univ : Finset (Fin n)), if J ⊆ B then f J else 0 := by
      intro B
      rw [← Finset.sum_filter]
      congr 1
      ext J
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      tauto
    simp_rw [hB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.sum_congr rfl (fun J hJ => by rw [hconst J (Finset.mem_powersetCard.1 hJ).2]),
    ← Finset.mul_sum, sum_harmonic hj1 hf, mul_zero]

/-! ### The pair harmonics `∏ᵢ (1_{aᵢ} − 1_{bᵢ})` -/

/-- The indicator of `a ∈ J`. -/
def ind {n : ℕ} (a : Fin n) (J : Finset (Fin n)) : ℚ := if a ∈ J then 1 else 0

/-- The pair function of `j` disjoint pairs `(aᵢ, bᵢ)`: `f(J) = ∏ᵢ (1_{aᵢ ∈ J} − 1_{bᵢ ∈ J})`. -/
def pairF {n j : ℕ} (a b : Fin j → Fin n) (J : Finset (Fin n)) : ℚ := ∏ i, (ind (a i) J - ind (b i) J)

theorem ind_insert_of_ne {n : ℕ} {c x : Fin n} (h : c ≠ x) (U : Finset (Fin n)) : ind c (insert x U) = ind c U := by
  simp [ind, Finset.mem_insert, h]

theorem ind_insert_of_notMem {n : ℕ} {c : Fin n} {U : Finset (Fin n)} (h : c ∉ U) (x : Fin n) :
    ind c (insert x U) = if x = c then 1 else 0 := by
  by_cases hx : x = c
  · subst hx
    simp [ind]
  · simp [ind, Finset.mem_insert, Ne.symm hx, h, hx]

/-- **The pair functions are harmonic**: for `j` pairwise disjoint pairs, `pairF a b` is a harmonic of degree `j`. -/
theorem pairF_harmonic {n j : ℕ} (a b : Fin j → Fin n) (hab : Function.Injective (Sum.elim a b)) :
    IsHarmonic j (pairF a b) := by
  intro U hU
  have ha : ∀ i i', a i = a i' → i = i' := fun i i' h => Sum.inl_injective (hab (by simpa using h))
  have hb : ∀ i i', b i = b i' → i = i' := fun i i' h => Sum.inr_injective (hab (by simpa using h))
  have hab' : ∀ i i', a i ≠ b i' := fun i i' h => Sum.inl_ne_inr (hab (by simpa using h))
  obtain ⟨i0, ha0, hb0⟩ : ∃ i0, a i0 ∉ U ∧ b i0 ∉ U := by
    by_contra hcon
    push Not at hcon
    let ψ : Fin j → Fin n := fun i => if a i ∈ U then a i else b i
    have hψ : ∀ i ∈ (univ : Finset (Fin j)), ψ i ∈ U := by
      intro i _
      by_cases h : a i ∈ U
      · simp [ψ, h]
      · simp [ψ, h, hcon i h]
    have hinj : Set.InjOn ψ (univ : Finset (Fin j)) := by
      intro i _ i' _ h
      simp only [ψ] at h
      split_ifs at h with h1 h2 h2
      · exact ha _ _ h
      · exact absurd h (hab' _ _)
      · exact absurd h.symm (hab' _ _)
      · exact hb _ _ h
    have := Finset.card_le_card_of_injOn ψ hψ hinj
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∀ x, pairF a b (insert x U) =
      (ind (a i0) (insert x U) - ind (b i0) (insert x U)) *
        ∏ i ∈ univ.erase i0, (ind (a i) (insert x U) - ind (b i) (insert x U)) := by
    intro x
    rw [pairF, (Finset.mul_prod_erase _ _ (Finset.mem_univ i0)).symm]
  simp_rw [hsplit, ind_insert_of_notMem ha0, ind_insert_of_notMem hb0, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_compl, if_pos ha0, if_pos hb0]
  rw [sub_eq_zero]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
  rw [ind_insert_of_ne (fun h => hne (ha _ _ h)), ind_insert_of_ne (hab' i i0).symm.symm,
    ind_insert_of_ne (fun h => hab' i0 i h.symm), ind_insert_of_ne (fun h => hne (hb _ _ h))]

theorem ind_sub_eq_sum {n : ℕ} (c d : Fin n) (X : Finset (Fin n)) :
    ind c X - ind d X = ∑ x ∈ X, ((if x = c then 1 else 0) - (if x = d then 1 else 0)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rfl

/-- The pair function as a sum over choice functions `φ`, one point per pair. -/
theorem pairF_eq_sum {n j : ℕ} (a b : Fin j → Fin n) (X : Finset (Fin n)) :
    pairF a b X = ∑ φ : Fin j → Fin n, if ∀ i, φ i ∈ X then
      ∏ i, ((if φ i = a i then (1 : ℚ) else 0) - (if φ i = b i then 1 else 0)) else 0 := by
  rw [pairF]
  simp_rw [ind_sub_eq_sum]
  rw [Finset.prod_univ_sum, ← Finset.sum_filter]
  congr 1
  ext φ
  simp [Fintype.mem_piFinset]

/-- **`f̃ = f` for the pair functions**: `∑_{J ⊆ S, |J| = j} pairF(J) = pairF(S)`. -/
theorem tilde_pairF {n j : ℕ} (a b : Fin j → Fin n) (hab : Function.Injective (Sum.elim a b)) (S : Finset (Fin n)) :
    tilde j (pairF a b) S = pairF a b S := by
  have ha : ∀ i i', a i = a i' → i = i' := fun i i' h => Sum.inl_injective (hab (by simpa using h))
  have hb : ∀ i i', b i = b i' → i = i' := fun i i' h => Sum.inr_injective (hab (by simpa using h))
  have hab' : ∀ i i', a i ≠ b i' := fun i i' h => Sum.inl_ne_inr (hab (by simpa using h))
  set cφ : (Fin j → Fin n) → ℚ := fun φ => ∏ i, ((if φ i = a i then (1 : ℚ) else 0) - (if φ i = b i then 1 else 0))
    with hcφ
  rw [tilde]
  simp_rw [pairF_eq_sum a b]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : cφ φ = 0
  · rw [show (∏ i, ((if φ i = a i then (1 : ℚ) else 0) - if φ i = b i then 1 else 0)) = cφ φ from rfl, hc]
    simp
  · have hφ : ∀ i, φ i = a i ∨ φ i = b i := by
      intro i
      by_contra h
      push Not at h
      exact hc (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h.1, h.2]))
    have hinj : Function.Injective φ := by
      intro i i' h
      rcases hφ i with h1 | h1 <;> rcases hφ i' with h2 | h2 <;> rw [h1, h2] at h
      · exact ha _ _ h
      · exact absurd h (hab' _ _)
      · exact absurd h.symm (hab' _ _)
      · exact hb _ _ h
    have hcard : (univ.image φ).card = j := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hfilt : #{J ∈ powersetCard j S | ∀ i, φ i ∈ J} = if ∀ i, φ i ∈ S then 1 else 0 := by
      split_ifs with hS
      · rw [Finset.card_eq_one]
        refine ⟨univ.image φ, ?_⟩
        ext J
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hJ⟩, hφJ⟩
          exact (Finset.eq_of_subset_of_card_le (fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
            exact hφJ i) (by rw [hJ, hcard])).symm
        · rintro rfl
          refine ⟨⟨fun x hx => ?_, hcard⟩, fun i => Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
          exact hS i
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro J hJ hφJ
        exact hS fun i => (Finset.mem_powersetCard.1 hJ).1 (hφJ i)
    rw [hfilt]
    split_ifs <;> simp

/-- The pair function on a support, as integers. -/
def pairZ {n j : ℕ} (a b : Fin j → Fin n) (w : Fin n → ZMod 2) : ℤ :=
  ∏ i, ((if w (a i) ≠ 0 then 1 else 0) - (if w (b i) ≠ 0 then 1 else 0))

theorem pairF_supp {n j : ℕ} (a b : Fin j → Fin n) (w : Fin n → ZMod 2) : pairF a b (supp w) = (pairZ a b w : ℚ) := by
  simp [pairF, pairZ, ind, supp]

/-- The weight-`d` coefficient of Bachoc's harmonic enumerator `W_{C,f}`: `∑_{wt c = d} f̃(supp c)`. -/
def harmCoeff {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) (f : Finset (Fin n) → ℚ) (d : ℕ) : ℚ :=
  ∑ v ∈ univ.filter (fun v : Fin k → ZMod 2 => wt (v ᵥ* gen) = d), tilde j f (supp (v ᵥ* gen))

/-- The supports of the words of weight `d`. -/
def blocksOf {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ) : Finset (Finset (Fin n)) :=
  (univ.filter (fun v : Fin k → ZMod 2 => wt (v ᵥ* gen) = d)).image fun v => supp (v ᵥ* gen)

theorem harmCoeff_eq_blocks {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : gen * R = 1) (j : ℕ) (f : Finset (Fin n) → ℚ) (d : ℕ) :
    harmCoeff gen j f d = ∑ B ∈ blocksOf gen d, tilde j f B := by
  rw [harmCoeff, blocksOf, Finset.sum_image]
  intro v _ v' _ h
  exact vecMul_injective gen R hR (supp_injective h)

/-- **The harmonic enumerator vanishes at a Steiner weight up to the strength** (general): with the hypotheses of
`steiner_of_minWeight` and `1 ≤ j ≤ t ≤ d`, the weight-`d` coefficient of `W_{C,f}` is zero for every harmonic `f` of
degree `j`. -/
theorem harm_vanish_of_steiner {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (hR : gen * R = 1) (d t : ℕ) (hmin : ∀ w ∈ rowCode gen, w ≠ 0 → d ≤ wt w) (hdt : d < 2 * t) (htd : t ≤ d)
    (hcount : wcount gen d * d.choose t = n.choose t) {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t)
    {f : Finset (Fin n) → ℚ} (hf : IsHarmonic j f) : harmCoeff gen j f d = 0 := by
  rw [harmCoeff_eq_blocks gen R hR]
  refine design_tilde_zero (blocksOf gen d) (w := d) (t := t) (c := 1) ?_ ?_ htd hj1 hjt hf
  · intro B hB
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hB
    rw [← wt_eq_card_supp]
    exact (Finset.mem_filter.1 hv).2
  · intro T hT
    obtain ⟨w, ⟨hw, hwd, hTw⟩, huniq⟩ := steiner_of_minWeight gen R hR d t hmin hdt hcount T hT
    rw [Finset.card_eq_one]
    refine ⟨supp w, ?_⟩
    ext B
    simp only [Finset.mem_filter, Finset.mem_singleton, blocksOf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hTB⟩
      rw [huniq (v ᵥ* gen) ⟨⟨v, rfl⟩, hv, hTB⟩]
    · rintro rfl
      obtain ⟨v, rfl⟩ := hw
      exact ⟨⟨v, hwd, rfl⟩, hTw⟩

/-- **Hamming: degrees 1, 2, 3 vanish** at weight 4 (the 3-design). -/
theorem ham_harm_vanish {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ 3) {f : Finset (Fin 8) → ℚ} (hf : IsHarmonic j f) :
    harmCoeff hamGen j f 4 = 0 :=
  harm_vanish_of_steiner hamGen hamR ham_R 4 3 ham_minWeight (by norm_num) (by norm_num)
    (by rw [ham_wcount]; decide) hj1 hjt hf

/-- **Golay: degrees 1, …, 5 vanish** at weight 8 (the 5-design of octads). -/
theorem golay_harm_vanish {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ 5) {f : Finset (Fin 24) → ℚ} (hf : IsHarmonic j f) :
    harmCoeff golayGen j f 8 = 0 :=
  harm_vanish_of_steiner golayGen golayR golay_R 8 5 golay_minWeight (by norm_num) (by norm_num)
    (by rw [golay_wcount]; decide) hj1 hjt hf

theorem harmCoeff_pairF {k n j : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (a b : Fin j → Fin n)
    (hab : Function.Injective (Sum.elim a b)) (d : ℕ) :
    harmCoeff gen j (pairF a b) d = ((∑ v : Fin k → ZMod 2,
      if wt (v ᵥ* gen) = d then pairZ a b (v ᵥ* gen) else 0 : ℤ) : ℚ) := by
  rw [harmCoeff, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [tilde_pairF a b hab, pairF_supp]
  · rfl

/-- The four pairs `(0, 1), (2, 3), (4, 5), (6, 7)` and the six pairs `(0, 1), …, (10, 11)`. -/
def hamPa : Fin 4 → Fin 8 := ![0, 2, 4, 6]
def hamPb : Fin 4 → Fin 8 := ![1, 3, 5, 7]
def golPa : Fin 6 → Fin 24 := ![0, 2, 4, 6, 8, 10]
def golPb : Fin 6 → Fin 24 := ![1, 3, 5, 7, 9, 11]

theorem hamPairs_inj : Function.Injective (Sum.elim hamPa hamPb) := by decide
theorem golPairs_inj : Function.Injective (Sum.elim golPa golPb) := by decide

/-- **Hamming's first harmonic is at degree 4**: the pair harmonic of `(0,1), (2,3), (4,5), (6,7)` is harmonic of degree
4 and its weight-4 coefficient is `8 ≠ 0`, so the 14 blocks are not a 4-design. -/
theorem ham_harm_four : IsHarmonic 4 (pairF hamPa hamPb) ∧ harmCoeff hamGen 4 (pairF hamPa hamPb) 4 = 8 := by
  refine ⟨pairF_harmonic _ _ hamPairs_inj, ?_⟩
  rw [harmCoeff_pairF _ _ _ hamPairs_inj]
  have : (∑ v : Fin 4 → ZMod 2, if wt (v ᵥ* hamGen) = 4 then pairZ hamPa hamPb (v ᵥ* hamGen) else 0 : ℤ) = 8 := by
    decide +kernel
  rw [this]
  norm_num

theorem sum_maskGen {M : Type*} [AddCommMonoid M] {k : ℕ} (n : ℕ) (g : Fin k → ℕ) (F : (Fin n → ZMod 2) → M) :
    ∑ v : Fin k → ZMod 2, F (v ᵥ* maskGen n g) = ∑ c ∈ range (2 ^ k), F (maskWord n (spanMask k g c)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (finFunctionFinEquiv.symm : Fin (2 ^ k) ≃ (Fin k → Fin 2)) _ _ fun c => ?_
  rw [maskWord_spanMask]
  show _ = F (((finFunctionFinEquiv.symm c : Fin k → Fin 2) : Fin k → ZMod 2) ᵥ* maskGen n g)
  rw [finFunctionFinEquiv_symm_eq]

set_option maxRecDepth 100000 in
/-- **Golay's first harmonic is at degree 6**: the pair harmonic of `(0,1), …, (10,11)` is harmonic of degree 6 and its
weight-8 coefficient is `6 ≠ 0`, so the octads are a 5-design and not a 6-design. -/
theorem golay_harm_six : IsHarmonic 6 (pairF golPa golPb) ∧ harmCoeff golayGen 6 (pairF golPa golPb) 8 = 6 := by
  refine ⟨pairF_harmonic _ _ golPairs_inj, ?_⟩
  rw [harmCoeff_pairF _ _ _ golPairs_inj, golayGen_eq,
    sum_maskGen 24 golayMask (fun w => if wt w = 8 then pairZ golPa golPb w else 0)]
  simp only [wt_maskWord]
  have : (∑ c ∈ range (2 ^ 12), if popCount 24 (spanMask 12 golayMask c) = 8 then
      pairZ golPa golPb (maskWord 24 (spanMask 12 golayMask c)) else 0 : ℤ) = 6 := by
    decide +kernel
  rw [this]
  norm_num

/-! ## 9. The code's matter is `Δ`: the theta map, coefficient by coefficient -/

section Theta

variable {R : Type} [CommRing R]

/-- The first `N` coefficients of a power series. -/
noncomputable def head (N : ℕ) (F : PowerSeries R) : List R := (List.range N).map fun k => PowerSeries.coeff k F

/-- Truncated product of coefficient lists. -/
def cmul (N : ℕ) (l1 l2 : List R) : List R :=
  (List.range N).map fun k => ∑ i ∈ range (k + 1), l1.getD i 0 * l2.getD (k - i) 0

def cadd (N : ℕ) (l1 l2 : List R) : List R := (List.range N).map fun k => l1.getD k 0 + l2.getD k 0

def csub (N : ℕ) (l1 l2 : List R) : List R := (List.range N).map fun k => l1.getD k 0 - l2.getD k 0

def cscale (N : ℕ) (c : R) (l : List R) : List R := (List.range N).map fun k => c * l.getD k 0

def cone (N : ℕ) : List R := (List.range N).map fun k => if k = 0 then 1 else 0

def cpow (N : ℕ) (l : List R) : ℕ → List R
  | 0 => cone N
  | k + 1 => cmul N (cpow N l k) l

theorem head_getD (N : ℕ) (F : PowerSeries R) (i : ℕ) :
    (head N F).getD i 0 = if i < N then PowerSeries.coeff i F else 0 := by
  rw [head, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < N
  · rw [List.getElem?_range h, if_pos h]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h), if_neg h]
    rfl

theorem head_mul (N : ℕ) (F G : PowerSeries R) : head N (F * G) = cmul N (head N F) (head N G) := by
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [head_getD, head_getD, if_pos (by omega), if_pos (by omega)]

theorem head_add (N : ℕ) (F G : PowerSeries R) : head N (F + G) = cadd N (head N F) (head N G) := by
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [map_add, head_getD, head_getD, if_pos hk, if_pos hk]

theorem head_sub (N : ℕ) (F G : PowerSeries R) : head N (F - G) = csub N (head N F) (head N G) := by
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [map_sub, head_getD, head_getD, if_pos hk, if_pos hk]

theorem head_C_mul (N : ℕ) (c : R) (F : PowerSeries R) : head N (PowerSeries.C c * F) = cscale N c (head N F) := by
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [PowerSeries.coeff_C_mul, head_getD, if_pos hk]

theorem head_ofNat_mul (N c : ℕ) [c.AtLeastTwo] (F : PowerSeries R) :
    head N ((OfNat.ofNat c : PowerSeries R) * F) = cscale N (OfNat.ofNat c) (head N F) := by
  rw [← map_ofNat PowerSeries.C c, head_C_mul]

theorem head_ofNat (N c : ℕ) [c.AtLeastTwo] :
    head N (OfNat.ofNat c : PowerSeries R) = (List.range N).map fun k => if k = 0 then (OfNat.ofNat c : R) else 0 := by
  rw [← map_ofNat PowerSeries.C c]
  refine List.map_congr_left fun k _ => ?_
  rw [PowerSeries.coeff_C]

theorem head_C (N : ℕ) (c : R) :
    head N (PowerSeries.C c) = (List.range N).map fun k => if k = 0 then c else 0 := by
  refine List.map_congr_left fun k _ => ?_
  rw [PowerSeries.coeff_C]

theorem getD_map_hom {S : Type} [CommRing S] (f : R →+* S) (l : List R) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp

theorem cmul_map {S : Type} [CommRing S] (f : R →+* S) (N : ℕ) (l1 l2 : List R) :
    cmul N (l1.map f) (l2.map f) = (cmul N l1 l2).map f := by
  rw [cmul, cmul, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, map_sum, map_mul, getD_map_hom]

theorem cpow_map {S : Type} [CommRing S] (f : R →+* S) (N : ℕ) (l : List R) (k : ℕ) :
    cpow N (l.map f) k = (cpow N l k).map f := by
  induction k with
  | zero =>
    rw [cpow, cpow, cone, cone, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  | succ k ih => rw [cpow, cpow, ih, cmul_map]

theorem head_one (N : ℕ) : head N (1 : PowerSeries R) = cone N := by
  refine List.map_congr_left fun k _ => ?_
  rw [PowerSeries.coeff_one]

theorem head_pow (N : ℕ) (F : PowerSeries R) (k : ℕ) : head N (F ^ k) = cpow N (head N F) k := by
  induction k with
  | zero => rw [pow_zero, head_one, cpow]
  | succ k ih => rw [pow_succ, head_mul, ih, cpow]

theorem head_mk (N : ℕ) (f : ℕ → R) : head N (PowerSeries.mk f) = (List.range N).map f := by
  refine List.map_congr_left fun k _ => ?_
  rw [PowerSeries.coeff_mk]

end Theta

/-- `θ₃(2τ) = ∑_{m ∈ ℤ} q^{m²}` in the variable `s = q^{1/4}`: the coefficient of `s^k` is `#{m ∈ ℤ : 4m² = k}` (every such
`m` has `|m| ≤ k`, `RH.E8Anisotropy.coordRange k`). -/
def Xs : PowerSeries ℤ :=
  PowerSeries.mk fun k => (((RH.E8Anisotropy.coordRange k).filter fun m : ℤ => 4 * m ^ 2 = (k : ℤ)).card : ℤ)

/-- `θ₂(2τ) = ∑_{m ∈ ℤ} q^{(m + 1/2)²}` in `s = q^{1/4}`: the coefficient of `s^k` is `#{m ∈ ℤ : (2m + 1)² = k}`. -/
def Ys : PowerSeries ℤ :=
  PowerSeries.mk fun k => (((RH.E8Anisotropy.coordRange k).filter fun m : ℤ => (2 * m + 1) ^ 2 = (k : ℤ)).card : ℤ)

def LX : List ℤ := [1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
def LY : List ℤ := [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem head_Xs : head 45 Xs = LX := by
  rw [Xs, head_mk]
  decide +kernel

theorem head_Ys : head 45 Ys = LY := by
  rw [Ys, head_mk]
  decide +kernel

/-- `W₈(θ₃(2τ), θ₂(2τ))` to `s^{44}` (`q^{11}`). -/
def LW8 : List ℤ := [1, 0, 0, 0, 240, 0, 0, 0, 2160, 0, 0, 0, 6720, 0, 0, 0, 17520, 0, 0, 0, 30240, 0, 0, 0, 60480, 0,
  0, 0, 82560, 0, 0, 0, 140400, 0, 0, 0, 181680, 0, 0, 0, 272160, 0, 0, 0, 319680]

/-- `φ₂₄(θ₃(2τ), θ₂(2τ))` to `s^{44}`. -/
def LD : List ℤ := [0, 0, 0, 0, 16, 0, 0, 0, -384, 0, 0, 0, 4032, 0, 0, 0, -23552, 0, 0, 0, 77280, 0, 0, 0, -96768, 0,
  0, 0, -267904, 0, 0, 0, 1351680, 0, 0, 0, -1818288, 0, 0, 0, -1854720, 0, 0, 0, 8553792]

/-- `W_Golay(θ₃(2τ), θ₂(2τ))` to `s^{44}`. -/
def LG : List ℤ := [1, 0, 0, 0, 48, 0, 0, 0, 195408, 0, 0, 0, 16785216, 0, 0, 0, 397963344, 0, 0, 0, 4629612960, 0, 0,
  0, 34417365696, 0, 0, 0, 187489131648, 0, 0, 0, 814883829840, 0, 0, 0, 2975546033136, 0, 0, 0, 9486545735520, 0, 0,
  0, 27052971581376]

theorem head_W8 : head 45 (W8 Xs Ys) = LW8 := by
  rw [W8, ← map_ofNat (PowerSeries.C (R := ℤ)) 14]
  simp only [head_add, head_mul, head_pow, head_C, head_Xs, head_Ys]
  decide +kernel

theorem head_phi24 : head 45 (phi24 Xs Ys) = LD := by
  simp only [phi24, head_sub, head_mul, head_pow, head_Xs, head_Ys]
  decide +kernel

theorem head_golay : head 45 (wEnum golayGen Xs Ys) = LG := by
  rw [(gleason_24 Xs Ys).2, ← map_ofNat (PowerSeries.C (R := ℤ)) 42]
  simp only [head_sub, head_mul, head_pow, head_C, head_W8, head_phi24]
  decide +kernel

/-- `240 σ₃(n)` for `n ≤ 11` (and `1` at `n = 0`): Mathlib's `E₄`. -/
def LE4 : List ℤ := [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680, 272160, 319680]

/-- `τ(n)` for `n ≤ 11`. -/
def LTau : List ℤ := [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612]

theorem tau_eq_LTau (n : ℕ) (hn : n < 12) : RH.LeechLock.tau n = ((LTau.getD n 0 : ℤ) : ℂ) := by
  rw [RH.LeechLock.tau_eq_tauc hn, RH.LeechLock.tauc_value n hn]
  rfl

section E4

open ModularForm UpperHalfPlane
open scoped MatrixGroups ArithmeticFunction.sigma

theorem sigma3_vals (n : ℕ) (hn : n < 12) (h0 : n ≠ 0) : (240 * σ 3 n : ℤ) = LE4.getD n 0 := by
  interval_cases n <;> first | exact absurd rfl h0 | decide +kernel

/-- Mathlib's `E₄`: `a₀ = 1`, `aₙ = 240 σ₃(n)`, for `n ≤ 11` from the list. -/
theorem E4_coeff_LE4 (n : ℕ) (hn : n < 12) : (qExpansion 1 E₄).coeff n = ((LE4.getD n 0 : ℤ) : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n]
  have hb : bernoulli 4 = -1 / 30 := by decide +kernel
  split_ifs with h
  · subst h
    simp [LE4]
  · rw [← sigma3_vals n hn h, hb]
    push_cast
    norm_num

/-- **The theta map, coefficient by coefficient** (to `q^{11}`). With `x = θ₃(2τ)`, `y = θ₂(2τ)` as power series in
`s = q^{1/4}` (`Xs`, `Ys`):
* `W₈(x, y)` has only powers of `q = s⁴`, with the coefficients of Mathlib's `E₄`;
* `φ₂₄(x, y) = x⁴y⁴(x⁴ − y⁴)⁴`, Gleason's cusp invariant, has the coefficients of `16 Δ` (`16 τ(n)`, Mathlib's `Δ`);
* the Golay enumerator `W₈³ − 42 φ₂₄` has the coefficients of `E₄³ − 672 Δ` (the cube of `E₄`'s `q`-expansion). -/
theorem theta_map :
    (∀ n < 12, ((PowerSeries.coeff (4 * n) (W8 Xs Ys) : ℤ) : ℂ) = (qExpansion 1 E₄).coeff n) ∧
    (∀ n < 12, ((PowerSeries.coeff (4 * n) (phi24 Xs Ys) : ℤ) : ℂ) = 16 * RH.LeechLock.tau n) ∧
    (∀ n < 12, ((PowerSeries.coeff (4 * n) (wEnum golayGen Xs Ys) : ℤ) : ℂ) =
      ((qExpansion 1 E₄) ^ 3).coeff n - 672 * RH.LeechLock.tau n) ∧
    (∀ k < 45, ¬ 4 ∣ k → PowerSeries.coeff k (W8 Xs Ys) = 0 ∧ PowerSeries.coeff k (phi24 Xs Ys) = 0 ∧
      PowerSeries.coeff k (wEnum golayGen Xs Ys) = 0) := by
  have hc : ∀ (F : PowerSeries ℤ) (L : List ℤ), head 45 F = L → ∀ k < 45, PowerSeries.coeff k F = L.getD k 0 := by
    intro F L h k hk
    rw [← h, head_getD, if_pos hk]
  have hcube : ∀ n < 12, ((qExpansion 1 E₄) ^ 3).coeff n = (((cpow 12 LE4 3).getD n 0 : ℤ) : ℂ) := by
    intro n hn
    have h1 : head 12 (qExpansion 1 E₄) = LE4.map (Int.castRingHom ℂ) := by
      calc head 12 (qExpansion 1 E₄) = (List.range 12).map (fun k => (Int.castRingHom ℂ) (LE4.getD k 0)) :=
            List.map_congr_left fun k hk => by rw [E4_coeff_LE4 k (List.mem_range.1 hk)]; rfl
        _ = ((List.range 12).map fun k => LE4.getD k 0).map (Int.castRingHom ℂ) := by rw [List.map_map]; rfl
        _ = LE4.map (Int.castRingHom ℂ) := by rw [show (List.range 12).map (fun k => LE4.getD k 0) = LE4 by decide]
    have h2 : head 12 ((qExpansion 1 E₄) ^ 3) = (cpow 12 LE4 3).map (Int.castRingHom ℂ) := by
      rw [head_pow, h1, cpow_map]
    have h3 := congrArg (fun l => l.getD n 0) h2
    simp only [head_getD, if_pos hn, getD_map_hom] at h3
    rw [h3]
    rfl
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun k hk h4 => ?_⟩
  · rw [hc _ _ head_W8 _ (by omega), E4_coeff_LE4 n hn]
    congr 1
    revert n
    decide
  · rw [hc _ _ head_phi24 _ (by omega), tau_eq_LTau n hn]
    have : ∀ n < 12, LD.getD (4 * n) 0 = 16 * LTau.getD n 0 := by decide
    rw [this n hn]
    push_cast
    ring
  · rw [hc _ _ head_golay _ (by omega), hcube n hn, tau_eq_LTau n hn]
    have : ∀ n < 12, LG.getD (4 * n) 0 = (cpow 12 LE4 3).getD n 0 - 672 * LTau.getD n 0 := by decide +kernel
    rw [this n hn]
    push_cast
    ring
  · rw [hc _ _ head_W8 k hk, hc _ _ head_phi24 k hk, hc _ _ head_golay k hk]
    revert k
    decide

end E4

/-- **The roots of rung 24 are the `q¹` coefficient**: the Golay theta image `E₄³ − 672Δ` has `q`-coefficient
`720 − 672 = 48`, the number of norm-2 vectors of Construction A of Golay (`golay_roots`); and `W₈`'s is `240`, the units
of `Λ₃ = E8` (`units_tower`). -/
theorem theta_roots :
    PowerSeries.coeff 4 (wEnum golayGen Xs Ys) = 48 ∧
    (PowerSeries.coeff 4 (wEnum golayGen Xs Ys) : ℤ) = {y : Fin 24 → ℤ | y ∈ constrA golayGen ∧ y ⬝ᵥ y = 4}.ncard ∧
    (PowerSeries.coeff 4 (W8 Xs Ys) : ℤ) = {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard := by
  have h1 : PowerSeries.coeff 4 (wEnum golayGen Xs Ys) = 48 := by
    rw [← head_getD 45 _ 4 |>.trans (if_pos (by norm_num)), head_golay]
    rfl
  have h2 : PowerSeries.coeff 4 (W8 Xs Ys) = 240 := by
    rw [← head_getD 45 _ 4 |>.trans (if_pos (by norm_num)), head_W8]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, golay_roots]
    rfl
  · rw [h2, units_tower.2.2.2]
    rfl

/-! ## 10. Angles on the circle from bits: Ramanujan at the small primes -/

/-- `Δ`'s Satake angle at `p`: `θ_p = arccos(τ(p)/(2 p^{11/2}))`. -/
noncomputable def deltaAngle (p : ℕ) : ℝ := Real.arccos ((LTau.getD p 0 : ℝ) / (2 * √((p : ℝ) ^ 11)))

/-- **The Ramanujan circle at every prime the tree has `τ` for** (`p = 2, 3, 5, 7, 11`, Mathlib's `Δ` through
`RH.LeechLock.tau`): `τ(p)² ≤ 4p¹¹`, so `|τ(p)| ≤ 2p^{11/2}`, and `τ(p) = 2p^{11/2} cos θ_p` with `θ_p ∈ [0, π]`. -/
theorem delta_angles (p : ℕ) (hp : p ∈ ({2, 3, 5, 7, 11} : Finset ℕ)) :
    ((LTau.getD p 0 : ℝ)) ^ 2 ≤ 4 * (p : ℝ) ^ 11 ∧ ‖RH.LeechLock.tau p‖ ≤ 2 * √((p : ℝ) ^ 11) ∧
    RH.LeechLock.tau p = ((2 * √((p : ℝ) ^ 11) * Real.cos (deltaAngle p) : ℝ) : ℂ) ∧
    0 ≤ deltaAngle p ∧ deltaAngle p ≤ Real.pi := by
  have hp12 : p < 12 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
  have hppos : (0 : ℝ) < p := by
    have : 0 < p := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
    exact_mod_cast this
  have hsq : (LTau.getD p 0) ^ 2 ≤ 4 * (p : ℤ) ^ 11 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hsqR : ((LTau.getD p 0 : ℝ)) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast hsq
  set t : ℝ := (LTau.getD p 0 : ℝ) with ht
  have hq : (0 : ℝ) < (p : ℝ) ^ 11 := by positivity
  have hs : 0 < √((p : ℝ) ^ 11) := Real.sqrt_pos.2 hq
  have habs : |t| ≤ 2 * √((p : ℝ) ^ 11) := by
    have h := Real.abs_le_sqrt hsqR
    rwa [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have h1 : -1 ≤ t / (2 * √((p : ℝ) ^ 11)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [neg_abs_le t]
  have h2 : t / (2 * √((p : ℝ) ^ 11)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_abs_self t]
  have htau : RH.LeechLock.tau p = (t : ℂ) := by
    rw [tau_eq_LTau p hp12, ht]
    push_cast
    rfl
  refine ⟨hsqR, ?_, ?_, Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  · rw [htau, Complex.norm_real, Real.norm_eq_abs]
    exact habs
  · rw [htau, deltaAngle, ← ht, Real.cos_arccos h1 h2]
    congr 1
    field_simp

/-! ## 11. Up the tower: E8 at 3 holes, the rank-32 lattice at 5 holes -/

/-- A generator matrix whose rows are exactly the monomials of degree at most `r` (each row a monomial, each monomial a
row) spans `RM(r, m)`. -/
theorem rowCode_eq_monGen {k m : ℕ} (gen : Matrix (Fin k) (Fin (2 ^ m)) (ZMod 2)) (r : ℕ)
    (h1 : ∀ i, ∃ S : Finset (Fin m), S.card ≤ r ∧ ∀ x, gen i x = mono S (pt m x))
    (h2 : ∀ S : Finset (Fin m), S.card ≤ r → ∃ i, ∀ x, gen i x = mono S (pt m x)) :
    rowCode gen = rowCode (monGen r m) := by
  rw [rowCode_monGen, rowCode, range_vecMulLinear, RMc, Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨S, hS, hx⟩ := h1 i
    exact ⟨mono S, ⟨S, hS, rfl⟩, funext fun x => (hx x).symm⟩
  · rintro ⟨g, ⟨S, hS, rfl⟩, rfl⟩
    obtain ⟨i, hx⟩ := h2 S hS
    exact ⟨i, funext fun x => hx x⟩

/-- The monomial of row `i` of the tree's `RM(2, 5)` generator matrix (`RH.OpenAIERH.Tensor.rmMono`). -/
def rm25Set (i : Fin 16) : Finset (Fin 5) := univ.filter fun j => j.val ∈ rmMono i

theorem rm25_card : ∀ i : Fin 16, (rm25Set i).card ≤ 2 := by decide +kernel

theorem rm25_rows (i : Fin 16) : ∀ x : Fin (2 ^ 5), rmGenF i x = mono (rm25Set i) (pt 5 x) := by
  fin_cases i <;> decide +kernel

theorem rm25_sets : ∀ S : Finset (Fin 5), S.card ≤ 2 → ∃ i : Fin 16, S = rm25Set i := by decide +kernel

theorem rm25_mons (S : Finset (Fin 5)) (hS : S.card ≤ 2) : ∃ i : Fin 16, ∀ x : Fin (2 ^ 5), rmGenF i x = mono S (pt 5 x) := by
  obtain ⟨i, rfl⟩ := rm25_sets S hS
  exact ⟨i, rm25_rows i⟩

/-- **Five holes: the tree's rank-32 rung.** The middle code `RM(2, 5)` of five holes is the code of
`RH.OpenAIERH.Tensor.rmGenF`, so its Construction A is the even unimodular lattice of `RH.OpenAIERH.Tensor.rm_lattice`. -/
theorem constrA_monGen_two_five : constrA (monGen 2 5) = constrA rmGenF := by
  have h := rowCode_eq_monGen (m := 5) rmGenF 2 (fun i => ⟨_, rm25_card i, rm25_rows i⟩) rm25_mons
  rw [constrA, constrA, ← h]
  rfl

/-- **Three holes: E8.** The middle code `RM(1, 3)` is Hamming; its Construction A is the tree's E8. -/
theorem constrA_monGen_one_three : constrA (monGen 1 3) = cA := by
  rw [← lam_eq, lam_three]

/-- **Five holes, both ways**: the general theorem (`rm_middle_even_unimodular 2`) and the tree's certified basis
(`rm_lattice`: an even Gram form `rmG` of determinant `±1`) describe the same lattice. -/
theorem rung32_both :
    ((∀ y ∈ constrA rmGenF, ∀ y' ∈ constrA rmGenF, (2 : ℤ) ∣ y ⬝ᵥ y') ∧ (∀ y ∈ constrA rmGenF, (4 : ℤ) ∣ y ⬝ᵥ y) ∧
      (constrA rmGenF).index = 2 ^ 16) ∧
    ((∃ e : (Fin 32 → ℤ) ≃+ constrA rmGenF,
      ∀ c c', (e c : Fin 32 → ℤ) ⬝ᵥ (e c' : Fin 32 → ℤ) = 2 * (c ⬝ᵥ (rmG *ᵥ c'))) ∧
      (∀ c : Fin 32 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (rmG *ᵥ c)) ∧ IsUnit rmG.det) := by
  have h := rm_middle_even_unimodular 2 (by norm_num)
  rw [show 2 * 2 + 1 = 5 by rfl, constrA_monGen_two_five] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.2⟩, rm_lattice⟩

/-! ## 12. The shtuka from one hole -/

/-- **The shtuka from one hole.** (Tom: "this is the shtuka"; "and it should go up from there".) What is proved:

* *The hole, three times.* The code tensor on three bits is the third tensor power of the single `ℤ/2` hole
  (`code_eq_tpow`); the sign patterns of its rows and their negatives are exactly `RM(1, 3)` (`code_rows`); on the eight
  points this is the Hamming code (`affGen_three`, `rowCode_affGen`), and its Construction A with `½ x · y` is the tree's
  E8 (`lam_three`).
* *Repeated `k` times: a member of every rung.* Construction A of `k` Hamming blocks is the set of vectors whose `k`
  blocks of eight lie in E8 (`constrA_hamPow_iff`); for every member `S` of the shtuka family at rung `k` it is an even
  lattice of rank `8k` isometric to `ℤ^{8k}` with the form `E₈ ⊕ ⋯ ⊕ E₈` of determinant `1` (`rung_on_family`). Up by
  `+8` per block.
* *Down: fewer holes.* `Λ₀ = ℤ`, `Λ₁ = ℤ²`, `Λ₂ = D₄` have `2, 4, 24` minimal vectors and `Λ₃ = E8` has `240`
  (`units_tower`); for `m ≤ 2`, `½ x · y` is not integral on `Λ_m` (`lam_not_integral`); the determinant
  `[ℤⁿ : Λ_m]² / 2ⁿ` is `1` exactly at `m = 3` (`latDet_eq_one_iff`).
* *Up by holes, `×2` per hole.* Plotkin's doubling `RM(r + 1, m + 1) = {(u | u + v)}` for every `r, m` (`RMc_succ`),
  and for every `r ≥ 1` Construction A of the middle code `RM(r, 2r + 1)` is integral, even and self-dual, rank
  `2^{2r+1}` (`rm_middle_even_unimodular`): 8 (E8), 32 (the tree's `rm_lattice`, `constrA_monGen_two_five`), 128, ….
  Among all Reed–Muller lattices, determinant `1` holds exactly for the middle codes, `m = 2r + 1`
  (`rm_unimodular_iff`): unimodularity switches on at every second hole (at `m = 1` the odd `ℤ²`, even from `m = 3`).

Cited, not proved here: that every even unimodular lattice has rank divisible by 8 (so nothing below rank 8 is even
unimodular, beyond the hole lattices treated here); the Barnes–Wall tower by Construction D. -/
theorem shtuka_from_one_hole (k : ℕ) (S : RH.ShtukaFamily.Shtuka k) :
    (∀ a x : Cube 3, code ℚ 3 (a, x) = OAI.NumberTheory.Transcendence.Tensor.tpow (hole ℚ) 3 (fun i => (a i, x i))) ∧
    (∀ w : (Fin 3 → ZMod 2) → ZMod 2,
      w ∈ RMc 1 3 ↔ ∃ (a : Cube 3) (s : ZMod 2), ∀ x : Cube 3, sgn ℚ (w (toZ x)) = sgn ℚ s * code ℚ 3 (a, x)) ∧
    rowCode hamGen = (RMc 1 3).map (toWord 3) ∧ lam 3 = cA ∧
    (∀ y : Fin (k * 8) → ℤ, y ∈ constrA (hamPow k) ↔ ∀ j, blk j y ∈ lam 3) ∧
    S.G.rank = k * 8 ∧
    (∃ e : (Fin (k * 8) → ℤ) ≃+ constrA (hamPow k),
      ∀ c c', (e c : Fin (k * 8) → ℤ) ⬝ᵥ (e c' : Fin (k * 8) → ℤ) = 2 * (c ⬝ᵥ (e8Pow k *ᵥ c'))) ∧
    (∀ c : Fin (k * 8) → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (e8Pow k *ᵥ c)) ∧ (e8Pow k).det = 1 ∧
    ({y | y ∈ lam 0 ∧ y ⬝ᵥ y = 1}.ncard = 2 ∧ {y | y ∈ lam 1 ∧ y ⬝ᵥ y = 1}.ncard = 4 ∧
      {y | y ∈ lam 2 ∧ y ⬝ᵥ y = 2}.ncard = 24 ∧ {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard = 240) ∧
    (∀ m ≤ 2, ∃ y ∈ lam m, ∃ y' ∈ lam m, ¬ (2 : ℤ) ∣ y ⬝ᵥ y') ∧ (∀ m, latDet m = 1 ↔ m = 3) ∧
    (∀ r m, RMc (r + 1) (m + 1) = ((RMc (r + 1) m).prod (RMc r m)).map (plot m)) ∧
    (∀ r, 1 ≤ r →
      (∀ y ∈ constrA (monGen r (2 * r + 1)), ∀ y' ∈ constrA (monGen r (2 * r + 1)), (2 : ℤ) ∣ y ⬝ᵥ y') ∧
      (∀ y ∈ constrA (monGen r (2 * r + 1)), (4 : ℤ) ∣ y ⬝ᵥ y) ∧
      (∀ v : Fin (2 ^ (2 * r + 1)) → ℚ,
        (∀ y ∈ constrA (monGen r (2 * r + 1)), ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
          ∃ y ∈ constrA (monGen r (2 * r + 1)), v = fun i => (y i : ℚ))) ∧
    (∀ r m, ((constrA (monGen r m)).index) ^ 2 = 2 ^ (2 ^ m) ↔ m = 2 * r + 1) ∧
    constrA (monGen 1 3) = cA ∧ constrA (monGen 2 5) = constrA rmGenF := by
  obtain ⟨hrank, hiso, heven, hdet⟩ := rung_on_family S
  refine ⟨fun a x => code_eq_tpow ℚ 3 a x, code_rows ℚ 3, ?_, lam_three, fun y => ?_, hrank, hiso, heven, hdet,
    units_tower, lam_not_integral, latDet_eq_one_iff, RMc_succ, fun r hr => ?_, rm_unimodular_iff,
    constrA_monGen_one_three, constrA_monGen_two_five⟩
  · rw [← affGen_three]
    ext w
    rw [mem_rowCode_affGen, Submodule.mem_map]
  · rw [constrA_hamPow_iff, lam_three]
  · have h := rm_middle_even_unimodular r hr
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end RH.CodeDescent
