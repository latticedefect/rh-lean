import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_Thesis_RicciBrandt167
import Vendor.Whole.Nov17.EisensteinIndex
import Vendor.Whole.Dec13.ExchangeCoupling.ExchangeCoupling
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# At level 167, 83 plays the part that 691 plays at rank 16

Tom, 2026-12-14: "Put it all in". `RH.ExchangeCoupling` is the neighbour exchange on the rank-16 genus, two classes
(`E8 ⊕ E8`, `D16⁺`) whose Siegel mass carries 691. This module is the same walk on the genus of level 167: the 15 classes
of maximal orders of the quaternion algebra ramified at `{167, ∞}`, walked by the Brandt matrices `B₂(167)` and
`B₃(167)`. The mass there is `83/6`, and 83 does what 691 did.

Data, all already in the tree and not re-entered: `B₂ = RH.Thesis.Framework.Brandt.B167` and `B₃ = B3_167`
(`Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean`, Sage's `BrandtModule(167).hecke_matrix(q)`), the class weights
`w = RH.Thesis.BrandtData.eichlerWeights` (`w_i = |O_i^×|/2`: 2 at `j = 1728`, class 0; 3 at `j = 0`, class 11; 1 at the
other 13) and the integer photon `mass167 = 6/w` (`RH.Thesis.Ramanujan167`). The class ordering of `RH.FillM8.c167`, on
which `RH.FillM8.BrandtCert.Eisenstein.index167` proves the index 83 for `T₂`, is a relabelling of this one
(`c167_relabel`). New data here: only the two triangular elimination certificates `E2, R2, E3, R3` for the cusp
determinants, checked by the kernel.

* **Mass** (`eichler_mass`): `Σ 1/w_i = 13 + 1/2 + 1/3 = 83/6 = (167 − 1)/12`; `167 ≡ 11 (mod 12)`, so both `j = 0` and
  `j = 1728` are supersingular (`w_census`).
* **Stationary weights** (`pi167`, `pi167_sum`): `π_i = 6/(83 w_i) = mass167_i/83`, summing to 1.
* **Detailed balance is the chirality** (`detailed_balance_two/three`, `reciprocity_two/three`, `chiral_iff`,
  `chiral_two/three`): `π_i B_ij = π_j B_ji`, i.e. `B_ij w_j = B_ji w_i`. So an entry is asymmetric exactly when it joins
  two classes of different weight: the thesis's chiral entries `B₂[0,1] = 2 ≠ 1 = B₂[1,0]` (at `j = 1728`) and
  `B₂[11,2] = 3 ≠ 1 = B₂[2,11]` (at `j = 0`) are the reciprocity with `π ∝ 1/w`, nothing else. `B₂` has 4 asymmetric
  entries, `B₃` has 6, all at classes 0 and 11.
* **Vacuum** (`vacuum_two/three`, the tree's `b167_photon_eigenvector`, `b3_167_four_regular`): `B_q 1 = (q + 1) 1`;
  the photon `mass167` is the left eigenvector (`photon_two/three`); `B₂B₃ = B₃B₂` (`hecke_commute`).
* **The exchange** (`exchange`): `½ Σ_{i≠j} π_i B_ij/(q + 1)`, half the probability that one step changes class. With
  two classes it is `RH.ExchangeCoupling`'s one-way exchange `π_E b/N = π_E π_D (b + c)/N` (`exchange_two_classes`). It
  equals `½(1 − Σ π_i B_ii/(q + 1))`, one minus the self-loops over the vacuum (`exchange_eq_selfLoops`). Values:
  `38/83` at `q = 2` (`exchange_two`) and `75/166` at `q = 3` (`exchange_three`). A walk that mixes in one step has
  exchange `½(1 − Σ π_i²) = 3204/83²` (`exchange_of_mixed`, `mixedExchange_eq`); with two classes that is `π_E π_D`, the
  rank-16 limit `115830/691²` (`mixed_two_classes`).
* **83 against the cusp part** (`charpoly_eq_mul_cuspMat`, `cuspChar_eq_div`): for every matrix whose rows sum to `r`,
  `charpoly T = (X − r) · charpoly (cuspMat T)`, `cuspMat T` the action on the degree-zero vectors. At `x = q + 1`:
  `det(3 − T₂ | cusp) = 90387 = 3²·11²·83` and `det(4 − T₃ | cusp) = 12961363 = 19·83·8219` (`cusp_value_two/three`),
  83 exactly once in each (`cusp_two_83`, `cusp_three_83`). For **every** integer matrix with constant row sums `r` in
  detailed balance with `mass167` (every Brandt matrix of level 167 is one), 83 divides the cusp value at `r`
  (`eisenstein_dvd`), because the photon's cusp coordinates are an eigenvector modulo `Σ mass167 = 83`
  (`photon_cusp_congr`). That is Mazur's Eisenstein ideal at 167, the analogue of Ramanujan's `691 ∣ 1 + p¹¹ − τ(p)`
  (`RH.ExchangeCoupling.gap_dvd_691`). The lattice form of the `T₃` congruence extends
  `RH.FillM8.BrandtCert.Eisenstein.eisenstein_congruence167` (which is `T₂`): `eisenstein_congruence_three`.
* **The thesis's 8217** (`orbitB_value`, `cusp_two_eq_orbits`): `Q_b(3) = 8217 = 3²·11·83` (the tree's `Q12Mat`), and
  `det(3 − T₂ | cusp) = (3² + 3 − 1)·Q_b(3) = 11·8217`. So 8217 is the product over the 12 orbit-b modes, not the whole
  cusp part; the golden orbit-a factor contributes 11 and no 83. That `charpoly(cuspMat B₂) = (X² + X − 1)·Q_b` is read
  from Sage, not proved here.

| | rank 16 (`RH.ExchangeCoupling`) | level 167 (here) |
|---|---|---|
| classes, weights | 2: `E8 ⊕ E8`, `D16⁺`; `π ∝ 1/|Aut|` | 15: `w = 2, 3, 1 (×13)`; `π_i = 6/(83 w_i)` |
| mass | `691/277667181515243520000` (`mass_rank16`) | `83/6` (`eichler_mass`) |
| exchange at the first prime | `115830·45/(691·32895)` at `p = 2` (`coupling16_two_691`) | `38/83` at `q = 2` |
| at the second prime | `π_E π_D·7075840/7176640` at `p = 3` | `75/166` at `q = 3` |
| mixed / geometric limit | `π_E π_D = 115830/691²` (`piEpiD_eq_691`) | `½(1 − Σπ²) = 3204/83²` |
| the congruence | `691 ∣ (1+p+p²+p³)(1 + p¹¹ − τ(p))`, given Ramanujan's `691 ∣ 1 + p¹¹ − τ(p)` (`gap_dvd_691`) | `83 ∣ det((q+1) − T_q ∣ cusp)`, given rows summing to `q + 1` and balance with `mass167` (`eisenstein_dvd`) |
| at `p, q = 2` | `18225 + 12870 = 691·45` | `90387 = 3²·11²·83` |

`side_by_side` states the rows as one theorem. That the exchange tends to `3204/83²` as `q → ∞` (equidistribution of the
Hecke walk, from the Eichler–Deligne bound) is read, not proved: the module has `T₂` and `T₃` only.

Sources: `new-physics/thesis_final`, Chapter 5 §5.1.6 (`05_brandt_hamiltonian/chapter.md` lines 296–301, the weights
and `B D = D Bᵀ`), line 2224 (the self-loops `1, 2, 1` at classes `0, 12, 14`), §5.5.6 line 5461 (`Q_b(3) = 8217`);
Chapter 7 §7.4.1 (`07_mass_spectrum/chapter.md` lines 2501–2523) and Chapter 10 §10.5 (`10_sm_lagrangian/chapter.md`
lines 2552–2580), the chiral entries at `p ≡ 11 (mod 12)`. Mazur, *Modular curves and the Eisenstein ideal* (1977), for
the reading of 83.
-/

set_option autoImplicit false

namespace RH.Exchange167

open Matrix Polynomial
open RH.Thesis.Framework.Brandt (B167 B3_167 b167_photon_eigenvector b3_167_four_regular)
open RH.Thesis.BrandtData (eichlerWeights)
open RH.Thesis.Ramanujan167 (mass167)

/-! ## The classes, their weights and the mass -/

/-- The class weights `w_i = |O_i^×|/2` at level 167: the tree's `RH.Thesis.BrandtData.eichlerWeights`. -/
abbrev w : Fin 15 → ℤ := eichlerWeights

/-- `167 ≡ 11 (mod 12)`: `167 ≡ 3 (mod 4)` makes `j = 1728` supersingular, `167 ≡ 2 (mod 3)` makes `j = 0` so. -/
theorem p_mod : 167 % 12 = 11 ∧ 167 % 4 = 3 ∧ 167 % 3 = 2 := by norm_num

/-- **The weights**: `w = 2` at class 0 (`j = 1728`), `w = 3` at class 11 (`j = 0`), `w = 1` at the other 13. -/
theorem w_census :
    w 0 = 2 ∧ w 11 = 3 ∧ (Finset.univ.filter fun i => w i = 1).card = 13 ∧
      (Finset.univ.filter fun i => w i = 2).card = 1 ∧ (Finset.univ.filter fun i => w i = 3).card = 1 := by
  decide +kernel

theorem w_pos : ∀ i, 0 < w i := by decide +kernel

/-- The tree's integer photon is `6/w`. -/
theorem w_mul_mass : ∀ i, w i * mass167 i = 6 := by decide +kernel

theorem mass_sum : ∑ i, mass167 i = 83 := by decide +kernel

/-- **The Eichler mass**: `Σ 1/w_i = 83/6`. -/
theorem eichler_mass : ∑ i, (1 : ℚ) / w i = 83 / 6 := by
  simp [Fin.sum_univ_succ, w, eichlerWeights]
  norm_num

/-- The mass is `(p − 1)/12` at `p = 167`. -/
theorem eichler_mass_eq : ∑ i, (1 : ℚ) / w i = ((167 : ℚ) - 1) / 12 := by
  rw [eichler_mass]; norm_num

/-! ## The stationary weights -/

/-- The stationary weights of the walk: `π_i = 6/(83 w_i)`. -/
def pi167 (i : Fin 15) : ℚ := 6 / (83 * w i)

theorem pi167_eq_mass (i : Fin 15) : pi167 i = mass167 i / 83 := by
  have hw : (w i : ℚ) ≠ 0 := by exact_mod_cast (w_pos i).ne'
  have h : (w i : ℚ) * mass167 i = 6 := by exact_mod_cast w_mul_mass i
  unfold pi167
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hw) (by norm_num)]
  linear_combination (-83 : ℚ) * h

/-- **The weights sum to 1.** -/
theorem pi167_sum : ∑ i, pi167 i = 1 := by
  simp_rw [pi167_eq_mass]
  rw [← Finset.sum_div]
  have h : (∑ i, (mass167 i : ℚ)) = 83 := by exact_mod_cast mass_sum
  rw [h]; norm_num

/-! ## Vacuum, photon, commuting -/

theorem rowsum_two : ∀ i, ∑ j, B167 i j = 3 := by decide +kernel

theorem rowsum_three : ∀ i, ∑ j, B3_167 i j = 4 := by decide +kernel

/-- **The vacuum at `q = 2`**: `B₂ 1 = 3·1` (the tree's `b167_photon_eigenvector`). -/
theorem vacuum_two : B167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 3 := b167_photon_eigenvector

/-- **The vacuum at `q = 3`**: `B₃ 1 = 4·1` (the tree's `b3_167_four_regular`). -/
theorem vacuum_three : B3_167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 4 := b3_167_four_regular

/-- The photon `mass167` is the left eigenvector: `mass167 B₂ = 3·mass167`. -/
theorem photon_two : mass167 ᵥ* B167 = (3 : ℤ) • mass167 := by decide +kernel

theorem photon_three : mass167 ᵥ* B3_167 = (4 : ℤ) • mass167 := by decide +kernel

/-- `B₂` and `B₃` commute: the two matrices are Hecke operators on the same ordering of the classes. -/
theorem hecke_commute : B167 * B3_167 = B3_167 * B167 := by decide +kernel

/-- The relabelling taking this ordering of the classes to that of `RH.FillM8.c167`. -/
def σ : Fin 15 → Fin 15 := ![4, 6, 5, 8, 11, 3, 14, 12, 13, 7, 1, 0, 9, 2, 10]

/-- **The tree's two orderings agree**: `RH.FillM8.c167`, on which `RH.FillM8.BrandtCert.Eisenstein.index167` proves the
index 83, is `B₂(167)` with its classes relabelled by `σ`, and its masses are `mass167`. -/
theorem c167_relabel :
    Function.Injective σ ∧ (∀ i j, RH.FillM8.c167.B (σ i) (σ j) = B167 i j) ∧
      ∀ i, RH.FillM8.c167.mass (σ i) = mass167 i := by
  have hB : ∀ i j, RH.FillM8.c167.B (σ i) (σ j) - B167 i j = 0 := by decide +kernel
  have hm : ∀ i, RH.FillM8.c167.mass (σ i) - mass167 i = 0 := by decide +kernel
  have hσ : Function.Injective σ := by decide +kernel
  exact ⟨hσ, fun i j => sub_eq_zero.mp (hB i j), fun i => sub_eq_zero.mp (hm i)⟩

/-! ## Detailed balance is the chirality -/

/-- **Reciprocity at `q = 2`** (thesis §5.1.6): `B_ij w_j = B_ji w_i`. -/
theorem reciprocity_two : ∀ i j, B167 i j * w j = B167 j i * w i := by decide +kernel

/-- **Reciprocity at `q = 3`.** -/
theorem reciprocity_three : ∀ i j, B3_167 i j * w j = B3_167 j i * w i := by decide +kernel

theorem photon_balance_two : ∀ i j, mass167 i * B167 i j = mass167 j * B167 j i := by decide +kernel

theorem photon_balance_three : ∀ i j, mass167 i * B3_167 i j = mass167 j * B3_167 j i := by decide +kernel

theorem detailed_balance_of {T : Matrix (Fin 15) (Fin 15) ℤ}
    (h : ∀ i j, mass167 i * T i j = mass167 j * T j i) (i j : Fin 15) :
    pi167 i * T i j = pi167 j * T j i := by
  rw [pi167_eq_mass, pi167_eq_mass, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  exact_mod_cast h i j

/-- **Detailed balance at `q = 2`**: `π_i B_ij = π_j B_ji`. -/
theorem detailed_balance_two (i j : Fin 15) : pi167 i * B167 i j = pi167 j * B167 j i :=
  detailed_balance_of photon_balance_two i j

/-- **Detailed balance at `q = 3`.** -/
theorem detailed_balance_three (i j : Fin 15) : pi167 i * B3_167 i j = pi167 j * B3_167 j i :=
  detailed_balance_of photon_balance_three i j

/-- **The chirality is the reciprocity**: for a matrix with `T_ij w_j = T_ji w_i`, an entry is asymmetric exactly when it
is nonzero and joins two classes of different weight. -/
theorem chiral_iff {T : Matrix (Fin 15) (Fin 15) ℤ} (hrec : ∀ i j, T i j * w j = T j i * w i) (i j : Fin 15) :
    T i j ≠ T j i ↔ T i j ≠ 0 ∧ w i ≠ w j := by
  have hwi := w_pos i
  have hwj := w_pos j
  have h := hrec i j
  constructor
  · intro hne
    refine ⟨fun h0 => hne ?_, fun hw => hne ?_⟩
    · rw [h0, zero_mul] at h
      rw [h0]
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1.symm
      · exact absurd h1 hwi.ne'
    · rw [hw] at h
      exact mul_right_cancel₀ hwj.ne' h
  · rintro ⟨h0, hw⟩ heq
    rw [heq] at h h0
    exact hw (mul_left_cancel₀ h0 h).symm

/-- So the asymmetric entries sit at the classes of weight 2 and 3. -/
theorem chiral_at_heavy {T : Matrix (Fin 15) (Fin 15) ℤ} (hrec : ∀ i j, T i j * w j = T j i * w i) (i j : Fin 15)
    (h : T i j ≠ T j i) : w i ≠ 1 ∨ w j ≠ 1 := by
  rcases eq_or_ne (w i) 1 with hi | hi
  · rcases eq_or_ne (w j) 1 with hj | hj
    · exact absurd (hi.trans hj.symm) ((chiral_iff hrec i j).mp h).2
    · exact Or.inr hj
  · exact Or.inl hi

/-- **The chiral entries of `B₂(167)`**: exactly `(0,1), (1,0), (2,11), (11,2)`, the thesis's 4 (Chapter 10 §10.5). -/
theorem chiral_two : ∀ i j, B167 i j ≠ B167 j i ↔
    (i, j) ∈ ({(0, 1), (1, 0), (2, 11), (11, 2)} : Finset (Fin 15 × Fin 15)) := by
  have h : ∀ i j, B167 i j - B167 j i ≠ 0 ↔
      (i, j) ∈ ({(0, 1), (1, 0), (2, 11), (11, 2)} : Finset (Fin 15 × Fin 15)) := by
    decide +kernel
  exact fun i j => by rw [← h i j, ne_eq, ne_eq, sub_eq_zero]

/-- **The chiral entries of `B₃(167)`**: exactly `(0,5), (5,0), (0,10), (10,0), (11,13), (13,11)`. -/
theorem chiral_three : ∀ i j, B3_167 i j ≠ B3_167 j i ↔
    (i, j) ∈ ({(0, 5), (5, 0), (0, 10), (10, 0), (11, 13), (13, 11)} : Finset (Fin 15 × Fin 15)) := by
  have h : ∀ i j, B3_167 i j - B3_167 j i ≠ 0 ↔
      (i, j) ∈ ({(0, 5), (5, 0), (0, 10), (10, 0), (11, 13), (13, 11)} : Finset (Fin 15 × Fin 15)) := by
    decide +kernel
  exact fun i j => by rw [← h i j, ne_eq, ne_eq, sub_eq_zero]

/-! ## The exchange -/

/-- The one-way exchange of the walk `T/r` at the weights `π`: `½ Σ_{i≠j} π_i T_ij / r`, half the probability that one
step changes class. -/
def exchange {K : Type*} [Field K] {n : ℕ} (π : Fin n → K) (T : Matrix (Fin n) (Fin n) K) (r : K) : K :=
  (1 / 2) * ∑ i, ∑ j, if i = j then 0 else π i * T i j / r

/-- With two classes in detailed balance the exchange is `π_0 T_01 / r`. -/
theorem exchange_fin_two {K : Type*} [Field K] [CharZero K] (π : Fin 2 → K) (T : Matrix (Fin 2) (Fin 2) K) (r : K)
    (hdb : π 0 * T 0 1 = π 1 * T 1 0) : exchange π T r = π 0 * T 0 1 / r := by
  simp only [exchange, Fin.sum_univ_two, Fin.isValue, if_true]
  simp only [show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 0) = False by decide, if_false,
    zero_add, add_zero]
  rw [← hdb]
  ring

/-- **The rank-16 exchange is this one with two classes**: at `π = (m_E, m_D)/(m_E + m_D)` and the walk
`[[N − b, b], [c, N − c]]` it is `RH.ExchangeCoupling`'s coupling `π_E π_D (b + c)/N`. -/
theorem exchange_two_classes {mE mD b c N : ℝ} (hE : 0 < mE) (hD : 0 < mD) (hrec : b * mE = c * mD) (hN : N ≠ 0) :
    exchange ![mE / (mE + mD), mD / (mE + mD)] !![N - b, b; c, N - c] N =
      mE / (mE + mD) * (mD / (mE + mD)) * (b + c) / N := by
  rw [exchange_fin_two]
  · exact RH.ExchangeCoupling.coupling_eq hE hD hrec hN
  · exact RH.ExchangeCoupling.detailed_balance hE hD hrec

/-- **The exchange is one minus the self-loops over the vacuum**: if every row sums to `r ≠ 0` and `Σ π = 1`, the
exchange is `½(1 − Σ π_i T_ii / r)`. -/
theorem exchange_eq_selfLoops {K : Type*} [Field K] {n : ℕ} (π : Fin n → K) (T : Matrix (Fin n) (Fin n) K) (r : K)
    (hr : ∀ i, ∑ j, T i j = r) (hπ : ∑ i, π i = 1) (hr0 : r ≠ 0) :
    exchange π T r = (1 / 2) * (1 - (∑ i, π i * T i i) / r) := by
  have hrow : ∀ i, ∑ j, (if i = j then (0 : K) else π i * T i j / r) = π i - π i * T i i / r := by
    intro i
    have e : ∀ j, (if i = j then (0 : K) else π i * T i j / r) =
        π i * T i j / r - if i = j then π i * T i j / r else 0 := by
      intro j; split_ifs <;> simp
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← Finset.sum_div, ← Finset.mul_sum,
      hr i, mul_div_cancel_right₀ _ hr0]
  unfold exchange
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_sub_distrib, hπ, Finset.sum_div]

/-- A walk that mixes in one step (`T_ii = r π_i`) has exchange `½(1 − Σ π_i²)`. -/
theorem exchange_of_mixed {K : Type*} [Field K] {n : ℕ} (π : Fin n → K) (T : Matrix (Fin n) (Fin n) K) (r : K)
    (hr : ∀ i, ∑ j, T i j = r) (hπ : ∑ i, π i = 1) (hr0 : r ≠ 0) (hmix : ∀ i, T i i = r * π i) :
    exchange π T r = (1 / 2) * (1 - ∑ i, π i ^ 2) := by
  rw [exchange_eq_selfLoops π T r hr hπ hr0, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmix i]
  field_simp

/-- With two classes, `½(1 − π_E² − π_D²) = π_E π_D`: the mixed exchange is the rank-16 geometric limit. -/
theorem mixed_two_classes {K : Type*} [Field K] [CharZero K] (a b : K) (h : a + b = 1) :
    (1 / 2) * (1 - (a ^ 2 + b ^ 2)) = a * b := by
  linear_combination (-(1 / 2) * (1 + a + b)) * h

/-- `B₂(167)` over `ℚ`. -/
abbrev B2Q : Matrix (Fin 15) (Fin 15) ℚ := B167.map (Int.cast : ℤ → ℚ)

/-- `B₃(167)` over `ℚ`. -/
abbrev B3Q : Matrix (Fin 15) (Fin 15) ℚ := B3_167.map (Int.cast : ℤ → ℚ)

/-- The self-loops of `B₂` weighted by the photon: `3·1 + 6·2 + 6·1 = 21` (loops `1, 2, 1` at classes `0, 12, 14`). -/
theorem selfLoops_two : ∑ i, mass167 i * B167 i i = 21 := by decide +kernel

/-- The self-loops of `B₃`: `6·1 + 6·2 + 2·1 + 6·2 = 32` (loops `1, 2, 1, 2` at classes `2, 3, 11, 14`). -/
theorem selfLoops_three : ∑ i, mass167 i * B3_167 i i = 32 := by decide +kernel

theorem selfLoops_cast (T : Matrix (Fin 15) (Fin 15) ℤ) :
    ∑ i, pi167 i * (T.map (Int.cast : ℤ → ℚ)) i i = ((∑ i, mass167 i * T i i : ℤ) : ℚ) / 83 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pi167_eq_mass, Matrix.map_apply]
  ring

/-- **The exchange at `q = 2` is `38/83`.** -/
theorem exchange_two : exchange pi167 B2Q 3 = 38 / 83 := by
  rw [exchange_eq_selfLoops pi167 B2Q 3 (fun i => by simp only [B2Q, Matrix.map_apply]; exact_mod_cast rowsum_two i)
    pi167_sum (by norm_num), selfLoops_cast, selfLoops_two]
  norm_num

/-- **The exchange at `q = 3` is `75/166`.** -/
theorem exchange_three : exchange pi167 B3Q 4 = 75 / 166 := by
  rw [exchange_eq_selfLoops pi167 B3Q 4 (fun i => by simp only [B3Q, Matrix.map_apply]; exact_mod_cast rowsum_three i)
    pi167_sum (by norm_num), selfLoops_cast, selfLoops_three]
  norm_num

/-- The exchange of a walk on the 15 classes that mixes in one step. -/
def mixedExchange : ℚ := (1 / 2) * (1 - ∑ i, pi167 i ^ 2)

theorem mass_sq_sum : ∑ i, mass167 i ^ 2 = 481 := by decide +kernel

/-- **The mixed exchange at level 167 is `3204/83²`** (`3204 = 2²·3²·89`). -/
theorem mixedExchange_eq : mixedExchange = 3204 / 83 ^ 2 := by
  have h : ∑ i, pi167 i ^ 2 = ((∑ i, mass167 i ^ 2 : ℤ) : ℚ) / 83 ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pi167_eq_mass, div_pow]
  unfold mixedExchange
  rw [h, mass_sq_sum]
  norm_num

/-! ## The cusp part -/

section Cusp

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix of `x ↦ x T` on the basis `e_k − e_last` (`k < n`) of the degree-zero vectors, for `T` with constant row
sums (`cuspMat_spec`). -/
def cuspMat (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => T i.castSucc k.castSucc - T (Fin.last n) k.castSucc

theorem cuspMat_apply (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i k : Fin n) :
    cuspMat T i k = T i.castSucc k.castSucc - T (Fin.last n) k.castSucc := rfl

/-- If every row of `A` sums to `s`, then `det A = s · det (cuspMat A)`. -/
theorem det_eq_mul_det_cuspMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : R) (hs : ∀ i, ∑ j, A i j = s) :
    A.det = s * (cuspMat A).det := by
  classical
  set A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => if i = Fin.last n then A i j else A i j - A (Fin.last n) j with hA₁
  have h1 : A.det = A₁.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = Fin.last n then 0 else 1)
      (Fin.last n) (by simp) fun i j => ?_
    by_cases hi : i = Fin.last n
    · simp [hA₁, hi]
    · simp [hA₁, hi]
  set Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => if j = Fin.last n then 1 else if i = j then 1 else 0 with hQdef
  have hQ : Q.det = 1 := by
    have hup : Q.IsUpperTriangular := by
      intro i j hij
      have hj : j ≠ Fin.last n := Fin.ne_last_of_lt hij
      have hij' : i ≠ j := (ne_of_lt hij).symm
      simp [hQdef, hj, hij']
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Finset.prod_eq_one fun i _ => by simp [hQdef]
  have h2 : A₁.det = (A₁ * Q).det := by rw [Matrix.det_mul, hQ, mul_one]
  have hlast : ∀ i, (A₁ * Q) i (Fin.last n) = if i = Fin.last n then s else 0 := by
    intro i
    rw [Matrix.mul_apply]
    simp only [hQdef, Matrix.of_apply, if_true, mul_one]
    by_cases hi : i = Fin.last n
    · simp [hA₁, hi, hs]
    · simp [hA₁, hi, Finset.sum_sub_distrib, hs]
  have hcs : ∀ i k : Fin n, (A₁ * Q) i.castSucc k.castSucc = cuspMat A i k := by
    intro i k
    rw [Matrix.mul_apply]
    simp [hQdef, hA₁, Fin.castSucc_ne_last, cuspMat]
  have hsub : (A₁ * Q).submatrix Fin.castSucc Fin.castSucc = cuspMat A := by
    ext i k; exact hcs i k
  rw [h1, h2, Matrix.det_succ_column (A₁ * Q) (Fin.last n), Fin.sum_univ_castSucc]
  simp only [hlast, Fin.castSucc_ne_last, if_false, if_true, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.succAbove_last, hsub]
  rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **The cusp factor of the characteristic polynomial**: if every row of `T` sums to `r`,
`charpoly T = (X − r) · charpoly (cuspMat T)`. -/
theorem charpoly_eq_mul_cuspMat (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : R) (hr : ∀ i, ∑ j, T i j = r) :
    T.charpoly = (X - C r) * (cuspMat T).charpoly := by
  have hsum : ∀ i, ∑ j, charmatrix T i j = X - C r := by
    intro i
    simp only [Matrix.charmatrix_apply, Finset.sum_sub_distrib, Matrix.diagonal_apply, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, ← map_sum, hr]
  have hcusp : cuspMat (charmatrix T) = charmatrix (cuspMat T) := by
    refine Matrix.ext fun i k => ?_
    have hk : Fin.last n ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
    by_cases hik : i = k
    · subst hik
      simp only [cuspMat_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply, hk, if_true, if_false, map_sub]
      ring
    · have hik' : i.castSucc ≠ k.castSucc := fun h => hik (Fin.castSucc_injective _ h)
      simp only [cuspMat_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply, hk, hik, hik', if_false, map_sub]
      ring
  unfold Matrix.charpoly
  rw [det_eq_mul_det_cuspMat (charmatrix T) (X - C r) hsum, hcusp]

/-- The cuspidal characteristic polynomial, `charpoly T / (X − r)`, is `charpoly (cuspMat T)`. -/
theorem cuspChar_eq_div (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : R) (hr : ∀ i, ∑ j, T i j = r) :
    T.charpoly /ₘ (X - C r) = (cuspMat T).charpoly := by
  rw [charpoly_eq_mul_cuspMat T r hr, mul_divByMonic_cancel_left _ (monic_X_sub_C r)]

/-- `cuspMat T` is the action `x ↦ x T` on the degree-zero vectors, in the basis `e_k − e_last`. -/
theorem cuspMat_spec (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : R) (hr : ∀ i, ∑ j, T i j = r) (i : Fin n) :
    (Pi.single i.castSucc 1 - Pi.single (Fin.last n) 1 : Fin (n + 1) → R) ᵥ* T =
      ∑ k, cuspMat T i k • (Pi.single k.castSucc 1 - Pi.single (Fin.last n) 1 : Fin (n + 1) → R) := by
  rw [Matrix.sub_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul]
  funext j
  simp only [Pi.sub_apply, Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  have hne : ∀ x : Fin n, (Fin.last n = x.castSucc) ↔ False := fun x => iff_false_intro (Fin.castSucc_ne_last x).symm
  have hne' : ∀ x : Fin n, (x.castSucc = Fin.last n) ↔ False := fun x => iff_false_intro (Fin.castSucc_ne_last x)
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · have h1 := hr i.castSucc
    have h2 := hr (Fin.last n)
    rw [Fin.sum_univ_castSucc] at h1 h2
    simp only [Pi.single_apply, hne, if_false, if_true, mul_zero, mul_one, Finset.sum_const_zero, zero_sub,
      cuspMat_apply, Finset.sum_sub_distrib]
    linear_combination h1 - h2
  · simp only [Pi.single_apply, Fin.castSucc_inj, hne', if_false, mul_zero, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_zero, cuspMat_apply, Finset.sum_const_zero]

end Cusp

/-! ### The photon is an eigenvector modulo 83 on the cusp lattice -/

/-- **The Eisenstein congruence in cusp coordinates**: if the rows of `T` sum to `r` and `m` is in detailed balance with
`T`, the cusp coordinates `(m_k)_{k < n}` of the photon satisfy `m (r − cuspMat T) = (Σ m) · (last row of T)`. -/
theorem photon_cusp_congr {n : ℕ} (m : Fin (n + 1) → ℤ) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (r : ℤ)
    (hr : ∀ i, ∑ j, T i j = r) (hbal : ∀ i j, m i * T i j = m j * T j i) :
    (fun k : Fin n => m k.castSucc) ᵥ* (Matrix.scalar (Fin n) r - cuspMat T) =
      (∑ i, m i) • fun k => T (Fin.last n) k.castSucc := by
  funext j
  have hphot : ∑ i, m i * T i j.castSucc = m j.castSucc * r := by
    rw [← hr j.castSucc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hbal i j.castSucc
  rw [Fin.sum_univ_castSucc] at hphot
  have e1 : ∑ k : Fin n, m k.castSucc * (Matrix.scalar (Fin n) r) k j = m j.castSucc * r := by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  have e2 : ∑ k : Fin n, m k.castSucc * cuspMat T k j =
      ∑ k : Fin n, m k.castSucc * T k.castSucc j.castSucc - (∑ k : Fin n, m k.castSucc) * T (Fin.last n) j.castSucc := by
    simp only [cuspMat_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have e3 : ∑ i, m i = ∑ k : Fin n, m k.castSucc + m (Fin.last n) := Fin.sum_univ_castSucc m
  have hl : ((fun k : Fin n => m k.castSucc) ᵥ* (Matrix.scalar (Fin n) r - cuspMat T)) j =
      ∑ k : Fin n, m k.castSucc * (Matrix.scalar (Fin n) r) k j - ∑ k : Fin n, m k.castSucc * cuspMat T k j := by
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hl, e1, e2, Pi.smul_apply, smul_eq_mul, e3]
  linear_combination (-1 : ℤ) * hphot

/-- **83 divides the cusp value at every Brandt operator of level 167**: for every integer matrix `T` whose rows sum to
`r` and which is in detailed balance with `mass167` (as every `B_q(167)` is, with `r = q + 1`), `83` divides the cuspidal
characteristic polynomial of `T` at `r`, `det(r − T | cusp)`. Mazur's Eisenstein ideal at 167; the analogue of
`RH.ExchangeCoupling.gap_dvd_691`. -/
theorem eisenstein_dvd (T : Matrix (Fin 15) (Fin 15) ℤ) (r : ℤ) (hr : ∀ i, ∑ j, T i j = r)
    (hbal : ∀ i j, mass167 i * T i j = mass167 j * T j i) : (83 : ℤ) ∣ (cuspMat T).charpoly.eval r := by
  have : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  rw [Matrix.eval_charpoly]
  have hc := photon_cusp_congr mass167 T r hr hbal
  rw [mass_sum] at hc
  set M := Matrix.scalar (Fin 14) r - cuspMat T with hM
  set φ : ℤ →+* ZMod 83 := Int.castRingHom (ZMod 83) with hφ
  have key : (φ.mapMatrix M).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun k => φ (mass167 k.castSucc), ?_, ?_⟩
    · intro h
      have h1 := congrFun h 1
      have h6 : mass167 (Fin.castSucc 1 : Fin 15) = 6 := by decide +kernel
      simp only [Pi.zero_apply, h6, hφ, eq_intCast] at h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      norm_num at h1
    · funext j
      have h := congrArg φ (congrFun hc j)
      rw [RingHom.map_vecMul] at h
      have h83 : φ 83 = 0 := by
        rw [hφ, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
      simpa [Pi.smul_apply, smul_eq_mul, map_mul, h83, Function.comp_def] using h
  have hdet : ((M.det : ℤ) : ZMod 83) = 0 := by
    rw [← key, ← RingHom.map_det, hφ, eq_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 83).mp hdet

/-! ### The values at `q = 2` and `q = 3` -/

/-- The elimination certificate for `3 − T₂ | cusp`: `E2` lower triangular, `E2 (3 − cuspMat B₂) = R2` upper
triangular. -/
def E2 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 6, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 6, 2, 10, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 6, 2, 10, 24, 62, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 6, 2, 10, 6, 8, 18, 0, 0, 0, 0, 0, 0, 0;
    3, 6, 2, 10, 6, 8, 18, 36, 0, 0, 0, 0, 0, 0;
    33, 66, 22, 110, 156, 88, 108, 126, 270, 0, 0, 0, 0, 0;
    21, 42, 62, 22, 12, 8, 12, 6, 6, 144, 0, 0, 0, 0;
    53, 106, 86, 126, 136, 214, 136, 68, 68, 152, 370, 0, 0, 0;
    865, 1730, 2938, 522, -82, -727, -82, -41, -41, 307, -2017, 2259, 0, 0;
    179, 358, 750, -34, -230, -541, -230, -115, -115, 1142, -1163, 250, 3839, 0;
    -7, -14, -180, 152, 235, -14, 235, 567, 567, -346, -512, -60, -346, 899]

def R2 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1;
    0, 4, -2, -2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3;
    0, 0, 10, -2, 0, 0, 0, 0, 0, -4, 7, -4, 0, 7;
    0, 0, 0, 24, -10, 0, -10, 0, 0, -2, 21, -2, 0, 21;
    0, 0, 0, 0, 62, -24, -10, 0, -24, -2, 45, -2, 0, 45;
    0, 0, 0, 0, 0, 162, -72, 0, -24, -2, 45, -2, 0, 107;
    0, 0, 0, 0, 0, 0, 36, -18, -6, -2, 45, -2, 0, 53;
    0, 0, 0, 0, 0, 0, 0, 90, -42, -2, 81, -2, 0, 53;
    0, 0, 0, 0, 0, 0, 0, 0, 528, -22, 891, -22, 0, 583;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 370, 183, -62, -144, 323;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2259, -86, -152, 1379;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3839, -307, 5713;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2697, 4320;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2739]

/-- The elimination certificate for `4 − T₃ | cusp`. -/
def E3 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -3, -4, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -5, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, -4, -5, 0, -1, 20, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -5, 0, 4, 0, 15, 0, 0, 0, 0, 0, 0, 0;
    55, -199, -50, 0, 139, 220, -15, 770, 0, 0, 0, 0, 0, 0;
    1045, -3781, -950, 0, -130, 4180, 2486, 775, 13855, 0, 0, 0, 0, 0;
    41, -77, -394, 0, 70, 164, 70, 287, 287, 1308, 0, 0, 0, 0;
    1342, -1019, -1463, 0, -365, 633, -365, -76, -76, 891, 4735, 0, 0, 0;
    -64, -359, -434, 0, -207, -163, -207, -262, -262, -244, -93, 3073, 0, 0;
    331, -1182, -2214, 2195, 1050, 1234, 1050, -58, -58, -302, 90, 0, 4390, 0;
    70964, -182353, -240370, 265847, -80097, -85, -80097, -84330, -84330, -16768, 283941, 168434, 26392, 505302]

def R3 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![4, 1, 1, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0;
    0, 5, 1, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 19, 0, 1, 0, 1, -5, -5, 1, 0, 0, 0, 0;
    0, 0, 0, 38, 3, 0, 3, 4, 4, 3, 0, 0, -19, -19;
    0, 0, 0, 0, 75, 0, -20, -14, 5, -1, 0, 0, -19, 0;
    0, 0, 0, 0, 0, 70, 5, -14, -15, 4, -10, 0, -19, 0;
    0, 0, 0, 0, 0, 0, 55, 1, -10, -1, 0, 0, -19, 0;
    0, 0, 0, 0, 0, 0, 0, 2771, -155, -571, -110, 0, -344, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 49704, -10849, -2090, 0, -6536, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4735, -1390, 0, -304, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15365, 0, 97, -9470;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9219, 577, -9033;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12031, -2375;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 682177]

/-- The determinant from a triangular certificate `E M = R`. -/
theorem det_of_cert {M E R : Matrix (Fin 14) (Fin 14) ℤ} (hEM : E * M = R)
    (hE : ∀ i j : Fin 14, (if i < j then E i j else 0) = 0) (hR : ∀ i j : Fin 14, (if j < i then R i j else 0) = 0) :
    (∏ i, E i i) * M.det = ∏ i, R i i := by
  have hlow : E.IsLowerTriangular := fun i j h => by
    have := hE i j
    rwa [if_pos (OrderDual.toDual_lt_toDual.mp h)] at this
  have hup : R.IsUpperTriangular := fun i j h => by
    have := hR i j
    rwa [if_pos (show j < i from h)] at this
  rw [← Matrix.det_of_isLowerTriangular E hlow, ← Matrix.det_of_isUpperTriangular hup, ← hEM, Matrix.det_mul]

theorem cert_two : E2 * (Matrix.scalar (Fin 14) (3 : ℤ) - cuspMat B167) = R2 := by decide +kernel

theorem cert_three : E3 * (Matrix.scalar (Fin 14) (4 : ℤ) - cuspMat B3_167) = R3 := by decide +kernel

/-- **`det(3 − T₂ | cusp) = 90387`.** -/
theorem det_cusp_two : (Matrix.scalar (Fin 14) (3 : ℤ) - cuspMat B167).det = 90387 := by
  have hE : ∏ i, E2 i i = 8651470657627530805248000 := by decide +kernel
  have hR : ∏ i, R2 i i = 781980478330979626893950976000 := by decide +kernel
  have h := det_of_cert cert_two (by decide +kernel) (by decide +kernel)
  rw [hE, hR] at h
  exact mul_left_cancel₀ (by norm_num : (8651470657627530805248000 : ℤ) ≠ 0) (h.trans (by norm_num))

/-- **`det(4 − T₃ | cusp) = 12961363`.** -/
theorem det_cusp_three : (Matrix.scalar (Fin 14) (4 : ℤ) - cuspMat B3_167).det = 12961363 := by
  have hE : ∏ i, E3 i i = 243894238583875109558981730000000 := by decide +kernel
  have hR : ∏ i, R3 i i = 3161201759894211241658732112897990000000 := by decide +kernel
  have h := det_of_cert cert_three (by decide +kernel) (by decide +kernel)
  rw [hE, hR] at h
  exact mul_left_cancel₀ (by norm_num : (243894238583875109558981730000000 : ℤ) ≠ 0) (h.trans (by norm_num))

/-- The cuspidal characteristic polynomial of `B₂(167)`: `charpoly B₂ / (X − 3) = charpoly (cuspMat B₂)`. -/
theorem cuspChar_two : B167.charpoly /ₘ (X - C 3) = (cuspMat B167).charpoly := cuspChar_eq_div B167 3 rowsum_two

theorem cuspChar_three : B3_167.charpoly /ₘ (X - C 4) = (cuspMat B3_167).charpoly :=
  cuspChar_eq_div B3_167 4 rowsum_three

/-- **The cuspidal characteristic polynomial of `B₂(167)` at `3` is `90387`.** -/
theorem cusp_value_two : (B167.charpoly /ₘ (X - C 3)).eval 3 = 90387 := by
  rw [cuspChar_two, Matrix.eval_charpoly, det_cusp_two]

/-- **The cuspidal characteristic polynomial of `B₃(167)` at `4` is `12961363`.** -/
theorem cusp_value_three : (B3_167.charpoly /ₘ (X - C 4)).eval 4 = 12961363 := by
  rw [cuspChar_three, Matrix.eval_charpoly, det_cusp_three]

/-- **83 exactly once at `q = 2`**: `90387 = 3²·11²·83`. -/
theorem cusp_two_83 : (90387 : ℤ) = 3 ^ 2 * 11 ^ 2 * 83 ∧ (83 : ℤ) ∣ 90387 ∧ ¬ (83 ^ 2 : ℤ) ∣ 90387 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-- **83 exactly once at `q = 3`**: `12961363 = 19·83·8219`. -/
theorem cusp_three_83 : (12961363 : ℤ) = 19 * 83 * 8219 ∧ (83 : ℤ) ∣ 12961363 ∧ ¬ (83 ^ 2 : ℤ) ∣ 12961363 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-- The general theorem at `q = 2` (agrees with `cusp_value_two`). -/
theorem eisenstein_dvd_two : (83 : ℤ) ∣ (cuspMat B167).charpoly.eval 3 :=
  eisenstein_dvd B167 3 rowsum_two photon_balance_two

/-- The general theorem at `q = 3`. -/
theorem eisenstein_dvd_three : (83 : ℤ) ∣ (cuspMat B3_167).charpoly.eval 4 :=
  eisenstein_dvd B3_167 4 rowsum_three photon_balance_three

/-- **The thesis's `Q_b(3) = 8217`** (the tree's `Q12Mat` at `3`), `= 3²·11·83`. -/
theorem orbitB_value : RH.Thesis.RicciBrandt167.Q12Mat (3 : ℤ) = 8217 ∧ (8217 : ℤ) = 3 ^ 2 * 11 * 83 := by
  refine ⟨?_, by norm_num⟩
  unfold RH.Thesis.RicciBrandt167.Q12Mat
  norm_num

/-- **The cusp value is the orbit-a value times the orbit-b value**: `90387 = (3² + 3 − 1)·Q_b(3) = 11·8217`. -/
theorem cusp_two_eq_orbits : (cuspMat B167).charpoly.eval 3 = (3 ^ 2 + 3 - 1) * RH.Thesis.RicciBrandt167.Q12Mat (3 : ℤ) := by
  rw [Matrix.eval_charpoly, det_cusp_two, orbitB_value.1]
  norm_num

/-! ### The `T₃` congruence in the language of `RH.FillM8.BrandtCert.Eisenstein` -/

/-- The congruence vector `83 e₀ − v`, `v = mass167` the photon. -/
def congrVec : Fin 15 → ℤ := (83 : ℤ) • Pi.single 0 1 - mass167

/-- **The Eisenstein congruence for `T₃` at level 167**: `w = 83 e₀ − v` lies in the cusp lattice, `w B₃ − 4 w = 83 u`
with `u` in the cusp lattice, and no `r ≠ ±1` dividing 83 divides `w`. The `T₂` case is
`RH.FillM8.BrandtCert.Eisenstein.eisenstein_congruence167` (in the ordering of `RH.FillM8.c167`, `c167_relabel`). -/
theorem eisenstein_congruence_three :
    congrVec ∈ (RH.FillM8.BrandtCert.Eisenstein.cusp : AddSubgroup (Fin 15 → ℤ)) ∧
    (∃ u ∈ (RH.FillM8.BrandtCert.Eisenstein.cusp : AddSubgroup (Fin 15 → ℤ)),
      congrVec ᵥ* B3_167 - (4 : ℤ) • congrVec = (83 : ℤ) • u) ∧
    ∀ r : ℤ, r ∣ 83 → (∀ i, r ∣ congrVec i) → IsUnit r := by
  refine ⟨?_, ⟨Pi.single 0 1 ᵥ* B3_167 - (4 : ℤ) • Pi.single 0 1, ?_, ?_⟩, ?_⟩
  · rw [RH.FillM8.BrandtCert.Eisenstein.mem_cusp, RH.FillM8.BrandtCert.Eisenstein.deg_apply]
    decide +kernel
  · rw [RH.FillM8.BrandtCert.Eisenstein.mem_cusp, RH.FillM8.BrandtCert.Eisenstein.deg_apply]
    decide +kernel
  · decide +kernel
  · intro r h83 hw
    have h1 := hw 1
    have e : (-14) * congrVec 1 + (-1) * 83 = 1 := by decide +kernel
    have : r ∣ (-14) * congrVec 1 + (-1) * 83 := dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h83 _)
    rw [e] at this
    exact isUnit_of_dvd_one this

/-! ## Side by side with rank 16 -/

/-- **691 at rank 16, 83 at level 167**: the masses, the mixed (geometric) exchange, the exchange at the first prime,
and the congruence at every prime. -/
theorem side_by_side :
    (1 / RH.ExchangeCoupling.autE + 1 / RH.ExchangeCoupling.autD = 691 / 277667181515243520000 ∧
      ∑ i, (1 : ℚ) / w i = 83 / 6) ∧
    (RH.ExchangeCoupling.piEpiD = 115830 / 691 ^ 2 ∧ mixedExchange = 3204 / 83 ^ 2) ∧
    (RH.ExchangeCoupling.coupling16 2 (-24) = 115830 * 45 / (691 * 32895) ∧ exchange pi167 B2Q 3 = 38 / 83) ∧
    ((∀ p τ : ℤ, (691 : ℤ) ∣ 1 + p ^ 11 - τ → (691 : ℤ) ∣ (1 + p + p ^ 2 + p ^ 3) * (1 + p ^ 11 - τ)) ∧
      ∀ (T : Matrix (Fin 15) (Fin 15) ℤ) (r : ℤ), (∀ i, ∑ j, T i j = r) →
        (∀ i j, mass167 i * T i j = mass167 j * T j i) → (83 : ℤ) ∣ (cuspMat T).charpoly.eval r) :=
  ⟨⟨RH.ExchangeCoupling.mass_rank16, eichler_mass⟩, ⟨RH.ExchangeCoupling.piEpiD_eq_691, mixedExchange_eq⟩,
    ⟨RH.ExchangeCoupling.coupling16_two_691, exchange_two⟩,
    ⟨fun _ _ h => RH.ExchangeCoupling.gap_dvd_691 h, eisenstein_dvd⟩⟩

end RH.Exchange167
