import Mathlib
import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Vendor.Whole.Dec14.CodeDescent.CodeDescent
import Vendor.Whole.Dec12.OpenaiErh.Isometry32

/-!
# The prime ladder: even unimodular lattices from the quadratic residues, at every rank `p + 1`, `p ≡ 7 (mod 8)`

Tom, 2026-12-14: "Yes, build them" (the prime ladder); "we should have it just needs to be wired". The third ladder of
even unimodular lattices beside the two already in the tree: **blocks**, `Hamming^k` at every rank `8k`
(`RH.CodeLadder`, `rung_on_family`), and **holes**, `RM(r, 2r + 1)` at ranks `8, 32, 128, …` (`RH.CodeDescent`,
`rm_middle_even_unimodular`). Here, **primes**: Construction A of the extended quadratic-residue code of length `p + 1`
for every prime `p ≡ 7 (mod 8)`, ranks `8, 24, 32, 48, 72, 80, …`. Everything is in Construction A with the form
`½ x · y`, as in `RH.CodeLadder`.

**1. The criterion without a basis** (§1). `RH.CodeLadder.even_unimodular_of_code` asks for independent generators with
a right inverse. Here the code is spanned by `p` dependent rows, so self-duality is read from the dimension: the dual has
dimension `n − dim C` (`finrank_ker_eq`, from `rank = rank of the transpose`), a self-orthogonal code has `2 dim C ≤ n`
(`two_mul_finrank_le`) and is self-dual at `2 dim C = n` (`rowCode_eq_ker_of_finrank`); then Construction A is its own
dual (`constrA_dual_eq_of_selfDual`) with index `2^{n − dim C}` (`constrA_index_eq`): `evenUnimodular_of_finrank`.

**2. The squares** (§2). `qr p` is the image of `x ↦ x²` on the nonzero residues (`mem_qr`: the nonzero squares). For
`p ≡ 3 (mod 4)`: `−1` is not a square (`neg_one_not_square`), negation swaps squares and nonsquares
(`neg_mem_qr_iff`), `2|Q| = p − 1` (`card_qr`). **The Paley difference set** (`four_mul_diffCount`): for `d ≠ 0`,
`|Q ∩ (Q − d)| = (p − 3)/4`, proved by counting: the count is unchanged by multiplying `d` by a square
(`diffCount_mul`) and by negating it (`diffCount_neg`), so it is one number on all `d ≠ 0`, and the counts add up to
`|Q|²` (`sum_diffCount`). For `p ≡ 7 (mod 8)`: `2` is a square (`two_isSquare`), so `2Q = Q` (`two_mul_mem_qr_iff`);
this is what makes the span of the shifts a cyclic QR code with idempotent `Σ_{r∈Q} xʳ`, and the proof below does not
need it.

**3. The code, for every `p ≡ 7 (mod 8)`** (§3). `extQRGen p`: row `k` is the indicator of `Q + k` followed by its
parity digit (the point at infinity). Each row has weight `(p − 1)/2 + 1 = (p + 1)/2 ≡ 0 (mod 4)` (`wt_extQRGen`);
two rows meet in `(p − 3)/4` points plus the parity digit, an even number, and a row meets itself in `(p + 1)/2`
(`extQRGen_orth`). So the code is doubly even (`qr_doublyEven`). Its dimension is `(p + 1)/2` (`qr_finrank`): at most
that, being self-orthogonal; at least that, because with the nonsquare code it fills `F₂^p`
(`e_k = 1_{Q+k} + 1_{N+k} + 𝟙`, `single_eq`, `sup_eq_top`) and the nonsquare code is the image of the square code under
`j ↦ −j` (`ind_qr_negP`, `finrank_nqr_le`). Hence self-dual (`qr_selfDual`) and **`qr_evenUnimodular`**: for every
prime `p ≡ 7 (mod 8)`, Construction A is an even unimodular lattice of rank `p + 1`, of index `2^{(p+1)/2}`.

**4. The first rungs, wired to the tree** (§4, §5). Coordinate permutations carry codes, Construction A, weights and
root counts across (`map_funLeft_eq`, `constrA_perm`, `dot_comp_equiv`, `ncard_norm_perm`, `minWeight_perm`).
* `p = 7`: QR(7) extended, relabelled by `tau7` (Sage), is the tree's Hamming code (`qr7_eq_ham`); its lattice is the
  tree's E8 `cA` (`qr7_lattice_e8`), 240 roots (`qr7_roots`), minimum weight 4 (`qr7_minWeight`).
* `p = 23`: ym_gap's `GolayQR` definitions are ported raw (`YMGap.GolayQR`: `qrSet`, `qrShift`, `qrCode`, `extendL`,
  `sigma`, `phi`, `extQRCode`) and wired: `qrSet = qr 23`, `qrShift = ind`, `extendL = parExtL 23`,
  `qrCode = ⟨shifts⟩` (`qrSet_eq_qr`, `qrShift_eq`, `extendL_eq`, `qrCode_eq`); relabelled by `tau23 = sigma ∘ rho`
  the code is the tree's Golay code `golayGen` (`qr23_eq_golay`), and ym_gap's `sigma`-relabelled `extQRCode`, relabelled
  by `rho`, is `⟨golayGen⟩` (**`extQRCode_eq_golayGen`**). Its lattice is the tree's Golay lattice
  (`qr23_lattice_golay`), 48 roots (`qr23_roots`), minimum weight 8 (`qr23_minWeight`).
* `p = 31`: the general code is, on the nose, the tree's rank-32 Frobenius-side code `qrGenF` of `Rung32`
  (`qr31_eq_qrGenF`), so it has the tree's certified basis (`qr31_lattice`), minimum weight 8 (`qr31_minWeight`, from
  the tree's kernel count `qr_no_weight4`) and 64 roots (`qr31_roots`). Beside the hole rung `RM(2, 5)` at rank 32
  (`rung32_two_ways`); **the two lattices are not isometric** (`rung32_not_isometric`, the tree's
  `rank32_lattices_not_isometric`).
* `p = 47`: rank 48 (`rung48`), an instance of the general theorem.

**5. The three ladders** (§6). `three_ladders`: blocks at every `8k`, holes at every `2^{2r+1}`, primes at every
`p + 1` with `p ≡ 7 (mod 8)` prime, each rung even unimodular of that rank; at rank 8 all three are E8. `ladders_meet`:
the shared ranks 8, 24, 32.

Cited, not proved here: that the span of the shifts is the quadratic-residue code in the sense of a generator
polynomial or an idempotent (Sage's identification, in the receipt); the minimum distance of QR(p)^ for `p ≥ 47` in
general (the square-root bound; the receipt has `d = 12` at `p = 47` and no word of weight 4 for every `p < 200` except
`7`); `Aut ⊇ PSL₂(p)`; the weight enumerators
of the two rank-32 codes agree (Gleason's theorem with `d = 8`; Sage in the receipt), not proved in Lean; that the
Construction A of QR(23) extended is the Niemeier lattice `N(A₁²⁴)` by name (its 48 roots are proved); the root count of
`E8³`.
-/

set_option autoImplicit false

namespace RH.PrimeLadder

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder

/-! ## 1. Self-dual codes without a basis -/

section Criterion

variable {k n : ℕ}

/-- The rank of `gen` is the dimension of its code (the span of its rows). -/
theorem rank_eq_finrank_rowCode (gen : Matrix (Fin k) (Fin n) (ZMod 2)) :
    gen.rank = Module.finrank (ZMod 2) (rowCode gen) := by
  rw [Matrix.rank_eq_finrank_span_row, rowCode, _root_.range_vecMulLinear]

/-- The dual code `{v : gen v = 0}` has dimension `n − dim C`. -/
theorem finrank_ker_eq (gen : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin gen)) =
      n - Module.finrank (ZMod 2) (rowCode gen) := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin gen)
  have hr : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin gen)) =
      Module.finrank (ZMod 2) (rowCode gen) := rank_eq_finrank_rowCode gen
  rw [Module.finrank_fin_fun, hr] at h
  omega

/-- A self-orthogonal code has dimension at most half its length. -/
theorem two_mul_finrank_le (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0) :
    2 * Module.finrank (ZMod 2) (rowCode gen) ≤ n := by
  have h1 := Submodule.finrank_mono (rowCode_le_ker gen horth)
  have h2 := Submodule.finrank_le (rowCode gen)
  rw [finrank_ker_eq] at h1
  rw [Module.finrank_fin_fun] at h2
  omega

/-- **Self-dual from the dimension.** A self-orthogonal code of dimension `n/2` is its own dual; no basis is needed. -/
theorem rowCode_eq_ker_of_finrank (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0)
    (hdim : 2 * Module.finrank (ZMod 2) (rowCode gen) = n) :
    rowCode gen = LinearMap.ker (Matrix.mulVecLin gen) :=
  Submodule.eq_of_le_of_finrank_eq (rowCode_le_ker gen horth) (by rw [finrank_ker_eq]; omega)

/-- **Construction A of a self-dual code is its own dual** under `½ x · y` (as `RH.CodeLadder.constrA_dual_eq`, with
self-duality as the hypothesis in place of a right inverse). -/
theorem constrA_dual_eq_of_selfDual (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0)
    (hsd : rowCode gen = LinearMap.ker (Matrix.mulVecLin gen)) (v : Fin n → ℚ) :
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
    rw [← hsd] at hker
    exact hker
  · rintro ⟨y, hy, rfl⟩ y' hy'
    obtain ⟨t, ht⟩ := constrA_even_dot gen horth hy hy'
    refine ⟨t, ?_⟩
    have : ((y ⬝ᵥ y' : ℤ) : ℚ) = (fun i => (y i : ℚ)) ⬝ᵥ (fun i => (y' i : ℚ)) := by
      simp [dotProduct]
    rw [← this, ht]
    push_cast
    ring

/-- **The index from the dimension**: `[ℤⁿ : constrA gen] = 2^{n − dim C}`, for any generators. -/
theorem constrA_index_eq (gen : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (constrA gen).index = 2 ^ (n - Module.finrank (ZMod 2) (rowCode gen)) := by
  have hsurj : Function.Surjective (redN n) := fun w => ⟨lift w, redN_lift w⟩
  rw [constrA, AddSubgroup.index_comap_of_surjective _ hsurj]
  have h1 := (rowCode gen).toAddSubgroup.index_mul_card
  have h2 : Nat.card (rowCode gen).toAddSubgroup = 2 ^ Module.finrank (ZMod 2) (rowCode gen) := by
    have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := rowCode gen)
    rw [Nat.card_zmod] at this
    exact this
  have h3 : Nat.card (Fin n → ZMod 2) = 2 ^ n := by simp
  have hk : Module.finrank (ZMod 2) (rowCode gen) ≤ n := by
    have := Submodule.finrank_le (rowCode gen)
    rwa [Module.finrank_fin_fun] at this
  rw [h2, h3] at h1
  have h4 : 2 ^ (n - Module.finrank (ZMod 2) (rowCode gen)) * 2 ^ Module.finrank (ZMod 2) (rowCode gen) = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (h1.trans h4.symm)

/-- **An even unimodular lattice from a code.** Construction A of `gen`, with the form `½ x · y`, is integral
(`2 ∣ y · y'`), even (`4 ∣ y · y`) and its own dual (a rational vector pairing integrally with every lattice vector is
a lattice vector). Its rank is the length `n`. -/
def EvenUnimodular (gen : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  (∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') ∧
  (∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) ∧
  (∀ v : Fin n → ℚ, (∀ y ∈ constrA gen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) ↔
    ∃ y ∈ constrA gen, v = fun i => (y i : ℚ))

/-- **The criterion without a basis.** Pairwise orthogonal generators of weight divisible by 4 spanning a code of
dimension `n/2`: Construction A is even unimodular, of index `2^{n/2}` in `ℤⁿ`. -/
theorem evenUnimodular_of_finrank (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0)
    (hdim : 2 * Module.finrank (ZMod 2) (rowCode gen) = n) (hrows : ∀ i, 4 ∣ wt (gen i)) :
    EvenUnimodular gen ∧ (constrA gen).index = 2 ^ Module.finrank (ZMod 2) (rowCode gen) := by
  refine ⟨⟨fun y hy y' hy' => constrA_even_dot gen horth hy hy',
    fun y hy => constrA_even_of_doublyEven gen (fun w hw => doublyEven_of_rows gen horth hrows hw) hy,
    constrA_dual_eq_of_selfDual gen horth (rowCode_eq_ker_of_finrank gen horth hdim)⟩, ?_⟩
  rw [constrA_index_eq]
  congr 1
  omega

/-- The basis form of the criterion (`RH.CodeLadder.even_unimodular_of_code`) in the language of `EvenUnimodular`. -/
theorem evenUnimodular_of_code (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2))
    (horth : gen * genᵀ = 0) (hR : gen * R = 1) (hn : n = 2 * k) (hrows : ∀ i, 4 ∣ wt (gen i)) :
    EvenUnimodular gen := by
  have h := even_unimodular_of_code gen R horth hR hn hrows
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- A row of `gen` is a word of its code. -/
theorem row_mem (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (i : Fin k) : gen i ∈ rowCode gen := by
  rw [rowCode, _root_.range_vecMulLinear]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The rows of `A * g` are combinations of the rows of `g`: `⟨A g⟩ ≤ ⟨g⟩`. -/
theorem rowCode_mul_le {m : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2)) (g : Matrix (Fin k) (Fin n) (ZMod 2)) :
    rowCode (A * g) ≤ rowCode g := by
  rintro w ⟨v, rfl⟩
  exact ⟨v ᵥ* A, by simp [Matrix.vecMul_vecMul]⟩

/-- The code of the images of the rows under a linear map is the image of the code. -/
theorem rowCode_of_map {m : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (g : Matrix (Fin k) (Fin n) (ZMod 2)) :
    rowCode (Matrix.of fun i => f (g i)) = (rowCode g).map f := by
  rw [rowCode, rowCode, _root_.range_vecMulLinear, _root_.range_vecMulLinear, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨g i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

end Criterion

/-! ## 2. Residues, squares and the difference-set count -/

section Squares

variable (p : ℕ) [NeZero p]

/-- The coordinate `j : Fin p` as a residue mod `p`. -/
def res (j : Fin p) : ZMod p := ((j : ℕ) : ZMod p)

omit [NeZero p] in
theorem res_injective : Function.Injective (res p) := by
  intro a b h
  have h' := (ZMod.natCast_eq_natCast_iff' (a : ℕ) b p).1 h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
  exact Fin.ext h'

theorem res_surjective : Function.Surjective (res p) := fun x =>
  ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩

/-- The coordinates of a word of length `p` are the residues mod `p`. -/
noncomputable def resEquiv : Fin p ≃ ZMod p := Equiv.ofBijective (res p) ⟨res_injective p, res_surjective p⟩

theorem resEquiv_apply (j : Fin p) : resEquiv p j = res p j := rfl

theorem res_resEquiv_symm (x : ZMod p) : res p ((resEquiv p).symm x) = x := (resEquiv p).apply_symm_apply x

theorem sum_res {M : Type*} [AddCommMonoid M] (f : ZMod p → M) : ∑ j : Fin p, f (res p j) = ∑ x, f x :=
  Fintype.sum_equiv (resEquiv p) _ _ fun _ => rfl

/-- **The squares mod `p`**: the nonzero squares, as the image of `x ↦ x²` on the nonzero residues. -/
def qr : Finset (ZMod p) := (univ.filter fun x : ZMod p => x ≠ 0).image fun x => x ^ 2

/-- **The nonsquares mod `p`**: the nonzero residues that are not squares. -/
def nqr : Finset (ZMod p) := univ.filter fun x : ZMod p => x ≠ 0 ∧ x ∉ qr p

theorem mem_nqr {x : ZMod p} : x ∈ nqr p ↔ x ≠ 0 ∧ x ∉ qr p := by simp [nqr]

variable [Fact p.Prime]

theorem mem_qr {x : ZMod p} : x ∈ qr p ↔ x ≠ 0 ∧ IsSquare x := by
  simp only [qr, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨pow_ne_zero 2 hy, ⟨y, sq y⟩⟩
  · rintro ⟨hx, r, rfl⟩
    exact ⟨r, fun h => hx (by simp [h]), sq r⟩

theorem zero_notMem_qr : (0 : ZMod p) ∉ qr p := fun h => ((mem_qr p).1 h).1 rfl

theorem zero_notMem_nqr : (0 : ZMod p) ∉ nqr p := fun h => ((mem_nqr p).1 h).1 rfl

/-- Over `ZMod p`, `p` prime: a product of two nonzero residues is a square exactly when both or neither are. -/
theorem isSquare_mul_iff {u x : ZMod p} (hu : u ≠ 0) (hx : x ≠ 0) :
    IsSquare (u * x) ↔ (IsSquare u ↔ IsSquare x) := by
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hu hx), map_mul,
    ← quadraticChar_one_iff_isSquare hu, ← quadraticChar_one_iff_isSquare hx]
  rcases quadraticChar_dichotomy hu with h1 | h1 <;> rcases quadraticChar_dichotomy hx with h2 | h2 <;>
    norm_num [h1, h2]

omit [NeZero p] in
/-- **`−1` is not a square** when `p ≡ 3 (mod 4)` (Mathlib's `ZMod.exists_sq_eq_neg_one_iff`). -/
theorem neg_one_not_square (hp : p % 4 = 3) : ¬ IsSquare (-1 : ZMod p) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  omega

omit [NeZero p] in
/-- **`2` is a square** when `p ≡ 7 (mod 8)` (Mathlib's `ZMod.exists_sq_eq_two_iff`, the second supplement). -/
theorem two_isSquare (hp : p % 8 = 7) : IsSquare (2 : ZMod p) :=
  (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inr hp)

/-- Multiplying by a square keeps the squares: `q x ∈ Q ↔ x ∈ Q` for `q ∈ Q`. -/
theorem mul_mem_qr_iff {q x : ZMod p} (hq : q ∈ qr p) : q * x ∈ qr p ↔ x ∈ qr p := by
  rw [mem_qr] at hq
  rw [mem_qr, mem_qr]
  by_cases hx : x = 0
  · simp [hx]
  · rw [isSquare_mul_iff p hq.1 hx]
    simp [hq.1, hx, hq.2]

/-- **The squares are closed under doubling** when `p ≡ 7 (mod 8)`: `2Q = Q`. This is what makes the span of the
shifts a cyclic quadratic-residue code with idempotent `Σ_{r ∈ Q} xʳ`; the self-duality below does not use it. -/
theorem two_mul_mem_qr_iff (hp : p % 8 = 7) {x : ZMod p} : 2 * x ∈ qr p ↔ x ∈ qr p :=
  mul_mem_qr_iff p ((mem_qr p).2 ⟨fun h => by
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have h2 := Nat.le_of_dvd (by norm_num) this
    have hp2 := (Fact.out : p.Prime).two_le
    omega, two_isSquare p hp⟩)

/-- For `p ≡ 3 (mod 4)`, negation swaps the squares and the nonsquares. -/
theorem neg_mem_qr_iff (hp : p % 4 = 3) {x : ZMod p} (hx : x ≠ 0) : -x ∈ qr p ↔ x ∉ qr p := by
  rw [mem_qr, mem_qr, neg_eq_neg_one_mul, isSquare_mul_iff p (neg_ne_zero.2 one_ne_zero) hx]
  simp [hx, neg_one_not_square p hp]

theorem neg_mem_nqr_iff (hp : p % 4 = 3) (x : ZMod p) : -x ∈ nqr p ↔ x ∈ qr p := by
  by_cases hx : x = 0
  · simp [hx, zero_notMem_nqr, zero_notMem_qr]
  · rw [mem_nqr, neg_mem_qr_iff p hp hx]
    simp [hx]

/-- **Half the nonzero residues are squares**: `2 |Q| = p − 1` for `p ≡ 3 (mod 4)` (negation is a bijection from the
squares to the nonsquares). -/
theorem card_qr (hp : p % 4 = 3) : 2 * #(qr p) = p - 1 := by
  have hN : #(nqr p) = #(qr p) := by
    refine Finset.card_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : x ∈ nqr p := hx
      have : -(-x) ∈ nqr p := by rwa [neg_neg]
      exact (neg_mem_nqr_iff p hp (-x)).1 this
    · intro x hx
      exact (neg_mem_nqr_iff p hp x).2 hx
    · intro x _
      simp
    · intro x _
      simp
  have hsplit : #((univ.filter fun x : ZMod p => x ≠ 0).filter fun x => x ∈ qr p) +
      #((univ.filter fun x : ZMod p => x ≠ 0).filter fun x => ¬ x ∈ qr p) =
      #(univ.filter fun x : ZMod p => x ≠ 0) := Finset.card_filter_add_card_filter_not _
  have e1 : ((univ.filter fun x : ZMod p => x ≠ 0).filter fun x => x ∈ qr p) = qr p := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨((mem_qr p).1 h).1, h⟩⟩
  have e2 : ((univ.filter fun x : ZMod p => x ≠ 0).filter fun x => ¬ x ∈ qr p) = nqr p := by
    ext x
    simp [nqr]
  have e3 : #(univ.filter fun x : ZMod p => x ≠ 0) = p - 1 := by
    rw [Finset.filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [e1, e2, e3, hN] at hsplit
  omega

/-- The difference count `λ(d) = |Q ∩ (Q − d)|`: the squares `y` with `y + d` a square. -/
def diffCount (d : ZMod p) : ℕ := #{y ∈ qr p | y + d ∈ qr p}

theorem diffCount_zero : diffCount p 0 = #(qr p) := by
  simp [diffCount]

/-- `λ(qd) = λ(d)` for a square `q` (multiply both squares by `q`). -/
theorem diffCount_mul {q : ZMod p} (hq : q ∈ qr p) (d : ZMod p) : diffCount p (q * d) = diffCount p d := by
  have hq0 : q ≠ 0 := ((mem_qr p).1 hq).1
  refine (Finset.card_nbij' (fun y => q * y) (fun z => q⁻¹ * z) ?_ ?_ ?_ ?_).symm
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq] at hy ⊢
    refine ⟨(mul_mem_qr_iff p hq).2 hy.1, ?_⟩
    rw [← mul_add]
    exact (mul_mem_qr_iff p hq).2 hy.2
  · intro z hz
    simp only [coe_filter, Set.mem_ofPred_eq] at hz ⊢
    have hz1 : q * (q⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    refine ⟨(mul_mem_qr_iff p hq).1 (by rw [hz1]; exact hz.1), (mul_mem_qr_iff p hq).1 ?_⟩
    rw [mul_add, hz1]
    exact hz.2
  · intro y _
    simp [← mul_assoc, inv_mul_cancel₀ hq0]
  · intro z _
    simp [← mul_assoc, mul_inv_cancel₀ hq0]

/-- `λ(−d) = λ(d)` (translate by `d`). -/
theorem diffCount_neg (d : ZMod p) : diffCount p (-d) = diffCount p d := by
  refine Finset.card_nbij' (fun y => y - d) (fun z => z + d) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq] at hy ⊢
    refine ⟨by rw [← sub_eq_add_neg] at hy; exact hy.2, by rw [sub_add_cancel]; exact hy.1⟩
  · intro z hz
    simp only [coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨hz.2, by rw [← sub_eq_add_neg, add_sub_cancel_right]; exact hz.1⟩
  · intro y _
    simp
  · intro z _
    simp

/-- For `p ≡ 3 (mod 4)`, `λ` is constant off `0`: every `d ≠ 0` is `q · 1` or `−(q · 1)` with `q` a square. -/
theorem diffCount_eq_one (hp : p % 4 = 3) {d : ZMod p} (hd : d ≠ 0) : diffCount p d = diffCount p 1 := by
  by_cases hdq : d ∈ qr p
  · have h := diffCount_mul p hdq 1
    rwa [mul_one] at h
  · have hnd : -d ∈ qr p := (neg_mem_qr_iff p hp hd).2 hdq
    have h := diffCount_mul p hnd 1
    rw [mul_one] at h
    rw [← h, ← diffCount_neg p d]

/-- Every ordered pair of squares has one difference: `Σ_d λ(d) = |Q|²`. -/
theorem sum_diffCount : ∑ d, diffCount p d = #(qr p) * #(qr p) := by
  simp only [diffCount, Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ y : ZMod p, (∑ d : ZMod p, if y + d ∈ qr p then 1 else 0) = #(qr p) := by
    intro y
    rw [Fintype.sum_equiv (Equiv.addLeft y) (fun d => if y + d ∈ qr p then 1 else 0)
      (fun e => if e ∈ qr p then 1 else 0) (fun d => rfl)]
    simp [Finset.sum_ite_mem]
  simp only [h, sum_const, smul_eq_mul]

/-- **The Paley difference set.** For `p ≡ 3 (mod 4)` and `d ≠ 0`, `|Q ∩ (Q − d)| = (p − 3)/4`: each nonzero difference
occurs `(p − 3)/4` times among the squares. -/
theorem four_mul_diffCount (hp : p % 4 = 3) {d : ZMod p} (hd : d ≠ 0) : 4 * diffCount p d = p - 3 := by
  have hs := sum_diffCount p
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), diffCount_zero,
    Finset.sum_congr rfl (fun e he => diffCount_eq_one p hp (Finset.ne_of_mem_erase he)), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul] at hs
  rw [diffCount_eq_one p hp hd]
  have hq := card_qr p hp
  set t := #(qr p)
  set c := diffCount p 1
  have hp1 : p - 1 = 2 * t := hq.symm
  have ht : 0 < t := by
    have := (Fact.out : p.Prime).two_le
    omega
  have key : t * (1 + 2 * c) = t * t := by
    rw [hp1] at hs
    nlinarith [hs]
  have := Nat.eq_of_mul_eq_mul_left ht key
  omega

end Squares

/-! ## 3. The extended quadratic-residue code of length `p + 1` -/

section Parity

variable (p : ℕ)

/-- The parity extension: the `p` letters, then their sum at index `p` (the point at infinity). -/
def parExt (w : Fin p → ZMod 2) : Fin (p + 1) → ZMod 2 := fun j => if h : (j : ℕ) < p then w ⟨j, h⟩ else ∑ i, w i

/-- The parity extension, as a linear map. -/
def parExtL : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin (p + 1) → ZMod 2) where
  toFun := parExt p
  map_add' := by
    intro u v
    funext j
    by_cases h : (j : ℕ) < p <;> simp [parExt, h, Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    funext j
    by_cases h : (j : ℕ) < p <;> simp [parExt, h, Finset.mul_sum]

theorem parExtL_apply (w : Fin p → ZMod 2) : parExtL p w = parExt p w := rfl

theorem parExt_castSucc (w : Fin p → ZMod 2) (i : Fin p) : parExt p w (Fin.castSucc i) = w i := by
  simp [parExt]

theorem parExt_last (w : Fin p → ZMod 2) : parExt p w (Fin.last p) = ∑ i, w i := by
  simp [parExt]

theorem parExt_injective : Function.Injective (parExt p) := by
  intro u v h
  funext i
  have := congrFun h (Fin.castSucc i)
  rwa [parExt_castSucc, parExt_castSucc] at this

/-- The dot product of two extended words: `û · v̂ = u · v + (Σu)(Σv)`. -/
theorem dot_parExt (u v : Fin p → ZMod 2) :
    parExt p u ⬝ᵥ parExt p v = u ⬝ᵥ v + (∑ i, u i) * (∑ i, v i) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [parExt_castSucc, parExt_last]
  rfl

theorem sum_eq_wt {m : ℕ} (w : Fin m → ZMod 2) : ∑ i, w i = (wt w : ZMod 2) := by
  rw [wt_eq_sum_val, Nat.cast_sum]
  simp

/-- The weight of an extended word: the weight plus the parity digit. -/
theorem wt_parExt (w : Fin p → ZMod 2) : wt (parExt p w) = wt w + (∑ i, w i).val := by
  rw [wt_eq_sum_val, wt_eq_sum_val, Fin.sum_univ_castSucc]
  simp only [parExt_castSucc, parExt_last]

theorem cast_odd {a : ℕ} (h : a % 2 = 1) : (a : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod, h, Nat.cast_one]

end Parity

section Code

variable (p : ℕ) [NeZero p]

/-- The indicator of `S + a` on the coordinates `Fin p`: letter `j` is `1` when `j − a ∈ S`. -/
def ind (S : Finset (ZMod p)) (a : ZMod p) : Fin p → ZMod 2 := fun j => if res p j - a ∈ S then 1 else 0

/-- The `p` shifts of `S` as the rows of a `p × p` matrix: row `k` is the indicator of `S + k`. -/
def shiftGen (S : Finset (ZMod p)) : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun k => ind p S (res p k)

/-- **The extended quadratic-residue code of length `p + 1`.** Row `k` is the indicator of `Q + k` (`Q` the squares
mod `p`) followed by its parity digit; the code is the span of the `p` rows (they are not independent). -/
def extQRGen : Matrix (Fin p) (Fin (p + 1)) (ZMod 2) := Matrix.of fun k => parExt p (ind p (qr p) (res p k))

theorem extQRGen_apply (k : Fin p) : extQRGen p k = parExt p (ind p (qr p) (res p k)) := rfl

theorem card_res (P : ZMod p → Prop) [DecidablePred P] : #{j : Fin p | P (res p j)} = #{x : ZMod p | P x} := by
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_res p (fun x => if P x then 1 else 0)

theorem card_sub_mem (S : Finset (ZMod p)) (a : ZMod p) : #{x : ZMod p | x - a ∈ S} = #S := by
  refine Finset.card_nbij' (fun x => x - a) (fun y => y + a) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro y hy
    simpa using hy
  · intro x _
    simp
  · intro y _
    simp

theorem card_sub_mem' (S : Finset (ZMod p)) (c : ZMod p) : #{x : ZMod p | c - x ∈ S} = #S := by
  refine Finset.card_nbij' (fun x => c - x) (fun y => c - y) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro y hy
    simpa using hy
  · intro x _
    simp
  · intro y _
    simp

omit [NeZero p] in
theorem ind_ne_zero_iff (S : Finset (ZMod p)) (a : ZMod p) (j : Fin p) : ind p S a j ≠ 0 ↔ res p j - a ∈ S := by
  unfold ind
  split_ifs with h <;> simp [h]

/-- The indicator of `S + a` has weight `|S|`. -/
theorem wt_ind (S : Finset (ZMod p)) (a : ZMod p) : wt (ind p S a) = #S := by
  have h : wt (ind p S a) = #{j : Fin p | res p j - a ∈ S} := by
    unfold wt
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ind_ne_zero_iff p S a j
  rw [h, card_res p (fun x => x - a ∈ S), card_sub_mem]

theorem sum_ind (S : Finset (ZMod p)) (a : ZMod p) : ∑ j, ind p S a j = (#S : ZMod 2) := by
  rw [sum_eq_wt, wt_ind]

/-- The dot product of two indicators counts the common points: `1_{S+a} · 1_{T+b} = |S ∩ (T − (a − b))| mod 2`. -/
theorem dot_ind (S T : Finset (ZMod p)) (a b : ZMod p) :
    ind p S a ⬝ᵥ ind p T b = (#{y ∈ S | y + (a - b) ∈ T} : ZMod 2) := by
  have h1 : ind p S a ⬝ᵥ ind p T b = ∑ j : Fin p, if res p j - a ∈ S ∧ res p j - b ∈ T then (1 : ZMod 2) else 0 := by
    simp only [dotProduct, ind]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  rw [h1, sum_res p (fun x => if x - a ∈ S ∧ x - b ∈ T then (1 : ZMod 2) else 0)]
  rw [← Equiv.sum_comp (Equiv.addRight a)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [Finset.sum_boole]
  congr 2
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> [rwa [add_sub_assoc] at h2; rwa [add_sub_assoc]]

/-- The coordinate permutation `j ↦ −j` of `Fin p`. -/
noncomputable def negP (j : Fin p) : Fin p := (resEquiv p).symm (-res p j)

theorem res_negP (j : Fin p) : res p (negP p j) = -res p j := res_resEquiv_symm p _

theorem negP_surjective : Function.Surjective (negP p) := by
  intro j
  refine ⟨negP p j, res_injective p ?_⟩
  rw [res_negP, res_negP, neg_neg]

variable [Fact p.Prime]

theorem card_qr_odd (hp : p % 8 = 7) : #(qr p) % 2 = 1 := by
  have := card_qr p (by omega)
  omega

theorem diffCount_odd (hp : p % 8 = 7) {d : ZMod p} (hd : d ≠ 0) : diffCount p d % 2 = 1 := by
  have := four_mul_diffCount p (by omega) hd
  omega

/-- **Each generator has weight `(p + 1)/2 ≡ 0 (mod 4)`**: `|Q| = (p − 1)/2` letters and an odd parity digit. -/
theorem wt_extQRGen (hp : p % 8 = 7) (k : Fin p) : wt (extQRGen p k) = (p + 1) / 2 := by
  rw [extQRGen_apply, wt_parExt, wt_ind, sum_ind, cast_odd (card_qr_odd p hp)]
  have := card_qr p (by omega)
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1]
  omega

theorem extQRGen_rows (hp : p % 8 = 7) (k : Fin p) : 4 ∣ wt (extQRGen p k) := by
  rw [wt_extQRGen p hp]
  exact ⟨(p + 1) / 8, by omega⟩

/-- **The generators are pairwise orthogonal**: `ŝ_k · ŝ_l = λ(k − l) + |Q|² ≡ 0`. For `k = l`, `λ(0) = |Q|` is odd;
for `k ≠ l`, `λ(k − l) = (p − 3)/4` is odd (`p ≡ 7 mod 8`); the parity digits add `1`. -/
theorem extQRGen_orth (hp : p % 8 = 7) : extQRGen p * (extQRGen p)ᵀ = 0 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h : ∑ j, extQRGen p k j * (extQRGen p)ᵀ j l = extQRGen p k ⬝ᵥ extQRGen p l := rfl
  rw [h, extQRGen_apply, extQRGen_apply, dot_parExt, dot_ind]
  simp only [sum_ind, cast_odd (card_qr_odd p hp)]
  have hd : #{y ∈ qr p | y + (res p k - res p l) ∈ qr p} = diffCount p (res p k - res p l) := rfl
  rw [hd]
  by_cases hkl : k = l
  · subst hkl
    rw [sub_self, diffCount_zero, cast_odd (card_qr_odd p hp)]
    rfl
  · have hne : res p k - res p l ≠ 0 := sub_ne_zero.2 fun h => hkl (res_injective p h)
    rw [cast_odd (diffCount_odd p hp hne)]
    rfl

/-- **The code is doubly even**: every word of the extended QR code has weight divisible by 4. -/
theorem qr_doublyEven (hp : p % 8 = 7) : ∀ w ∈ rowCode (extQRGen p), 4 ∣ wt w :=
  fun _ hw => doublyEven_of_rows (extQRGen p) (extQRGen_orth p hp) (extQRGen_rows p hp) hw

/-- Negating the coordinates sends a shift of the squares to a shift of the nonsquares: `1_{Q+a} ∘ (−) = 1_{N−a}`. -/
theorem ind_qr_negP (hp : p % 4 = 3) (a : ZMod p) :
    LinearMap.funLeft (ZMod 2) (ZMod 2) (negP p) (ind p (qr p) a) = ind p (nqr p) (-a) := by
  funext j
  simp only [LinearMap.funLeft_apply, ind, res_negP]
  have e : -res p j - a = -(res p j - -a) := by ring
  have hiff : -res p j - a ∈ qr p ↔ res p j - -a ∈ nqr p := by
    rw [e, ← neg_mem_nqr_iff p hp (-(res p j - -a)), neg_neg]
  by_cases h : res p j - -a ∈ nqr p
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (mt hiff.1 h), if_neg h]

/-- **The nonsquare code is no bigger than the square code**: `dim ⟨N + k⟩ ≤ dim ⟨Q + k⟩` (it is its image under
`j ↦ −j`). -/
theorem finrank_nqr_le (hp : p % 4 = 3) :
    Module.finrank (ZMod 2) (rowCode (shiftGen p (nqr p))) ≤ Module.finrank (ZMod 2) (rowCode (shiftGen p (qr p))) := by
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_map_le (LinearMap.funLeft (ZMod 2) (ZMod 2) (negP p)) (rowCode (shiftGen p (qr p))))
  rw [rowCode, _root_.range_vecMulLinear, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  refine ⟨ind p (qr p) (-res p k), ?_, ?_⟩
  · have hm : ind p (qr p) (res p ((resEquiv p).symm (-res p k))) ∈ rowCode (shiftGen p (qr p)) := row_mem _ _
    rw [res_resEquiv_symm] at hm
    exact hm
  · rw [ind_qr_negP p hp, neg_neg]
    rfl

omit [NeZero p] [Fact p.Prime] in
theorem ind_mem (S : Finset (ZMod p)) (k : Fin p) : ind p S (res p k) ∈ rowCode (shiftGen p S) :=
  row_mem (shiftGen p S) k

/-- The all-ones word is the sum of the shifts of the squares (each point lies in `|Q|` shifts, an odd number). -/
theorem sum_shifts (hp : p % 8 = 7) : ∑ l, ind p (qr p) (res p l) = fun _ => 1 := by
  funext j
  rw [Finset.sum_apply]
  have h : ∑ l, ind p (qr p) (res p l) j = ∑ l : Fin p, if res p j - res p l ∈ qr p then (1 : ZMod 2) else 0 := rfl
  rw [h, sum_res p (fun x => if res p j - x ∈ qr p then (1 : ZMod 2) else 0), Finset.sum_boole, card_sub_mem',
    cast_odd (card_qr_odd p hp)]

/-- **A unit vector from the two codes**: `e_k = 1_{Q+k} + 1_{N+k} + 𝟙`. -/
theorem single_eq (hp : p % 8 = 7) (k : Fin p) :
    (fun j => if k = j then (1 : ZMod 2) else 0) =
      ind p (qr p) (res p k) + ind p (nqr p) (res p k) + ∑ l, ind p (qr p) (res p l) := by
  rw [sum_shifts p hp]
  funext j
  simp only [Pi.add_apply, ind]
  by_cases hjk : k = j
  · subst hjk
    rw [sub_self]
    simp [zero_notMem_qr, zero_notMem_nqr]
  · have hne : res p j - res p k ≠ 0 := sub_ne_zero.2 fun h => hjk (res_injective p h).symm
    rw [if_neg hjk]
    by_cases hq : res p j - res p k ∈ qr p
    · have hn : res p j - res p k ∉ nqr p := fun h => ((mem_nqr p).1 h).2 hq
      rw [if_pos hq, if_neg hn]
      rfl
    · have hn : res p j - res p k ∈ nqr p := (mem_nqr p).2 ⟨hne, hq⟩
      rw [if_neg hq, if_pos hn]
      rfl

/-- **The two codes fill the space**: `⟨Q + k⟩ + ⟨N + k⟩ = F₂^p`. -/
theorem sup_eq_top (hp : p % 8 = 7) : rowCode (shiftGen p (qr p)) ⊔ rowCode (shiftGen p (nqr p)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [pi_eq_sum_univ w]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  rw [single_eq p hp k]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (ind_mem p _ k)
  · exact Submodule.mem_sup_right (ind_mem p _ k)
  · exact Submodule.mem_sup_left (Submodule.sum_mem _ fun l _ => ind_mem p _ l)

omit [Fact p.Prime] in
/-- The extended code is the image of the shift code under the parity extension. -/
theorem rowCode_extQRGen : rowCode (extQRGen p) = (rowCode (shiftGen p (qr p))).map (parExtL p) :=
  rowCode_of_map (parExtL p) (shiftGen p (qr p))

/-- **The dimension is `(p + 1)/2`.** Above: the code is self-orthogonal of length `p + 1`. Below: with the nonsquare
code it fills `F₂^p`, and the nonsquare code is no bigger. -/
theorem qr_finrank (hp : p % 8 = 7) : 2 * Module.finrank (ZMod 2) (rowCode (extQRGen p)) = p + 1 := by
  have hup := two_mul_finrank_le (extQRGen p) (extQRGen_orth p hp)
  have hext : Module.finrank (ZMod 2) (rowCode (extQRGen p)) = Module.finrank (ZMod 2) (rowCode (shiftGen p (qr p))) := by
    rw [rowCode_extQRGen]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (parExtL p) (parExt_injective p) _)).symm
  have hsup := Submodule.finrank_add_le_finrank_add_finrank (rowCode (shiftGen p (qr p))) (rowCode (shiftGen p (nqr p)))
  rw [sup_eq_top p hp, finrank_top, Module.finrank_fin_fun] at hsup
  have hle := finrank_nqr_le p (by omega)
  omega

/-- **The extended QR code is self-dual**: it equals its dual `{v : gen v = 0}`. -/
theorem qr_selfDual (hp : p % 8 = 7) : rowCode (extQRGen p) = LinearMap.ker (Matrix.mulVecLin (extQRGen p)) :=
  rowCode_eq_ker_of_finrank (extQRGen p) (extQRGen_orth p hp) (qr_finrank p hp)

/-- **The prime rung.** For every prime `p ≡ 7 (mod 8)`, Construction A of the extended quadratic-residue code of
length `p + 1`, with the form `½ x · y`, is an even unimodular lattice of rank `p + 1`, of index `2^{(p+1)/2}` in
`ℤ^{p+1}`. -/
theorem qr_evenUnimodular (hp : p % 8 = 7) :
    EvenUnimodular (extQRGen p) ∧ (constrA (extQRGen p)).index = 2 ^ ((p + 1) / 2) := by
  have h := evenUnimodular_of_finrank (extQRGen p) (extQRGen_orth p hp) (qr_finrank p hp) (extQRGen_rows p hp)
  refine ⟨h.1, h.2.trans ?_⟩
  have := qr_finrank p hp
  congr 1
  omega

end Code

/-! ## 4. Coordinate permutations -/

section Perm

variable {k k' n : ℕ}

/-- A coordinate permutation that carries one code into another of the same dimension carries it onto it. -/
theorem map_funLeft_eq (g : Matrix (Fin k) (Fin n) (ZMod 2)) (g' : Matrix (Fin k') (Fin n) (ZMod 2))
    (τ : Fin n → Fin n) (hτ : Function.Surjective τ)
    (hle : (rowCode g).map (LinearMap.funLeft (ZMod 2) (ZMod 2) τ) ≤ rowCode g')
    (hdim : Module.finrank (ZMod 2) (rowCode g) = Module.finrank (ZMod 2) (rowCode g')) :
    (rowCode g).map (LinearMap.funLeft (ZMod 2) (ZMod 2) τ) = rowCode g' := by
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← hdim]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (LinearMap.funLeft_injective_of_surjective (ZMod 2) (ZMod 2) τ hτ) _)).symm

/-- **A coordinate permutation carrying one code onto another carries Construction A onto Construction A**:
`y ∈ constrA g ↔ y ∘ e ∈ constrA g'`. -/
theorem constrA_perm (g : Matrix (Fin k) (Fin n) (ZMod 2)) (g' : Matrix (Fin k') (Fin n) (ZMod 2))
    (e : Fin n ≃ Fin n) (h : (rowCode g).map (LinearMap.funLeft (ZMod 2) (ZMod 2) e) = rowCode g')
    (y : Fin n → ℤ) : y ∈ constrA g ↔ y ∘ e ∈ constrA g' := by
  have hred : redN n (y ∘ e) = LinearMap.funLeft (ZMod 2) (ZMod 2) e (redN n y) := rfl
  constructor
  · intro hy
    show redN n (y ∘ e) ∈ rowCode g'
    rw [hred, ← h]
    exact Submodule.mem_map_of_mem hy
  · intro hy
    have hy' : redN n (y ∘ e) ∈ rowCode g' := hy
    rw [hred, ← h] at hy'
    obtain ⟨w, hw, hwe⟩ := hy'
    have : w = redN n y := by
      funext i
      have := congrFun hwe (e.symm i)
      simpa [LinearMap.funLeft_apply] using this
    show redN n y ∈ rowCode g
    rw [← this]
    exact hw

/-- A coordinate permutation keeps the dot product: `(y ∘ e) · (y' ∘ e) = y · y'`. -/
theorem dot_comp_equiv (e : Fin n ≃ Fin n) (y y' : Fin n → ℤ) : (y ∘ e) ⬝ᵥ (y' ∘ e) = y ⬝ᵥ y' := by
  simp only [dotProduct, Function.comp_apply]
  exact Equiv.sum_comp e (fun i => y i * y' i)

/-- A coordinate permutation keeps the weight. -/
theorem wt_comp_equiv (w : Fin n → ZMod 2) (e : Fin n ≃ Fin n) : wt (w ∘ e) = wt w := by
  unfold wt
  refine Finset.card_nbij' e e.symm ?_ ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro j hj
    simpa using hj
  · intro i _
    simp
  · intro j _
    simp

/-- A coordinate permutation carrying one code onto another carries a minimum-weight bound back. -/
theorem minWeight_perm (g : Matrix (Fin k) (Fin n) (ZMod 2)) (g' : Matrix (Fin k') (Fin n) (ZMod 2))
    (e : Fin n ≃ Fin n) (h : (rowCode g).map (LinearMap.funLeft (ZMod 2) (ZMod 2) e) = rowCode g') (d : ℕ)
    (hd : ∀ w ∈ rowCode g', w ≠ 0 → d ≤ wt w) : ∀ w ∈ rowCode g, w ≠ 0 → d ≤ wt w := by
  intro w hw hw0
  have hm : w ∘ e ∈ rowCode g' := by
    rw [← h]
    exact Submodule.mem_map_of_mem hw
  have hne : w ∘ e ≠ 0 := fun h0 => hw0 (funext fun i => by simpa using congrFun h0 (e.symm i))
  rw [← wt_comp_equiv w e]
  exact hd _ hm hne

end Perm

/-! ## 5. The first rungs: QR(7) is Hamming, QR(23) is Golay, QR(31) beside RM(2, 5) -/

/-- `7` is prime. -/
scoped instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- `23` is prime. -/
scoped instance fact_prime_twentyThree : Fact (Nat.Prime 23) := ⟨by norm_num⟩
/-- `31` is prime. -/
scoped instance fact_prime_thirtyOne : Fact (Nat.Prime 31) := ⟨by norm_num⟩
/-- `47` is prime. -/
scoped instance fact_prime_fortySeven : Fact (Nat.Prime 47) := ⟨by norm_num⟩

theorem qr_seven : qr 7 = {1, 2, 4} := by decide

/-- The relabelling of the extended QR code mod `7` onto the tree's Hamming code (found by Sage): Hamming letter `i`
is QR letter `tau7 i` (QR letters `0, …, 6` are the residues, `7` the parity digit). -/
def tau7 : Fin 8 → Fin 8 := ![0, 1, 2, 5, 3, 7, 4, 6]

theorem tau7_bijective : Function.Bijective tau7 := by decide

/-- Each relabelled row of QR(7) is a Hamming word. -/
theorem qr7_rows : ∀ k : Fin 7, ∃ a : Fin 4 → ZMod 2, a ᵥ* hamGen = fun i => extQRGen 7 k (tau7 i) := by
  decide +kernel

/-- `tau7` as a permutation. -/
noncomputable def tau7e : Fin 8 ≃ Fin 8 := Equiv.ofBijective tau7 tau7_bijective

/-- **QR(7) extended is the tree's Hamming code**, relabelled by `tau7`: `{c ∘ tau7 : c ∈ QR(7)^} = ⟨hamGen⟩`. -/
theorem qr7_eq_ham : (rowCode (extQRGen 7)).map (LinearMap.funLeft (ZMod 2) (ZMod 2) tau7) = rowCode hamGen := by
  refine map_funLeft_eq _ _ tau7 tau7_bijective.2 ?_ ?_
  · rw [rowCode, _root_.range_vecMulLinear, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := qr7_rows k
    exact ⟨a, ha⟩
  · rw [finrank_rowCode hamGen hamR ham_R]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (qr_finrank 7 (by norm_num))

/-- **The prime rung `p = 7` is E8**: `y` is in Construction A of QR(7) extended exactly when `y ∘ tau7` is in the
tree's E8 (`cA`, `RH.OpenAIERH.Tensor.constructionA_e8`), and the relabelling keeps the dot product. -/
theorem qr7_lattice_e8 (y : Fin 8 → ℤ) : y ∈ constrA (extQRGen 7) ↔ y ∘ tau7e ∈ cA := by
  rw [← constrA_hamGen]
  exact constrA_perm (extQRGen 7) hamGen tau7e qr7_eq_ham y

/-! ### The extended QR code mod 23, from ym_gap

Ported raw from ym_gap's `YMGap/GolayQR.lean` (copied in `intake/raw/plans_2026-11-19/ym_gap_codes/YMGap/GolayQR.lean`),
under the wrapper namespace `RH.PrimeLadder.YMGap.GolayQR`, with its docstrings: the definitions only. Its theorems
that compare with ym_gap's `GolayCode` (`shift_mem`, `basis_eq`, `extQRCode_eq_golay`, `golay_eq_extendedQR`,
`isExtendedBinaryGolayCode_extQR`) are not ported: `GolayCode` is itself a port of the older thesis-folder Lean, which is
not used here. In their place the code is wired to the tree's Golay code `RH.CodeLadder.golayGen` below
(`extQRCode_eq_golayGen`). File names in the docstrings (`scratch_golay/…`) are ym_gap's. -/

namespace YMGap.GolayQR

/-- A binary word of length `n`. -/
abbrev BinWord (n : ℕ) := Fin n → ZMod 2

/-- The nonzero squares mod `23`. -/
def qrSet : Finset (ZMod 23) := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

/-- **The set is the squares mod `23`.** -/
theorem qrSet_eq_squares :
    qrSet = (Finset.univ.filter (fun x : ZMod 23 => x ≠ 0)).image (fun x => x ^ 2) := by
  decide

/-- The indicator of `qrSet + k`: the cyclic shift by `k` of the indicator of the squares. -/
def qrShift (k : ZMod 23) : BinWord 23 :=
  fun j => if (((j : ℕ) : ZMod 23) - k) ∈ qrSet then (1 : ZMod 2) else 0

/-- **The quadratic-residue code of length `23`**: the span of the twenty-three shifts. -/
def qrCode : Submodule (ZMod 2) (BinWord 23) :=
  Submodule.span (ZMod 2) (Set.range qrShift)

/-- The parity extension: the twenty-three letters, then their sum at index `23`. -/
def extendFun (w : BinWord 23) : BinWord 24 :=
  fun k => if h : k.1 < 23 then w ⟨k.1, h⟩ else ∑ j, w j

/-- The parity extension, as a linear map. -/
def extendL : BinWord 23 →ₗ[ZMod 2] BinWord 24 where
  toFun := extendFun
  map_add' := by
    intro u v
    funext k
    by_cases h : k.1 < 23 <;> simp [extendFun, h, Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    funext k
    by_cases h : k.1 < 23 <;> simp [extendFun, h, Finset.mul_sum]

/-- The relabelling of the twenty-four coordinates (Sage, `scratch_golay/qr23.sage`). -/
def sigma : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 5, 12, 18, 13, 10, 7, 19, 6, 22, 15, 14, 17, 23, 8, 16, 20, 11, 21, 9]

/-- `sigma` is a bijection. -/
theorem sigma_bijective : Function.Bijective sigma := by
  decide

/-- The extension followed by the relabelling, as a function. -/
def phiFun (w : BinWord 23) : BinWord 24 :=
  fun k => extendFun w (sigma k)

/-- The extension followed by the relabelling, as a linear map. -/
def phi : BinWord 23 →ₗ[ZMod 2] BinWord 24 :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) sigma ∘ₗ extendL

theorem phi_apply (w : BinWord 23) : phi w = phiFun w := rfl

/-- **The extended quadratic-residue code mod `23`, relabelled by `sigma`.** -/
def extQRCode : Submodule (ZMod 2) (BinWord 24) :=
  qrCode.map phi

end YMGap.GolayQR

open YMGap.GolayQR in
/-- The ported `qrSet` is the general `qr 23`. -/
theorem qrSet_eq_qr : qrSet = qr 23 := qrSet_eq_squares

open YMGap.GolayQR in
/-- The ported shifts are the general shifts at `p = 23`. -/
theorem qrShift_eq (a : ZMod 23) : qrShift a = ind 23 (qr 23) a := by
  funext j
  simp only [qrShift, ind, res, qrSet_eq_qr]
  by_cases h : ((j : ℕ) : ZMod 23) - a ∈ qr 23 <;> simp [h]

open YMGap.GolayQR in
/-- The ported parity extension is the general one at `p = 23`. -/
theorem extendL_eq : extendL = parExtL 23 := rfl

open YMGap.GolayQR in
/-- The ported QR code mod 23 is the general shift code at `p = 23`. -/
theorem qrCode_eq : qrCode = rowCode (shiftGen 23 (qr 23)) := by
  rw [qrCode, rowCode, _root_.range_vecMulLinear]
  congr 1
  ext w
  simp only [Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(resEquiv 23).symm a, ?_⟩
    show ind 23 (qr 23) (res 23 ((resEquiv 23).symm a)) = qrShift a
    rw [res_resEquiv_symm, qrShift_eq]
  · rintro ⟨k, rfl⟩
    exact ⟨res 23 k, qrShift_eq _⟩

/-- The relabelling of the extended QR code mod `23` onto the tree's Golay code (found by Sage): Golay letter `i` is QR
letter `tau23 i` (QR letters `0, …, 22` are the residues, `23` the parity digit). -/
def tau23 : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 5, 19, 15, 18, 22, 20, 16, 17, 21, 6, 11, 10, 13, 12, 7, 23, 9, 14, 8]

/-- The second relabelling, from ym_gap's `sigma`-relabelled code to the tree's Golay code: `tau23 = sigma ∘ rho`. -/
def rho : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 5, 11, 14, 7, 13, 20, 19, 16, 22, 12, 21, 9, 8, 6, 10, 17, 23, 15, 18]

theorem tau23_bijective : Function.Bijective tau23 := by decide

theorem rho_bijective : Function.Bijective rho := by decide

theorem sigma_comp_rho : YMGap.GolayQR.sigma ∘ rho = tau23 := by decide

/-- `tau23` as a permutation. -/
noncomputable def tau23e : Fin 24 ≃ Fin 24 := Equiv.ofBijective tau23 tau23_bijective

/-- Each relabelled row of QR(23) is a Golay word: the tree's `golayGen` is systematic, so the word is its first twelve
letters times `golayGen`. -/
theorem qr23_rows : ∀ k : Fin 23,
    (fun i : Fin 12 => LinearMap.funLeft (ZMod 2) (ZMod 2) tau23 (extQRGen 23 k) (Fin.castLE (by norm_num) i)) ᵥ* golayGen =
      LinearMap.funLeft (ZMod 2) (ZMod 2) tau23 (extQRGen 23 k) := by
  decide +kernel

/-- **QR(23) extended is the tree's Golay code**, relabelled by `tau23`: `{c ∘ tau23 : c ∈ QR(23)^} = ⟨golayGen⟩`. -/
theorem qr23_eq_golay :
    (rowCode (extQRGen 23)).map (LinearMap.funLeft (ZMod 2) (ZMod 2) tau23) = rowCode golayGen := by
  refine map_funLeft_eq _ _ tau23 tau23_bijective.2 ?_ ?_
  · rw [rowCode, _root_.range_vecMulLinear, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    show LinearMap.funLeft (ZMod 2) (ZMod 2) tau23 (extQRGen 23 k) ∈ rowCode golayGen
    rw [rowCode, LinearMap.mem_range]
    refine ⟨fun i : Fin 12 => LinearMap.funLeft (ZMod 2) (ZMod 2) tau23 (extQRGen 23 k) (Fin.castLE (by norm_num) i), ?_⟩
    rw [Matrix.vecMulLinear_apply]
    exact qr23_rows k
  · rw [finrank_rowCode golayGen golayR golay_R]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (qr_finrank 23 (by norm_num))

open YMGap.GolayQR in
/-- **Wired: ym_gap's extended QR code mod 23 is the tree's Golay code.** `extQRCode` (the parity extension of the span
of the twenty-three shifts, relabelled by ym_gap's `sigma`), relabelled once more by `rho`, is `⟨golayGen⟩`. -/
theorem extQRCode_eq_golayGen :
    extQRCode.map (LinearMap.funLeft (ZMod 2) (ZMod 2) rho) = rowCode golayGen := by
  rw [← qr23_eq_golay, rowCode_extQRGen, extQRCode, qrCode_eq, YMGap.GolayQR.phi, ← Submodule.map_comp,
    ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun i => ?_
  show extendFun w (sigma (rho i)) = parExt 23 w (tau23 i)
  rw [← sigma_comp_rho]
  rfl

/-- **The prime rung `p = 23` is the tree's Golay lattice** (`golay_even_unimodular`, `golay_lattice`, the Niemeier
lattice with roots `A₁²⁴`): `y` is in Construction A of QR(23) extended exactly when `y ∘ tau23` is in Construction A of
`golayGen`. -/
theorem qr23_lattice_golay (y : Fin 24 → ℤ) : y ∈ constrA (extQRGen 23) ↔ y ∘ tau23e ∈ constrA golayGen :=
  constrA_perm (extQRGen 23) golayGen tau23e qr23_eq_golay y

/-- A relabelling of the coordinates keeps the number of lattice vectors of each norm. -/
theorem ncard_norm_perm {k k' n : ℕ} (g : Matrix (Fin k) (Fin n) (ZMod 2)) (g' : Matrix (Fin k') (Fin n) (ZMod 2))
    (e : Fin n ≃ Fin n) (h : (rowCode g).map (LinearMap.funLeft (ZMod 2) (ZMod 2) e) = rowCode g') (N : ℤ) :
    {y : Fin n → ℤ | y ∈ constrA g ∧ y ⬝ᵥ y = N}.ncard = {y : Fin n → ℤ | y ∈ constrA g' ∧ y ⬝ᵥ y = N}.ncard := by
  have hset : {y : Fin n → ℤ | y ∈ constrA g' ∧ y ⬝ᵥ y = N} =
      (fun y => y ∘ e) '' {y : Fin n → ℤ | y ∈ constrA g ∧ y ⬝ᵥ y = N} := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      have hyy : (y ∘ e.symm) ∘ e = y := by
        funext i
        simp
      refine ⟨y ∘ e.symm, ⟨(constrA_perm g g' e h _).2 (by rw [hyy]; exact hy), ?_⟩, hyy⟩
      rw [← dot_comp_equiv e, hyy]
      exact hn
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      exact ⟨(constrA_perm g g' e h x).1 hx, by rw [dot_comp_equiv]; exact hn⟩
  rw [hset, Set.ncard_image_of_injective]
  intro a b hab
  funext i
  have := congrFun hab (e.symm i)
  simpa using this

/-- **The prime rung `p = 23` has 48 roots**: exactly 48 vectors with `y · y = 4` (norm 2 in `½ x · y`), the root system
`A₁²⁴`, as for the tree's Golay lattice (`golay_roots`). -/
theorem qr23_roots : {y : Fin 24 → ℤ | y ∈ constrA (extQRGen 23) ∧ y ⬝ᵥ y = 4}.ncard = 48 := by
  rw [ncard_norm_perm (extQRGen 23) golayGen tau23e qr23_eq_golay, golay_roots]

/-- **QR(7) extended has minimum weight 4** (the Hamming code's, `RH.CodeDescent.ham_minWeight`). -/
theorem qr7_minWeight : ∀ w ∈ rowCode (extQRGen 7), w ≠ 0 → 4 ≤ wt w :=
  minWeight_perm (extQRGen 7) hamGen tau7e qr7_eq_ham 4 RH.CodeDescent.ham_minWeight

/-- **QR(23) extended has minimum weight 8** (the Golay code's, `golay_minWeight`). -/
theorem qr23_minWeight : ∀ w ∈ rowCode (extQRGen 23), w ≠ 0 → 8 ≤ wt w :=
  minWeight_perm (extQRGen 23) golayGen tau23e qr23_eq_golay 8 golay_minWeight

/-- **The prime rung `p = 7` has 240 roots**, the 240 of E8 (`RH.CodeDescent.units_tower`). -/
theorem qr7_roots : {y : Fin 8 → ℤ | y ∈ constrA (extQRGen 7) ∧ y ⬝ᵥ y = 4}.ncard = 240 := by
  rw [ncard_norm_perm (extQRGen 7) hamGen tau7e qr7_eq_ham, constrA_hamGen, ← RH.CodeDescent.lam_three]
  exact RH.CodeDescent.units_tower.2.2.2

/-- **Rank 32, two ways.** The prime rung `p = 31` (the extended QR code `[32, 16]`) and the hole rung `r = 2` (the middle
Reed–Muller code `RM(2, 5)`, `RH.CodeDescent.rm_middle_even_unimodular`) both give an even unimodular lattice of rank
32 and index `2^16`. They are not isometric (`rung32_not_isometric`, below). -/
theorem rung32_two_ways :
    (EvenUnimodular (extQRGen 31) ∧ (constrA (extQRGen 31)).index = 2 ^ 16) ∧
    (EvenUnimodular (RH.CodeDescent.monGen 2 (2 * 2 + 1)) ∧
      (constrA (RH.CodeDescent.monGen 2 (2 * 2 + 1))).index = 2 ^ 16) := by
  refine ⟨qr_evenUnimodular 31 (by norm_num), ?_⟩
  have h := RH.CodeDescent.rm_middle_even_unimodular 2 (by norm_num)
  exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- The tree's rank-32 QR code (`RH.OpenAIERH.Tensor.qrGenF`, `Rung32`: the 31 translates of `{0} ∪ N` with `0` at
infinity, and the all-ones word) from `extQRGen 31`: row `t < 31` is the sum of the rows `k ≠ t`, row 31 the sum of all. -/
theorem qrGenF_rows :
    (Matrix.of fun (t : Fin 32) (k : Fin 31) => if t.val = 31 then (1 : ZMod 2) else if k.val = t.val then 0 else 1) *
      extQRGen 31 = qrGenF := by
  decide +kernel

/-- `extQRGen 31` from the tree's `qrGenF`: row `k` is row `k` plus the all-ones row. -/
theorem extQRGen31_rows :
    (Matrix.of fun (k : Fin 31) (t : Fin 32) => if t.val = k.val ∨ t.val = 31 then (1 : ZMod 2) else 0) * qrGenF =
      extQRGen 31 := by
  decide +kernel

/-- **The prime rung `p = 31` is the tree's rank-32 Frobenius-side code**: the general extended QR code at `p = 31`
equals `RH.OpenAIERH.Tensor.qrGenF` on the nose (residues `0, …, 30`, infinity `31`). -/
theorem qr31_eq_qrGenF : rowCode (extQRGen 31) = rowCode qrGenF := by
  apply le_antisymm
  · rw [← extQRGen31_rows]
    exact rowCode_mul_le _ _
  · rw [← qrGenF_rows]
    exact rowCode_mul_le _ _

theorem constrA_qr31 : constrA (extQRGen 31) = constrA qrGenF := by
  rw [constrA, constrA, qr31_eq_qrGenF]

/-- **The prime rung `p = 31` has the tree's certified basis** (`RH.OpenAIERH.Tensor.qr_lattice`): Construction A of
`extQRGen 31` is isometric to `ℤ³²` with the even Gram form `qrG` of determinant `±1`. -/
theorem qr31_lattice :
    (∃ e : (Fin 32 → ℤ) ≃+ constrA (extQRGen 31),
      ∀ c c', (e c : Fin 32 → ℤ) ⬝ᵥ (e c' : Fin 32 → ℤ) = 2 * (c ⬝ᵥ (qrG *ᵥ c'))) ∧
    (∀ c : Fin 32 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (qrG *ᵥ c)) ∧ IsUnit qrG.det := by
  rw [constrA_qr31]
  exact qr_lattice

/-- **QR(31) extended has minimum weight 8**: doubly even (`qr_doublyEven`) and no word of weight 4 (the tree's
`qr_no_weight4`, a kernel count of all `2^16` words). -/
theorem qr31_minWeight : ∀ w ∈ rowCode (extQRGen 31), w ≠ 0 → 8 ≤ wt w := by
  intro w hw hw0
  have h4 := qr_doublyEven 31 (by norm_num) w hw
  have hne4 : wt w ≠ 4 := by
    have hF : wtF w = wt w := by
      unfold wtF wt
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      rcases RH.CodeDescent.zmod2_cases (w x) with h | h <;> simp [h]
    rw [← hF]
    exact qr_no_weight4 (qr31_eq_qrGenF ▸ hw)
  have hne0 : wt w ≠ 0 := fun h0 => hw0 (eq_zero_of_wt w h0)
  obtain ⟨c, hc⟩ := h4
  omega

/-- **The prime rung `p = 31` has exactly 64 roots**, the frame `±2eᵢ` (minimum weight `8 ≥ 5`,
`RH.CodeDescent.roots_count`); so does the hole rung `RM(2, 5)`. -/
theorem qr31_roots : {y : Fin (31 + 1) → ℤ | y ∈ constrA (extQRGen 31) ∧ y ⬝ᵥ y = 4}.ncard = 64 := by
  rw [RH.CodeDescent.roots_count (extQRGen 31) fun w hw hw0 => le_trans (by norm_num) (qr31_minWeight w hw hw0)]

/-- **The two rank-32 rungs are different lattices.** No isometry carries Construction A of the hole rung `RM(2, 5)` onto
Construction A of the prime rung QR(31): the tree's `rank32_lattices_not_isometric` (`Isometry32`), through
`constrA_monGen_two_five` and `constrA_qr31`. What distinguishes them (proved there): both have only the 64 roots
`±2eᵢ`, so an isometry would be a signed permutation carrying one code onto the other; and the minimum words of
`RM(2, 5)` have a fourth point through any three coordinates (`fourthPoint_rm`), those of QR(31) do not
(`not_fourthPoint_qr`). -/
theorem rung32_not_isometric :
    ¬ ∃ e : constrA (RH.CodeDescent.monGen 2 5) ≃+ constrA (extQRGen 31),
      ∀ y y' : constrA (RH.CodeDescent.monGen 2 5),
        (e y : Fin 32 → ℤ) ⬝ᵥ (e y' : Fin 32 → ℤ) = (y : Fin 32 → ℤ) ⬝ᵥ (y' : Fin 32 → ℤ) := by
  rw [RH.CodeDescent.constrA_monGen_two_five, constrA_qr31]
  exact rank32_lattices_not_isometric

/-- **The prime rung `p = 47`**: an even unimodular lattice of rank 48, index `2^24`. -/
theorem rung48 : EvenUnimodular (extQRGen 47) ∧ (constrA (extQRGen 47)).index = 2 ^ 24 :=
  qr_evenUnimodular 47 (by norm_num)

/-! ## 6. The three ladders -/

/-- **The three ladders of even unimodular lattices, in one theorem.** Each rung is Construction A of a binary code with
the form `½ x · y`, an even unimodular lattice (`EvenUnimodular`: integral, even, its own dual) whose rank is the length
of the code, written in its type:

* **blocks**: `k` Hamming blocks (`hamPow k`), rank `8k`, for every `k` (`E8^k`, `RH.CodeLadder.e8Pow_lattice`); every
  member of the shtuka family at rung `k` has a genus of rank `8k` (`RH.CodeLadder.rung_on_family`);
* **holes**: the middle Reed–Muller code `RM(r, 2r + 1)` (`monGen r (2r + 1)`), rank `2^{2r+1}` = 8, 32, 128, …, for
  every `r ≥ 1` (`RH.CodeDescent.rm_middle_even_unimodular`);
* **primes**: the extended quadratic-residue code (`extQRGen p`), rank `p + 1` = 8, 24, 32, 48, 72, 80, …, for every prime
  `p ≡ 7 (mod 8)` (`qr_evenUnimodular`).

Each with its index `[ℤⁿ : L] = 2^{n/2}`. At rank 8 the three ladders meet in one lattice, E8 (`cA`): the Hamming block,
`RM(1, 3)`, and QR(7) after the relabelling `tau7`. -/
theorem three_ladders :
    (∀ k : ℕ, EvenUnimodular (hamPow k) ∧ (constrA (hamPow k)).index = 2 ^ (k * 4) ∧
      ∀ S : RH.ShtukaFamily.Shtuka k, S.G.rank = k * 8) ∧
    (∀ r : ℕ, 1 ≤ r → EvenUnimodular (RH.CodeDescent.monGen r (2 * r + 1)) ∧
      (constrA (RH.CodeDescent.monGen r (2 * r + 1))).index = 2 ^ (4 ^ r)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p % 8 = 7 →
      EvenUnimodular (extQRGen p) ∧ (constrA (extQRGen p)).index = 2 ^ ((p + 1) / 2)) ∧
    (constrA hamGen = cA ∧ constrA (RH.CodeDescent.monGen 1 3) = cA ∧
      ∀ y : Fin 8 → ℤ, y ∈ constrA (extQRGen 7) ↔ y ∘ tau7e ∈ cA) := by
  refine ⟨fun k => ?_, fun r hr => ?_, fun p _ hp => qr_evenUnimodular p hp, constrA_hamGen,
    RH.CodeDescent.constrA_monGen_one_three, qr7_lattice_e8⟩
  · have h := hamPow_even_unimodular k
    exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2, fun S => (rung_on_family S).1⟩
  · have h := RH.CodeDescent.rm_middle_even_unimodular r hr
    exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- **Where the ladders share a rank.** Rank 8: all three give E8 (`three_ladders`); the prime rung has its 240 roots
(`qr7_roots`). Rank 24: the prime rung is the tree's Golay lattice `N(A₁²⁴)` after the relabelling `tau23`, with 48 roots
(`qr23_lattice_golay`, `qr23_roots`); the block rung there is `E8³` (its root count is not proved here). Rank 32: the
prime rung QR(31) and the hole rung `RM(2, 5)` are both even unimodular of index `2^16`, both with only the 64 roots
`±2eᵢ` (`qr31_roots`), and they are not isometric (`rung32_not_isometric`). -/
theorem ladders_meet :
    {y : Fin 8 → ℤ | y ∈ constrA (extQRGen 7) ∧ y ⬝ᵥ y = 4}.ncard = 240 ∧
    (∀ y : Fin 24 → ℤ, y ∈ constrA (extQRGen 23) ↔ y ∘ tau23e ∈ constrA golayGen) ∧
    {y : Fin 24 → ℤ | y ∈ constrA (extQRGen 23) ∧ y ⬝ᵥ y = 4}.ncard = 48 ∧
    (EvenUnimodular (extQRGen 31) ∧ (constrA (extQRGen 31)).index = 2 ^ 16) ∧
    (EvenUnimodular (RH.CodeDescent.monGen 2 (2 * 2 + 1)) ∧
      (constrA (RH.CodeDescent.monGen 2 (2 * 2 + 1))).index = 2 ^ 16) ∧
    {y : Fin (31 + 1) → ℤ | y ∈ constrA (extQRGen 31) ∧ y ⬝ᵥ y = 4}.ncard = 64 ∧
    ¬ ∃ e : constrA (RH.CodeDescent.monGen 2 5) ≃+ constrA (extQRGen 31),
      ∀ y y' : constrA (RH.CodeDescent.monGen 2 5),
        (e y : Fin 32 → ℤ) ⬝ᵥ (e y' : Fin 32 → ℤ) = (y : Fin 32 → ℤ) ⬝ᵥ (y' : Fin 32 → ℤ) :=
  ⟨qr7_roots, qr23_lattice_golay, qr23_roots, rung32_two_ways.1, rung32_two_ways.2, qr31_roots,
    rung32_not_isometric⟩

end RH.PrimeLadder
