import Mathlib
import Vendor.Whole.Dec14.PrimeLadder.PrimeLadder

/-!
# Turyn: Golay from three copies of OpenAI's tensor and one twist; Leech from three E8s

Tom, 2026-12-14: "are we sure the golay codes isn't openAI tensors just arranged that way", then "Yes, build it".

**The answer.** The extended Hamming code `H` is OpenAI's tensor: `rmCode`, the code of the rung-3 code tensor
`code ℚ 3 = tpow (hole ℚ) 3` (`RH.OpenAIERH.Tensor.code_eq_tpow`, `code_row_word`). The Golay code is not a tensor power,
but it is three copies of `H` glued by Turyn's map `(a, b, x) ↦ (a + x, b + x, a + b + x)` (Turyn 1967), one copy
relabelled by a twist `π` that is *not* one of the tensor's relabellings. Exactly:

* **The twist** (§1–§4) is field inversion `x ↦ x⁻¹` on `F₈ = F₂[α]/(α³ + α + 1)` read on the 8 points by their bits
  (`inv8`, `inv8_mul`). `H` is the extended cyclic code of `1 + x + x³` and `π(H)` the one of the reversed polynomial
  `1 + x² + x³` (`rmCode_eq_cyc`, `piH_eq_cyc`). `π` is APN (`inv8_apn`, `inv8_two_to_one`); for *any* APN permutation
  `H ∩ π(H) = {0, 𝟙}` (`inter_of_apn`: the weight-4 words of `H` are the 2-flats, `rmWord_flat`, `flat_rmWord`, and a
  2-flat's image is a 2-flat only if its four points sum to 0, `flat_sum`, `flat_of_sum`, `rmWord_supp_sum`). The affine
  maps of the cube, `AGL(3, 2)`, send `H` onto `H` (`affine_eq`); `π` is not affine (`inv8_not_affine`), `π(H) ≠ H`.
* **Walsh spectra in OpenAI's terms** (§5). A relabelled row of the code tensor, `y ↦ code(u, f y)`, under OpenAI's code
  transform `walsh`: an affine `f` gives a single character, `±8` at one point (`walsh_affine`, from OpenAI's
  `sum_code_mul`); the twist gives `0, ±4` only, each row spreading its energy `64` over four points (`walsh_inv8`,
  `walshZ_inv8`, `walshZ_inv8_parseval`): almost bent, `4 = 2^{(3+1)/2} = √2 · √8`, square-root size. The 2-adic price:
  every coefficient of an affine map is divisible by `2³` (the full `n log 2` of OpenAI's `price_walsh_two_adic`,
  `affine_two_adic`); the twist's are divisible by `2²` and not all by `2³` (`twist_two_adic`).
* **Turyn's code** (§6). `T = {(a + x, b + x, a + b + x) : a, b ∈ H, x ∈ π(H)}` (`turyn`, `turynCode_eq`): dimension 12,
  self-dual, doubly even, weights `1, 759, 2576, 759, 1` and minimum weight 8 by counting all 4096 words in the kernel
  (`turyn_wcount`, `turyn_minWeight`), and, relabelled by `turynSigma` (Sage), the tree's Golay code `⟨golayGen⟩`
  (`turyn_eq_golay`), hence QR(23) extended (`turyn_eq_QR`, through `RH.PrimeLadder.extQRCode_eq_golayGen`).
* **The control** (§7). Without the twist, `{(a + x, b + x, a + b + x) : a, b, x ∈ H}` is `Hamming³` (`turyn0_eq_ham3`),
  the tree's block rung at 24, with 42 words of weight 4 (`turyn0_wcount_four`, `turyn0_weight_four`): the twist is
  exactly what kills weight 4. `golay_from_tensor` states it all in one theorem.
* **Leech from three E8s** (§8). In the tree's E8 (`cA`), `A = had(E8)` (the Hadamard doubling of the bit-0 pairs,
  `latA_eq_had`) and `B = w(A)`, `w = s₅s₃s₁s₀` four simple reflections (`mem_latB_iff`, `KB_eq`; the shortest such word,
  Sage), are copies of `√2 E8` (`dot_sim`) with `A ∩ B = 2E8` (`latA_inf_latB`, a mod-2 certificate). The lattice
  `Λ = {(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ B}` (`leechT`), with `¼ u · u'`, is even (`leechT_even`, structurally),
  integral, of rank 24 and unimodular (`leechT_lattice`, a certified basis `leechB` with Gram `leechG`), and has no roots:
  `u · u ≥ 16` for `u ≠ 0` (`leechT_min`, `leechT_no_roots`), structurally from `A ∩ B = 2E8`, the minimum 2 of E8
  (`RH.CodeDescent.lam_norm_ge`) and evenness. `leech_from_three_E8` states it in one theorem.

Cited, not proved here: Conway's theorem that an even unimodular rank-24 lattice without roots is the Leech lattice (Sage
finds an explicit isometry with the Golay-built Leech lattice and counts 196560 minimal vectors: receipt
`compute/receipts/2026-12-14_turyn/`); that the Walsh coefficients are Kloosterman sums over `F₈`, equal to
`#E_a(F₈) − 8` for `E_a : y² + xy = x³ + a` (Lachaud–Wolfmann), whose square-root size is Hasse's bound, RH for these
curves (the tree's `WeilConjectures.hasse_elliptic_curve`, not linked here; checked in Sage); `|Aut(Golay)| = |M₂₄|`.
-/

set_option autoImplicit false

namespace RH.Turyn

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.PrimeLadder

/-! ## 1. The cube as the field `F₈`, and the twist -/

/-- The vector `(c₀, c₁, c₂)` of `F₂³` as a point of the cube: `c₀ + 2c₁ + 4c₂`. Inverse of the tree's `vecOf`. -/
def ofVec (v : Fin 3 → ZMod 2) : Fin 8 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val, by
    have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1); have h2 := ZMod.val_lt (v 2); omega⟩

theorem vecOf_ofVec : ∀ v : Fin 3 → ZMod 2, vecOf (ofVec v) = v := by decide +kernel

theorem ofVec_vecOf : ∀ x : Fin 8, ofVec (vecOf x) = x := by decide +kernel

/-- Multiplication in `F₈ = F₂[α]/(α³ + α + 1)` on coefficient vectors, `(c₀, c₁, c₂) ↔ c₀ + c₁α + c₂α²`: the
product's coefficients `c₀, …, c₄` of `1, …, α⁴`, reduced by `α³ = α + 1`, `α⁴ = α² + α`. -/
def f8mul (p q : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![p 0 * q 0 + (p 1 * q 2 + p 2 * q 1),
    p 0 * q 1 + p 1 * q 0 + (p 1 * q 2 + p 2 * q 1) + p 2 * q 2,
    p 0 * q 2 + p 1 * q 1 + p 2 * q 0 + p 2 * q 2]

/-- The product of two points of the cube in `F₈`. -/
def pmul (x y : Fin 8) : Fin 8 := ofVec (f8mul (vecOf x) (vecOf y))

/-- `α = 2` (bit 1) satisfies `α³ = α + 1`: the field is `F₂[α]/(α³ + α + 1)`. -/
theorem alpha_cubed : pmul 2 (pmul 2 2) = 3 := by decide

/-- The twist: field inversion `x ↦ x⁻¹` on `F₈`, `0 ↦ 0`, read on the 8 points through their bits. -/
def inv8 : Fin 8 → Fin 8 := ![0, 1, 5, 6, 7, 2, 3, 4]

/-- **`inv8` is field inversion**: `x · inv8 x = 1` for `x ≠ 0`, and `inv8 0 = 0`. -/
theorem inv8_mul : ∀ x : Fin 8, x ≠ 0 → pmul x (inv8 x) = 1 := by decide

theorem inv8_zero : inv8 0 = 0 := rfl

theorem inv8_inv8 : ∀ x : Fin 8, inv8 (inv8 x) = x := by decide

/-- The twist as a permutation of the 8 points. -/
def invPerm : Equiv.Perm (Fin 8) := ⟨inv8, inv8, inv8_inv8, inv8_inv8⟩

theorem invPerm_apply (x : Fin 8) : invPerm x = inv8 x := rfl

/-! ## 2. The two Hamming codes: the cube's code and its twist -/

/-- The relabelling of a word by a map of the points: `w ↦ w ∘ f`. -/
abbrev relab (f : Fin 8 → Fin 8) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) f

/-- `H′ = π(H)`: the cube's code `rmCode` (rung 3 of OpenAI's tensor) relabelled by the twist. -/
def piH : Submodule (ZMod 2) (Fin 8 → ZMod 2) := rmCode.map (relab inv8)

/-- The generator rows of `H′`: the rows of `hamGen` read through the twist. -/
def hamPi : Matrix (Fin 4) (Fin 8) (ZMod 2) := Matrix.of fun i => relab inv8 (hamGen i)

theorem rowCode_hamPi : rowCode hamPi = piH := by
  rw [hamPi, rowCode_of_map, rowCode_hamGen, piH]

/-- The points `α^i`, `i = 0, …, 6`: `expPt i = α^i` as a point (`expPt_succ`). -/
def expPt : Fin 7 → Fin 8 := ![1, 2, 4, 3, 6, 7, 5]

theorem expPt_zero : expPt 0 = 1 := rfl

theorem expPt_succ : ∀ i : Fin 7, expPt (i + 1) = pmul 2 (expPt i) := by decide

/-- The discrete logarithm of a nonzero point. -/
def logPt : Fin 8 → Fin 7 := ![0, 0, 1, 3, 2, 6, 4, 5]

theorem expPt_logPt : ∀ x : Fin 8, x ≠ 0 → expPt (logPt x) = x := by decide

/-- The extended cyclic code word of `x^j g(x)`: position `α^i` carries the coefficient `g_{i − j}` (indices mod 7),
position `0` carries the parity. -/
def extCyc (g : Fin 7 → ZMod 2) (j : Fin 7) : Fin 8 → ZMod 2 :=
  fun x => if x = 0 then ∑ i, g i else g (logPt x - j)

/-- The generator of the extended cyclic code of `g`: the words of `g, xg, x²g, x³g`. -/
def cycGen (g : Fin 7 → ZMod 2) : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun j => extCyc g (Fin.castLE (by norm_num) j)

/-- `g(x) = 1 + x + x³`. -/
def gPoly : Fin 7 → ZMod 2 := ![1, 1, 0, 1, 0, 0, 0]

/-- The reversed polynomial `x³g(1/x) = 1 + x² + x³`. -/
def gRev : Fin 7 → ZMod 2 := ![1, 0, 1, 1, 0, 0, 0]

theorem cyc_H_eq : cycGen gPoly = (!![1, 0, 0, 1; 1, 1, 0, 0; 1, 1, 1, 0; 1, 1, 1, 1] : Matrix (Fin 4) (Fin 4) (ZMod 2)) * hamGen := by decide +kernel

theorem H_cyc_eq : hamGen = (!![1, 0, 1, 1; 1, 1, 1, 1; 0, 1, 1, 0; 0, 0, 1, 1] : Matrix (Fin 4) (Fin 4) (ZMod 2)) * cycGen gPoly := by decide +kernel

theorem cyc_piH_eq : cycGen gRev = (!![1, 0, 1, 1; 1, 1, 1, 1; 1, 1, 1, 0; 1, 1, 0, 0] : Matrix (Fin 4) (Fin 4) (ZMod 2)) * hamPi := by decide +kernel

theorem piH_cyc_eq : hamPi = (!![1, 1, 0, 1; 1, 1, 0, 0; 0, 0, 1, 1; 0, 1, 1, 0] : Matrix (Fin 4) (Fin 4) (ZMod 2)) * cycGen gRev := by decide +kernel

/-- **`H` is the extended cyclic Hamming code of `1 + x + x³`** on the points `α^i` of `F₈` and the parity point `0`. -/
theorem rmCode_eq_cyc : rowCode (cycGen gPoly) = rmCode := by
  rw [← rowCode_hamGen]
  refine le_antisymm ?_ ?_
  · rw [cyc_H_eq]; exact rowCode_mul_le _ _
  · conv_lhs => rw [H_cyc_eq]
    exact rowCode_mul_le _ _

/-- **`π(H)` is the extended cyclic Hamming code of the reversed polynomial `1 + x² + x³`.** -/
theorem piH_eq_cyc : rowCode (cycGen gRev) = piH := by
  rw [← rowCode_hamPi]
  refine le_antisymm ?_ ?_
  · rw [cyc_piH_eq]; exact rowCode_mul_le _ _
  · conv_lhs => rw [piH_cyc_eq]
    exact rowCode_mul_le _ _

/-! ## 3. APN: the twist never maps a 2-flat to a 2-flat, so `H ∩ π(H) = {0, 𝟙}` -/

/-- A map of the cube is almost perfect nonlinear (APN): the four values on any 2-flat `{x, x+a, x+b, x+a+b}`
(`a, b ≠ 0`, `a ≠ b`) never sum to `0` in `F₂³`. -/
def IsAPN (f : Fin 8 → Fin 8) : Prop :=
  ∀ x a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
    vecOf (f x) + vecOf (f (x ^^^ a)) + vecOf (f (x ^^^ b)) + vecOf (f (x ^^^ a ^^^ b)) ≠ 0

/-- **The twist is APN** (the 2-flat form). -/
theorem inv8_apn : IsAPN inv8 := by
  unfold IsAPN
  decide +kernel

/-- **The twist is APN** (the derivative form): for `a ≠ 0`, `x ↦ π(x + a) + π(x)` is at most 2-to-1. -/
theorem inv8_two_to_one : ∀ a : Fin 8, a ≠ 0 → ∀ c : Fin 8, #{x | inv8 (x ^^^ a) ^^^ inv8 x = c} ≤ 2 := by
  decide +kernel

/-- The support of a word: the points where it is `1`. -/
def supp (w : Fin 8 → ZMod 2) : Finset (Fin 8) := univ.filter fun x => w x = 1

/-- **The weight-4 words of `H` are the 2-flats**: the support of every nonconstant word of the cube's code is a 2-flat
`{x, x+a, x+b, x+a+b}`. -/
theorem rmWord_flat : ∀ p : (Fin 3 → ZMod 2) × ZMod 2, rmWord p ≠ 0 → rmWord p ≠ 1 →
    ∃ x a b : Fin 8, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ∀ y, rmWord p y = 1 ↔ (y = x ∨ y = x ^^^ a ∨ y = x ^^^ b ∨ y = x ^^^ a ^^^ b) := by
  decide +kernel

/-- **Every 2-flat is the support of a word of `H`.** With `rmWord_flat`: the nonconstant words of `H` are exactly the
`14` affine 2-flats (`RH.CodeLadder.ham_wcount`: `14` words of weight 4). -/
theorem flat_rmWord : ∀ x a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
    ∃ p : (Fin 3 → ZMod 2) × ZMod 2,
      ∀ y, rmWord p y = 1 ↔ (y = x ∨ y = x ^^^ a ∨ y = x ^^^ b ∨ y = x ^^^ a ^^^ b) := by
  decide +kernel

/-- The four points of a 2-flat sum to `0`. -/
theorem flat_sum : ∀ x a b : Fin 8,
    vecOf x + vecOf (x ^^^ a) + vecOf (x ^^^ b) + vecOf (x ^^^ a ^^^ b) = 0 := by
  decide +kernel

/-- Four points summing to `0` are a 2-flat: `{p, q, r, s} = {p, p + a, p + b, p + a + b}` with `a = p + q`,
`b = p + r`. With `flat_sum`: four distinct points form a 2-flat exactly when they sum to `0`. -/
theorem flat_of_sum : ∀ p q r s : Fin 8, vecOf p + vecOf q + vecOf r + vecOf s = 0 →
    q = p ^^^ (p ^^^ q) ∧ r = p ^^^ (p ^^^ r) ∧ s = p ^^^ (p ^^^ q) ^^^ (p ^^^ r) := by
  decide +kernel

/-- The support of every word of `H` sums to `0`. -/
theorem rmWord_supp_sum : ∀ p : (Fin 3 → ZMod 2) × ZMod 2, ∑ y ∈ supp (rmWord p), vecOf y = 0 := by
  decide +kernel

/-- The four points of a 2-flat are distinct. -/
theorem flat_distinct : ∀ x a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
    x ∉ ({x ^^^ a, x ^^^ b, x ^^^ a ^^^ b} : Finset (Fin 8)) ∧ x ^^^ a ∉ ({x ^^^ b, x ^^^ a ^^^ b} : Finset (Fin 8)) ∧
      x ^^^ b ≠ x ^^^ a ^^^ b := by
  decide +kernel

/-- **APN ⇒ `H ∩ π(H) = {0, 𝟙}`, for every APN permutation `π` of the cube.** A word of `H ∩ π(H)` other than `0, 𝟙` has
a 2-flat as support (`rmWord_flat`); `π` maps it onto the support of a word of `H`, whose points sum to `0`
(`rmWord_supp_sum`); APN says they do not. -/
theorem inter_of_apn (π : Equiv.Perm (Fin 8)) (hπ : IsAPN π) {w : Fin 8 → ZMod 2} (hw : w ∈ rmCode)
    (hw' : w ∈ rmCode.map (relab π)) : w = 0 ∨ w = 1 := by
  obtain ⟨p, rfl⟩ := hw
  obtain ⟨w', ⟨p', rfl⟩, hpp⟩ := hw'
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨x, a, b, ha, hb, hab, hsupp⟩ := rmWord_flat p hne.1 hne.2
  have hval : ∀ y, rmWord p' (π y) = rmWord p y := fun y => congrFun hpp y
  have hS : supp (rmWord p) = {x, x ^^^ a, x ^^^ b, x ^^^ a ^^^ b} := by
    ext y
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact hsupp y
  have hmap : supp (rmWord p') = (supp (rmWord p)).map π.toEmbedding := by
    ext y
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hy
      exact ⟨π.symm y, by rw [← hval, Equiv.apply_symm_apply]; exact hy, Equiv.apply_symm_apply π y⟩
    · rintro ⟨z, hz, rfl⟩
      rw [hval]
      exact hz
  have h0 := rmWord_supp_sum p'
  rw [hmap, Finset.sum_map, hS] at h0
  obtain ⟨d1, d2, d3⟩ := flat_distinct x a b ha hb hab
  rw [Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert (by simpa using d3), Finset.sum_singleton] at h0
  simp only [Equiv.toEmbedding_apply] at h0
  exact hπ x a b ha hb hab (by rw [← h0]; abel)

/-- **`H ∩ π(H) = {0, 𝟙}`** for the twist `π = x ↦ x⁻¹`. -/
theorem inter_H_piH {w : Fin 8 → ZMod 2} (hw : w ∈ rmCode) (hw' : w ∈ piH) : w = 0 ∨ w = 1 :=
  inter_of_apn invPerm inv8_apn hw hw'

/-- `0` and `𝟙` lie in both codes. -/
theorem one_mem_H : (1 : Fin 8 → ZMod 2) ∈ rmCode := ⟨(0, 1), by decide⟩

theorem one_mem_piH : (1 : Fin 8 → ZMod 2) ∈ piH := ⟨1, one_mem_H, rfl⟩

/-! ## 4. The twist is not a symmetry of the tensor -/

/-- The affine map `x ↦ Ax + c` of the cube `F₂³`, on the 8 points. -/
def affPt (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Fin 3 → ZMod 2) (x : Fin 8) : Fin 8 := ofVec (A *ᵥ vecOf x + c)

theorem rmWord_eq_dot (p : (Fin 3 → ZMod 2) × ZMod 2) (x : Fin 8) : rmWord p x = p.1 ⬝ᵥ vecOf x + p.2 := by
  simp [rmWord, vecOf, dotProduct]

/-- An affine relabelling sends the word of `(a, b)` to the word of `(aA, a·c + b)`. -/
theorem rmWord_affPt (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Fin 3 → ZMod 2) (p : (Fin 3 → ZMod 2) × ZMod 2)
    (x : Fin 8) : rmWord p (affPt A c x) = rmWord (p.1 ᵥ* A, p.1 ⬝ᵥ c + p.2) x := by
  rw [rmWord_eq_dot, rmWord_eq_dot, affPt, vecOf_ofVec, dotProduct_add, Matrix.dotProduct_mulVec]
  ring

/-- **Every affine map of the cube sends `H` into `H`.** -/
theorem affine_le (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Fin 3 → ZMod 2) : rmCode.map (relab (affPt A c)) ≤ rmCode := by
  rintro w ⟨w', ⟨p, rfl⟩, rfl⟩
  exact ⟨(p.1 ᵥ* A, p.1 ⬝ᵥ c + p.2), funext fun x => (rmWord_affPt A c p x).symm⟩

/-- **The affine maps of the cube (`AGL(3, 2)`) are symmetries of `H`**: an invertible `A` sends `H` onto `H`. -/
theorem affine_eq (A A' : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hA : A' * A = 1) (c : Fin 3 → ZMod 2) :
    rmCode.map (relab (affPt A c)) = rmCode := by
  refine le_antisymm (affine_le A c) ?_
  rintro w ⟨q, rfl⟩
  refine ⟨rmWord (q.1 ᵥ* A', (q.1 ᵥ* A') ⬝ᵥ c + q.2), ⟨_, rfl⟩, funext fun x => ?_⟩
  show rmWord _ (affPt A c x) = rmWord q x
  rw [rmWord_affPt, Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
  rw [rmWord_eq_dot, rmWord_eq_dot]
  simp only
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (h2) * ((q.1 ᵥ* A') ⬝ᵥ c)

/-- The relabelled word `hamGen 1 ∘ π` is in `π(H)` and is neither `0` nor `𝟙`. -/
theorem piWord_mem : relab inv8 (rmWord (![1, 0, 0], 0)) ∈ piH := ⟨_, ⟨_, rfl⟩, rfl⟩

theorem piWord_ne : relab inv8 (rmWord (![1, 0, 0], 0)) ≠ 0 ∧ relab inv8 (rmWord (![1, 0, 0], 0)) ≠ 1 := by
  decide +kernel

/-- **`π(H) ≠ H`**: the twist is not a symmetry of the cube's code. -/
theorem piH_ne_H : piH ≠ rmCode := by
  intro h
  have hm := piWord_mem
  rcases inter_H_piH (h ▸ hm) hm with h0 | h1
  · exact piWord_ne.1 h0
  · exact piWord_ne.2 h1

/-- **The twist is not affine**: `π ∉ AGL(3, 2)`, so it is not one of the tensor's relabellings. -/
theorem inv8_not_affine (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Fin 3 → ZMod 2) : inv8 ≠ affPt A c := by
  intro h
  have hle : piH ≤ rmCode := by
    rw [piH, h]
    exact affine_le A c
  have hm := piWord_mem
  rcases inter_H_piH (hle hm) hm with h0 | h1
  · exact piWord_ne.1 h0
  · exact piWord_ne.2 h1

/-! ## 5. Walsh spectra: one character for the tensor's relabellings, square-root size for the twist -/

/-- The inverse of `cubeOf`: the cube point `y` as `y₀ + 2y₁ + 4y₂`. -/
def cubeIdx (y : Cube 3) : Fin 8 :=
  ⟨(y 0).val + 2 * (y 1).val + 4 * (y 2).val, by
    have h0 := (y 0).isLt; have h1 := (y 1).isLt; have h2 := (y 2).isLt; omega⟩

theorem cubeIdx_cubeOf : ∀ x : Fin 8, cubeIdx (cubeOf x) = x := by decide +kernel

theorem cubeOf_cubeIdx : ∀ y : Cube 3, cubeOf (cubeIdx y) = y := by decide +kernel

/-- The 8 points are the cube of OpenAI's tensor. -/
def cubeEquiv : Fin 8 ≃ Cube 3 := ⟨cubeOf, cubeIdx, cubeIdx_cubeOf, cubeOf_cubeIdx⟩

/-- Row `u` of OpenAI's code tensor `code ℚ 3`, read through a map `f` of the points: `y ↦ code(u, f y)`. -/
def twistRow (f : Fin 8 → Fin 8) (u : Fin 8) : Cube 3 → ℚ := fun y => code ℚ 3 (cubeOf u, cubeOf (f (cubeIdx y)))

/-- The sign `(−1)^{a·x}`, an entry of the code tensor, as an integer. -/
def chiZ (a x : Fin 8) : ℤ := if rmWord (vecOf a, 0) x = 1 then -1 else 1

/-- The Walsh coefficient `Σ_x (−1)^{u·f(x) + x·v}` of `f`, as an integer. -/
def walshZ (f : Fin 8 → Fin 8) (u v : Fin 8) : ℤ := ∑ x : Fin 8, chiZ u (f x) * chiZ x v

/-- OpenAI's code transform `walsh` of a relabelled row of the tensor is the Walsh coefficient of the relabelling. -/
theorem walsh_twistRow (f : Fin 8 → Fin 8) (u v : Fin 8) :
    walsh ℚ (twistRow f u) (cubeOf v) = (walshZ f u v : ℚ) := by
  unfold walsh twistRow walshZ
  rw [← cubeEquiv.sum_comp]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  show code ℚ 3 (cubeOf u, cubeOf (f (cubeIdx (cubeOf x)))) * code ℚ 3 (cubeOf x, cubeOf v) = _
  rw [cubeIdx_cubeOf, code_row_word, code_row_word]
  unfold chiZ
  split_ifs <;> norm_num

/-- An affine relabelling of a row of the tensor is a row of the tensor up to sign: `code(u, Ax + c) =
(−1)^{u·c} code(uA, x)`. -/
theorem twistRow_affine (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Fin 3 → ZMod 2) (u : Fin 8) :
    twistRow (affPt A c) u =
      fun y => (if vecOf u ⬝ᵥ c = 1 then -1 else 1) * code ℚ 3 (cubeOf (ofVec (vecOf u ᵥ* A)), y) := by
  funext y
  obtain ⟨x, rfl⟩ := cubeEquiv.surjective y
  show code ℚ 3 (cubeOf u, cubeOf (affPt A c (cubeIdx (cubeOf x)))) = _ * code ℚ 3 (cubeOf _, cubeOf x)
  rw [cubeIdx_cubeOf, code_row_word, code_row_word, rmWord_affPt, rmWord_eq_dot, rmWord_eq_dot, vecOf_ofVec]
  simp only [add_zero]
  generalize (vecOf u ᵥ* A) ⬝ᵥ vecOf x = r
  generalize vecOf u ⬝ᵥ c = t
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 r with rfl | rfl <;> rcases h01 t with rfl | rfl <;> simp (config := { decide := true })

/-- **The tensor's own relabellings take a character to a character.** For an affine map `x ↦ Ax + c` of the cube, the
code transform of a relabelled row is `±8` at the single point `uA` and `0` elsewhere: OpenAI's `sum_code_mul`. -/
theorem walsh_affine (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Fin 3 → ZMod 2) (u : Fin 8) (y : Cube 3) :
    walsh ℚ (twistRow (affPt A c) u) y =
      (if vecOf u ⬝ᵥ c = 1 then -1 else 1) * (if cubeOf (ofVec (vecOf u ᵥ* A)) = y then 8 else 0) := by
  rw [twistRow_affine]
  unfold walsh
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_code_mul]
  norm_num

/-- **The twist is almost bent**: for every `u ≠ 0`, every Walsh coefficient of `π` is `0` or `±4`, `4 = 2^{(3+1)/2}`. -/
theorem walshZ_inv8 : ∀ u v : Fin 8, u ≠ 0 → walshZ inv8 u v = 0 ∨ walshZ inv8 u v = 4 ∨ walshZ inv8 u v = -4 := by
  decide +kernel

/-- **The twist on OpenAI's tensor**: the code transform of every nonzero row of the tensor read through `π` takes only
the values `0, ±4`, the square-root size `4 = √2 · √8` against the tensor's own peak `8`. -/
theorem walsh_inv8 (u v : Fin 8) (hu : u ≠ 0) : walsh ℚ (twistRow inv8 u) (cubeOf v) ∈ ({0, 4, -4} : Set ℚ) := by
  rw [walsh_twistRow]
  rcases walshZ_inv8 u v hu with h | h | h <;> simp [h]

/-- The twist spreads each row's energy `64 = 8²` (Parseval) over exactly four points, `4 · 4²`. -/
theorem walshZ_inv8_parseval : ∀ u : Fin 8, u ≠ 0 →
    ∑ v, walshZ inv8 u v ^ 2 = 64 ∧ #{v | walshZ inv8 u v ≠ 0} = 4 := by
  decide +kernel

/-- **The 2-adic price of the twist.** Every Walsh coefficient of `π` is divisible by `4 = 2²`, and each row `u ≠ 0` has
one not divisible by `8`: the twist's spectrum has 2-adic valuation exactly `2 = (3 + 1)/2`. -/
theorem twist_two_adic : ∀ u : Fin 8, u ≠ 0 → (∀ v, (4 : ℤ) ∣ walshZ inv8 u v) ∧ ∃ v, ¬ (8 : ℤ) ∣ walshZ inv8 u v := by
  decide +kernel

/-- **The 2-adic price of the cube's own relabellings**: every Walsh coefficient of an affine map is divisible by
`8 = 2³`, the full `n log 2` of `price_walsh_two_adic`. -/
theorem affine_two_adic (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Fin 3 → ZMod 2) (u v : Fin 8) :
    (8 : ℤ) ∣ walshZ (affPt A c) u v := by
  have h := walsh_twistRow (affPt A c) u v
  rw [walsh_affine] at h
  split_ifs at h
  · exact ⟨-1, by exact_mod_cast (by rw [← h]; norm_num : ((walshZ (affPt A c) u v : ℤ) : ℚ) = ((8 * -1 : ℤ) : ℚ))⟩
  · exact ⟨0, by exact_mod_cast (by rw [← h]; norm_num : ((walshZ (affPt A c) u v : ℤ) : ℚ) = ((8 * 0 : ℤ) : ℚ))⟩
  · exact ⟨1, by exact_mod_cast (by rw [← h]; norm_num : ((walshZ (affPt A c) u v : ℤ) : ℚ) = ((8 * 1 : ℤ) : ℚ))⟩
  · exact ⟨0, by exact_mod_cast (by rw [← h]; norm_num : ((walshZ (affPt A c) u v : ℤ) : ℚ) = ((8 * 0 : ℤ) : ℚ))⟩

/-! ## 6. Turyn's construction: three copies of the tensor's code glued by `(a + x, b + x, a + b + x)` -/

/-- Three blocks of length `n` glued into a word of length `3n`, block `j` on the coordinates `nj, …, nj + n − 1`
(`RH.CodeLadder.blockEquiv`, as in `hamPow`). -/
def glue3 {R : Type} {n : ℕ} (u v w : Fin n → R) : Fin (3 * n) → R :=
  fun t => ![u, v, w] ((blockEquiv n 3).symm t).2 ((blockEquiv n 3).symm t).1

theorem glue3_apply {R : Type} {n : ℕ} (u v w : Fin n → R) (i : Fin n) (j : Fin 3) :
    glue3 u v w (blockEquiv n 3 (i, j)) = ![u, v, w] j i := by
  simp [glue3]

theorem blk_glue3 {R : Type} {n : ℕ} (u v w : Fin n → R) (j : Fin 3) : blk j (glue3 u v w) = ![u, v, w] j :=
  funext fun i => glue3_apply u v w i j

theorem glue3_add {R : Type} [Add R] {n : ℕ} (u v w u' v' w' : Fin n → R) :
    glue3 (u + u') (v + v') (w + w') = glue3 u v w + glue3 u' v' w' := by
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n 3).surjective t
  rw [Pi.add_apply, glue3_apply, glue3_apply, glue3_apply]
  fin_cases j <;> rfl

theorem glue3_smul {R S : Type} [SMul S R] {n : ℕ} (c : S) (u v w : Fin n → R) :
    glue3 (c • u) (c • v) (c • w) = c • glue3 u v w := by
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n 3).surjective t
  rw [Pi.smul_apply, glue3_apply, glue3_apply]
  fin_cases j <;> rfl

theorem glue3_zero {R : Type} [Zero R] {n : ℕ} : glue3 (0 : Fin n → R) 0 0 = 0 := by
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n 3).surjective t
  rw [glue3_apply]
  fin_cases j <;> rfl

theorem glue3_neg {R : Type} [Neg R] {n : ℕ} (u v w : Fin n → R) : glue3 (-u) (-v) (-w) = -glue3 u v w := by
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n 3).surjective t
  rw [Pi.neg_apply, glue3_apply, glue3_apply]
  fin_cases j <;> rfl

/-- **Turyn's map** `(a, b, x) ↦ (a + x, b + x, a + b + x)`. -/
def turynL : ((Fin 8 → ZMod 2) × (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2)) →ₗ[ZMod 2] (Fin 24 → ZMod 2) where
  toFun p := glue3 (p.1 + p.2.2) (p.2.1 + p.2.2) (p.1 + p.2.1 + p.2.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    rw [← glue3_add]
    congr 1 <;> abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [← glue3_smul]
    congr 1 <;> simp [smul_add]

theorem turynL_apply (a b x : Fin 8 → ZMod 2) : turynL (a, b, x) = glue3 (a + x) (b + x) (a + b + x) := rfl

/-- **Turyn's code** of two codes `C, C′` of length 8: `{(a + x, b + x, a + b + x) : a, b ∈ C, x ∈ C′}`. -/
def turynCode (C C' : Submodule (ZMod 2) (Fin 8 → ZMod 2)) : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  (C.prod (C.prod C')).map turynL

/-- The generator of Turyn's code: row `(i, 0)` is `(gᵢ, 0, gᵢ)`, row `(i, 1)` is `(0, gᵢ, gᵢ)`, row `(i, 2)` is
`(g′ᵢ, g′ᵢ, g′ᵢ)`. -/
def turynGenOf (g g' : Matrix (Fin 4) (Fin 8) (ZMod 2)) : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  Matrix.of fun r => turynL (![(g ((blockEquiv 4 3).symm r).1, 0, 0), (0, g ((blockEquiv 4 3).symm r).1, 0),
    (0, 0, g' ((blockEquiv 4 3).symm r).1)] ((blockEquiv 4 3).symm r).2)

/-- The image of a code under a linear map lies in `rowCode M` as soon as the images of its generators do. -/
theorem map_rowCode_le {m : ℕ} (f : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (g : Matrix (Fin 4) (Fin 8) (ZMod 2))
    (M : Matrix (Fin 12) (Fin m) (ZMod 2)) (h : ∀ i, f (g i) ∈ rowCode M) : (rowCode g).map f ≤ rowCode M := by
  rw [← rowCode_of_map, rowCode, _root_.range_vecMulLinear, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i

/-- **Turyn's code is the code of its generator.** -/
theorem turynCode_eq (g g' : Matrix (Fin 4) (Fin 8) (ZMod 2)) :
    turynCode (rowCode g) (rowCode g') = rowCode (turynGenOf g g') := by
  have hrow : ∀ (i : Fin 4) (j : Fin 3), turynGenOf g g' (blockEquiv 4 3 (i, j)) =
      turynL (![(g i, 0, 0), (0, g i, 0), (0, 0, g' i)] j) := by
    intro i j
    show turynL (![(g ((blockEquiv 4 3).symm (blockEquiv 4 3 (i, j))).1, 0, 0),
      (0, g ((blockEquiv 4 3).symm (blockEquiv 4 3 (i, j))).1, 0),
      (0, 0, g' ((blockEquiv 4 3).symm (blockEquiv 4 3 (i, j))).1)] ((blockEquiv 4 3).symm (blockEquiv 4 3 (i, j))).2) = _
    rw [Equiv.symm_apply_apply]
  apply le_antisymm
  · rintro w ⟨⟨a, b, x⟩, ⟨ha, hb, hx⟩, rfl⟩
    have hsplit : turynL (a, b, x) = turynL (a, 0, 0) + turynL (0, b, 0) + turynL (0, 0, x) := by
      rw [← map_add, ← map_add]
      simp
    rw [hsplit]
    refine add_mem (add_mem ?_ ?_) ?_
    · refine map_rowCode_le (turynL.comp (LinearMap.inl (ZMod 2) _ _)) g _ (fun i => ?_) ⟨a, ha, rfl⟩
      have := row_mem (turynGenOf g g') (blockEquiv 4 3 (i, 0))
      rw [hrow] at this
      exact this
    · refine map_rowCode_le (turynL.comp ((LinearMap.inr (ZMod 2) _ _).comp (LinearMap.inl (ZMod 2) _ _))) g _
        (fun i => ?_) ⟨b, hb, rfl⟩
      have := row_mem (turynGenOf g g') (blockEquiv 4 3 (i, 1))
      rw [hrow] at this
      exact this
    · refine map_rowCode_le (turynL.comp ((LinearMap.inr (ZMod 2) _ _).comp (LinearMap.inr (ZMod 2) _ _))) g' _
        (fun i => ?_) ⟨x, hx, rfl⟩
      have := row_mem (turynGenOf g g') (blockEquiv 4 3 (i, 2))
      rw [hrow] at this
      exact this
  · rw [rowCode, _root_.range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv 4 3).surjective r
    show turynGenOf g g' (blockEquiv 4 3 (i, j)) ∈ _
    rw [hrow]
    refine ⟨_, ?_, rfl⟩
    fin_cases j
    · exact ⟨row_mem g i, zero_mem _, zero_mem _⟩
    · exact ⟨zero_mem _, row_mem g i, zero_mem _⟩
    · exact ⟨zero_mem _, zero_mem _, row_mem g' i⟩

/-- **The Turyn code** `T = {(a + x, b + x, a + b + x) : a, b ∈ H, x ∈ π(H)}`, `H` the cube's code (OpenAI's tensor at
rung 3), `π` the twist. -/
def turyn : Submodule (ZMod 2) (Fin 24 → ZMod 2) := turynCode rmCode piH

/-- The generator of `T`. -/
def turynGen : Matrix (Fin 12) (Fin 24) (ZMod 2) := turynGenOf hamGen hamPi

theorem turyn_eq_rowCode : turyn = rowCode turynGen := by
  rw [turyn, turynGen, ← turynCode_eq, rowCode_hamGen, rowCode_hamPi]

/-- The twelve generator rows as bit masks. -/
def turynMask : Fin 12 → ℕ :=
  ![16711935, 11141290, 13369548, 15728880, 16776960, 11184640, 13421568, 15790080, 16777215, 5658198, 7895160,
    10263708]

theorem turynGen_eq : turynGen = maskGen 24 turynMask := by decide +kernel

/-- A right inverse of `turynGen` (Sage). -/
def turynR : Matrix (Fin 24) (Fin 12) (ZMod 2) :=
  !![0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1;
     0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0;
     0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1;
     0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1;
     0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem turyn_orth : turynGen * turynGenᵀ = 0 := by decide +kernel
theorem turyn_R : turynGen * turynR = 1 := by decide +kernel
theorem turyn_rows : ∀ i, 4 ∣ wt (turynGen i) := by decide +kernel

/-- **`T` has dimension 12** (`4096` words). -/
theorem turyn_finrank : Module.finrank (ZMod 2) turyn = 12 := by
  rw [turyn_eq_rowCode, finrank_rowCode turynGen turynR turyn_R]

theorem turyn_card : Nat.card turyn = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), turyn_finrank, Nat.card_zmod]
  norm_num

/-- **`T` is self-dual**: it is its own dual `{v : turynGen v = 0}`. -/
theorem turyn_selfDual : turyn = LinearMap.ker (Matrix.mulVecLin turynGen) := by
  rw [turyn_eq_rowCode]
  exact rowCode_eq_ker turynGen turynR turyn_orth turyn_R rfl

/-- **`T` is doubly even.** -/
theorem turyn_doublyEven : ∀ w ∈ turyn, 4 ∣ wt w := by
  rw [turyn_eq_rowCode]
  exact fun _ hw => doublyEven_of_rows turynGen turyn_orth turyn_rows hw

/-- Every word of `T` has weight `0, 8, 12, 16` or `24`: checked on all `4096` words. -/
theorem turyn_support : ∀ c ∈ range (2 ^ 12), popCount 24 (spanMask 12 turynMask c) ∈ ({0, 8, 12, 16, 24} : Finset ℕ) :=
  forall_of_count _ (by decide +kernel)

theorem turyn_counts : ∀ t ∈ ({0, 8, 12, 16, 24} : Finset ℕ),
    #{c ∈ range (2 ^ 12) | popCount 24 (spanMask 12 turynMask c) = t} = golayA t := by
  decide +kernel

/-- **The weight distribution of `T`** is Golay's: `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24`. -/
theorem turyn_wcount (t : ℕ) : wcount turynGen t = golayA t := by
  rw [turynGen_eq]
  refine wcount_eq_of_masks 24 turynMask _ golayA turyn_support turyn_counts (fun t ht => ?_) t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  simp [golayA, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]

/-- **`T` has minimum weight 8.** -/
theorem turyn_minWeight : ∀ w ∈ turyn, w ≠ 0 → 8 ≤ wt w := by
  rw [turyn_eq_rowCode]
  rintro w ⟨v, rfl⟩ hw
  have h := forall_wt_of_masks 24 turynMask (· ∈ ({0, 8, 12, 16, 24} : Finset ℕ)) turyn_support v
  rw [← turynGen_eq] at h
  have h0 : wt (Matrix.vecMulLinear turynGen v) ≠ 0 := fun h0 => hw (eq_zero_of_wt _ h0)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rw [Matrix.vecMulLinear_apply] at h0 ⊢
  omega

/-- The relabelling of `T` onto the tree's Golay code (Sage): Golay letter `i` is `T` letter `turynSigma i`. -/
def turynSigma : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 8, 22, 5, 12, 21, 7, 23, 6, 19, 11, 13, 14, 10, 18, 15, 17, 16, 20, 9]

theorem turynSigma_bijective : Function.Bijective turynSigma := by decide

/-- Each relabelled row of `T` is a Golay word (`golayGen` is systematic: the word is its first twelve letters times
`golayGen`). -/
theorem turyn_rows_golay : ∀ r : Fin 12,
    (fun i : Fin 12 => LinearMap.funLeft (ZMod 2) (ZMod 2) turynSigma (turynGen r) (Fin.castLE (by norm_num) i)) ᵥ*
      golayGen = LinearMap.funLeft (ZMod 2) (ZMod 2) turynSigma (turynGen r) := by
  decide +kernel

/-- **`T` is the tree's Golay code**, relabelled by `turynSigma`: `{w ∘ σ : w ∈ T} = ⟨golayGen⟩`. -/
theorem turyn_eq_golay : turyn.map (LinearMap.funLeft (ZMod 2) (ZMod 2) turynSigma) = rowCode golayGen := by
  rw [turyn_eq_rowCode]
  refine map_funLeft_eq _ _ turynSigma turynSigma_bijective.2 ?_ ?_
  · rw [rowCode, _root_.range_vecMulLinear, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    refine ⟨fun i : Fin 12 => LinearMap.funLeft (ZMod 2) (ZMod 2) turynSigma (turynGen r) (Fin.castLE (by norm_num) i), ?_⟩
    rw [Matrix.vecMulLinear_apply]
    exact turyn_rows_golay r
  · rw [finrank_rowCode turynGen turynR turyn_R, finrank_rowCode golayGen golayR golay_R]

/-- **`T` is QR(23) extended**: relabelled by `turynSigma` it is ym_gap's extended quadratic-residue code mod 23,
relabelled by `rho` (`RH.PrimeLadder.extQRCode_eq_golayGen`). -/
theorem turyn_eq_QR : turyn.map (LinearMap.funLeft (ZMod 2) (ZMod 2) turynSigma) =
    YMGap.GolayQR.extQRCode.map (LinearMap.funLeft (ZMod 2) (ZMod 2) rho) := by
  rw [turyn_eq_golay, extQRCode_eq_golayGen]

/-! ## 7. The control: without the twist, weight 4 survives -/

/-- **The untwisted control** `T₀ = {(a + x, b + x, a + b + x) : a, b, x ∈ H}`. -/
def turyn0 : Submodule (ZMod 2) (Fin 24 → ZMod 2) := turynCode rmCode rmCode

def turyn0Gen : Matrix (Fin 12) (Fin 24) (ZMod 2) := turynGenOf hamGen hamGen

theorem turyn0_eq_rowCode : turyn0 = rowCode turyn0Gen := by
  rw [turyn0, turyn0Gen, ← turynCode_eq, rowCode_hamGen]

def turyn0Mask : Fin 12 → ℕ :=
  ![16711935, 11141290, 13369548, 15728880, 16776960, 11184640, 13421568, 15790080, 16777215, 11184810, 13421772,
    15790320]

theorem turyn0Gen_eq : turyn0Gen = maskGen 24 turyn0Mask := by decide +kernel

/-- **Without the twist there are `42` words of weight 4.** -/
theorem turyn0_wcount_four : wcount turyn0Gen 4 = 42 := by
  rw [turyn0Gen_eq, wcount_maskGen]
  decide +kernel

theorem ham3_turyn0 : hamPow 3 = (!![0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1;
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
    1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] : Matrix (Fin 12) (Fin 12) (ZMod 2)) * turyn0Gen := by decide +kernel

theorem turyn0_ham3 : turyn0Gen = (!![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1;
    1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] : Matrix (Fin 12) (Fin 12) (ZMod 2)) * hamPow 3 := by decide +kernel

/-- **The control is `Hamming³`**, the tree's rung-24 block code `hamPow 3` (`E8³` by Construction A): untwisted, the
blocks just ladder. -/
theorem turyn0_eq_ham3 : turyn0 = rowCode (hamPow 3) := by
  rw [turyn0_eq_rowCode]
  apply le_antisymm
  · rw [turyn0_ham3]; exact rowCode_mul_le _ _
  · rw [ham3_turyn0]; exact rowCode_mul_le _ _

/-- A weight-4 word of the control: `(h, 0, 0) = (0 + h, h + h, 0 + h + h)` for `h` of weight 4 in `H`. -/
theorem turyn0_weight_four : ∃ w ∈ turyn0, wt w = 4 :=
  ⟨turynL (0, hamGen 1, hamGen 1), ⟨_, ⟨zero_mem _, by rw [← rowCode_hamGen]; exact row_mem _ 1,
    by rw [← rowCode_hamGen]; exact row_mem _ 1⟩, rfl⟩, by decide +kernel⟩

/-! ## 8. Leech from three E8s: the same glue on lattices

`E = cA` is the tree's E8 (`RH.OpenAIERH.Tensor.constructionA_e8`), with the dot product (its norm-2 roots have dot
square 4). `A = had(E)`, the Hadamard doubling, and `B = w(A)`, `w = s₅s₃s₁s₀` a product of four simple reflections of
E8 (found by Sage, the shortest word that works), are two copies of `√2 E8` in `E` with `A ∩ B = 2E`. The Turyn lattice
is `Λ = {(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ B}` with the form `¼ u · u'`. -/

section Leech

open CartanMatrix

/-- The Hadamard doubling on the bit-0 pairs `{2k, 2k + 1}`: `(y, y') ↦ (y + y', y − y')`. -/
def had : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 0, 0, 0, 0, 0, 0;
     1, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 1, -1]

/-- `had` in the coordinates of `rootB`: `had (phi c) = phi (c KA)` (`had_phi`). -/
def KA : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 3, 4, 7, 5, 4, 2, 1;
     0, -1, 1, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0, 0;
     0, -1, -2, -2, -1, 0, 0, 0;
     0, 1, 1, 2, 2, 0, 0, 0;
     0, -1, -1, -2, -3, -2, -1, 0;
     0, 1, 1, 2, 2, 2, 2, 0;
     -2, -3, -4, -6, -5, -4, -4, -2]

/-- The twisted doubling in the coordinates of `rootB`: `KB = KA s₀ s₁ s₃ s₅` (`KB_eq`). -/
def KB : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 4, 4, 6, 5, 3, 2, 1;
     1, 1, 1, 2, 0, 0, 0, 0;
     1, -1, 1, 0, 0, 0, 0, 0;
     -2, -1, -2, -2, -1, -1, 0, 0;
     1, 1, 1, 2, 2, 2, 0, 0;
     -1, -1, -1, -3, -3, -2, -1, 0;
     1, 1, 1, 2, 2, 2, 2, 0;
     -2, -3, -4, -6, -5, -5, -4, -2]

/-- Certificate for `A ∩ B = 2E8` (Sage): mod 2, `certM` fixes the rows of `KA` and kills those of `KB`. -/
def certM : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 0, 1, 1;
     0, 1, 1, 1, 1, 0, 1, 1;
     0, 0, 0, 0, 1, 0, 1, 0;
     0, 1, 0, 1, 0, 0, 1, 1;
     0, 1, 0, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 1, 0, 0, 1;
     0, 0, 0, 1, 1, 0, 1, 1]

/-- `KA certM = KA + 2 certRA`. -/
def certRA : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 7, 1, 4, 8, -2, 9, 7;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 0, 1, 1;
     0, -1, 0, -1, -2, 0, -3, -2;
     0, 1, 0, 1, 1, 0, 3, 2;
     0, -3, 0, -2, -2, 1, -3, -3;
     0, 3, 0, 2, 3, -1, 2, 3;
     1, -8, -1, -6, -9, 2, -8, -8]

/-- `KB certM = 2 certRB`. -/
def certRB : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 8, 3, 8, 10, 0, 10, 8;
     0, 1, 1, 1, 2, 0, 2, 1;
     0, 1, 1, 0, 0, 0, 0, 0;
     0, -3, -2, -2, -3, 0, -3, -2;
     0, 3, 1, 2, 3, 0, 3, 2;
     0, -4, -1, -3, -4, 0, -4, -3;
     0, 4, 1, 3, 4, 0, 3, 3;
     0, -10, -3, -9, -12, 0, -10, -9]


/-- The simple reflection `sᵢ` of E8 in the coordinates of `rootB`: `c ↦ c − (c E₈)ᵢ eᵢ`. -/
def sRefl (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ := 1 - Matrix.of fun j k => if k = i then E₈ j i else 0

/-- `sᵢ` is an isometry of E8, an involution, and negates the simple root `eᵢ` (`rootB i`): the reflection in it. -/
theorem sRefl_isometry : ∀ i, sRefl i * E₈ * (sRefl i)ᵀ = E₈ := by decide +kernel

theorem sRefl_sq : ∀ i, sRefl i * sRefl i = 1 := by decide +kernel

theorem sRefl_root : ∀ i : Fin 8, Pi.single i 1 ᵥ* sRefl i = -Pi.single i 1 := by decide +kernel

/-- The twisted doubling is the doubling followed by `w = s₅s₃s₁s₀`. -/
theorem KB_eq : KB = KA * (sRefl 0 * sRefl 1 * sRefl 3 * sRefl 5) := by decide +kernel

theorem had_mat : rootB * hadᵀ = KA * rootB := by decide +kernel
theorem KA_sim : KA * E₈ * KAᵀ = (2 : ℤ) • E₈ := by decide +kernel
theorem KB_sim : KB * E₈ * KBᵀ = (2 : ℤ) • E₈ := by decide +kernel
theorem KA_sq : KA * KA = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide +kernel
theorem cert_A : KA * certM = KA + (2 : ℤ) • certRA := by decide +kernel
theorem cert_B : KB * certM = (2 : ℤ) • certRB := by decide +kernel

/-- `A = had(E8)`: the doubling of the tree's E8. -/
def latA : AddSubgroup (Fin 8 → ℤ) := (LinearMap.range (Matrix.vecMulLinear (KA * rootB))).toAddSubgroup

/-- `B = w(A)`: the twisted doubling. -/
def latB : AddSubgroup (Fin 8 → ℤ) := (LinearMap.range (Matrix.vecMulLinear (KB * rootB))).toAddSubgroup

theorem mem_latA {a : Fin 8 → ℤ} : a ∈ latA ↔ ∃ c, a = phi (c ᵥ* KA) := by
  simp only [latA, Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.vecMulLinear_apply, phi,
    Matrix.vecMul_vecMul]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

theorem mem_latB {x : Fin 8 → ℤ} : x ∈ latB ↔ ∃ c, x = phi (c ᵥ* KB) := by
  simp only [latB, Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.vecMulLinear_apply, phi,
    Matrix.vecMul_vecMul]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

theorem had_phi (c : Fin 8 → ℤ) : had *ᵥ phi c = phi (c ᵥ* KA) := by
  rw [phi, phi, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, had_mat]

/-- **`A` is the Hadamard doubling of the tree's E8**: `A = had(cA)`, `had (y, y') = (y + y', y − y')` on each bit-0 pair. -/
theorem latA_eq_had {a : Fin 8 → ℤ} : a ∈ latA ↔ ∃ z ∈ cA, a = had *ᵥ z := by
  rw [mem_latA]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨phi c, phi_mem c, (had_phi c).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := phi_surjective hz
    exact ⟨c, had_phi c⟩

/-- **`B` is `A` moved by `w = s₅s₃s₁s₀`**, four simple reflections of E8. -/
theorem mem_latB_iff {x : Fin 8 → ℤ} :
    x ∈ latB ↔ ∃ c, x = phi ((c ᵥ* KA) ᵥ* (sRefl 0 * sRefl 1 * sRefl 3 * sRefl 5)) := by
  rw [mem_latB, KB_eq]
  simp only [Matrix.vecMul_vecMul]

/-- The minimum of the tree's E8: `y · y ≥ 4` (`RH.CodeDescent.lam_norm_ge` at three holes). -/
theorem e8_min {y : Fin 8 → ℤ} (hy : y ∈ cA) (h0 : y ≠ 0) : 4 ≤ y ⬝ᵥ y := by
  have h := RH.CodeDescent.lam_norm_ge 3 (y := y) (by rw [RH.CodeDescent.lam_three]; exact hy) h0
  norm_num at h
  exact h

/-- E8 is even: `4 ∣ y · y`. -/
theorem e8_four_dvd {y : Fin 8 → ℤ} (hy : y ∈ cA) : 4 ∣ y ⬝ᵥ y := by
  obtain ⟨c, rfl⟩ := phi_surjective hy
  rw [gram_phi]
  obtain ⟨k, hk⟩ := gram_even E₈ e8U e8_U c
  exact ⟨k, by rw [hk]; ring⟩

/-- A similarity of norm 2 of E8, in the coordinates of `rootB`, doubles the dot product. -/
theorem dot_sim (K : Matrix (Fin 8) (Fin 8) ℤ) (hK : K * E₈ * Kᵀ = (2 : ℤ) • E₈) (c c' : Fin 8 → ℤ) :
    phi (c ᵥ* K) ⬝ᵥ phi (c' ᵥ* K) = 2 * (phi c ⬝ᵥ phi c') := by
  rw [gram_phi, gram_phi, ← Matrix.mulVec_transpose K c', Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hK, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A doubled copy is doubly even with minimum `8`: `8 ∣ a · a`, `a · a ≥ 8` for `a ≠ 0`, and `4 ∣ a · a'`. -/
theorem sim_props (K : Matrix (Fin 8) (Fin 8) ℤ) (hK : K * E₈ * Kᵀ = (2 : ℤ) • E₈) (c : Fin 8 → ℤ) :
    8 ∣ phi (c ᵥ* K) ⬝ᵥ phi (c ᵥ* K) ∧ (phi (c ᵥ* K) ≠ 0 → 8 ≤ phi (c ᵥ* K) ⬝ᵥ phi (c ᵥ* K)) := by
  rw [dot_sim K hK]
  obtain ⟨k, hk⟩ := e8_four_dvd (phi_mem c)
  refine ⟨⟨k, by rw [hk]; ring⟩, fun h0 => ?_⟩
  have hc : phi c ≠ 0 := by
    intro hc
    apply h0
    have : c = 0 := phi_injective (by rw [hc]; simp [phi])
    simp [this, phi]
  have := e8_min (phi_mem c) hc
  linarith

theorem latA_props {a : Fin 8 → ℤ} (ha : a ∈ latA) : 8 ∣ a ⬝ᵥ a ∧ (a ≠ 0 → 8 ≤ a ⬝ᵥ a) := by
  obtain ⟨c, rfl⟩ := mem_latA.1 ha
  exact sim_props KA KA_sim c

theorem latB_props {x : Fin 8 → ℤ} (hx : x ∈ latB) : 8 ∣ x ⬝ᵥ x ∧ (x ≠ 0 → 8 ≤ x ⬝ᵥ x) := by
  obtain ⟨c, rfl⟩ := mem_latB.1 hx
  exact sim_props KB KB_sim c

theorem latA_le {a : Fin 8 → ℤ} (ha : a ∈ latA) : a ∈ cA := by
  obtain ⟨c, rfl⟩ := mem_latA.1 ha
  exact phi_mem _

theorem latB_le {x : Fin 8 → ℤ} (hx : x ∈ latB) : x ∈ cA := by
  obtain ⟨c, rfl⟩ := mem_latB.1 hx
  exact phi_mem _

/-- `2E ⊆ A`: `had² = 2`. -/
theorem two_mem_latA {z : Fin 8 → ℤ} (hz : z ∈ cA) : (2 : ℤ) • z ∈ latA := by
  obtain ⟨c, rfl⟩ := phi_surjective hz
  refine mem_latA.2 ⟨c ᵥ* KA, ?_⟩
  rw [Matrix.vecMul_vecMul, KA_sq, Matrix.vecMul_smul, Matrix.vecMul_one, phi, phi, Matrix.smul_vecMul]

/-- **`A ∩ B = 2E`**: a vector in both copies is twice a vector of E8 (certificate `certM`). -/
theorem latA_inf_latB {y : Fin 8 → ℤ} (hA : y ∈ latA) (hB : y ∈ latB) : ∃ e ∈ cA, y = (2 : ℤ) • e := by
  obtain ⟨c, rfl⟩ := mem_latA.1 hA
  obtain ⟨d, hd⟩ := mem_latB.1 hB
  have h := phi_injective hd
  have h1 : c ᵥ* KA ᵥ* certM = c ᵥ* KA + (2 : ℤ) • (c ᵥ* certRA) := by
    rw [Matrix.vecMul_vecMul, cert_A, Matrix.vecMul_add, Matrix.vecMul_smul]
  have h2 : d ᵥ* KB ᵥ* certM = (2 : ℤ) • (d ᵥ* certRB) := by
    rw [Matrix.vecMul_vecMul, cert_B, Matrix.vecMul_smul]
  rw [h, h2] at h1
  refine ⟨phi (d ᵥ* certRB - c ᵥ* certRA), phi_mem _, ?_⟩
  have key : c ᵥ* KA = (2 : ℤ) • (d ᵥ* certRB - c ᵥ* certRA) := by
    rw [smul_sub, h1, h]
    abel
  rw [key, phi, phi, Matrix.smul_vecMul]

/-- **The Turyn lattice** `Λ = {(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ B} ⊆ E8³ ⊆ ℤ²⁴`, form `¼ u · u'`. -/
def leechT : AddSubgroup (Fin 24 → ℤ) where
  carrier := {u | ∃ a ∈ latA, ∃ b ∈ latA, ∃ x ∈ latB, u = glue3 (a + x) (b + x) (a + b + x)}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp [glue3_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, x, hx, rfl⟩ ⟨a', ha', b', hb', x', hx', rfl⟩
    refine ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', x + x', add_mem hx hx', ?_⟩
    rw [← glue3_add]
    congr 1 <;> abel
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, x, hx, rfl⟩
    refine ⟨-a, neg_mem ha, -b, neg_mem hb, -x, neg_mem hx, ?_⟩
    rw [← glue3_neg]
    congr 1 <;> abel

theorem dot_glue3 (u v w u' v' w' : Fin 8 → ℤ) :
    glue3 u v w ⬝ᵥ glue3 u' v' w' = u ⬝ᵥ u' + v ⬝ᵥ v' + w ⬝ᵥ w' := by
  rw [dotProduct_blk]
  simp [blk_glue3, Fin.sum_univ_three]

theorem dot_add_self (p q : Fin 8 → ℤ) : (p + q) ⬝ᵥ (p + q) = p ⬝ᵥ p + 2 * (p ⬝ᵥ q) + q ⬝ᵥ q := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm q p]
  ring

/-- **`Λ` is even**: `8 ∣ u · u`, so `¼ u · u` is even. -/
theorem leechT_even {u : Fin 24 → ℤ} (hu : u ∈ leechT) : 8 ∣ u ⬝ᵥ u := by
  obtain ⟨a, ha, b, hb, x, hx, rfl⟩ := hu
  rw [dot_glue3, dot_add_self, dot_add_self, dot_add_self]
  have hab : a + b ∈ latA := add_mem ha hb
  have h1 := (latA_props ha).1
  have h2 := (latA_props hb).1
  have h3 := (latA_props hab).1
  have h4 := (latB_props hx).1
  have h5 : 2 ∣ (a + b) ⬝ᵥ x := even_dot (latA_le hab) (latB_le hx)
  have e : (a + b) ⬝ᵥ x = a ⬝ᵥ x + b ⬝ᵥ x := add_dotProduct a b x
  omega

theorem dot_self_nonneg (y : Fin 8 → ℤ) : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)

theorem two_smul_dot (e : Fin 8 → ℤ) : ((2 : ℤ) • e) ⬝ᵥ ((2 : ℤ) • e) = 4 * (e ⬝ᵥ e) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Three blocks in `A` summing to a vector of `2E`, not all zero: their norms add up to at least `16`. -/
theorem blocks_min {P Q R : Fin 8 → ℤ} (hP : P ∈ latA) (hQ : Q ∈ latA) (hR : R ∈ latA) {g : Fin 8 → ℤ}
    (hg : g ∈ cA) (hsum : P + Q + R = (2 : ℤ) • g) (h0 : ¬(P = 0 ∧ Q = 0 ∧ R = 0)) :
    16 ≤ P ⬝ᵥ P + Q ⬝ᵥ Q + R ⬝ᵥ R := by
  have nP := dot_self_nonneg P
  have nQ := dot_self_nonneg Q
  have nR := dot_self_nonneg R
  have single : ∀ S : Fin 8 → ℤ, S = (2 : ℤ) • g → S ≠ 0 → 16 ≤ S ⬝ᵥ S := by
    rintro S rfl hS
    have hg0 : g ≠ 0 := by rintro rfl; exact hS (smul_zero _)
    rw [two_smul_dot]
    have := e8_min hg hg0
    linarith
  by_cases hP0 : P = 0 <;> by_cases hQ0 : Q = 0 <;> by_cases hR0 : R = 0
  · exact absurd ⟨hP0, hQ0, hR0⟩ h0
  · subst hP0 hQ0
    have := single R (by simpa using hsum) hR0
    linarith
  · subst hP0 hR0
    have := single Q (by simpa using hsum) hQ0
    linarith
  · have := (latA_props hQ).2 hQ0
    have := (latA_props hR).2 hR0
    linarith
  · subst hQ0 hR0
    have := single P (by simpa using hsum) hP0
    linarith
  · have := (latA_props hP).2 hP0
    have := (latA_props hR).2 hR0
    linarith
  · have := (latA_props hP).2 hP0
    have := (latA_props hQ).2 hQ0
    linarith
  · have := (latA_props hP).2 hP0
    have := (latA_props hQ).2 hQ0
    linarith

/-- **`Λ` has no roots**: every nonzero vector has `u · u ≥ 16`, i.e. `¼ u · u ≥ 4`. If `x ∈ 2E`, the three blocks lie
in `A` and sum into `2E`; otherwise no block lies in `A` (`A ∩ B = 2E`), so each is a nonzero vector of E8 (`≥ 4`) and
evenness lifts `12` to `16`. -/
theorem leechT_min {u : Fin 24 → ℤ} (hu : u ∈ leechT) (h0 : u ≠ 0) : 16 ≤ u ⬝ᵥ u := by
  have hev := leechT_even hu
  obtain ⟨a, ha, b, hb, x, hx, rfl⟩ := hu
  rw [dot_glue3] at hev ⊢
  have hab : a + b ∈ latA := add_mem ha hb
  by_cases hx2 : ∃ f ∈ cA, x = (2 : ℤ) • f
  · obtain ⟨f, hf, rfl⟩ := hx2
    have h2f := two_mem_latA hf
    refine blocks_min (add_mem ha h2f) (add_mem hb h2f) (add_mem hab h2f)
      (g := a + b + (3 : ℤ) • f) (add_mem (add_mem (latA_le ha) (latA_le hb)) (zsmul_mem hf 3)) ?_ ?_
    · simp only [smul_add, smul_smul]
      module
    · rintro ⟨h1, h2, h3⟩
      exact h0 (by rw [h1, h2, h3, glue3_zero])
  · have block : ∀ c ∈ latA, c + x ∈ cA ∧ c + x ≠ 0 := by
      intro c hc
      refine ⟨add_mem (latA_le hc) (latB_le hx), fun hcx => hx2 ?_⟩
      have hxA : x ∈ latA := by
        have : x = -c := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hcx
        rw [this]
        exact neg_mem hc
      exact latA_inf_latB hxA hx
    have h1 := e8_min (block a ha).1 (block a ha).2
    have h2 := e8_min (block b hb).1 (block b hb).2
    have h3 := e8_min (block (a + b) hab).1 (block (a + b) hab).2
    omega

/-- **No roots**: no vector of `Λ` has `¼ u · u = 2`. -/
theorem leechT_no_roots {u : Fin 24 → ℤ} (hu : u ∈ leechT) : u ⬝ᵥ u ≠ 8 := by
  by_cases h0 : u = 0
  · subst h0; simp
  · have := leechT_min hu h0
    omega

/-! ### The basis: rank 24 and unimodular -/

/-- The Turyn map on lattices, `(a, b, x) ↦ (a + x, b + x, a + b + x)`. -/
def turynZL : ((Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ)) →ₗ[ℤ] (Fin 24 → ℤ) where
  toFun p := glue3 (p.1 + p.2.2) (p.2.1 + p.2.2) (p.1 + p.2.1 + p.2.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    rw [← glue3_add]
    congr 1 <;> abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [← glue3_smul]
    congr 1 <;> simp [smul_add]

/-- A linear map applied to `p M` is `p` times the matrix of the images of the rows. -/
theorem map_vecMul {m : ℕ} (f : (Fin 8 → ℤ) →ₗ[ℤ] (Fin m → ℤ)) (p : Fin 8 → ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    f (p ᵥ* M) = p ᵥ* Matrix.of fun i => f (M i) := by
  rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

/-- The rows `(Aᵢ, 0, Aᵢ)`, `Aᵢ = had(rootB i)`. -/
def rowsP : Matrix (Fin 8) (Fin 24) ℤ := Matrix.of fun i => turynZL ((KA * rootB) i, 0, 0)
/-- The rows `(0, Aᵢ, Aᵢ)`. -/
def rowsQ : Matrix (Fin 8) (Fin 24) ℤ := Matrix.of fun i => turynZL (0, (KA * rootB) i, 0)
/-- The rows `(Bᵢ, Bᵢ, Bᵢ)`, `Bᵢ = w(had(rootB i))`. -/
def rowsS : Matrix (Fin 8) (Fin 24) ℤ := Matrix.of fun i => turynZL (0, 0, (KB * rootB) i)

/-- **The Turyn basis**: the 24 rows `(Aᵢ, 0, Aᵢ)`, `(0, Aᵢ, Aᵢ)`, `(Bᵢ, Bᵢ, Bᵢ)`. -/
def leechB : Matrix (Fin 24) (Fin 24) ℤ := glue3 rowsP rowsQ rowsS

theorem turynZL_decomp (p q s : Fin 8 → ℤ) :
    turynZL (phi (p ᵥ* KA), phi (q ᵥ* KA), phi (s ᵥ* KB)) = p ᵥ* rowsP + q ᵥ* rowsQ + s ᵥ* rowsS := by
  have hsplit : turynZL (phi (p ᵥ* KA), phi (q ᵥ* KA), phi (s ᵥ* KB)) =
      turynZL (phi (p ᵥ* KA), 0, 0) + turynZL (0, phi (q ᵥ* KA), 0) + turynZL (0, 0, phi (s ᵥ* KB)) := by
    rw [← map_add, ← map_add]
    simp
  rw [hsplit]
  simp only [phi, Matrix.vecMul_vecMul]
  congr 1
  · congr 1
    · exact map_vecMul (turynZL.comp (LinearMap.inl ℤ _ _)) p (KA * rootB)
    · exact map_vecMul (turynZL.comp ((LinearMap.inr ℤ _ _).comp (LinearMap.inl ℤ _ _))) q (KA * rootB)
  · exact map_vecMul (turynZL.comp ((LinearMap.inr ℤ _ _).comp (LinearMap.inr ℤ _ _))) s (KB * rootB)

theorem vecMul_leechB (t : Fin (3 * 8) → ℤ) : t ᵥ* leechB = blk 0 t ᵥ* rowsP + blk 1 t ᵥ* rowsQ + blk 2 t ᵥ* rowsS := by
  rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum]
  rw [← (blockEquiv 8 3).sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_three]
  have h : ∀ (i : Fin 8) (j : Fin 3), leechB (blockEquiv 8 3 (i, j)) = ![rowsP, rowsQ, rowsS] j i :=
    fun i j => glue3_apply rowsP rowsQ rowsS i j
  simp only [h]
  rfl

/-- **`Λ` is the span of the Turyn basis.** -/
theorem mem_leechT_iff (u : Fin 24 → ℤ) : u ∈ leechT ↔ ∃ t : Fin 24 → ℤ, u = t ᵥ* leechB := by
  constructor
  · rintro ⟨a, ha, b, hb, x, hx, rfl⟩
    obtain ⟨p, rfl⟩ := mem_latA.1 ha
    obtain ⟨q, rfl⟩ := mem_latA.1 hb
    obtain ⟨s, rfl⟩ := mem_latB.1 hx
    refine ⟨glue3 p q s, ?_⟩
    rw [vecMul_leechB, blk_glue3, blk_glue3, blk_glue3, ← turynZL_decomp]
    rfl
  · rintro ⟨t, rfl⟩
    rw [vecMul_leechB, ← turynZL_decomp]
    exact ⟨_, mem_latA.2 ⟨_, rfl⟩, _, mem_latA.2 ⟨_, rfl⟩, _, mem_latB.2 ⟨_, rfl⟩, rfl⟩

/-- The Gram form of the Turyn basis: a quarter of its dot products. -/
def leechG : Matrix (Fin 24) (Fin 24) ℤ :=
  !![4, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -1, 2, -2, 0, -1;
     0, 4, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -2, -1, 3, 0, -1, 1, -1, 0;
     -2, 0, 4, -2, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 2, -1, -1, 0, -1, 3, -1, 0;
     0, -2, -2, 4, -2, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0, -1, 0, 0, -1, 2, -2, 2, -1;
     0, 0, 0, -2, 4, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 2, -1, -1, 2, -1, -1, -1, 2;
     0, 0, 0, 0, -2, 4, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, -1, 3, 1, -2, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -2, 4, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, -1, -1, 2, -1, -1, 3, -2;
     0, 0, 0, 0, 0, 0, -2, 4, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, -1, 2, 0, -2, 3;
     2, 0, -1, 0, 0, 0, 0, 0, 4, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, -1, 2, -2, 0, -1;
     0, 2, 0, -1, 0, 0, 0, 0, 0, 4, 0, -2, 0, 0, 0, 0, -2, -1, 3, 0, -1, 1, -1, 0;
     -1, 0, 2, -1, 0, 0, 0, 0, -2, 0, 4, -2, 0, 0, 0, 0, 2, -1, -1, 0, -1, 3, -1, 0;
     0, -1, -1, 2, -1, 0, 0, 0, 0, -2, -2, 4, -2, 0, 0, 0, -1, 0, 0, -1, 2, -2, 2, -1;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, -2, 4, -2, 0, 0, 2, -1, -1, 2, -1, -1, -1, 2;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, -2, 4, -2, 0, -1, 3, 1, -2, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, -2, 4, -2, 0, -1, -1, 2, -1, -1, 3, -2;
     0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, -2, 4, -1, 0, 0, -1, 2, 0, -2, 3;
     0, -2, 2, -1, 2, -1, 0, -1, 0, -2, 2, -1, 2, -1, 0, -1, 6, 0, -3, 0, 0, 0, 0, 0;
     2, -1, -1, 0, -1, 3, -1, 0, 2, -1, -1, 0, -1, 3, -1, 0, 0, 6, 0, -3, 0, 0, 0, 0;
     0, 3, -1, 0, -1, 1, -1, 0, 0, 3, -1, 0, -1, 1, -1, 0, -3, 0, 6, -3, 0, 0, 0, 0;
     -1, 0, 0, -1, 2, -2, 2, -1, -1, 0, 0, -1, 2, -2, 2, -1, 0, -3, -3, 6, -3, 0, 0, 0;
     2, -1, -1, 2, -1, -1, -1, 2, 2, -1, -1, 2, -1, -1, -1, 2, 0, 0, 0, -3, 6, -3, 0, 0;
     -2, 1, 3, -2, -1, 2, -1, 0, -2, 1, 3, -2, -1, 2, -1, 0, 0, 0, 0, 0, -3, 6, -3, 0;
     0, -1, -1, 2, -1, -1, 3, -2, 0, -1, -1, 2, -1, -1, 3, -2, 0, 0, 0, 0, 0, -3, 6, -3;
     -1, 0, 0, -1, 2, 0, -2, 3, -1, 0, 0, -1, 2, 0, -2, 3, 0, 0, 0, 0, 0, 0, -3, 6]

/-- The inverse of `leechG`, which is integral. -/
def leechGinv : Matrix (Fin 24) (Fin 24) ℤ :=
  !![8, 10, 14, 20, 16, 12, 8, 4, 4, 5, 7, 10, 8, 6, 4, 2, -4, -4, -6, -6, -6, -4, -4, -2;
     10, 16, 20, 30, 24, 18, 12, 6, 5, 8, 10, 15, 12, 9, 6, 3, -4, -3, -7, -5, -5, -4, -5, -3;
     14, 20, 28, 40, 32, 24, 16, 8, 7, 10, 14, 20, 16, 12, 8, 4, -6, -4, -8, -6, -7, -6, -7, -4;
     20, 30, 40, 60, 48, 36, 24, 12, 10, 15, 20, 30, 24, 18, 12, 6, -6, -3, -8, -3, -5, -4, -8, -5;
     16, 24, 32, 48, 40, 30, 20, 10, 8, 12, 16, 24, 20, 15, 10, 5, -6, -4, -8, -5, -5, -4, -7, -5;
     12, 18, 24, 36, 30, 24, 16, 8, 6, 9, 12, 18, 15, 12, 8, 4, -4, -4, -6, -4, -4, -4, -6, -4;
     8, 12, 16, 24, 20, 16, 12, 6, 4, 6, 8, 12, 10, 8, 6, 3, -4, -5, -7, -8, -7, -6, -7, -4;
     4, 6, 8, 12, 10, 8, 6, 4, 2, 3, 4, 6, 5, 4, 3, 2, -2, -3, -4, -5, -5, -4, -4, -3;
     4, 5, 7, 10, 8, 6, 4, 2, 8, 10, 14, 20, 16, 12, 8, 4, -4, -4, -6, -6, -6, -4, -4, -2;
     5, 8, 10, 15, 12, 9, 6, 3, 10, 16, 20, 30, 24, 18, 12, 6, -4, -3, -7, -5, -5, -4, -5, -3;
     7, 10, 14, 20, 16, 12, 8, 4, 14, 20, 28, 40, 32, 24, 16, 8, -6, -4, -8, -6, -7, -6, -7, -4;
     10, 15, 20, 30, 24, 18, 12, 6, 20, 30, 40, 60, 48, 36, 24, 12, -6, -3, -8, -3, -5, -4, -8, -5;
     8, 12, 16, 24, 20, 15, 10, 5, 16, 24, 32, 48, 40, 30, 20, 10, -6, -4, -8, -5, -5, -4, -7, -5;
     6, 9, 12, 18, 15, 12, 8, 4, 12, 18, 24, 36, 30, 24, 16, 8, -4, -4, -6, -4, -4, -4, -6, -4;
     4, 6, 8, 12, 10, 8, 6, 3, 8, 12, 16, 24, 20, 16, 12, 6, -4, -5, -7, -8, -7, -6, -7, -4;
     2, 3, 4, 6, 5, 4, 3, 2, 4, 6, 8, 12, 10, 8, 6, 4, -2, -3, -4, -5, -5, -4, -4, -3;
     -4, -4, -6, -6, -6, -4, -4, -2, -4, -4, -6, -6, -6, -4, -4, -2, 12, 15, 21, 30, 24, 18, 12, 6;
     -4, -3, -4, -3, -4, -4, -5, -3, -4, -3, -4, -3, -4, -4, -5, -3, 15, 24, 30, 45, 36, 27, 18, 9;
     -6, -7, -8, -8, -8, -6, -7, -4, -6, -7, -8, -8, -8, -6, -7, -4, 21, 30, 42, 60, 48, 36, 24, 12;
     -6, -5, -6, -3, -5, -4, -8, -5, -6, -5, -6, -3, -5, -4, -8, -5, 30, 45, 60, 90, 72, 54, 36, 18;
     -6, -5, -7, -5, -5, -4, -7, -5, -6, -5, -7, -5, -5, -4, -7, -5, 24, 36, 48, 72, 60, 45, 30, 15;
     -4, -4, -6, -4, -4, -4, -6, -4, -4, -4, -6, -4, -4, -4, -6, -4, 18, 27, 36, 54, 45, 36, 24, 12;
     -4, -5, -7, -8, -7, -6, -7, -4, -4, -5, -7, -8, -7, -6, -7, -4, 12, 18, 24, 36, 30, 24, 18, 9;
     -2, -3, -4, -5, -5, -4, -4, -3, -2, -3, -4, -5, -5, -4, -4, -3, 6, 9, 12, 18, 15, 12, 9, 6]

/-- The upper half of `leechG`: `leechG = leechU + leechUᵀ`. -/
def leechU : Matrix (Fin 24) (Fin 24) ℤ :=
  !![2, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -1, 2, -2, 0, -1;
     0, 2, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -2, -1, 3, 0, -1, 1, -1, 0;
     0, 0, 2, -2, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 2, -1, -1, 0, -1, 3, -1, 0;
     0, 0, 0, 2, -2, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0, -1, 0, 0, -1, 2, -2, 2, -1;
     0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 2, -1, -1, 2, -1, -1, -1, 2;
     0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, -1, 3, 1, -2, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, -1, -1, 2, -1, -1, 3, -2;
     0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, -1, 2, 0, -2, 3;
     0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, -1, 2, -2, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, -2, -1, 3, 0, -1, 1, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 2, -1, -1, 0, -1, 3, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, -1, 0, 0, -1, 2, -2, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 2, -1, -1, 2, -1, -1, -1, 2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -1, 3, 1, -2, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -1, -1, 2, -1, -1, 3, -2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, -1, 2, 0, -2, 3;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, -3, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, -3, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]

theorem leech_gram : leechB * leechBᵀ = (4 : ℤ) • leechG := by decide +kernel
theorem leech_inv : leechGinv * leechG = 1 := by decide +kernel
theorem leech_U : leechG = leechU + leechUᵀ := by decide +kernel

/-- A lattice spanned by `n` vectors `B` with `B Bᵀ = d G`, `G` invertible over `ℤ`: it is isometric to `ℤⁿ` with the
form `d G`. -/
theorem iso_of_span {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (B G Ginv : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hL : ∀ u, u ∈ L ↔ ∃ t, u = t ᵥ* B) (hgram : B * Bᵀ = d • G) (hinv : Ginv * G = 1) :
    ∃ e : (Fin n → ℤ) ≃+ L, ∀ c c', (e c : Fin n → ℤ) ⬝ᵥ (e c' : Fin n → ℤ) = d * (c ⬝ᵥ (G *ᵥ c')) := by
  have hgr : ∀ c c' : Fin n → ℤ, (c ᵥ* B) ⬝ᵥ (c' ᵥ* B) = d * (c ⬝ᵥ (G *ᵥ c')) := by
    intro c c'
    rw [← Matrix.mulVec_transpose B c', ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hgram,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hinj : ∀ c c' : Fin n → ℤ, c ᵥ* B = c' ᵥ* B → c = c' := by
    intro c c' h
    have hd0 : (c - c') ᵥ* B = 0 := by
      rw [Matrix.sub_vecMul]
      exact sub_eq_zero.2 h
    have h2 : d • (G *ᵥ (c - c')) = 0 := by
      have := congrArg (B *ᵥ ·) hd0
      simp only [Matrix.mulVec_zero] at this
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec] at this
      exact this
    have h3 : G *ᵥ (c - c') = 0 := (smul_eq_zero.1 h2).resolve_left hd
    have h4 : c - c' = 0 := by
      have := congrArg (Ginv *ᵥ ·) h3
      simp only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    exact sub_eq_zero.1 h4
  let f : (Fin n → ℤ) →+ L :=
    { toFun := fun c => ⟨c ᵥ* B, (hL _).2 ⟨c, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp [Matrix.add_vecMul] }
  have hbij : Function.Bijective f :=
    ⟨fun a b h => hinj a b (congrArg Subtype.val h), fun y => by
      obtain ⟨c, hc⟩ := (hL _).1 y.2
      exact ⟨c, Subtype.ext hc.symm⟩⟩
  exact ⟨AddEquiv.ofBijective f hbij, fun c c' => hgr c c'⟩

/-- **`Λ` is an even unimodular lattice of rank 24**: isometric to `ℤ²⁴` with the even form `leechG` of determinant
`±1`, under `¼ u · u'`. -/
theorem leechT_lattice :
    (∃ e : (Fin 24 → ℤ) ≃+ leechT,
      ∀ c c', (e c : Fin 24 → ℤ) ⬝ᵥ (e c' : Fin 24 → ℤ) = 4 * (c ⬝ᵥ (leechG *ᵥ c'))) ∧
    (∀ c : Fin 24 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (leechG *ᵥ c)) ∧ IsUnit leechG.det :=
  ⟨iso_of_span leechT leechB leechG leechGinv 4 (by norm_num) mem_leechT_iff leech_gram leech_inv,
    gram_even leechG leechU leech_U, det_isUnit leechG leechGinv leech_inv⟩

/-- `¼ u · u'` is integral on `Λ`. -/
theorem leechT_integral {u u' : Fin 24 → ℤ} (hu : u ∈ leechT) (hu' : u' ∈ leechT) : 4 ∣ u ⬝ᵥ u' := by
  obtain ⟨t, rfl⟩ := (mem_leechT_iff u).1 hu
  obtain ⟨t', rfl⟩ := (mem_leechT_iff u').1 hu'
  refine ⟨t ⬝ᵥ (leechG *ᵥ t'), ?_⟩
  rw [← Matrix.mulVec_transpose leechB t', ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, leech_gram,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end Leech

/-! ## 9. The answer -/

/-- **Golay is three copies of OpenAI's rung-3 tensor glued by `(a + x, b + x, a + b + x)`, one copy relabelled by an
almost-bent twist whose Walsh spectrum sits at square-root size.**
1. `H` is OpenAI's tensor: the rung-3 code tensor is OpenAI's `tpow` of the hole, and its rows are the words of `H`.
2. The tensor's own relabellings, the affine maps of the cube, send `H` onto `H`; the twist `π = x⁻¹` on `F₈` is not
   one of them, and `π(H) ≠ H`.
3. `π` is APN and almost bent: `H ∩ π(H) = {0, 𝟙}`, and the code transform of every relabelled row takes only the
   values `0, ±4` (against the single `±8` of an affine relabelling, `walsh_affine`).
4. Glued, the three copies are the tree's Golay code, of dimension 12 and minimum weight 8.
5. Without the twist the same glue gives `Hamming³` (`E8³` by Construction A) with `42` words of weight 4. -/
theorem golay_from_tensor :
    (∀ a x : Fin 8, code ℚ 3 (cubeOf a, cubeOf x) =
        OAI.NumberTheory.Transcendence.Tensor.tpow (hole ℚ) 3 (fun i => (cubeOf a i, cubeOf x i)) ∧
      code ℚ 3 (cubeOf a, cubeOf x) = if rmWord (vecOf a, 0) x = 1 then -1 else 1) ∧
    rowCode hamGen = rmCode ∧
    (∀ A A' : Matrix (Fin 3) (Fin 3) (ZMod 2), A' * A = 1 → ∀ c, rmCode.map (relab (affPt A c)) = rmCode) ∧
    (∀ A c, inv8 ≠ affPt A c) ∧ piH ≠ rmCode ∧
    IsAPN inv8 ∧ (∀ w ∈ rmCode, w ∈ piH → w = 0 ∨ w = 1) ∧
    (∀ u v : Fin 8, u ≠ 0 → walsh ℚ (twistRow inv8 u) (cubeOf v) ∈ ({0, 4, -4} : Set ℚ)) ∧
    turyn.map (LinearMap.funLeft (ZMod 2) (ZMod 2) turynSigma) = rowCode golayGen ∧
    Module.finrank (ZMod 2) turyn = 12 ∧ (∀ w ∈ turyn, w ≠ 0 → 8 ≤ wt w) ∧
    turyn0 = rowCode (hamPow 3) ∧ wcount turyn0Gen 4 = 42 :=
  ⟨fun a x => ⟨code_eq_tpow ℚ 3 _ _, code_row_word a x⟩, rowCode_hamGen, fun A A' hA c => affine_eq A A' hA c,
    inv8_not_affine, piH_ne_H, inv8_apn, fun _ hw hw' => inter_H_piH hw hw', walsh_inv8, turyn_eq_golay,
    turyn_finrank, turyn_minWeight, turyn0_eq_ham3, turyn0_wcount_four⟩

/-- **Leech from three E8s, by the same glue.** `A = had(E8)` and `B = w(A)` (`w` four simple reflections) are copies of
`√2 E8` in the tree's E8 with `A ∩ B = 2E8`; `Λ = {(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ B}` with `¼ u · u'` is
isometric to `ℤ²⁴` with an even form of determinant `±1`, and has no vector of norm below 4 (no roots). By
Conway's theorem (cited) it is the Leech lattice; Sage finds the isometry (receipt). -/
theorem leech_from_three_E8 :
    (∀ a, a ∈ latA ↔ ∃ z ∈ cA, a = had *ᵥ z) ∧
    (∀ x, x ∈ latB ↔ ∃ c, x = phi ((c ᵥ* KA) ᵥ* (sRefl 0 * sRefl 1 * sRefl 3 * sRefl 5))) ∧
    (∀ y, y ∈ latA → y ∈ latB → ∃ e ∈ cA, y = (2 : ℤ) • e) ∧
    (∃ e : (Fin 24 → ℤ) ≃+ leechT,
      ∀ c c', (e c : Fin 24 → ℤ) ⬝ᵥ (e c' : Fin 24 → ℤ) = 4 * (c ⬝ᵥ (leechG *ᵥ c'))) ∧
    (∀ c : Fin 24 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (leechG *ᵥ c)) ∧ IsUnit leechG.det ∧
    (∀ u ∈ leechT, u ≠ 0 → 16 ≤ u ⬝ᵥ u) :=
  ⟨fun _ => latA_eq_had, fun _ => mem_latB_iff, fun _ hA hB => latA_inf_latB hA hB, leechT_lattice.1,
    leechT_lattice.2.1, leechT_lattice.2.2, fun _ hu h0 => leechT_min hu h0⟩

end RH.Turyn
