import Vendor.Whole.Dec12.OpenaiErh.Rung32

-- The certificate qrCert below is written by scratch/split32_data.py.

/-!
# The rank-32 split: the doubling side and the Frobenius side are different codes

`FourthPoint C` says that for any three distinct coordinates there is a fourth that every minimum word (weight 8) through
the three also contains. It is invariant under permuting coordinates.
- `fourthPoint_rm`: `RM(2, 5)` has it. Every weight-8 word is closed under `x, y, z ↦ x ⊕ y ⊕ z` on `F₂⁵`
  (`rm_minword_closed`), which the kernel checks over all `2^16` words, in 16 chunks (`rm_enum`).
- `not_fourthPoint_qr`: the quadratic-residue code on `P¹(F₃₁)` does not. At the coordinates `0, 1, 2`, every other
  coordinate is missed by some weight-8 word through them (`qr_cert_ok`, 29 explicit words).
- `rank32_codes_differ`: no permutation of the 32 coordinates carries `RM(2, 5)` onto the quadratic-residue code.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.OpenAIERH.Tensor

open Matrix

/-- The weight of a binary word of length 32. -/
def wtF (u : Fin 32 → ZMod 2) : ℕ := (Finset.univ.filter (fun x => u x = 1)).card

/-- A boolean as an element of `ZMod 2`. -/
def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by cases a <;> cases b <;> decide

theorem b2z_eq_one (b : Bool) : b2z b = 1 ↔ b = true := by cases b <;> decide

/-- The xor of the masks `g j` over the bits `j` of `k`. -/
def wordOfF : (n : ℕ) → (Fin n → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, g, k => (if k % 2 = 1 then g 0 else 0) ^^^ wordOfF n (fun j => g j.succ) (k / 2)

/-- Bit `x` of `wordOfF n g k` is the sum over the bits `j` of `k` of bit `x` of `g j`. -/
theorem testBit_wordOfF (n : ℕ) (g : Fin n → ℕ) (k x : ℕ) :
    b2z ((wordOfF n g k).testBit x) = ∑ j : Fin n, ((k / 2 ^ (j : ℕ) % 2 : ℕ) : ZMod 2) * b2z ((g j).testBit x) := by
  induction n generalizing k with
  | zero => simp [wordOfF, b2z]
  | succ n ih =>
    rw [wordOfF, Nat.testBit_xor, b2z_xor, ih, Fin.sum_univ_succ]
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, b2z]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

/-- The masks of `RM(2, 5)`'s generators, in `rmMono` order. -/
def rmMasksF : Fin 16 → ℕ := ![4294967295, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 2290649224, 2694881440, 2852170240, 2863267840, 3233857728, 3422604288, 3435921408, 4026593280, 4042260480, 4278190080]

theorem rmGenF_eq_mask_mat : rmGenF = Matrix.of (fun j (x : Fin 32) => b2z ((rmMasksF j).testBit x)) := by
  decide +kernel

theorem rmGenF_eq_mask (j : Fin 16) (x : Fin 32) : rmGenF j x = b2z ((rmMasksF j).testBit x) := by
  rw [rmGenF_eq_mask_mat]
  rfl

/-- The vector of the bits of `k`. -/
def vecNat (k : ℕ) : Fin 16 → ZMod 2 := fun j => ((k / 2 ^ (j : ℕ) % 2 : ℕ) : ZMod 2)

theorem vecMul_rm_eq (k : ℕ) (x : Fin 32) : (vecNat k ᵥ* rmGenF) x = b2z ((wordOfF 16 rmMasksF k).testBit x) := by
  rw [testBit_wordOfF]
  simp only [Matrix.vecMul, dotProduct, vecNat, rmGenF_eq_mask]

theorem exists_vecNat (a : Fin 16 → ZMod 2) : ∃ k < 2 ^ 16, vecNat k = a := by
  let a' : Fin 16 → Fin 2 := fun j => ⟨(a j).val, ZMod.val_lt (a j)⟩
  let e : (Fin 16 → Fin 2) ≃ Fin (2 ^ 16) := finFunctionFinEquiv
  refine ⟨(e a' : ℕ), (e a').isLt, ?_⟩
  funext j
  have h : ((e.symm (e a')) j : ℕ) = (e a' : ℕ) / 2 ^ (j : ℕ) % 2 := finFunctionFinEquiv_symm_apply_val (e a') j
  rw [e.symm_apply_apply] at h
  simp only [vecNat]
  rw [← h]
  exact ZMod.natCast_zmod_val (a j)

/-- The coordinates where `W` has a set bit. -/
def setBits (W : ℕ) : List ℕ := (List.range 32).filter (fun x => W.testBit x)

/-- `W` is closed under `x, y, z ↦ x ⊕ y ⊕ z` on its set bits. -/
def closedL (W : ℕ) : Bool :=
  (setBits W).all fun x => (setBits W).all fun y => (setBits W).all fun z => W.testBit (x ^^^ y ^^^ z)

/-- The check on word `k` of `RM(2, 5)`: weight other than 8, or closed. -/
def okRM (k : ℕ) : Bool := (setBits (wordOfF 16 rmMasksF k)).length != 8 || closedL (wordOfF 16 rmMasksF k)

/-- `P` holds on the `2^j` numbers from `a`. -/
def allR (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => P a
  | j + 1, a => allR P j a && allR P j (a + 2 ^ j)

theorem allR_spec (P : ℕ → Bool) (j a : ℕ) (h : allR P j a = true) : ∀ i < 2 ^ j, P (a + i) = true := by
  induction j generalizing a with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simpa [allR] using h
  | succ j ih =>
    intro i hi
    simp only [allR, Bool.and_eq_true] at h
    by_cases hij : i < 2 ^ j
    · exact ih a h.1 i hij
    · have hi' : i - 2 ^ j < 2 ^ j := by rw [pow_succ] at hi; omega
      have := ih (a + 2 ^ j) h.2 (i - 2 ^ j) hi'
      rwa [show a + 2 ^ j + (i - 2 ^ j) = a + i by omega] at this

/-- The kernel checks words `0` to `4095` of `RM(2, 5)`. -/
theorem rm_enum_0 : allR okRM 12 (4096 * 0) = true := by
  decide +kernel

/-- The kernel checks words `4096` to `8191` of `RM(2, 5)`. -/
theorem rm_enum_1 : allR okRM 12 (4096 * 1) = true := by
  decide +kernel

/-- The kernel checks words `8192` to `12287` of `RM(2, 5)`. -/
theorem rm_enum_2 : allR okRM 12 (4096 * 2) = true := by
  decide +kernel

/-- The kernel checks words `12288` to `16383` of `RM(2, 5)`. -/
theorem rm_enum_3 : allR okRM 12 (4096 * 3) = true := by
  decide +kernel

/-- The kernel checks words `16384` to `20479` of `RM(2, 5)`. -/
theorem rm_enum_4 : allR okRM 12 (4096 * 4) = true := by
  decide +kernel

/-- The kernel checks words `20480` to `24575` of `RM(2, 5)`. -/
theorem rm_enum_5 : allR okRM 12 (4096 * 5) = true := by
  decide +kernel

/-- The kernel checks words `24576` to `28671` of `RM(2, 5)`. -/
theorem rm_enum_6 : allR okRM 12 (4096 * 6) = true := by
  decide +kernel

/-- The kernel checks words `28672` to `32767` of `RM(2, 5)`. -/
theorem rm_enum_7 : allR okRM 12 (4096 * 7) = true := by
  decide +kernel

/-- The kernel checks words `32768` to `36863` of `RM(2, 5)`. -/
theorem rm_enum_8 : allR okRM 12 (4096 * 8) = true := by
  decide +kernel

/-- The kernel checks words `36864` to `40959` of `RM(2, 5)`. -/
theorem rm_enum_9 : allR okRM 12 (4096 * 9) = true := by
  decide +kernel

/-- The kernel checks words `40960` to `45055` of `RM(2, 5)`. -/
theorem rm_enum_10 : allR okRM 12 (4096 * 10) = true := by
  decide +kernel

/-- The kernel checks words `45056` to `49151` of `RM(2, 5)`. -/
theorem rm_enum_11 : allR okRM 12 (4096 * 11) = true := by
  decide +kernel

/-- The kernel checks words `49152` to `53247` of `RM(2, 5)`. -/
theorem rm_enum_12 : allR okRM 12 (4096 * 12) = true := by
  decide +kernel

/-- The kernel checks words `53248` to `57343` of `RM(2, 5)`. -/
theorem rm_enum_13 : allR okRM 12 (4096 * 13) = true := by
  decide +kernel

/-- The kernel checks words `57344` to `61439` of `RM(2, 5)`. -/
theorem rm_enum_14 : allR okRM 12 (4096 * 14) = true := by
  decide +kernel

/-- The kernel checks words `61440` to `65535` of `RM(2, 5)`. -/
theorem rm_enum_15 : allR okRM 12 (4096 * 15) = true := by
  decide +kernel

/-- The kernel's check holds on all `2^16` words of `RM(2, 5)`, in 16 chunks of `2^12`. -/
theorem rm_enum (k : ℕ) (hk : k < 2 ^ 16) : okRM k = true := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have h12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  set c := k / 4096 with hcdef
  have hc : c < 16 := by omega
  have hchunk : allR okRM 12 (4096 * c) = true := by
    interval_cases c
    exacts [rm_enum_0, rm_enum_1, rm_enum_2, rm_enum_3, rm_enum_4, rm_enum_5, rm_enum_6, rm_enum_7, rm_enum_8, rm_enum_9, rm_enum_10, rm_enum_11, rm_enum_12, rm_enum_13, rm_enum_14, rm_enum_15]
  have := allR_spec okRM 12 (4096 * c) hchunk (k % 4096) (by rw [h12]; exact Nat.mod_lt _ (by norm_num))
  rwa [hcdef, Nat.div_add_mod] at this

theorem card_filter_range (p : ℕ → Bool) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin n => p x = true)).card = ((List.range n).filter p).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases h : p n = true
    · simp [h]
    · simp [h]

/-- `x ⊕ y ⊕ z` on `F₂⁵`, the coordinates of `RM(2, 5)`. -/
def fxor (x y z : Fin 32) : Fin 32 :=
  ⟨x.val ^^^ y.val ^^^ z.val, Nat.xor_lt_two_pow (n := 5) (Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt) z.isLt⟩

/-- Every weight-8 word of `RM(2, 5)` is closed under `x, y, z ↦ x ⊕ y ⊕ z`. -/
theorem rm_minword_closed {u : Fin 32 → ZMod 2} (hu : u ∈ rowCode rmGenF) (h8 : wtF u = 8) (x y z : Fin 32)
    (hx : u x = 1) (hy : u y = 1) (hz : u z = 1) : u (fxor x y z) = 1 := by
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hu
  obtain ⟨k, hk, rfl⟩ := exists_vecNat a
  simp only [Matrix.vecMulLinear_apply] at h8 hx hy hz ⊢
  rw [vecMul_rm_eq, b2z_eq_one] at hx hy hz ⊢
  have hok : okRM k = true := rm_enum k hk
  have hpop : (setBits (wordOfF 16 rmMasksF k)).length = 8 := by
    rw [← h8, setBits, ← card_filter_range, wtF]
    exact congrArg Finset.card (Finset.filter_congr (fun t _ => by rw [vecMul_rm_eq, b2z_eq_one]))
  have hcl : closedL (wordOfF 16 rmMasksF k) = true := by
    simp only [okRM, hpop] at hok
    simpa using hok
  simp only [closedL, List.all_eq_true, setBits, List.mem_filter, List.mem_range] at hcl
  exact hcl x.val ⟨x.isLt, hx⟩ y.val ⟨y.isLt, hy⟩ z.val ⟨z.isLt, hz⟩

/-- For any three distinct coordinates, a fourth that every weight-8 word through them contains. -/
def FourthPoint (C : Submodule (ZMod 2) (Fin 32 → ZMod 2)) : Prop :=
  ∀ x y z : Fin 32, x ≠ y → y ≠ z → x ≠ z → ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
    ∀ u ∈ C, wtF u = 8 → u x = 1 → u y = 1 → u z = 1 → u w = 1

theorem fourthPoint_rm : FourthPoint (rowCode rmGenF) := by
  intro x y z hxy hyz hxz
  refine ⟨fxor x y z, ?_, ?_, ?_, fun u hu h8 hx hy hz => rm_minword_closed hu h8 x y z hx hy hz⟩
  · intro he
    have hv : x.val ^^^ y.val ^^^ z.val = x.val := congrArg Fin.val he
    have h1 := congrArg (x.val ^^^ ·) hv
    rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
    have h2 := congrArg (y.val ^^^ ·) h1
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h2
    exact hyz (Fin.ext h2.symm)
  · intro he
    have hv : x.val ^^^ y.val ^^^ z.val = y.val := congrArg Fin.val he
    rw [Nat.xor_comm x.val y.val] at hv
    have h1 := congrArg (y.val ^^^ ·) hv
    rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
    have h2 := congrArg (x.val ^^^ ·) h1
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h2
    exact hxz (Fin.ext h2.symm)
  · intro he
    have hv : x.val ^^^ y.val ^^^ z.val = z.val := congrArg Fin.val he
    have h1 := congrArg (· ^^^ z.val) hv
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
    have h2 := congrArg (x.val ^^^ ·) h1
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h2
    exact hxy (Fin.ext h2.symm)

/-- For each coordinate `w` outside `{0, 1, 2}`, a combination of the quadratic-residue generators. -/
def qrCert : Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Each certificate word has weight 8, contains `0, 1, 2`, and misses `w`. -/
theorem qr_cert_ok : ∀ w : Fin 32, w ≠ 0 → w ≠ 1 → w ≠ 2 →
    wtF (qrCert w ᵥ* qrGen) = 8 ∧ (qrCert w ᵥ* qrGen) 0 = 1 ∧ (qrCert w ᵥ* qrGen) 1 = 1 ∧
      (qrCert w ᵥ* qrGen) 2 = 1 ∧ (qrCert w ᵥ* qrGen) w = 0 := by
  decide +kernel

theorem not_fourthPoint_qr : ¬ FourthPoint (rowCode qrGenF) := by
  intro h
  obtain ⟨w, hw0, hw1, hw2, hall⟩ := h 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨h8, h0, h1, h2, hw⟩ := qr_cert_ok w hw0 hw1 hw2
  have hmem : qrCert w ᵥ* qrGen ∈ rowCode qrGenF := by
    rw [← qrGen_eq]
    exact LinearMap.mem_range.2 ⟨qrCert w, rfl⟩
  have := hall _ hmem h8 h0 h1 h2
  rw [hw] at this
  exact zero_ne_one this

theorem wtF_comp (v : Fin 32 → ZMod 2) (σ : Equiv.Perm (Fin 32)) : wtF (v ∘ σ) = wtF v := by
  unfold wtF
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext t
  simp [Finset.mem_map_equiv]

/-- **The rank-32 split.** No permutation of the 32 coordinates carries `RM(2, 5)`, the doubling side, onto the
quadratic-residue code on `P¹(F₃₁)`, the Frobenius side. -/
theorem rank32_codes_differ :
    ¬ ∃ σ : Equiv.Perm (Fin 32), ∀ u : Fin 32 → ZMod 2, u ∈ rowCode rmGenF ↔ u ∘ σ ∈ rowCode qrGenF := by
  rintro ⟨σ, hσ⟩
  apply not_fourthPoint_qr
  intro x y z hxy hyz hxz
  obtain ⟨w, hwx, hwy, hwz, hall⟩ :=
    fourthPoint_rm (σ x) (σ y) (σ z) (σ.injective.ne hxy) (σ.injective.ne hyz) (σ.injective.ne hxz)
  refine ⟨σ.symm w, ?_, ?_, ?_, ?_⟩
  · intro h; apply hwx; rw [← h, Equiv.apply_symm_apply]
  · intro h; apply hwy; rw [← h, Equiv.apply_symm_apply]
  · intro h; apply hwz; rw [← h, Equiv.apply_symm_apply]
  · intro v hv h8 hvx hvy hvz
    have hu : v ∘ σ.symm ∈ rowCode rmGenF := by
      rw [hσ]
      have : (v ∘ σ.symm) ∘ σ = v := by funext t; simp
      rwa [this]
    have := hall _ hu (by rw [wtF_comp]; exact h8) (by simpa using hvx) (by simpa using hvy) (by simpa using hvz)
    simpa using this

end RH.OpenAIERH.Tensor
