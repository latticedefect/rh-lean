import Vendor.Whole.Dec12.OpenaiErh.Split32

-- qrBasisF and qrV are written by scratch/iso32_test.py.

/-!
# The two rank-32 lattices are not isometric

Construction A of `RM(2, 5)` (the doubling side) and of the quadratic-residue code on `P¹(F₃₁)` (the Frobenius side) are
even unimodular of rank 32 (`Rung32`), with the same weight distribution, so the same theta series. They are still not
isometric.
- `qr_no_weight4`: the quadratic-residue code has no word of weight 4. The kernel checks all `2^16` words, written in a
  basis of 16 generators, in 16 chunks.
- `qr_root`: so the vectors of its Construction A with dot square 4 are exactly the frame `±2eᵢ`.
- `rank32_lattices_not_isometric`: an isometry would send the frame of the first lattice into that frame. It would then be
  a signed permutation of coordinates carrying one code onto the other, which `rank32_codes_differ` rules out.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.OpenAIERH.Tensor

open Matrix

/-- 16 independent generators of the quadratic-residue code: its generator rows 0 to 14 and the all-ones row 31. -/
def qrBasisF : Fin 16 → ℕ := ![1843574857, 1539666067, 931848487, 1863696974, 1579910301, 1012336955, 2024673910, 1901864173, 1656244699, 1165005751, 182527855, 365055710, 730111420, 1460222840, 772962033, 4294967295]

/-- Each generator row of the quadratic-residue code in the basis `qrBasisF`. -/
def qrV : Matrix (Fin 32) (Fin 16) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0;
    1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0;
    0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0;
    1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0;
    1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0;
    0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0;
    0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0;
    1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0;
    0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0;
    1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0;
    0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0;
    0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0;
    1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem qrGen_eq_V : qrGen = qrV * Matrix.of (fun j (x : Fin 32) => b2z ((qrBasisF j).testBit x)) := by
  decide +kernel

/-- The words of a mask basis, read as bitmasks. -/
theorem vecMul_mask_eq (g : Fin 16 → ℕ) (k : ℕ) (x : Fin 32) :
    (vecNat k ᵥ* Matrix.of (fun j (x : Fin 32) => b2z ((g j).testBit x))) x = b2z ((wordOfF 16 g k).testBit x) := by
  rw [testBit_wordOfF]
  simp only [Matrix.vecMul, dotProduct, vecNat, Matrix.of_apply]

/-- The check on word `k` of the quadratic-residue code: weight other than 4. -/
def okQR (k : ℕ) : Bool := (setBits (wordOfF 16 qrBasisF k)).length != 4

/-- The kernel checks words `0` to `4095` of the quadratic-residue code. -/
theorem qr_enum_0 : allR okQR 12 (4096 * 0) = true := by
  decide +kernel

/-- The kernel checks words `4096` to `8191` of the quadratic-residue code. -/
theorem qr_enum_1 : allR okQR 12 (4096 * 1) = true := by
  decide +kernel

/-- The kernel checks words `8192` to `12287` of the quadratic-residue code. -/
theorem qr_enum_2 : allR okQR 12 (4096 * 2) = true := by
  decide +kernel

/-- The kernel checks words `12288` to `16383` of the quadratic-residue code. -/
theorem qr_enum_3 : allR okQR 12 (4096 * 3) = true := by
  decide +kernel

/-- The kernel checks words `16384` to `20479` of the quadratic-residue code. -/
theorem qr_enum_4 : allR okQR 12 (4096 * 4) = true := by
  decide +kernel

/-- The kernel checks words `20480` to `24575` of the quadratic-residue code. -/
theorem qr_enum_5 : allR okQR 12 (4096 * 5) = true := by
  decide +kernel

/-- The kernel checks words `24576` to `28671` of the quadratic-residue code. -/
theorem qr_enum_6 : allR okQR 12 (4096 * 6) = true := by
  decide +kernel

/-- The kernel checks words `28672` to `32767` of the quadratic-residue code. -/
theorem qr_enum_7 : allR okQR 12 (4096 * 7) = true := by
  decide +kernel

/-- The kernel checks words `32768` to `36863` of the quadratic-residue code. -/
theorem qr_enum_8 : allR okQR 12 (4096 * 8) = true := by
  decide +kernel

/-- The kernel checks words `36864` to `40959` of the quadratic-residue code. -/
theorem qr_enum_9 : allR okQR 12 (4096 * 9) = true := by
  decide +kernel

/-- The kernel checks words `40960` to `45055` of the quadratic-residue code. -/
theorem qr_enum_10 : allR okQR 12 (4096 * 10) = true := by
  decide +kernel

/-- The kernel checks words `45056` to `49151` of the quadratic-residue code. -/
theorem qr_enum_11 : allR okQR 12 (4096 * 11) = true := by
  decide +kernel

/-- The kernel checks words `49152` to `53247` of the quadratic-residue code. -/
theorem qr_enum_12 : allR okQR 12 (4096 * 12) = true := by
  decide +kernel

/-- The kernel checks words `53248` to `57343` of the quadratic-residue code. -/
theorem qr_enum_13 : allR okQR 12 (4096 * 13) = true := by
  decide +kernel

/-- The kernel checks words `57344` to `61439` of the quadratic-residue code. -/
theorem qr_enum_14 : allR okQR 12 (4096 * 14) = true := by
  decide +kernel

/-- The kernel checks words `61440` to `65535` of the quadratic-residue code. -/
theorem qr_enum_15 : allR okQR 12 (4096 * 15) = true := by
  decide +kernel
/-- The check holds on all `2^16` words of the quadratic-residue code. -/
theorem qr_enum (k : ℕ) (hk : k < 2 ^ 16) : okQR k = true := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have h12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  set c := k / 4096 with hcdef
  have hc : c < 16 := by omega
  have hchunk : allR okQR 12 (4096 * c) = true := by
    interval_cases c
    exacts [qr_enum_0, qr_enum_1, qr_enum_2, qr_enum_3, qr_enum_4, qr_enum_5, qr_enum_6, qr_enum_7, qr_enum_8, qr_enum_9, qr_enum_10, qr_enum_11, qr_enum_12, qr_enum_13, qr_enum_14, qr_enum_15]
  have := allR_spec okQR 12 (4096 * c) hchunk (k % 4096) (by rw [h12]; exact Nat.mod_lt _ (by norm_num))
  rwa [hcdef, Nat.div_add_mod] at this

/-- The quadratic-residue code has no word of weight 4. -/
theorem qr_no_weight4 {u : Fin 32 → ZMod 2} (hu : u ∈ rowCode qrGenF) : wtF u ≠ 4 := by
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hu
  rw [Matrix.vecMulLinear_apply, ← qrGen_eq, qrGen_eq_V, ← Matrix.vecMul_vecMul]
  obtain ⟨k, hk, hkv⟩ := exists_vecNat (a ᵥ* qrV)
  rw [← hkv]
  intro h4
  have hok := qr_enum k hk
  have hpop : (setBits (wordOfF 16 qrBasisF k)).length = 4 := by
    rw [← h4, setBits, ← card_filter_range, wtF]
    exact congrArg Finset.card (Finset.filter_congr (fun t _ => by rw [vecMul_mask_eq, b2z_eq_one]))
  simp [okQR, hpop] at hok

/-- The frame vector `2eᵢ`. -/
def frameV (i : Fin 32) : Fin 32 → ℤ := fun x => if x = i then 2 else 0

theorem frameV_mem {k : ℕ} (gen : Matrix (Fin k) (Fin 32) (ZMod 2)) (i : Fin 32) : frameV i ∈ constrA gen := by
  show redN 32 (frameV i) ∈ rowCode gen
  have h : redN 32 (frameV i) = 0 := by
    funext x
    by_cases hx : x = i
    · simp only [redN, frameV, hx, AddMonoidHom.compLeft_apply, Function.comp_apply, if_true, Pi.zero_apply]
      decide
    · simp [redN, frameV, hx]
  rw [h]
  exact Submodule.zero_mem _

/-- The vectors of dot square 4 in Construction A of the quadratic-residue code are the frame. -/
theorem qr_root {y : Fin 32 → ℤ} (hy : y ∈ constrA qrGenF) (h4 : y ⬝ᵥ y = 4) : ∃ i, y = frameV i ∨ y = -frameV i := by
  by_cases hbig : ∃ i, 2 ≤ |y i|
  · obtain ⟨i, hi⟩ := hbig
    have hsq : 4 ≤ y i * y i := by nlinarith [abs_mul_abs_self (y i), abs_nonneg (y i)]
    have hsum : y ⬝ᵥ y = y i * y i + ∑ x ∈ Finset.univ.erase i, y x * y x := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.erase i, y x * y x := Finset.sum_nonneg (fun x _ => mul_self_nonneg _)
    have hyi : y i * y i = 4 := by linarith
    have hrest : ∑ x ∈ Finset.univ.erase i, y x * y x = 0 := by linarith
    have hzero : ∀ x, x ≠ i → y x = 0 := by
      intro x hx
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (y x))).1 hrest x
        (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
      exact mul_self_eq_zero.1 this
    have hyi2 : y i = 2 ∨ y i = -2 := by
      have : (y i - 2) * (y i + 2) = 0 := by linear_combination hyi
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    refine ⟨i, ?_⟩
    rcases hyi2 with h | h
    · left
      funext x
      by_cases hx : x = i
      · subst hx; simp [frameV, h]
      · simp [frameV, hx, hzero x hx]
    · right
      funext x
      by_cases hx : x = i
      · subst hx; simp [frameV, h]
      · simp [frameV, hx, hzero x hx]
  · exfalso
    push Not at hbig
    have hsmall : ∀ x, y x * y x = if redN 32 y x = 1 then 1 else 0 := by
      intro x
      have h1 : |y x| < 2 := hbig x
      have : y x = -1 ∨ y x = 0 ∨ y x = 1 := by
        rcases abs_lt.1 h1 with ⟨h1, h2⟩
        omega
      rcases this with h | h | h
      · simp only [redN, AddMonoidHom.compLeft_apply, Function.comp_apply, h]
        decide
      · simp only [redN, AddMonoidHom.compLeft_apply, Function.comp_apply, h]
        decide
      · simp only [redN, AddMonoidHom.compLeft_apply, Function.comp_apply, h]
        decide
    have hw : (wtF (redN 32 y) : ℤ) = 4 := by
      rw [← h4, dotProduct]
      simp_rw [hsmall]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, wtF]
    exact qr_no_weight4 (show redN 32 y ∈ rowCode qrGenF from hy) (by exact_mod_cast hw)

/-- The integer lift of a binary word. -/
def liftZ (u : Fin 32 → ZMod 2) : Fin 32 → ℤ := fun x => ((u x).val : ℤ)

theorem liftZ_mem {k : ℕ} {gen : Matrix (Fin k) (Fin 32) (ZMod 2)} {u : Fin 32 → ZMod 2} (hu : u ∈ rowCode gen) :
    liftZ u ∈ constrA gen := by
  show redN 32 (liftZ u) ∈ rowCode gen
  have h : redN 32 (liftZ u) = u := by
    funext x
    simp [redN, liftZ]
  rw [h]
  exact hu

/-- **The two rank-32 lattices are not isometric.** No additive bijection between Construction A of `RM(2, 5)` and of the
quadratic-residue code on `P¹(F₃₁)` preserves the dot product. -/
theorem rank32_lattices_not_isometric :
    ¬ ∃ e : constrA rmGenF ≃+ constrA qrGenF, ∀ y y' : constrA rmGenF,
      (e y : Fin 32 → ℤ) ⬝ᵥ (e y' : Fin 32 → ℤ) = (y : Fin 32 → ℤ) ⬝ᵥ (y' : Fin 32 → ℤ) := by
  rintro ⟨e, he⟩
  let f : Fin 32 → constrA rmGenF := fun i => ⟨frameV i, frameV_mem rmGenF i⟩
  have hff : ∀ i j, frameV i ⬝ᵥ frameV j = if i = j then 4 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [frameV, dotProduct]
    · simp [frameV, dotProduct, hij, Ne.symm hij]
  have hfy : ∀ (y : Fin 32 → ℤ) i, y ⬝ᵥ frameV i = 2 * y i := by
    intro y i
    simp [frameV, dotProduct, mul_comm]
  have hf : ∀ i, ∃ j, (e (f i) : Fin 32 → ℤ) = frameV j ∨ (e (f i) : Fin 32 → ℤ) = -frameV j := by
    intro i
    apply qr_root (e (f i)).2
    rw [he]
    simp [f, hff]
  choose π hπ using hf
  have hπinj : Function.Injective π := by
    intro i j hij
    by_contra hne
    have h0 : (e (f i) : Fin 32 → ℤ) ⬝ᵥ (e (f j) : Fin 32 → ℤ) = 0 := by
      rw [he]; simp [f, hff, hne]
    rcases hπ i with hi | hi <;> rcases hπ j with hj | hj <;> rw [hi, hj, hij] at h0 <;> simp [hff] at h0
  have hcoord : ∀ (y : constrA rmGenF) i,
      (e y : Fin 32 → ℤ) (π i) = (y : Fin 32 → ℤ) i ∨ (e y : Fin 32 → ℤ) (π i) = -(y : Fin 32 → ℤ) i := by
    intro y i
    have h := he y (f i)
    simp only [f] at h
    rw [hfy] at h
    rcases hπ i with hi | hi
    · left
      rw [show (e ⟨frameV i, frameV_mem rmGenF i⟩ : Fin 32 → ℤ) = frameV (π i) from hi, hfy] at h
      linarith
    · right
      rw [show (e ⟨frameV i, frameV_mem rmGenF i⟩ : Fin 32 → ℤ) = -frameV (π i) from hi, dotProduct_neg, hfy] at h
      linarith
  have hred : ∀ (y : constrA rmGenF) i, redN 32 (e y) (π i) = redN 32 y i := by
    intro y i
    rcases hcoord y i with h | h
    · simp [redN, h]
    · simp [redN, h, ZMod.neg_eq_self_mod_two]
  let σ : Equiv.Perm (Fin 32) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj)
  have hσ : ∀ i, σ i = π i := fun i => rfl
  apply rank32_codes_differ
  refine ⟨σ.symm, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · let y : constrA rmGenF := ⟨liftZ u, liftZ_mem hu⟩
    have hy : redN 32 y = u := by funext x; simp [y, redN, liftZ]
    have hmem : redN 32 (e y) ∈ rowCode qrGenF := (e y).2
    have hfun : redN 32 (e y) = u ∘ σ.symm := by
      funext x
      have h := hred y (σ.symm x)
      rw [← hσ, Equiv.apply_symm_apply] at h
      rw [h, hy]
      rfl
    rwa [hfun] at hmem
  · let y' : constrA qrGenF := ⟨liftZ (u ∘ σ.symm), liftZ_mem hu⟩
    let y : constrA rmGenF := e.symm y'
    have hmem : redN 32 y ∈ rowCode rmGenF := y.2
    have hfun : redN 32 y = u := by
      funext i
      have h := hred y i
      rw [show e y = y' from e.apply_symm_apply y'] at h
      rw [← h]
      simp only [y', redN, liftZ, AddMonoidHom.compLeft_apply, Function.comp_apply]
      rw [← hσ, Equiv.symm_apply_apply]
      simp
    rwa [hfun] at hmem

end RH.OpenAIERH.Tensor
