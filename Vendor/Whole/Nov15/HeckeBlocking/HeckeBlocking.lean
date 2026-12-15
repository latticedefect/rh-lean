-- MOVED from intake/raw/plans_2026-11-15/hecke_blocking/HeckeBlocking.lean@b75b7a677 (whole file, raw).
-- rh-lean's own (2026-11-15; Tom: "Yes, write it"). The Hecke operator at an odd prime `ℓ` on the Hurwitz lattice as a
-- blocking step. The block of `g` is the sublattice `ℌ · g`. For `nrm g = ℓ`: every vector of the block has its squared
-- length multiplied by `ℓ` (`nrm_mul_block`), and over `ℝ` right multiplication by `g` is `√ℓ` times a linear isometry
-- (`exists_isometry_mulRight`): the block is the lattice rotated and dilated by `√ℓ`. At every norm `n ≥ 1`, odd or even,
-- the blocks number the sum of the odd divisors of `n` (`card_blocks_of_pos`, from the sealed count of the shell and the
-- free action of the 24 units): `ℓ + 1` at an odd prime (`card_blocks`, `ncard_blocks`), one at 2 (`card_blocks_two`).
-- Together the blocks at a prime are the vectors whose squared length is divisible by it (`mem_some_block_iff`).
-- What is not here: the index `ℓ²` of a block; the cast of `ℌ` into `ℍ[ℝ]` joining the two forms of the similarity; any
-- level with more than one class. Compile against `.lake/intake_build` (it imports the intake module `FourD`).
-- Intake only: not built, not in the DAG.
import Vendor.Whole.Nov11.FourD

set_option autoImplicit false
noncomputable section

namespace RH.FourD

open RH.DLadder.Four

/-! ## Blocks of the Hurwitz lattice -/

/-- The block of `g`: the sublattice `ℌ · g` of the Hurwitz lattice. -/
def block (g : ℌ) : Set ℌ := {x | ∃ y : ℌ, x = y * g}

/-- **A block is the lattice under a similarity.** Right multiplication by `g` multiplies the squared length of every
lattice vector by `nrm g`.
Proof path: the Hecke operator at `ℓ` as a blocking step of scale `√ℓ` on the four-dimensional lattice. -/
theorem nrm_mul_block (y g : ℌ) : nrm (y * g) = nrm y * nrm g := nrm_mul y g

/-- Every vector of a block has squared length divisible by `nrm g`. -/
theorem nrm_mem_block {g x : ℌ} (hx : x ∈ block g) : nrm g ∣ nrm x := by
  obtain ⟨y, rfl⟩ := hx
  rw [nrm_mul]
  exact Dvd.intro_left _ rfl

/-- **The blocks at a prime cover exactly the vectors of squared length divisible by it.** For a prime `ℓ`, a Hurwitz
quaternion lies in the block of some `g` of norm `ℓ` if and only if `ℓ` divides its norm.
Proof path: the coarse lattices of the blocking step at `ℓ`, taken together. -/
theorem mem_some_block_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (x : ℌ) :
    (∃ g : ℌ, nrm g = ℓ ∧ x ∈ block g) ↔ ℓ ∣ nrm x := by
  constructor
  · rintro ⟨g, hg, hx⟩
    rw [← hg]
    exact nrm_mem_block hx
  · intro h
    obtain ⟨y, g, hg, rfl⟩ := cover hℓ h
    exact ⟨g, hg, y, rfl⟩

/-- Two generators of norm `ℓ` give the same block exactly when they differ by a unit on the left. -/
theorem block_eq_iff {ℓ : ℕ} (hℓ : 0 < ℓ) {g g' : ℌ} (hg : nrm g = ℓ) (hg' : nrm g' = ℓ) :
    block g' = block g ↔ ∃ c : ℌ, nrm c = 1 ∧ g' = c * g := by
  constructor
  · intro h
    have hmem : g' ∈ block g' := ⟨1, (one_mul g').symm⟩
    rw [h] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, ?_, hy⟩
    have hn := congrArg nrm hy
    rw [nrm_mul, hg, hg'] at hn
    have h1 : nrm y * ℓ = 1 * ℓ := by rw [one_mul]; exact hn.symm
    exact Nat.eq_of_mul_eq_mul_right hℓ h1
  · rintro ⟨c, hc, rfl⟩
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y * c, by rw [mul_assoc]⟩
    · rintro ⟨y, rfl⟩
      refine ⟨y * hstar c, ?_⟩
      rw [mul_assoc, ← mul_assoc (hstar c) c g, unit_left hc, one_mul]

/-! ## The number of blocks at every norm, odd or even -/

open Classical in
/-- **The number of blocks at norm `n` is the sum of the odd divisors of `n`.** For every `n ≥ 1`, the sublattices
`ℌ · g` with `nrm g = n` number `Fo n = Σ_{d ∣ n, d odd} d`: the Hurwitz quaternions of norm `n` fall into classes of 24
under the units.
Proof path: the Hecke operator of the one-class order at every `n`, as a count of coarse lattices; the power of 2 in `n`
does not change the count. -/
theorem card_blocks_of_pos {n : ℕ} (hn : 0 < n) : ((S n).image block).card = Fo n := by
  have hfib : ∀ g ∈ S n, ((S n).filter (fun a => block a = block g)).card = 24 := by
    intro g hg
    rw [mem_S] at hg
    have himg : (S n).filter (fun a => block a = block g) = (S 1).image (fun c => c * g) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image, mem_S]
      constructor
      · rintro ⟨ha, hab⟩
        obtain ⟨c, hc, rfl⟩ := (block_eq_iff hn hg ha).mp hab
        exact ⟨c, hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        have hcg : nrm (c * g) = n := by rw [nrm_mul, hc, one_mul, hg]
        exact ⟨hcg, (block_eq_iff hn hg hcg).mpr ⟨c, hc, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective, card_S_one]
    intro c c' h
    have hz : (c - c') * g = 0 := by
      have h' : c * g = c' * g := h
      rw [sub_mul, h', sub_self]
    have hnz := congrArg nrm hz
    rw [nrm_mul, hg, nrm_eq_zero.mpr rfl] at hnz
    have h0 : nrm (c - c') = 0 := by
      rcases Nat.mul_eq_zero.mp hnz with h | h
      · exact h
      · exact absurd h hn.ne'
    exact sub_eq_zero.mp (nrm_eq_zero.mp h0)
  have hcount := Finset.card_eq_sum_card_image block (S n)
  have hsum : ∑ b ∈ (S n).image block, ((S n).filter (fun a => block a = b)).card
      = ((S n).image block).card * 24 := by
    refine Finset.sum_const_nat (fun b hb => ?_)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hb
    exact hfib g hg
  rw [hsum, card_S_eq_vendored n hn] at hcount
  omega

open Classical in
/-- **The blocking step at an odd prime `ℓ` has `ℓ + 1` blocks.** The sublattices `ℌ · g` with `nrm g = ℓ` are
`ℓ + 1` in number.
Proof path: the photon value `ℓ + 1` of the Hecke operator of the one-class order is the number of coarse lattices of
the blocking step. -/
theorem card_blocks {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) : ((S ℓ).image block).card = ℓ + 1 := by
  rw [card_blocks_of_pos hℓ.pos, Fo_eq_sigma_of_odd (hℓ.odd_of_ne_two h2), ArithmeticFunction.sigma_one_apply,
    Nat.Prime.sum_divisors hℓ]

open Classical in
/-- **At the even prime there is one block.** The sublattices `ℌ · g` with `nrm g = 2` are one sublattice.
Proof path: at the prime of the level the Hecke operator is not a blocking into `ℓ + 1` lattices; here it is a single
coarse lattice. -/
theorem card_blocks_two : ((S 2).image block).card = 1 := by
  have h : Fo 2 = 1 := by decide
  rw [card_blocks_of_pos (by norm_num), h]

open Classical in
/-- The same count as a set: the sublattices `ℌ · g` with `nrm g = ℓ`, `ℓ` an odd prime, form a set of `ℓ + 1` elements.
Proof path: the `ℓ + 1` neighbours of the Hecke operator as coarser sublattices of the four-dimensional lattice. -/
theorem ncard_blocks {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) :
    Set.ncard {L : Set ℌ | ∃ g : ℌ, nrm g = ℓ ∧ L = block g} = ℓ + 1 := by
  have h : {L : Set ℌ | ∃ g : ℌ, nrm g = ℓ ∧ L = block g} = ↑((S ℓ).image block) := by
    ext L
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_S]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
  rw [h, Set.ncard_coe_finset, card_blocks hℓ h2]

/-! ## Over the reals: a rotation times `√ℓ` -/

open Quaternion in
/-- **Right multiplication by a real quaternion of squared length `ℓ` is `√ℓ` times a linear isometry.**
Proof path: each block of the blocking step is the lattice rotated and dilated by `√ℓ`. -/
theorem exists_isometry_mulRight (g : ℍ[ℝ]) {ℓ : ℝ} (hℓ : 0 < ℓ) (hg : Quaternion.normSq g = ℓ) :
    ∃ ρ : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ], ∀ x : ℍ[ℝ], x * g = Real.sqrt ℓ • ρ x := by
  have hnorm : ‖g‖ = Real.sqrt ℓ := by
    rw [← hg, Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg g)]
  have hn : ‖g‖ ≠ 0 := by rw [hnorm]; exact (Real.sqrt_pos.mpr hℓ).ne'
  refine ⟨⟨‖g‖⁻¹ • LinearMap.mulRight ℝ g, fun x => ?_⟩, fun x => ?_⟩
  · show ‖‖g‖⁻¹ • (x * g)‖ = ‖x‖
    rw [norm_smul, norm_inv, norm_norm, norm_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  · show x * g = Real.sqrt ℓ • (‖g‖⁻¹ • (x * g))
    rw [← hnorm, smul_smul, mul_inv_cancel₀ hn, one_smul]

end RH.FourD

#print axioms RH.FourD.mem_some_block_iff
#print axioms RH.FourD.card_blocks_of_pos
#print axioms RH.FourD.card_blocks
#print axioms RH.FourD.card_blocks_two
#print axioms RH.FourD.ncard_blocks
#print axioms RH.FourD.exists_isometry_mulRight
