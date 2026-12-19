import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Dec13.Rank16Reduction
import Vendor.Whole.Dec18.TurokCmHartnollMp.GlobalHoles

/-!
# The global holonomy at ranks 16, 24 and 32 as families of black holes

The shtuka's photon at every rank `n` has its Galois representation with no hypothesis
(`RH.ShtukaFamily.hasGaloisRep_photon`): `diagCyc 2 (photonExps n)`, exponents `0, 1, …, n − 2` and the centre
`n/2 − 1`. At a Frobenius at `p` it is `diag(p^e)`. The involution `e ↦ (n − 2) − e` pairs the eigenvalues into `n/2`
holes at `q = p^{n−2}`, spin `p^{n/2−1}/2`: `n/2 − 1` sub-extremal pairs `(p^k, p^{n−2−k})` and the extremal centre
`2p^{n/2−1}`, whose exponent is `rotationPlanes n`. At `n = 16, 24, 32` the centre is at `7, 11, 15`, and the photon
count is the sum of the pair traces.

At rank 16 the second eigen-system carries `τ(p)` (`RH.Rank16Holonomy.mu16`). Its global holonomy is the tree's
`globalHolonomy_rank16`, from the nodes `CLSpectrum` and `DeligneDelta`. The hole of `τ(p)·pⁱ` at `q = p^{11+2i}` is
over-extremal exactly when `τ(p)² ≤ 4p¹¹`, and never extremal, since `4p¹¹` is not a square. `τ(p)² < 4p¹¹` is proved
here at `p = 2, 3, 5, 7, 11`; at every prime it is Deligne's theorem, cited.
-/

namespace RH.LadderHoles

open RH.GluedGenus RH.ShtukaFamily

/-! ## 1. Pairs and centres, any weight -/

theorem sqrt_pow_two_mul {p : ℝ} (hp : 0 ≤ p) (c : ℕ) : √(p ^ (2 * c)) = p ^ c := by
  rw [show p ^ (2 * c) = (p ^ c) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- **The hole of a Frobenius pair** `(p^k, p^{2c−k})` at `q = p^{2c}`: its horizons are `p^k/2` and `p^{2c−k}/2`. -/
theorem pair_horizons (p : ℝ) (c k : ℕ) (hk : k ≤ 2 * c) :
    RH.HeckeHoles.kerrDelta ((p ^ k + p ^ (2 * c - k)) / 4) (√(p ^ (2 * c)) / 2) (p ^ k / 2) = 0 ∧
      RH.HeckeHoles.kerrDelta ((p ^ k + p ^ (2 * c - k)) / 4) (√(p ^ (2 * c)) / 2) (p ^ (2 * c - k) / 2) = 0 := by
  have hq : (0 : ℝ) ≤ p ^ (2 * c) := by rw [pow_mul]; positivity
  have hprod : p ^ k * p ^ (2 * c - k) = p ^ (2 * c) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [RH.HeckeHoles.kerrDelta_hole hq, RH.HeckeHoles.kerrDelta_hole hq]
  constructor <;> linear_combination (-1 / 4 : ℝ) * hprod

/-- **Off-centre pairs are sub-extremal**: for `p > 1`, `k < c`, `4p^{2c} < (p^k + p^{2c−k})²`. -/
theorem pair_sub {p : ℝ} (hp : 1 < p) (c k : ℕ) (hk : k < c) : 4 * p ^ (2 * c) < (p ^ k + p ^ (2 * c - k)) ^ 2 := by
  have hprod : p ^ k * p ^ (2 * c - k) = p ^ (2 * c) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hlt : p ^ k < p ^ (2 * c - k) := pow_lt_pow_right₀ hp (by omega)
  nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]

/-- **The centre is extremal**: the hole of `2p^c` at `q = p^{2c}` has horizon function `(r − p^c/2)²`. -/
theorem centre_extremal {p : ℝ} (hp : 0 ≤ p) (c : ℕ) (r : ℝ) :
    RH.HeckeHoles.kerrDelta ((p ^ c + p ^ c) / 4) (√(p ^ (2 * c)) / 2) r = (r - p ^ c / 2) ^ 2 := by
  rw [sqrt_pow_two_mul hp]
  unfold RH.HeckeHoles.kerrDelta
  ring

/-! ## 2. The photon representation at every rank -/

/-- **At a Frobenius at `p ≠ ℓ` the photon representation of rank `n` is `diag(p^e)`.** -/
theorem frob_photon_diagonal (n ℓ : ℕ) [Fact ℓ.Prime] {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime)
    (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) :
    (diagCyc ℓ (photonExps n) σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.diagonal fun i => (p : PadicAlgCl ℓ) ^ photonExps n i := by
  rw [diagCyc_val_vendored]
  have h : ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = p := by
    change toPadicAlgCl ℓ ((cycChar ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = _
    rw [cycChar_frob_vendored ℓ hp hpl hσ, map_natCast]
  rw [h]

/-- The exponent at slot `i` (`photonExps` on `ℕ`). -/
def expAt (n i : ℕ) : ℕ := if i < n - 1 then i else n / 2 - 1

/-- The involution on the slots: `i ↦ n − 2 − i`, with the two centre slots `n/2 − 1` and `n − 1` swapped. -/
def pairIdx (n i : ℕ) : ℕ := if i < n - 1 then (if i = n / 2 - 1 then n - 1 else n - 2 - i) else n / 2 - 1

/-- **The involution at ranks 16, 24, 32**: it maps slots to slots, squares to the identity, and sends exponent `e` to
`(n − 2) − e`. -/
theorem pairing_ranks :
    (∀ i, i < 16 → pairIdx 16 i < 16 ∧ pairIdx 16 (pairIdx 16 i) = i ∧ expAt 16 (pairIdx 16 i) = 14 - expAt 16 i) ∧
      (∀ i, i < 24 → pairIdx 24 i < 24 ∧ pairIdx 24 (pairIdx 24 i) = i ∧ expAt 24 (pairIdx 24 i) = 22 - expAt 24 i) ∧
      (∀ i, i < 32 → pairIdx 32 i < 32 ∧ pairIdx 32 (pairIdx 32 i) = i ∧ expAt 32 (pairIdx 32 i) = 30 - expAt 32 i) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `expAt` is `photonExps`. -/
theorem expAt_eq (n : ℕ) (i : Fin n) : photonExps n i = expAt n i := rfl

/-- **The photon count is the sum of the pair traces**, at ranks 16, 24, 32. -/
theorem photonCount_pairs (p : ℕ) :
    (photonCount 16 p : ℝ) = ∑ k ∈ Finset.range 7, ((p : ℝ) ^ k + (p : ℝ) ^ (14 - k)) + ((p : ℝ) ^ 7 + (p : ℝ) ^ 7) ∧
      (photonCount 24 p : ℝ) =
        ∑ k ∈ Finset.range 11, ((p : ℝ) ^ k + (p : ℝ) ^ (22 - k)) + ((p : ℝ) ^ 11 + (p : ℝ) ^ 11) ∧
      (photonCount 32 p : ℝ) =
        ∑ k ∈ Finset.range 15, ((p : ℝ) ^ k + (p : ℝ) ^ (30 - k)) + ((p : ℝ) ^ 15 + (p : ℝ) ^ 15) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [photonCount, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    norm_num
    ring

/-- **The centres are the rotation planes**: `rotationPlanes 16 = 7`, `rotationPlanes 24 = 11`, `rotationPlanes 32 = 15`,
the centre exponents `n/2 − 1`. -/
theorem centres_planes :
    rotationPlanes 16 = 7 ∧ rotationPlanes 24 = 11 ∧ rotationPlanes 32 = 15 ∧
      16 / 2 - 1 = 7 ∧ 24 / 2 - 1 = 11 ∧ 32 / 2 - 1 = 15 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Rank 16: the `τ`-holes -/

open RH.Rank16Holonomy

/-- **`4p¹¹` is never a square**: for a prime `p` and every integer `t`, `t² ≠ 4p¹¹`. -/
theorem sq_ne_four_pow_eleven {p : ℕ} (hp : p.Prime) (t : ℤ) : t ^ 2 ≠ 4 * (p : ℤ) ^ 11 := by
  intro h
  have hfact : Fact p.Prime := ⟨hp⟩
  have h' : t.natAbs ^ 2 = 4 * p ^ 11 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have h2 : 2 ∣ t.natAbs := by
    have : 2 ∣ t.natAbs ^ 2 := ⟨2 * p ^ 11, by rw [h']; ring⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
  obtain ⟨s, hs⟩ := h2
  have hs2 : s ^ 2 = p ^ 11 := by
    rw [hs] at h'
    have : 4 * s ^ 2 = 4 * p ^ 11 := by linarith [h', show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
    omega
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs2
    exact hp.ne_zero (pow_eq_zero_iff (by norm_num) |>.1 hs2.symm)
  have hv := congrArg (padicValNat p) hs2
  rw [padicValNat.pow s 2, padicValNat.prime_pow] at hv
  omega

/-- **The `τ`-hole** of `τ(p)·pⁱ` at `q = p^{11+2i}` is over-extremal (no real horizon) iff `τ(p)² ≤ 4p¹¹` (Ramanujan). -/
theorem tau_hole_iff {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((tau p : ℝ) * (p : ℝ) ^ i / 4) (√((p : ℝ) ^ (11 + 2 * i)) / 2) r ≠ 0) ↔
      tau p ^ 2 ≤ 4 * (p : ℤ) ^ 11 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ (11 + 2 * i) := by positivity
  rw [RH.HeckeHoles.hole_no_horizon_iff hq]
  have hne := sq_ne_four_pow_eleven hp (tau p)
  have hpi : (0 : ℝ) < (p : ℝ) ^ (2 * i) := by positivity
  have key : ((tau p : ℝ) * (p : ℝ) ^ i) ^ 2 < 4 * (p : ℝ) ^ (11 + 2 * i) ↔ (tau p : ℝ) ^ 2 < 4 * (p : ℝ) ^ 11 := by
    have e1 : ((tau p : ℝ) * (p : ℝ) ^ i) ^ 2 = (tau p : ℝ) ^ 2 * (p : ℝ) ^ (2 * i) := by ring
    have e2 : 4 * (p : ℝ) ^ (11 + 2 * i) = 4 * (p : ℝ) ^ 11 * (p : ℝ) ^ (2 * i) := by ring
    rw [e1, e2]
    exact mul_lt_mul_iff_of_pos_right hpi
  rw [key]
  constructor
  · intro h
    have : (tau p ^ 2 : ℤ) < 4 * (p : ℤ) ^ 11 := by exact_mod_cast h
    exact this.le
  · intro h
    have : (tau p ^ 2 : ℤ) < 4 * (p : ℤ) ^ 11 := lt_of_le_of_ne h hne
    exact_mod_cast this

/-- **Ramanujan at the first primes**: `τ(p)² < 4p¹¹` at `p = 2, 3, 5, 7, 11`. -/
theorem tau_small : ∀ p ∈ [2, 3, 5, 7, 11], tau p ^ 2 < 4 * (p : ℤ) ^ 11 := by decide +kernel

/-- **The `τ`-holes are over-extremal at `p = 2, 3, 5, 7, 11`** (every `i`). -/
theorem tau_holes_small (i : ℕ) :
    ∀ p ∈ [2, 3, 5, 7, 11], ∀ r : ℝ,
      RH.HeckeHoles.kerrDelta ((tau p : ℝ) * (p : ℝ) ^ i / 4) (√((p : ℝ) ^ (11 + 2 * i)) / 2) r ≠ 0 := by
  intro p hp
  have hprime : p.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact (tau_hole_iff hprime i).2 (tau_small p hp).le

/-! ## 4. The seam -/

/-- **The global holonomy at ranks 16, 24, 32 is a family of black holes.** The photon at each rank has its Galois
representation; at a Frobenius it is `diag(p^e)`; the involution `e ↦ (n − 2) − e` pairs the slots; the photon count
is the sum of the pair traces; the off-centre pairs are sub-extremal and the centre (at `rotationPlanes n` = 7, 11, 15)
is extremal. At rank 16 the global holonomy holds from the nodes `CLSpectrum` and `DeligneDelta`. Its `τ`-holes are
over-extremal exactly under Ramanujan, never extremal, and over-extremal at `p ≤ 11`. -/
theorem ladder_holes :
    (HasGaloisRep 16 (fun p => (photonCount 16 p : ℚ)) ∧ HasGaloisRep 24 (fun p => (photonCount 24 p : ℚ)) ∧
        HasGaloisRep 32 (fun p => (photonCount 32 p : ℚ))) ∧
      (∀ (n ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup ℚ) (p : ℕ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
        (diagCyc ℓ (photonExps n) σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
          Matrix.diagonal fun i => (p : PadicAlgCl ℓ) ^ photonExps n i) ∧
      (∀ p : ℕ,
        (photonCount 16 p : ℝ) = ∑ k ∈ Finset.range 7, ((p : ℝ) ^ k + (p : ℝ) ^ (14 - k)) + ((p : ℝ) ^ 7 + (p : ℝ) ^ 7) ∧
        (photonCount 24 p : ℝ) =
          ∑ k ∈ Finset.range 11, ((p : ℝ) ^ k + (p : ℝ) ^ (22 - k)) + ((p : ℝ) ^ 11 + (p : ℝ) ^ 11) ∧
        (photonCount 32 p : ℝ) =
          ∑ k ∈ Finset.range 15, ((p : ℝ) ^ k + (p : ℝ) ^ (30 - k)) + ((p : ℝ) ^ 15 + (p : ℝ) ^ 15)) ∧
      (∀ p : ℝ, 1 < p → ∀ c k : ℕ, k < c → 4 * p ^ (2 * c) < (p ^ k + p ^ (2 * c - k)) ^ 2) ∧
      (∀ p : ℝ, 0 ≤ p → ∀ (c : ℕ) (r : ℝ),
        RH.HeckeHoles.kerrDelta ((p ^ c + p ^ c) / 4) (√(p ^ (2 * c)) / 2) r = (r - p ^ c / 2) ^ 2) ∧
      (rotationPlanes 16 = 7 ∧ rotationPlanes 24 = 11 ∧ rotationPlanes 32 = 15) ∧
      (∀ (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ), CLSpectrum nbrOdd → ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        CyclotomicAt ℓ → DeligneDelta ℓ → GlobalHolonomy (rank16 nbrOdd)) ∧
      (∀ p : ℕ, p.Prime → ∀ i : ℕ,
        ((∀ r : ℝ, RH.HeckeHoles.kerrDelta ((tau p : ℝ) * (p : ℝ) ^ i / 4) (√((p : ℝ) ^ (11 + 2 * i)) / 2) r ≠ 0) ↔
          tau p ^ 2 ≤ 4 * (p : ℤ) ^ 11)) ∧
      (∀ p ∈ [2, 3, 5, 7, 11], tau p ^ 2 < 4 * (p : ℤ) ^ 11) :=
  ⟨⟨hasGaloisRep_photon 16 (by norm_num), hasGaloisRep_photon 24 (by norm_num), hasGaloisRep_photon 32 (by norm_num)⟩,
    fun n ℓ _ _ _ hp hpl hσ => frob_photon_diagonal n ℓ hp hpl hσ, photonCount_pairs,
    fun _ hp c k hk => pair_sub hp c k hk, fun _ hp c r => centre_extremal hp c r,
    ⟨centres_planes.1, centres_planes.2.1, centres_planes.2.2.1⟩,
    fun nbrOdd hCL ℓ _ hχ hD => RH.Rank16Holonomy.globalHolonomy_rank16_vendored nbrOdd hCL ℓ hχ hD,
    fun _ hp i => tau_hole_iff hp i, tau_small⟩

end RH.LadderHoles
