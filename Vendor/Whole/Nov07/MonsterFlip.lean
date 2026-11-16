-- VENDORED from intake/raw/plans_2026-11-07/fold_rungs/MonsterFlip.lean@57f041b3 (whole file, sealed as it is; source sha256 b10761ca331008c84f8540db17aeec718358cdd2e372d91e2df121eefac715db): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.Cert41
import Definitions.Def_RH_Lattice_MassFormula
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_Thesis_GoldenFive

/-!
# The flip at the Monster primes, and the Leech prime 23

Frobenius `j ↦ j^p` permutes the supersingular `j`-invariants mod `p`. On the Brandt module it is the flip, and the
flip-odd vectors carry the cusp forms that are even under Fricke, the forms on `X₀(p)⁺`.

* `p = 41`, a Monster prime. Every supersingular `j` lies in `𝔽₄₁`, the data permutation `frob41` is the Frobenius on the
  listed `j`'s, and no nonzero vector is flip-odd.
* `p = 83`. `frob83` is the Frobenius on the eight listed `j`'s (checked in `𝔽₈₃(i)`). The flip-odd vectors are the
  multiples of `e₂ − e₃`, and `B₂` acts on them by `−1`.
* `p = 167`. The flip-odd vectors of `frob167` are exactly the integer combinations of `gold1 = e₄ − e₆` and
  `gold2 = e₇ − e₈`. `B₂` acts on them by `[[0, −1], [−1, −1]]`, and `B₂² + B₂ − 1` kills them: the golden pair.
* `p = 23`, the Leech prime. The three supersingular `j`'s `0, 1728, 19` lie in `𝔽₂₃`, and `B₂(23)` is the
  `Φ₂`-correspondence on them. `B₂² + B₂ − 1 = 𝟙 · massᵀ`, so the golden polynomial kills every photon-free vector:
  the whole cusp part is the golden pair, and no vector is flip-odd.

The primes `p < 168` with `p ≡ −1 (mod 24)` are `23, 47, 71, 167`. The first three are Monster primes; `167` is not.

The fixed-point counts of the flip are `4, 6, 11` at `41, 83, 167`. Classically, though not proved here,
`genus X₀(p)⁺ = (n − f)/2`, where `n` is the number of supersingular `j`'s and `f` the number fixed by Frobenius. That
gives `0, 1, 2`, and `0` at `23`.
-/

set_option autoImplicit false

open Polynomial ModularCurve Finset Matrix
open RH.Thesis

namespace RH.MonsterFlip

/-- A vector is flip-odd for `σ` when `v (σ i) = −v i` for every `i`. -/
def FlipOdd {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) : Prop := ∀ i, v (σ i) = -v i

/-! ## p = 41 -/

/-- **At 41 Frobenius fixes every supersingular `j`.** Each `ssJ i` satisfies `j^41 = j` in `𝔽₄₁`.
Proof path: the flip at a Monster prime is trivial, so the Brandt module at 41 has no flip-odd sector. -/
theorem ssJ41_frobenius (i : Fin 4) : Cert41.ssJ i ^ 41 = Cert41.ssJ i := ZMod.pow_card _

/-- The data permutation `frob41` is the Frobenius `j ↦ j^41` on the listed `j`'s.
Proof path: ties the recorded flip at 41 to Frobenius on the supersingular `j`'s. -/
theorem frob41_is_frobenius (i : Fin 4) :
    Cert41.ssJ (PackingMass.frob41 i) = Cert41.ssJ i ^ 41 := by
  rw [ssJ41_frobenius]; rfl

/-- **At 41 no nonzero vector is flip-odd.**
Proof path: at a Monster prime the flip-odd sector of the Brandt module is zero. -/
theorem flipOdd41_eq_zero (v : Fin 4 → ℤ) (h : FlipOdd PackingMass.frob41 v) : v = 0 := by
  funext i
  have hi := h i
  rw [show PackingMass.frob41 i = i from rfl] at hi
  simp only [Pi.zero_apply]
  linarith

/-! ## p = 83 -/

/-- The flip-odd vector at 83: `e₂ − e₃`. -/
def u83 : Fin 8 → ℤ := ![0, 0, 1, -1, 0, 0, 0, 0]

/-- **`frob83` is the Frobenius `j ↦ j^83` on the eight listed supersingular `j`'s**, in `𝔽₈₃(i)`.
Proof path: ties the recorded flip at 83 to Frobenius on the supersingular `j`'s. -/
theorem frob83_is_frobenius (i : Fin 8) :
    Cert83.ssJ (PackingMass.frob83 i) = Cert83.ssJ i ^ 83 := by
  revert i; decide +kernel

theorem frob83_apply (i : Fin 8) : PackingMass.frob83 i = ![0, 1, 3, 2, 4, 5, 6, 7] i := by
  revert i; decide

/-- **At 83 the flip-odd vectors are exactly the integer multiples of `e₂ − e₃`.**
Proof path: the flip-odd sector at 83 is one line. -/
theorem flipOdd83_iff (v : Fin 8 → ℤ) : FlipOdd PackingMass.frob83 v ↔ ∃ c : ℤ, v = c • u83 := by
  constructor
  · intro h
    refine ⟨v 2, ?_⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h4 := h 4
    have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp only [frob83_apply] at h0 h1 h2 h4 h5 h6 h7
    simp at h0 h1 h2 h4 h5 h6 h7
    funext i
    fin_cases i <;> simp [u83] <;> linarith
  · rintro ⟨c, rfl⟩ i
    rw [frob83_apply]
    fin_cases i <;> simp [u83]

/-- **`B₂(83)` acts on the flip-odd line by `−1`.**
Proof path: the flip-odd sector at 83 carries the eigenvalue `−1` of `B₂`. -/
theorem brandt83_u83 : Cert83.brandt *ᵥ u83 = -u83 := by decide +kernel

/-! ## p = 167 -/

open RH.Thesis.Ramanujan167
open RH.Thesis.GoldenFive (gold1 gold2)

theorem frob167_apply (i : Fin 15) :
    frob167 i = ![0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10, 11, 12, 13, 14] i := by
  revert i; decide

/-- **At 167 the flip-odd vectors are exactly the integer combinations of `gold1 = e₄ − e₆` and `gold2 = e₇ − e₈`.**
Proof path: the flip-odd sector at 167 is the plane of the golden pair. -/
theorem flipOdd167_iff (v : Fin 15 → ℤ) :
    FlipOdd frob167 v ↔ ∃ a b : ℤ, v = a • gold1 + b • gold2 := by
  constructor
  · intro h
    refine ⟨v 4, v 7, ?_⟩
    have hs : ∀ i, v (![0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10, 11, 12, 13, 14] i) = -v i := fun i => by
      rw [← frob167_apply]; exact h i
    have h0 := hs 0; have h1 := hs 1; have h2 := hs 2; have h3 := hs 3; have h4 := hs 4
    have h5 := hs 5; have h7 := hs 7; have h9 := hs 9; have h10 := hs 10; have h11 := hs 11
    have h12 := hs 12; have h13 := hs 13; have h14 := hs 14
    simp at h0 h1 h2 h3 h4 h5 h7 h9 h10 h11 h12 h13 h14
    funext i
    fin_cases i <;> simp [gold1, gold2] <;> linarith
  · rintro ⟨a, b, rfl⟩ i
    rw [frob167_apply]
    fin_cases i <;> simp [gold1, gold2]

/-- **`B₂(167) gold1 = −gold2`.**
Proof path: `B₂` maps the flip-odd plane at 167 to itself. -/
theorem brandt167_gold1' : brandt167 *ᵥ gold1 = -gold2 := by decide +kernel

/-- **`B₂(167) gold2 = −gold1 − gold2`.**
Proof path: `B₂` maps the flip-odd plane at 167 to itself. -/
theorem brandt167_gold2' : brandt167 *ᵥ gold2 = -gold1 - gold2 := by decide +kernel

/-- **On the flip-odd sector at 167, `B₂` acts by `[[0, −1], [−1, −1]]`.** For `v = a gold1 + b gold2`,
`B₂ v = (−b) gold1 + (−a − b) gold2`.
Proof path: the flip-odd plane at 167 carries the matrix whose characteristic polynomial is `λ² + λ − 1`. -/
theorem brandt167_flipOdd (a b : ℤ) :
    brandt167 *ᵥ (a • gold1 + b • gold2) = (-b) • gold1 + (-a - b) • gold2 := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, brandt167_gold1', brandt167_gold2']
  module

/-- **The golden polynomial kills the flip-odd sector at 167.** If `v` is flip-odd for `frob167`, then
`B₂² v + B₂ v − v = 0`.
Proof path: the flip-odd sector at 167 is the golden pair `(−1 ± √5)/2`. -/
theorem golden_flipOdd167 (v : Fin 15 → ℤ) (h : FlipOdd frob167 v) :
    brandt167 *ᵥ (brandt167 *ᵥ v) + brandt167 *ᵥ v - v = 0 := by
  obtain ⟨a, b, rfl⟩ := (flipOdd167_iff v).1 h
  rw [brandt167_flipOdd, brandt167_flipOdd]
  module

/-! ## p = 23, the Leech prime -/

instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- The three supersingular `j`-invariants mod 23: `0`, `1728 = 3`, `19`. -/
def ssJ23 : Fin 3 → ZMod 23 := ![0, 3, 19]

/-- `B₂(23)` in the row order of `ssJ23`. -/
def brandt23 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 3; 0, 1, 2; 1, 1, 1]

/-- Eichler weights `12/|Aut(E)|` at 23: `2` at `j = 0`, `3` at `j = 1728`, `6` at `j = 19`. -/
def mass23 : Fin 3 → ℤ := ![2, 3, 6]

/-- The three `Φ₂`-neighbours of `ssJ23 i`, with multiplicity, as indices. -/
def isoNbr23 : Fin 3 → Fin 3 → Fin 3 := ![![2, 2, 2], ![1, 2, 2], ![0, 1, 2]]

/-- `1728 = 3` in `𝔽₂₃`. -/
theorem twelve28_eq : (1728 : ZMod 23) = 3 := by decide

/-- **At 23 Frobenius fixes every supersingular `j`.**
Proof path: the flip at the Leech prime is trivial. -/
theorem ssJ23_frobenius (i : Fin 3) : ssJ23 i ^ 23 = ssJ23 i := ZMod.pow_card _

theorem brandt23_eq_of_isoNbr :
    brandt23 = Matrix.of fun i j => ((univ.filter fun l => isoNbr23 i l = j).card : ℤ) := by
  decide +kernel

theorem brandt23_eq_card_isoNbr (i j : Fin 3) :
    brandt23 i j = ((univ.filter fun l => isoNbr23 i l = j).card : ℤ) := by
  rw [brandt23_eq_of_isoNbr]; rfl

theorem ssJ23_vieta_raw (i : Fin 3) :
    ssJ23 (isoNbr23 i 0) + ssJ23 (isoNbr23 i 1) + ssJ23 (isoNbr23 i 2)
        = -(-ssJ23 i ^ 2 + 1488 * ssJ23 i - 162000) ∧
      ssJ23 (isoNbr23 i 0) * ssJ23 (isoNbr23 i 1) + ssJ23 (isoNbr23 i 0) * ssJ23 (isoNbr23 i 2)
          + ssJ23 (isoNbr23 i 1) * ssJ23 (isoNbr23 i 2)
        = 1488 * ssJ23 i ^ 2 + 40773375 * ssJ23 i + 8748000000 ∧
      ssJ23 (isoNbr23 i 0) * ssJ23 (isoNbr23 i 1) * ssJ23 (isoNbr23 i 2)
        = -(ssJ23 i ^ 3 - 162000 * ssJ23 i ^ 2 + 8748000000 * ssJ23 i - 157464000000000) := by
  revert i; decide +kernel

/-- **`B₂(23)` is the `Φ₂`-correspondence on the supersingular `j`'s.** Over `𝔽₂₃`,
`fibrePoly phiTwo (ssJ23 i) = ∏ⱼ (X − C (ssJ23 j)) ^ (brandt23 i j)`.
Proof path: makes `brandt23` the 2-isogeny graph on the listed `j`'s at the Leech prime. -/
theorem fibrePoly_phiTwo_ssJ23 (i : Fin 3) :
    fibrePoly phiTwo (ssJ23 i) = ∏ j, (X - C (ssJ23 j)) ^ (brandt23 i j).toNat := by
  have hB : ∀ j, (brandt23 i j).toNat = (univ.filter fun l => isoNbr23 i l = j).card := fun j => by
    rw [brandt23_eq_card_isoNbr, Int.toNat_natCast]
  simp only [hB]
  rw [Cert41.prod_pow_card_fiber, Cert41.fibrePoly_phiTwo_eq, Fin.prod_univ_three]
  obtain ⟨h2, h1, h0⟩ := ssJ23_vieta_raw i
  rw [← Cert41.eval₂_phiTwoC2 (k := ZMod 23)] at h2
  rw [← Cert41.eval₂_phiTwoC1 (k := ZMod 23)] at h1
  rw [← Cert41.eval₂_phiTwoC0 (k := ZMod 23)] at h0
  exact Cert41.cubic_eq_prod_of_vieta _ _ _ _ _ _ h2 h1 h0

/-- **The masses at 23 sum to `11 = (23 − 1)/2`.**
Proof path: the Eichler mass of the Brandt module at the Leech prime. -/
theorem mass23_sum : ∑ i, mass23 i = 11 := by decide +kernel

/-- **`diag(mass) B₂(23)` is symmetric.**
Proof path: `B₂(23)` is self-adjoint for the mass form. -/
theorem brandt23_selfAdjoint :
    diagonal mass23 * brandt23 = (diagonal mass23 * brandt23)ᵀ := by decide +kernel

/-- **The photon at 23: `B₂(23) 𝟙 = 3 · 𝟙`.**
Proof path: the photon is the eigenvalue `3` of `B₂` at the Leech prime. -/
theorem brandt23_photon : brandt23 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel

/-- **The golden identity at 23: `B₂² + B₂ − 1 = 𝟙 · massᵀ`.** Every row of `B₂(23)² + B₂(23) − 1` is `mass23`.
Proof path: at the Leech prime the golden polynomial of `B₂` is the photon projector, so the photon-free part is the
golden pair. -/
theorem brandt23_golden : brandt23 * brandt23 + brandt23 - 1 = Matrix.of fun _ j => mass23 j := by
  decide +kernel

/-- **The golden polynomial kills every photon-free vector at 23.** If `mass23 ⬝ᵥ v = 0`, then
`B₂² v + B₂ v − v = 0`.
Proof path: at the Leech prime the photon-free part of the Brandt module is the golden pair. -/
theorem golden_photonFree23 (v : Fin 3 → ℤ) (hv : mass23 ⬝ᵥ v = 0) :
    brandt23 *ᵥ (brandt23 *ᵥ v) + brandt23 *ᵥ v - v = 0 := by
  have h : (brandt23 * brandt23 + brandt23 - 1) *ᵥ v = 0 := by
    rw [brandt23_golden]
    funext i
    exact hv
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
  exact h

/-- **The photon-free eigenvalues at 23 are the golden pair.** A real eigenvector of `B₂(23)` that is mass-orthogonal to
the photon has eigenvalue `λ` with `λ² + λ − 1 = 0`.
Proof path: the cusp eigenvalues of `B₂` at the Leech prime are `(−1 ± √5)/2`. -/
theorem brandt23_eigen_golden (v : Fin 3 → ℝ) (lam : ℝ)
    (hv : brandt23.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass23 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) : lam ^ 2 + lam - 1 = 0 := by
  set B : Matrix (Fin 3) (Fin 3) ℝ := brandt23.map (Int.cast : ℤ → ℝ) with hBdef
  have hG : B * B + B - 1 = Matrix.of fun _ j => (mass23 j : ℝ) := by
    have h := congrArg (Int.castRingHom ℝ).mapMatrix brandt23_golden
    rw [map_sub, map_add, map_mul, map_one] at h
    have hB : (Int.castRingHom ℝ).mapMatrix brandt23 = B := by
      ext i j; simp [hBdef]
    rw [hB] at h
    rw [h]
    ext i j
    simp
  have h1 : (B * B + B - 1) *ᵥ v = 0 := by
    rw [hG]
    funext i
    exact hperp
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_smul, hv, smul_smul] at h1
  have h2 : (lam * lam + lam - 1) • v = 0 := by
    rw [sub_smul, add_smul, one_smul]; exact h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · linarith [h3, sq lam]
  · exact absurd h3 hne

/-! ## The primes `≡ −1 (mod 24)` -/

/-- **The primes below 168 that are `≡ −1 (mod 24)` are `23, 47, 71, 167`.**
Proof path: places the Leech prime 23 and the golden prime 167 in one residue class mod 24. -/
theorem primes_minusOne_mod24 :
    (Finset.range 168).filter (fun p => p % 24 = 23 ∧ p.Prime) = {23, 47, 71, 167} := by
  decide +kernel

/-- **`23, 47, 71` are Monster primes; `167` is not.**
Proof path: in the class `−1 (mod 24)` the Monster primes stop before 167. -/
theorem minusOne_mod24_monster :
    23 ∈ PackingMass.monsterPrimes ∧ 47 ∈ PackingMass.monsterPrimes ∧ 71 ∈ PackingMass.monsterPrimes ∧
      167 ∉ PackingMass.monsterPrimes := by
  decide

/-- **The flip's fixed points: `4` at 41, `6` at 83, `11` at 167.**
Proof path: the number of supersingular `j`'s fixed by Frobenius at each recorded prime. -/
theorem flip_fixed_counts :
    (univ.filter fun i => PackingMass.frob41 i = i).card = 4 ∧
      (univ.filter fun i => PackingMass.frob83 i = i).card = 6 ∧
      (univ.filter fun i => frob167 i = i).card = 11 := by
  decide

end RH.MonsterFlip
