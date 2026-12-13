import Mathlib
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_E8Holonomy
import Definitions.Def_U64_UnitaryTransfer
import Definitions.Def_U64_Rank16Defs
import Theorems.Thm_RH_GluedGenus_diagCyc_val
import Theorems.Thm_RH_GluedGenus_continuous_diagCyc
import Theorems.Thm_RH_GluedGenus_trace_diagCyc_frob
import Theorems.Thm_RH_GluedGenus_globalHolonomy_rank8
import Theorems.Thm_RH_GluedGenus_eigenvalue_rank8
import Theorems.Thm_RH_GluedGenus_globalHolonomy_of_unitary
import Theorems.Thm_RH_Rank16Holonomy_N16_two
import Theorems.Thm_RH_Rank16Holonomy_mu16_two
import Theorems.Thm_RH_Rank16Holonomy_N16_sub_mu16
import Theorems.Thm_RH_Rank16Holonomy_globalHolonomy_rank16_of_nodes
import Vendor.Whole.Dec13.Rank16Holonomy.Rank16MassGap
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# The shtuka at every dimension

One object, the glued genus of rank `n = 8k`, across all `k`, with its gluing operators at every prime and its holonomy
(`GlobalHolonomy`). `Shtuka k` is a genus of rank `8k` in which every class has `photonCount (8k) p` neighbours at every
prime `p` (Kneser's count, the hypothesis of the structure). `rank8` is the member `k = 1` (`shtukaOne`), `rank16 nbrOdd`
with the Chenevier–Lannes spectrum the member `k = 2` (`shtukaTwo`).

- The count: `photonCount n p = 1 + p + ⋯ + p^{n−2} + p^{n/2−1}`; over every finite field with `q` elements the hyperbolic
  space of dimension `2(m + 1)` has `(q − 1) · photonCount (2(m + 1)) q` nonzero isotropic vectors
  (`isotropic_count`, `card_isotropic`), so `photonCount n p` isotropic lines over `F_p`.
- The photon at every dimension, with no hypothesis beyond the count: the constant vector is a gluing eigenvector with
  eigenvalue `photonCount n p` (`photon_eigen`), and `R_n = ⊕_{j<n−1} εʲ ⊕ ε^{n/2−1}` is a continuous representation of
  `Gal(ℚ̄/ℚ)` with those Frobenius traces (`hasGaloisRep_photon`).
- Compression: `R_{n+8} = (R_n ⊗ ε⁴) ⊕ (ε⁰ ⊕ ⋯ ⊕ ε³) ⊕ (ε^{n+3} ⊕ ⋯ ⊕ ε^{n+6})` as characters at every element of the
  Galois group (`photon_compress_character`); a matter block `ρ ⊗ (εᵃ ⊕ ⋯ ⊕ ε^{a+3})` goes to `a + 4` (`matterBlock_boost`).
- The mass gap: every gluing eigenvalue is at most the photon's in absolute value (`abs_eigen_le`), and below it on every
  photon-free eigenvector when the neighbour graph is connected (`eigen_lt_of_connected`); rank 8 has no excited state;
  rank 16 is `massGap_rank16_lattice`; the touch (Ramanujan for the matter block) gives the gap at least
  `(1 + p + p² + p³)(p^{11/2} − 1)²` at rank 16 (`gap16_ge_touch`); under compression a boosted block's gap is multiplied
  by `p⁴` (`gap_compress`).
- Matter at every dimension: `GlobalHolonomy` of each member from `globalHolonomy_of_unitary`, and from grh-compact's
  form over `ℚ(√-D, ζ₅₀₄₀)` with the one node `Twist5040` (`globalHolonomy_of_5040`).
-/

set_option autoImplicit false

namespace RH.ShtukaFamily

open Finset RH.GluedGenus RH.Rank16Holonomy
open scoped Matrix

section Count

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

def W (m : ℕ) (c : F) : ℤ := ∑ x : Fin m → F, ∑ y : Fin m → F, if x ⬝ᵥ y = c then 1 else 0

theorem W_zero (c : F) : W F 0 c = if c = 0 then 1 else 0 := by
  simp [W, eq_comm]

omit [Fintype F] [DecidableEq F] in
theorem cons_dot (a b : F) {m : ℕ} (x y : Fin m → F) :
    (Fin.cons a x : Fin (m + 1) → F) ⬝ᵥ (Fin.cons b y : Fin (m + 1) → F) = a * b + x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ]

theorem W_succ (m : ℕ) (c : F) : W F (m + 1) c = ∑ a : F, ∑ b : F, W F m (c - a * b) := by
  have hce : ∀ (a : F) (x : Fin m → F), (Fin.consEquiv fun _ : Fin (m + 1) => F) (a, x) = Fin.cons a x :=
    fun _ _ => rfl
  unfold W
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => F).sum_comp]
  simp_rw [← (Fin.consEquiv fun _ : Fin (m + 1) => F).sum_comp]
  simp only [Fintype.sum_prod_type, hce, cons_dot]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination h

theorem count_mul_eq (c : F) :
    ∑ a : F, ∑ b : F, (if a * b = c then (1 : ℤ) else 0) =
      if c = 0 then 2 * (Fintype.card F : ℤ) - 1 else (Fintype.card F : ℤ) - 1 := by
  have hrow : ∀ a : F, ∑ b : F, (if a * b = c then (1 : ℤ) else 0) =
      if a = 0 then (if c = 0 then (Fintype.card F : ℤ) else 0) else 1 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      by_cases hc : c = 0
      · simp [hc]
      · simp [hc, Ne.symm hc]
    · have : ∀ b, (a * b = c ↔ b = a⁻¹ * c) := fun b =>
        ⟨fun h => by rw [← h, inv_mul_cancel_left₀ ha], fun h => by rw [h, mul_inv_cancel_left₀ ha]⟩
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, ha, if_false]
  rw [Finset.sum_congr rfl fun a _ => hrow a]
  have hsplit : ∀ a : F, (if a = 0 then (if c = 0 then (Fintype.card F : ℤ) else 0) else 1) =
      1 + (if a = 0 then ((if c = 0 then (Fintype.card F : ℤ) else 0) - 1) else 0) := by
    intro a; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  split_ifs <;> ring

/-- The two values of `W m`: `zSeq q m` at `0`, `vSeq q m` off `0`, by the recursion of `W_succ`. -/
def zvSeq (q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => ((2 * q - 1) * (zvSeq q m).1 + (q - 1) ^ 2 * (zvSeq q m).2,
      (q - 1) * (zvSeq q m).1 + (q ^ 2 - q + 1) * (zvSeq q m).2)

theorem W_eq (m : ℕ) (c : F) :
    W F m c = if c = 0 then (zvSeq (Fintype.card F) m).1 else (zvSeq (Fintype.card F) m).2 := by
  induction m generalizing c with
  | zero => rw [W_zero]; split_ifs <;> rfl
  | succ m ih =>
    set Z := (zvSeq (Fintype.card F) m).1
    set V := (zvSeq (Fintype.card F) m).2
    have hterm : ∀ a b : F, W F m (c - a * b) = V + (Z - V) * (if a * b = c then 1 else 0) := by
      intro a b
      rw [ih]
      by_cases h : a * b = c
      · rw [if_pos (by rw [h, sub_self]), if_pos h]; ring
      · rw [if_neg (by rwa [sub_eq_zero, eq_comm]), if_neg h]; ring
    rw [W_succ]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, count_mul_eq]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    show _ = if c = 0 then (2 * (Fintype.card F : ℤ) - 1) * Z + ((Fintype.card F : ℤ) - 1) ^ 2 * V
      else ((Fintype.card F : ℤ) - 1) * Z + ((Fintype.card F : ℤ) ^ 2 - Fintype.card F + 1) * V
    split_ifs <;> ring

theorem zvSeq_succ (q : ℤ) (m : ℕ) :
    (zvSeq q (m + 1)).1 = q ^ (2 * m + 1) + q ^ (m + 1) - q ^ m ∧
      (zvSeq q (m + 1)).2 = q ^ (2 * m + 1) - q ^ m := by
  induction m with
  | zero => refine ⟨?_, ?_⟩ <;> simp [zvSeq] <;> ring
  | succ m ih =>
    rw [show zvSeq q (m + 1 + 1) = ((2 * q - 1) * (zvSeq q (m + 1)).1 + (q - 1) ^ 2 * (zvSeq q (m + 1)).2,
      (q - 1) * (zvSeq q (m + 1)).1 + (q ^ 2 - q + 1) * (zvSeq q (m + 1)).2) from rfl, ih.1, ih.2]
    constructor <;> ring

/-- **The isotropic vectors of the hyperbolic space `F^{m+1} ⊕ F^{m+1}`.** For the form `Q(x, y) = x · y` over a finite
field with `q` elements, the isotropic vectors other than `0` number `(q − 1)(1 + q + ⋯ + q^{2m} + q^m)`. -/
theorem isotropic_count (m : ℕ) :
    W F (m + 1) 0 - 1 = ((Fintype.card F : ℤ) - 1) *
      (∑ j ∈ range (2 * m + 1), (Fintype.card F : ℤ) ^ j + (Fintype.card F : ℤ) ^ m) := by
  rw [W_eq, if_pos rfl, (zvSeq_succ _ m).1, mul_add, mul_comm _ (∑ j ∈ range (2 * m + 1), _), geom_sum_mul]
  ring

theorem card_isotropic (m : ℕ) :
    ((((univ : Finset ((Fin m → F) × (Fin m → F))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card : ℕ) : ℤ) = W F m 0 := by
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp [W]

end Count

/-! ## The photon count -/

/-- The photon count at dimension `n` and `p`: `1 + p + ⋯ + p^{n−2} + p^{n/2−1}`. -/
def photonCount (n p : ℕ) : ℕ := ∑ j ∈ range (n - 1), p ^ j + p ^ (n / 2 - 1)

/-- The same polynomial in a commutative semiring. -/
def photonPoly {R : Type*} [CommSemiring R] (n : ℕ) (x : R) : R := ∑ j ∈ range (n - 1), x ^ j + x ^ (n / 2 - 1)

theorem photonPoly_natCast {R : Type*} [CommSemiring R] (n p : ℕ) : photonPoly n (p : R) = (photonCount n p : R) := by
  simp [photonPoly, photonCount]

/-- **The photon count is the isotropic count.** Over `F_p`, the hyperbolic space `F_p^{m+1} ⊕ F_p^{m+1}` (dimension
`2(m + 1)`, form `x · y`) has `(p − 1) · photonCount (2(m + 1)) p` nonzero isotropic vectors: `photonCount` isotropic
lines. On the proof path it is the Kneser count that every member of the family is asked to satisfy. -/
theorem photonCount_isotropic (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((((univ : Finset ((Fin (m + 1) → ZMod p) × (Fin (m + 1) → ZMod p))).filter
        fun v => v.1 ⬝ᵥ v.2 = 0).card : ℕ) : ℤ) - 1 = ((p : ℤ) - 1) * (photonCount (2 * (m + 1)) p : ℤ) := by
  rw [card_isotropic, isotropic_count, ZMod.card]
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2 : 2 * (m + 1) / 2 - 1 = m := by omega
  simp only [photonCount, h1, h2]
  push_cast
  rfl

/-! ## The family -/

/-- **The shtuka at dimension `8k`**: a glued genus of rank `8k`, with at least one class, in which every class has
`photonCount (8k) p` neighbours at every prime `p` (Kneser's count of isotropic lines). On the proof path it is the one
object across dimensions whose holonomy is the field `GlobalHolonomy`. -/
structure Shtuka (k : ℕ) where
  G : GluedGenus
  rank_eq : G.rank = 8 * k
  nonempty : Nonempty G.ι
  kneser : ∀ p, p.Prime → ∀ i, ∑ j, G.nbr p i j = photonCount (8 * k) p

/-- The member `k = 1`: the genus of `E8`. -/
def shtukaOne : Shtuka 1 where
  G := rank8
  rank_eq := rfl
  nonempty := ⟨0⟩
  kneser p _ i := by simp [photonCount, e8Neighbours]

/-- `N16 p` is the photon count of dimension 16. -/
theorem N16_eq_photonCount (p : ℕ) : N16 p = (photonCount 16 p : ℚ) := by
  simp [N16, photonCount]

/-- The member `k = 2`: the genus of rank 16 (`E8 ⊕ E8`, `D16⁺`) with the Chenevier–Lannes spectrum at odd primes, which
gives Kneser's count there; at 2 it is the measured table. -/
def shtukaTwo (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) : Shtuka 2 where
  G := rank16 nbrOdd
  rank_eq := rfl
  nonempty := ⟨0⟩
  kneser p hp i := by
    by_cases h2 : p = 2
    · subst h2
      fin_cases i <;> simp [photonCount, nbr16Two, Fin.sum_univ_two, Finset.sum_range_succ]
    · have h := congrFun (hCL p hp h2).1 i
      have hq : ((∑ j, (rank16 nbrOdd).nbr p i j : ℕ) : ℚ) = (photonCount 16 p : ℚ) := by
        rw [← N16_eq_photonCount]
        fin_cases i <;> simp [heckeAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢ <;> linarith
      exact_mod_cast hq

theorem shtukaOne_G : shtukaOne.G = rank8 := rfl

theorem shtukaTwo_G (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) :
    (shtukaTwo nbrOdd hCL).G = rank16 nbrOdd := rfl

variable {k : ℕ}

/-! ## The photon at every dimension -/

/-- **The photon.** In every member, the constant vector is an eigenvector of the gluing at every prime `p`, with
eigenvalue the photon count. -/
theorem photon_eigen (S : Shtuka k) (p : ℕ) (hp : p.Prime) :
    (heckeAt S.G p).mulVec (fun _ => 1) = (photonCount (8 * k) p : ℚ) • (fun _ => 1) := by
  ext i
  simp only [heckeAt, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast S.kneser p hp i

theorem isHeckeEigen_photon (S : Shtuka k) :
    IsHeckeEigen S.G (fun _ => 1) (fun p => (photonCount (8 * k) p : ℚ)) := by
  refine ⟨fun h => ?_, fun p hp => photon_eigen S p hp⟩
  obtain ⟨i⟩ := S.nonempty
  simpa using congrFun h i

/-- The exponents of `R_n`: `0, 1, …, n − 2` and the centre `n/2 − 1`. -/
def photonExps (n : ℕ) (i : Fin n) : ℕ := if (i : ℕ) < n - 1 then i else n / 2 - 1

theorem sum_pow_photonExps {R : Type*} [CommSemiring R] (n : ℕ) (hn : 1 ≤ n) (x : R) :
    ∑ i : Fin n, x ^ photonExps n i = photonPoly n x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hlast : photonExps (m + 1) (Fin.last m) = (m + 1) / 2 - 1 := by simp [photonExps]
  have hcs : ∀ i : Fin m, photonExps (m + 1) (Fin.castSucc i) = i := fun i => by simp [photonExps, i.2]
  simp only [hlast, hcs, photonPoly, Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun j => x ^ j) m]

/-- The character of `R_n` at every element: `tr R_n(σ) = photonPoly n (χ(σ))`, `χ` the cyclotomic character. -/
theorem trace_photon (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hn : 1 ≤ n) (σ : Field.absoluteGaloisGroup ℚ) :
    Matrix.trace (diagCyc ℓ (photonExps n) σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      photonPoly n ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) := by
  rw [diagCyc_val, Matrix.trace_diagonal, sum_pow_photonExps n hn]

/-- **The photon's holonomy at every dimension.** For `n ≥ 1`, `R_n = ⊕_{j<n−1} εʲ ⊕ ε^{n/2−1}` is continuous and has
Frobenius trace `photonCount n p` at every prime `p ≠ 2` (`ℓ = 2`). On the proof path it is the photon part of
`GlobalHolonomy`, with no hypothesis. -/
theorem hasGaloisRep_photon (n : ℕ) (hn : 1 ≤ n) : HasGaloisRep n (fun p => (photonCount n p : ℚ)) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, h2, diagCyc 2 (photonExps n), {2}, continuous_diagCyc 2 _, fun p hp hS σ hσ => ?_⟩
  rw [trace_diagCyc_frob 2 _ hp (by simpa using hS) hσ, sum_pow_photonExps n hn, photonPoly_natCast, map_natCast]

/-- The photon eigen-system of every member has its Galois representation. -/
theorem photon_woven (S : Shtuka k) (hk : 1 ≤ k) : HasGaloisRep S.G.rank (fun p => (photonCount (8 * k) p : ℚ)) := by
  rw [S.rank_eq]
  exact hasGaloisRep_photon (8 * k) (by omega)

/-! ## Compression -/

/-- **Compression of the photon.** For `k ≥ 1`, in every commutative semiring:
`photonPoly (8(k + 1)) x = x⁴ · photonPoly (8k) x + (1 + x + x² + x³) + (x^{8k+3} + ⋯ + x^{8k+6})`. -/
theorem photonPoly_compress {R : Type*} [CommSemiring R] (hk : 1 ≤ k) (x : R) :
    photonPoly (8 * (k + 1)) x =
      x ^ 4 * photonPoly (8 * k) x + ∑ j ∈ range 4, x ^ j + ∑ j ∈ range 4, x ^ (8 * k + 3 + j) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [photonPoly]
  have ha : 8 * (k + 1 + 1) - 1 = 4 + (8 * (k + 1) - 1) + 4 := by omega
  have hc : 8 * (k + 1 + 1) / 2 - 1 = (8 * (k + 1) / 2 - 1) + 4 := by omega
  have he : ∀ j, 4 + (8 * (k + 1) - 1) + j = 8 * (k + 1) + 3 + j := fun j => by omega
  rw [ha, hc, Finset.sum_range_add, Finset.sum_range_add]
  simp only [he]
  generalize 8 * (k + 1) = N
  simp only [mul_add, Finset.mul_sum, pow_add]
  ring

/-- **Compression as characters.** At every element `σ` of `Gal(ℚ̄/ℚ)`, with `χ = χ(σ)` the `ℓ`-adic cyclotomic
character: `tr R_{8(k+1)}(σ) = χ⁴ · tr R_{8k}(σ) + (1 + χ + χ² + χ³) + (χ^{8k+3} + ⋯ + χ^{8k+6})`. On the proof path it
is the move up eight dimensions: the boost by `ε⁴` and four new modes at each end; read downwards it is compression. -/
theorem photon_compress_character (ℓ : ℕ) [Fact ℓ.Prime] (hk : 1 ≤ k) (σ : Field.absoluteGaloisGroup ℚ) :
    Matrix.trace (diagCyc ℓ (photonExps (8 * (k + 1))) σ :
        Matrix (Fin (8 * (k + 1))) (Fin (8 * (k + 1))) (PadicAlgCl ℓ)) =
      ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ 4 *
          Matrix.trace (diagCyc ℓ (photonExps (8 * k)) σ : Matrix (Fin (8 * k)) (Fin (8 * k)) (PadicAlgCl ℓ)) +
        ∑ j ∈ range 4, ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ j +
        ∑ j ∈ range 4, ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ (8 * k + 3 + j) := by
  rw [trace_photon ℓ _ (by omega), trace_photon ℓ _ (by omega), photonPoly_compress hk]

/-- The photon count under compression, at every prime. -/
theorem photonCount_compress (hk : 1 ≤ k) (p : ℕ) :
    photonCount (8 * (k + 1)) p =
      p ^ 4 * photonCount (8 * k) p + ∑ j ∈ range 4, p ^ j + ∑ j ∈ range 4, p ^ (8 * k + 3 + j) := by
  have h := photonPoly_compress (R := ℕ) hk p
  simpa [photonPoly, photonCount] using h

/-- A matter block `ρ ⊗ (εᵃ ⊕ ε^{a+1} ⊕ ε^{a+2} ⊕ ε^{a+3})` at an element where `tr ρ = t` and `χ = x`. -/
def matterBlock {R : Type*} [CommSemiring R] (t x : R) (a : ℕ) : R := t * ∑ j ∈ range 4, x ^ (a + j)

/-- **The ε⁴ boost moves a matter block up by 4.** On the proof path it is how a matter block is carried from dimension `n`
to `n + 8` when the rank-`(n + 8)` matter has that shape, a hypothesis wherever it is used. -/
theorem matterBlock_boost {R : Type*} [CommSemiring R] (t x : R) (a : ℕ) :
    x ^ 4 * matterBlock t x a = matterBlock t x (a + 4) := by
  simp only [matterBlock, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show a + 4 + j = 4 + (a + j) by omega, pow_add]
  ring

/-- The rank-16 matter is `Δ`'s block at `a = 0` plus `ε⁴ ⊕ ⋯ ⊕ ε¹⁰ ⊕ ε⁷`. -/
theorem mu16_eq_block (p : ℕ) :
    mu16 p = matterBlock (tau p : ℚ) (p : ℚ) 0 + ∑ j ∈ range 7, (p : ℚ) ^ (j + 4) + (p : ℚ) ^ 7 := by
  simp [mu16, matterBlock, Finset.sum_range_succ]

/-! ## The mass gap -/

/-- **The gap is nonnegative at every dimension.** In every member, every eigenvalue `λ` of the gluing at a prime `p` has
`|λ| ≤ photonCount (8k) p`: the neighbour counts are nonnegative and every row sums to the photon count. -/
theorem abs_eigen_le (S : Shtuka k) (p : ℕ) (hp : p.Prime) (v : S.G.ι → ℚ) (lam : ℚ)
    (hv : (heckeAt S.G p).mulVec v = lam • v) (hne : v ≠ 0) : |lam| ≤ photonCount (8 * k) p := by
  have := S.nonempty
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun j => |v j|) univ_nonempty
  have hvi : 0 < |v i| := by
    by_contra h
    apply hne
    funext j
    have := hi j (mem_univ j)
    simp only [Pi.zero_apply]
    exact abs_nonpos_iff.1 (by linarith)
  have hrow := congrFun hv i
  simp only [heckeAt, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hk : ∑ j, (S.G.nbr p i j : ℚ) = photonCount (8 * k) p := by exact_mod_cast S.kneser p hp i
  have key : |lam| * |v i| ≤ (photonCount (8 * k) p : ℚ) * |v i| := by
    calc |lam| * |v i| = |∑ j, (S.G.nbr p i j : ℚ) * v j| := by rw [← abs_mul, hrow]
      _ ≤ ∑ j, |(S.G.nbr p i j : ℚ) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, (S.G.nbr p i j : ℚ) * |v j| :=
          Finset.sum_congr rfl fun j _ => by rw [abs_mul, Nat.abs_cast]
      _ ≤ ∑ j, (S.G.nbr p i j : ℚ) * |v i| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (Nat.cast_nonneg _)
      _ = (photonCount (8 * k) p : ℚ) * |v i| := by rw [← Finset.sum_mul, hk]
  exact le_of_mul_le_mul_right key hvi

/-- The gap `photonCount − λ` is nonnegative for every eigenvalue. -/
theorem gap_nonneg (S : Shtuka k) (p : ℕ) (hp : p.Prime) (v : S.G.ι → ℚ) (lam : ℚ)
    (hv : (heckeAt S.G p).mulVec v = lam • v) (hne : v ≠ 0) : 0 ≤ (photonCount (8 * k) p : ℚ) - lam := by
  have := abs_eigen_le S p hp v lam hv hne
  linarith [le_abs_self lam]

/-- **Kneser's strong approximation (node).** The `p`-neighbour graph of the genus is connected: no nonempty proper set of
classes is closed under taking `p`-neighbours. -/
def Connected (G : GluedGenus) (p : ℕ) : Prop :=
  ∀ s : Finset G.ι, s.Nonempty → s ≠ univ → ∃ i ∈ s, ∃ j ∉ s, 0 < G.nbr p i j

/-- On a connected neighbour graph, an eigenvector with the photon's eigenvalue is constant. -/
theorem const_of_top (S : Shtuka k) (p : ℕ) (hp : p.Prime) (hconn : Connected S.G p) (v : S.G.ι → ℚ)
    (hv : (heckeAt S.G p).mulVec v = (photonCount (8 * k) p : ℚ) • v) : ∃ c, v = fun _ => c := by
  have := S.nonempty
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image univ v univ_nonempty
  set s := univ.filter fun i => v i = v i₀
  have hclosed : ∀ i ∈ s, ∀ j, 0 < S.G.nbr p i j → j ∈ s := by
    intro i hi j hij
    have hvi : v i = v i₀ := (mem_filter.1 hi).2
    have hrow := congrFun hv i
    simp only [heckeAt, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hk : ∑ j, (S.G.nbr p i j : ℚ) = photonCount (8 * k) p := by exact_mod_cast S.kneser p hp i
    have hsum : ∑ j, (S.G.nbr p i j : ℚ) * (v i₀ - v j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hk, hrow, hvi]
      ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hmax j (mem_univ j)))).1 hsum j (mem_univ j)
    have hpos : (0 : ℚ) < S.G.nbr p i j := by exact_mod_cast hij
    have : v i₀ - v j = 0 := (mul_eq_zero.1 hz).resolve_left hpos.ne'
    exact mem_filter.2 ⟨mem_univ _, by linarith⟩
  have hs : s = univ := by
    by_contra hne
    obtain ⟨i, hi, j, hj, hij⟩ := hconn s ⟨i₀, mem_filter.2 ⟨mem_univ _, rfl⟩⟩ hne
    exact hj (hclosed i hi j hij)
  refine ⟨v i₀, funext fun i => ?_⟩
  have : i ∈ s := hs ▸ mem_univ i
  exact (mem_filter.1 this).2

/-- **The gap is positive on a connected graph.** If the `p`-neighbour graph is connected, every eigenvector orthogonal to
the photon for the mass (`∑ᵢ vᵢ / |Aut i| = 0`), `v ≠ 0`, has eigenvalue strictly below the photon count. -/
theorem eigen_lt_of_connected (S : Shtuka k) (p : ℕ) (hp : p.Prime) (hconn : Connected S.G p) (v : S.G.ι → ℚ)
    (lam : ℚ) (hv : (heckeAt S.G p).mulVec v = lam • v) (hne : v ≠ 0)
    (hperp : ∑ i, v i / (S.G.aut i : ℚ) = 0) : lam < photonCount (8 * k) p := by
  have hle := abs_eigen_le S p hp v lam hv hne
  rcases (le_abs_self lam).trans hle |>.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [h] at hv
    obtain ⟨c, rfl⟩ := const_of_top S p hp hconn v hv
    have := S.nonempty
    have hpos : 0 < ∑ i, 1 / (S.G.aut i : ℚ) :=
      Finset.sum_pos (fun i _ => by have := S.G.aut_pos i; positivity) univ_nonempty
    have : c * ∑ i, 1 / (S.G.aut i : ℚ) = 0 := by
      rw [Finset.mul_sum, ← hperp]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_one_div]
    have hc : c = 0 := (mul_eq_zero.1 this).resolve_right hpos.ne'
    exact hne (funext fun _ => by simp [hc])

/-- **Rank 8 has no excited state**: every eigen-system of the member `k = 1` is the photon. -/
theorem rank8_only_photon {f : rank8.ι → ℚ} {a : ℕ → ℚ} (h : IsHeckeEigen rank8 f a) (p : ℕ) (hp : p.Prime) :
    a p = photonCount 8 p := by
  rw [eigenvalue_rank8 h hp]
  simp [photonCount, e8Neighbours]

/-- **The rank-16 gap, the member `k = 2`.** `massGap_rank16_lattice` (vacuum, kernel, spectrum `{0, gap16 p}`,
`691 ∣ gap16 p`, positivity), with `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))` and `gap16 2 = 31095 = 691 · 45`. -/
theorem massGap_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime)
    (hb : 0 < (rank16 nbrOdd).nbr p 0 1) :
    ((ham16 nbrOdd p).mulVec ![1, 1] = 0 ∧
      (∀ w, (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
      (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 nbrOdd p).mulVec w = E • w → E = 0 ∨ E = gap16 p) ∧
      (∃ k : ℤ, gap16 p = 691 * k) ∧ 0 < gap16 p) ∧
    gap16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) ∧
    gap16 2 = 31095 ∧ (31095 : ℚ) = 691 * 45 := by
  refine ⟨massGap_rank16_lattice nbrOdd hCL p hp hb, N16_sub_mu16 p, ?_, by norm_num⟩
  rw [gap16, N16_two, mu16_two]
  norm_num

/-- **The touch gives the gap (Galois form).** For a block of edge weight `E ≥ 0` in which a matter pair of trace `t`
replaces the photon's pair `(1, p^w)`, the gap is `E (1 + p^w − t)`; if `|t| ≤ 2√(p^w)` (Ramanujan for the block) it is
at least `E (√(p^w) − 1)²`. -/
theorem gap_of_touch (E P t : ℝ) (hE : 0 ≤ E) (hP : 0 ≤ P) (hR : |t| ≤ 2 * Real.sqrt P) :
    E * (Real.sqrt P - 1) ^ 2 ≤ E * (1 + P - t) := by
  have hs : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
  apply mul_le_mul_of_nonneg_left _ hE
  nlinarith [le_abs_self t]

/-- **The rank-16 gap from the touch.** With Ramanujan for `Δ` at `p` (`|τ(p)| ≤ 2 p^{11/2}`, Deligne), the gap is at least
`(1 + p + p² + p³)(p^{11/2} − 1)²`, positive for `p ≥ 2`. The lattice alone gives only `gap16 p ≥ 0`
(`tau_le_of_spectrum`). -/
theorem gap16_ge_touch (p : ℕ) (hp : 2 ≤ p) (hDel : |(tau p : ℝ)| ≤ 2 * Real.sqrt ((p : ℝ) ^ 11)) :
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 := by
  have hg : (gap16 p : ℝ) = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℝ) ^ 11 - tau p) := by
    rw [gap16, N16_sub_mu16]; push_cast; ring
  refine ⟨by rw [hg]; exact gap_of_touch _ _ _ (by positivity) (by positivity) hDel, ?_⟩
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℝ) < Real.sqrt ((p : ℝ) ^ 11) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (one_lt_pow₀ (by linarith) (by norm_num))
  have : 0 < (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 := by nlinarith
  positivity

/-- **The rank-16 gap as a boost against a rotation.** With Ramanujan for `Δ` at a prime `p` (`|τ(p)| ≤ 2 p^{11/2}`,
Deligne), `τ(p) = 2 p^{11/2} cos θ_p` for a real angle `θ_p`, and the gap is the ladder factor times the lag between the
photon's rapidity `η = ½ log p¹¹` and that angle: `gap16 p = (1 + p + p² + p³) · 2√(p¹¹) (cosh η − cos θ_p)`, positive
(`RH.BoostRotation.rank16_gap_angles`, through `angle_of_ramanujan` and `gap_eq`). On the proof path it is the touch of
`gap16_ge_touch` read as hyperbolic against circular angle. -/
theorem gap16_boost (p : ℕ) (hp : p.Prime) (hDel : |(tau p : ℝ)| ≤ 2 * Real.sqrt ((p : ℝ) ^ 11)) :
    ∃ θ : ℝ, (tau p : ℝ) = 2 * Real.sqrt ((p : ℝ) ^ 11) * Real.cos θ ∧
      (gap16 p : ℝ) = (1 + p + p ^ 2 + p ^ 3) *
        (2 * Real.sqrt ((p : ℝ) ^ 11) * (Real.cosh (RH.BoostRotation.rapidity ((p : ℝ) ^ 11)) - Real.cos θ)) ∧
      0 < (gap16 p : ℝ) := by
  have hg : (gap16 p : ℝ) = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℝ) ^ 11 - tau p) := by
    rw [gap16, N16_sub_mu16]; push_cast; ring
  obtain ⟨θ, hθ, heq, hpos⟩ := RH.BoostRotation.rank16_gap_angles hp hDel
  exact ⟨θ, hθ, hg.trans heq, hg ▸ hpos⟩

/-- **The gap under compression.** If the matter character at dimension `8(k + 1)` is `x⁴` times the one at `8k` plus the
same edge modes as the photon (`hM`, a hypothesis on the true matter), the gap is multiplied by `x⁴` (`p⁴` at a Frobenius
element). -/
theorem gap_compress {R : Type*} [CommRing R] (hk : 1 ≤ k) (x M M' : R)
    (hM : M' = x ^ 4 * M + ∑ j ∈ range 4, x ^ j + ∑ j ∈ range 4, x ^ (8 * k + 3 + j)) :
    photonPoly (8 * (k + 1)) x - M' = x ^ 4 * (photonPoly (8 * k) x - M) := by
  rw [photonPoly_compress hk, hM]
  ring

/-! ## Matter at every dimension -/

/-- **Matter through the unitary side, at every dimension.** For every member and every `ℓ`, `GlobalHolonomy` follows from
the descent `QuadraticDescent (8k) ℓ` and, over every `ℚ(√-D)`, a unitary transfer with grh-compact's theorem
(`globalHolonomy_of_unitary`). -/
theorem globalHolonomy_of_unitary_member (S : Shtuka k) (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * k) ℓ)
    (h : ∀ D, Squarefree D → 0 < D → ∃ U : UnitaryGenus D, UnitaryTransfer S.G U ∧ UnitaryHolonomyAt ℓ U) :
    GlobalHolonomy S.G :=
  globalHolonomy_of_unitary ℓ S.G (S.rank_eq ▸ hdesc) h

/-- A primitive 5040th root of unity in `ℚ̄`. -/
theorem exists_zeta5040 : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ 5040 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 5040 (AlgebraicClosure ℚ))
    (Polynomial.degree_cyclotomic_pos 5040 _ (by norm_num)).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero (by norm_num)).1 hζ⟩

/-- The chosen primitive 5040th root of unity. -/
noncomputable def zeta5040 : AlgebraicClosure ℚ := Classical.choose exists_zeta5040

/-- `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))`: the elements fixing `√-D` and `ζ₅₀₄₀`. -/
noncomputable def galE5040 (D : ℕ) : Subgroup (Field.absoluteGaloisGroup ℚ) :=
  galE D ⊓ MulAction.stabilizer _ zeta5040

/-- A continuous representation of `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` on `ℚ̄_ℓ^n` with Frobenius traces `a p` at every prime
`p ∤ 2Dℓ · 5040`. -/
def HasGaloisRepOn5040 (ℓ : ℕ) [Fact ℓ.Prime] (D n : ℕ) (a : ℕ → ℚ) : Prop :=
  ∃ ρ : galE5040 D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
    Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ * 5040 → ∀ σ : galE5040 D, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)

/-- grh-compact's theorem in the form it is proved: every eigen-system of the unitary genus over `ℚ(√-D)` is the Frobenius
traces of a continuous representation of `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` (its CM fields contain `ζ₅₀₄₀`). -/
def UnitaryHolonomy5040 (ℓ : ℕ) [Fact ℓ.Prime] {D : ℕ} (U : UnitaryGenus D) : Prop :=
  ∀ g b, IsUnitaryEigen U g b → HasGaloisRepOn5040 ℓ D U.rank b

/-- **The 5040 twist (node), the same at every dimension.** For every eigen-system of the genus and every `ℚ(√-D)`, a
representation of `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` with its traces gives one of `Gal(ℚ̄/ℚ(√-D))` with its traces at every prime
`p ∤ 2Dℓ`. What the fields with `ζ₅₀₄₀` do not see is the traces at the primes outside their Frobenius elements, so this
node fixes the twist by a Dirichlet character mod 5040. -/
def Twist5040 (ℓ : ℕ) [Fact ℓ.Prime] (G : GluedGenus) : Prop :=
  ∀ f a, IsHeckeEigen G f a → ∀ D, Squarefree D → 0 < D →
    HasGaloisRepOn5040 ℓ D G.rank a → HasGaloisRepOverAt ℓ D G.rank a

/-- **Matter at every dimension from grh-compact's form and the one twist node.** For every member: the descent
`QuadraticDescent (8k) ℓ`, over every `ℚ(√-D)` a unitary transfer with grh-compact's theorem over
`ℚ(√-D, ζ₅₀₄₀)`, and `Twist5040 ℓ` give `GlobalHolonomy`. On the proof path it is the matter side of the shtuka at every
dimension, with its nodes named. -/
theorem globalHolonomy_of_5040 (S : Shtuka k) (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * k) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D → ∃ U : UnitaryGenus D, UnitaryTransfer S.G U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ S.G) : GlobalHolonomy S.G := by
  intro f a hf
  refine (S.rank_eq ▸ hdesc) a fun D hD hD0 => htw f a hf D hD hD0 ?_
  obtain ⟨U, ⟨hrank, hT⟩, hU⟩ := htr D hD hD0
  obtain ⟨g, b, hg, hba⟩ := hT f a hf
  have hb := hU g b hg
  rw [hrank] at hb
  obtain ⟨ρ, hc, htrace⟩ := hb
  refine ⟨ρ, hc, fun p hp hpd σ hσ => ?_⟩
  rw [htrace p hp hpd σ hσ, hba p hp ⟨⟨σ, (Subgroup.mem_inf.1 σ.2).1⟩, hσ⟩]

/-! ## Where the Riemann hypothesis works -/

/-- **The photon's zero lines.** The photon's `L`-function is `∏ⱼ ζ(s − j)` over the exponents `j` of `R_n`. Under the
Riemann hypothesis every zero of the factor `ζ(s − j)` in its strip `j < Re s < j + 1` has `Re s = j + ½`: a ladder of
critical lines, the centre `j = n/2 − 1` on `Re s = (n − 1)/2`. On the proof path it is where RH (ERH at `ℚ`) does its work
on the shtuka: the zeros, not the touch. -/
theorem photon_zero_lines (hRH : RiemannHypothesis) (j : ℕ) (s : ℂ) (hz : riemannZeta (s - j) = 0)
    (h0 : (j : ℝ) < s.re) (h1 : s.re < j + 1) : s.re = j + 1 / 2 := by
  have hre : (s - j).re = s.re - j := by simp
  have htriv : ¬ ∃ n : ℕ, s - j = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    rw [hre] at this
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hne1 : s - j ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    simp at this
    linarith
  have := hRH (s - j) hz htriv hne1
  rw [hre] at this
  linarith

/-! ## The shtuka at every dimension -/

/-- **The shtuka at every dimension.** For every `k ≥ 1` and every member `S` of dimension `8k`:
- the photon, with no hypothesis: the constant vector is a gluing eigenvector at every prime with eigenvalue
  `photonCount (8k) p`, which is the number of isotropic lines of the hyperbolic space of dimension `8k` over `F_p`; its
  Galois representation `R_{8k}` exists, continuous, with those Frobenius traces; and moving up to `8(k + 1)` is, at every
  element of the Galois group, the boost by `ε⁴` with four new modes at each end;
- the mass gap: every gluing eigenvalue is at most the photon's in absolute value, and strictly below it on photon-free
  eigenvectors when the neighbour graph is connected;
- the whole shtuka: `GlobalHolonomy` from the descent, grh-compact's theorem over `ℚ(√-D, ζ₅₀₄₀)` with a unitary transfer,
  and the one node `Twist5040`.
On the proof path it is the shtuka as one object changing with dimension. -/
theorem shtuka_every_dimension (k : ℕ) (hk : 1 ≤ k) (S : Shtuka k) :
    (∀ p, p.Prime → (heckeAt S.G p).mulVec (fun _ => 1) = (photonCount (8 * k) p : ℚ) • (fun _ => 1)) ∧
    (∀ m, 2 * (m + 1) = 8 * k → ∀ p, [Fact p.Prime] →
      ((((univ : Finset ((Fin (m + 1) → ZMod p) × (Fin (m + 1) → ZMod p))).filter
        fun v => v.1 ⬝ᵥ v.2 = 0).card : ℕ) : ℤ) - 1 = ((p : ℤ) - 1) * (photonCount (8 * k) p : ℤ)) ∧
    HasGaloisRep S.G.rank (fun p => (photonCount (8 * k) p : ℚ)) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup ℚ),
      Matrix.trace (diagCyc ℓ (photonExps (8 * (k + 1))) σ :
          Matrix (Fin (8 * (k + 1))) (Fin (8 * (k + 1))) (PadicAlgCl ℓ)) =
        ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ 4 *
            Matrix.trace (diagCyc ℓ (photonExps (8 * k)) σ : Matrix (Fin (8 * k)) (Fin (8 * k)) (PadicAlgCl ℓ)) +
          ∑ j ∈ range 4, ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ j +
          ∑ j ∈ range 4, ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ (8 * k + 3 + j)) ∧
    (∀ p, p.Prime → ∀ (v : S.G.ι → ℚ) (lam : ℚ), (heckeAt S.G p).mulVec v = lam • v → v ≠ 0 →
      |lam| ≤ photonCount (8 * k) p ∧
      (Connected S.G p → ∑ i, v i / (S.G.aut i : ℚ) = 0 → lam < photonCount (8 * k) p)) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], QuadraticDescent (8 * k) ℓ →
      (∀ D, Squarefree D → 0 < D → ∃ U : UnitaryGenus D, UnitaryTransfer S.G U ∧ UnitaryHolonomy5040 ℓ U) →
      Twist5040 ℓ S.G → GlobalHolonomy S.G) := by
  refine ⟨photon_eigen S, fun m hm p _ => ?_, photon_woven S hk, fun ℓ _ σ => photon_compress_character ℓ hk σ,
    fun p hp v lam hv hne => ⟨abs_eigen_le S p hp v lam hv hne,
      fun hconn hperp => eigen_lt_of_connected S p hp hconn v lam hv hne hperp⟩,
    fun ℓ _ hdesc htr htw => globalHolonomy_of_5040 S ℓ hdesc htr htw⟩
  rw [photonCount_isotropic p m, hm]

/-- **The member `k = 1`.** It is `rank8`; its holonomy holds (`globalHolonomy_rank8`); every eigen-system is the photon,
so there is no excited state. -/
theorem shtuka_one :
    shtukaOne.G = rank8 ∧ GlobalHolonomy shtukaOne.G ∧
      ∀ f a, IsHeckeEigen rank8 f a → ∀ p, p.Prime → a p = photonCount 8 p :=
  ⟨rfl, globalHolonomy_rank8, fun _ _ h p hp => rank8_only_photon h p hp⟩

/-- **The member `k = 2`.** With the Chenevier–Lannes spectrum it is `rank16 nbrOdd`; its holonomy holds given Deligne's
`ρ_Δ` (`globalHolonomy_rank16_of_nodes`). -/
theorem shtuka_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime]
    (hD : DeligneDelta ℓ) :
    (shtukaTwo nbrOdd hCL).G = rank16 nbrOdd ∧ GlobalHolonomy (shtukaTwo nbrOdd hCL).G :=
  ⟨rfl, globalHolonomy_rank16_of_nodes nbrOdd hCL ℓ hD⟩

/-- **The mass gap at every dimension.** For every member of dimension `8k` and prime `p`: the gap `photonCount − λ` is
nonnegative for every eigenvalue; positive on photon-free eigenvectors when the neighbour graph is connected (Kneser's
strong approximation, `Connected`); and if the matter character at `8(k + 1)` is the `ε⁴`-boost of the one at `8k` with
the photon's edge modes (hypothesis `hM`), the gap at `8(k + 1)` is `p⁴` times the gap at `8k`. Rank 8 has only the photon
(`shtuka_one`); rank 16 is `massGap_two`; the touch bound needs Ramanujan for the matter block (`gap16_ge_touch`). -/
theorem massGap_every_dimension (k : ℕ) (hk : 1 ≤ k) (S : Shtuka k) (p : ℕ) (hp : p.Prime) :
    (∀ (v : S.G.ι → ℚ) (lam : ℚ), (heckeAt S.G p).mulVec v = lam • v → v ≠ 0 →
      0 ≤ (photonCount (8 * k) p : ℚ) - lam) ∧
    (Connected S.G p → ∀ (v : S.G.ι → ℚ) (lam : ℚ), (heckeAt S.G p).mulVec v = lam • v → v ≠ 0 →
      ∑ i, v i / (S.G.aut i : ℚ) = 0 → 0 < (photonCount (8 * k) p : ℚ) - lam) ∧
    (∀ M M' : ℚ, M' = (p : ℚ) ^ 4 * M + ∑ j ∈ range 4, (p : ℚ) ^ j + ∑ j ∈ range 4, (p : ℚ) ^ (8 * k + 3 + j) →
      (photonCount (8 * (k + 1)) p : ℚ) - M' = (p : ℚ) ^ 4 * ((photonCount (8 * k) p : ℚ) - M)) := by
  refine ⟨fun v lam hv hne => gap_nonneg S p hp v lam hv hne,
    fun hconn v lam hv hne hperp => sub_pos.2 (eigen_lt_of_connected S p hp hconn v lam hv hne hperp),
    fun M M' hM => ?_⟩
  rw [← photonPoly_natCast, ← photonPoly_natCast]
  exact gap_compress hk (p : ℚ) M M' hM

end RH.ShtukaFamily

#print axioms RH.ShtukaFamily.W_zero
#print axioms RH.ShtukaFamily.cons_dot
#print axioms RH.ShtukaFamily.W_succ
#print axioms RH.ShtukaFamily.count_mul_eq
#print axioms RH.ShtukaFamily.W_eq
#print axioms RH.ShtukaFamily.zvSeq_succ
#print axioms RH.ShtukaFamily.isotropic_count
#print axioms RH.ShtukaFamily.card_isotropic
#print axioms RH.ShtukaFamily.photonPoly_natCast
#print axioms RH.ShtukaFamily.photonCount_isotropic
#print axioms RH.ShtukaFamily.N16_eq_photonCount
#print axioms RH.ShtukaFamily.shtukaOne_G
#print axioms RH.ShtukaFamily.shtukaTwo_G
#print axioms RH.ShtukaFamily.photon_eigen
#print axioms RH.ShtukaFamily.isHeckeEigen_photon
#print axioms RH.ShtukaFamily.sum_pow_photonExps
#print axioms RH.ShtukaFamily.trace_photon
#print axioms RH.ShtukaFamily.hasGaloisRep_photon
#print axioms RH.ShtukaFamily.photon_woven
#print axioms RH.ShtukaFamily.photonPoly_compress
#print axioms RH.ShtukaFamily.photon_compress_character
#print axioms RH.ShtukaFamily.photonCount_compress
#print axioms RH.ShtukaFamily.matterBlock_boost
#print axioms RH.ShtukaFamily.mu16_eq_block
#print axioms RH.ShtukaFamily.abs_eigen_le
#print axioms RH.ShtukaFamily.gap_nonneg
#print axioms RH.ShtukaFamily.const_of_top
#print axioms RH.ShtukaFamily.eigen_lt_of_connected
#print axioms RH.ShtukaFamily.rank8_only_photon
#print axioms RH.ShtukaFamily.massGap_two
#print axioms RH.ShtukaFamily.gap_of_touch
#print axioms RH.ShtukaFamily.gap16_ge_touch
#print axioms RH.ShtukaFamily.gap16_boost
#print axioms RH.ShtukaFamily.gap_compress
#print axioms RH.ShtukaFamily.globalHolonomy_of_unitary_member
#print axioms RH.ShtukaFamily.exists_zeta5040
#print axioms RH.ShtukaFamily.globalHolonomy_of_5040
#print axioms RH.ShtukaFamily.photon_zero_lines
#print axioms RH.ShtukaFamily.shtuka_every_dimension
#print axioms RH.ShtukaFamily.shtuka_one
#print axioms RH.ShtukaFamily.shtuka_two
#print axioms RH.ShtukaFamily.massGap_every_dimension
