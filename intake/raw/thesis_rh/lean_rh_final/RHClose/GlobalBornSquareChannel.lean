import RHClose.HeckeLOperator

/-!
# GlobalBornSquareChannel -- the quadratic Hecke channel that restores the photon

The linear trace average is not the global transport: it forgets the window
vector and retains only a first moment.  The Born/Rankin--Selberg mechanism is
quadratic.  This file records its two algebraic inputs without asserting the
still-open analytic transport to the Pólya form.

* A Fricke-odd mode becomes Fricke-even after pointwise squaring.
* The photon coefficient of that pointwise square is exactly the mode's
  weighted norm square.
* At every good prime of every `HeckeTower`, the Hecke recursion gives
  `T_p^2 = T_{p^2} + p I`.  Thus on a simultaneous eigenpacket the square of
  the prime amplitude contains the scalar identity channel `p I`; this is the
  local algebra behind the Rankin--Selberg zeta factor.

These statements are uniform in the level and the good prime.  They do not
construct a concrete all-index Brandt tower, prove a Rankin--Selberg Euler
product in Lean, or prove the all-window Pólya gap.
-/

namespace RHClose.GlobalBornSquareChannel

open Matrix RHClose.HeckeLOperator

/-! ## The finite Born square and its photon load -/

/-- Componentwise (Born) square of a real finite mode. -/
def pointwiseSquare {ι : Type*} (psi : ι → ℝ) : ι → ℝ :=
  fun i => psi i ^ 2

/-- A sign-odd mode becomes invariant after componentwise squaring.  The map
`tau` is kept abstract so the theorem applies directly to any permutation
model of a Fricke involution. -/
theorem pointwiseSquare_invariant_of_odd {ι : Type*} (tau : ι → ι)
    (psi : ι → ℝ) (hodd : ∀ i, psi (tau i) = -psi i) :
    ∀ i, pointwiseSquare psi (tau i) = pointwiseSquare psi i := by
  intro i
  simp [pointwiseSquare, hodd]

/-- Photon pairing of the Born square in a diagonal positive-weight model. -/
def weightedPhotonLoad {ι : Type*} [Fintype ι]
    (weight psi : ι → ℝ) : ℝ :=
  ∑ i, weight i * pointwiseSquare psi i

/-- The corresponding diagonal weighted norm square. -/
def weightedNormSquare {ι : Type*} [Fintype ι]
    (weight psi : ι → ℝ) : ℝ :=
  ∑ i, weight i * psi i ^ 2

/-- The photon component of a componentwise Born square is exactly the
weighted norm square of the original mode. -/
theorem weightedPhotonLoad_eq_weightedNormSquare {ι : Type*} [Fintype ι]
    (weight psi : ι → ℝ) :
    weightedPhotonLoad weight psi = weightedNormSquare weight psi := by
  rfl

/-! ## The good-prime identity channel in the Hecke square -/

/-- At every good prime, the `k = 0` Hecke recursion is
`T_p^2 = T_{p^2} + p I`.  This is the level-generic operator form of the
identity/photon channel created by squaring a Hecke amplitude. -/
theorem hecke_prime_square {H N : ℕ} (S : HeckeTower H N) (p : ℕ)
    (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    S.T p * S.T p = S.T (p ^ 2) + (p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ) := by
  have h := S.recursion p 0 hp hN
  simp only [zero_add, pow_two, pow_one, pow_zero, S.T_one] at h
  rw [pow_two]
  rw [h]
  abel

/-- Vector form of `hecke_prime_square`: applying the squared prime operator
creates the `p`-fold identity channel on every vector. -/
theorem hecke_prime_square_apply {H N : ℕ} (S : HeckeTower H N) (p : ℕ)
    (hp : Nat.Prime p) (hN : ¬ p ∣ N) (psi : Fin H → ℤ) :
    S.T p *ᵥ (S.T p *ᵥ psi) =
      S.T (p ^ 2) *ᵥ psi + (p : ℤ) • psi := by
  calc
    S.T p *ᵥ (S.T p *ᵥ psi) = (S.T p * S.T p) *ᵥ psi :=
      Matrix.mulVec_mulVec psi (S.T p) (S.T p)
    _ = S.T (p ^ 2) *ᵥ psi + (p : ℤ) • psi := by
      rw [hecke_prime_square S p hp hN, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Scalar eigenpacket form of the same identity.  If `psi` is a nonzero
simultaneous eigenvector for `T_p` and `T_{p^2}`, with eigenvalues `a` and
`b`, then `a^2 = b + p`. -/
theorem hecke_eigenvalue_square_eq {H N : ℕ} (S : HeckeTower H N) (p : ℕ)
    (hp : Nat.Prime p) (hN : ¬ p ∣ N) (psi : Fin H → ℤ) (a b : ℤ)
    (hpsi : psi ≠ 0) (hpEig : S.T p *ᵥ psi = a • psi)
    (hp2Eig : S.T (p ^ 2) *ᵥ psi = b • psi) :
    a ^ 2 = b + p := by
  have hv := hecke_prime_square_apply S p hp hN psi
  rw [hpEig, Matrix.mulVec_smul, hpEig, hp2Eig, smul_smul, ← add_smul] at hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hpsi
  have hvi := congrFun hv i
  simp only [Pi.smul_apply, smul_eq_mul] at hvi
  have hzero : (a ^ 2 - (b + (p : ℤ))) * psi i = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hzero with hcoeff | hcoord
  · linarith
  · exact (hi hcoord).elim

#print axioms RHClose.GlobalBornSquareChannel.pointwiseSquare_invariant_of_odd
#print axioms RHClose.GlobalBornSquareChannel.weightedPhotonLoad_eq_weightedNormSquare
#print axioms RHClose.GlobalBornSquareChannel.hecke_prime_square
#print axioms RHClose.GlobalBornSquareChannel.hecke_prime_square_apply
#print axioms RHClose.GlobalBornSquareChannel.hecke_eigenvalue_square_eq

end RHClose.GlobalBornSquareChannel
