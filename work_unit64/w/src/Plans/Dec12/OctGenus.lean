import Plans.Dec12.E8Holonomy
import Theorems.Thm_RH_Connect_Octavians_Omega_length

/-!
# The octonion genus: `G₂` over `ℤ`

Coxeter's integral octonions (the octavians) have `E8` as their norm lattice; their automorphism group is the group
`G₂` over `ℤ` of Gross ("Groups over Z", 1996), compact at `∞`, with `G₂(ℤ) ≅ G₂(𝔽₂)` of order `12096` and class number
one. So its genus is one class, like `E8` (`rank8`), and its algebraic modular forms of level one are the constants.
Recorded here as `octGenus`:
- one class, weight `|G₂(𝔽₂)| = 2⁶(2⁶−1)(2²−1) = 12096` (`g2F2Order_eq`);
- the mass `1/12096` is Gross's `|ζ(−1)ζ(−5)|/4` through Mathlib's Bernoulli numbers (`mass_octGenus`);
- the gluing at `p` is the Hecke operator of the small coweight of `G₂`, of degree `p + p² + ⋯ + p⁶` (Macdonald's
  formula; receipt `compute/receipts/2026-12-13_glued_genus_g2_hecke`, from the root system);
- `theta` is `E8`'s (the octavians' norm form), and its first coefficient is the number of unit octavians in
  `RH.Connect.Octavians.Omega` (`theta_octGenus_one`);
- the holonomy is 7-dimensional, `ε⁰ ⊕ ε¹ ⊕ ⋯ ⊕ ε⁶` (`G₂ ⊂ SO₇` acting on the imaginary octonions), and its Frobenius
  trace is the eigenvalue **plus one** (`hasGaloisRep_octGenus`, `holonomy_octGenus`): the `7`-dimensional representation
  of the dual group has a zero weight, and the Satake transform of the small coweight is `p³ χ₇ − 1`
  (the receipt checks the `−1`). For `E8` the coweight is minuscule and no shift appears (`globalHolonomy_rank8`).
-/

namespace RH.GluedGenus

/-- `|G₂(𝔽₂)| = q⁶ (q⁶ − 1)(q² − 1)` at `q = 2`. -/
def g2F2Order : ℕ := 2 ^ 6 * (2 ^ 6 - 1) * (2 ^ 2 - 1)

/-- `|G₂(𝔽₂)| = 12096`. On the proof path it is the weight of the one class of the octonion genus. -/
theorem g2F2Order_eq : g2F2Order = 12096 := by decide

/-- The degree `p + p² + ⋯ + p⁶` of the Hecke operator of the small coweight of `G₂` at `p`. -/
def g2Degree (p : ℕ) : ℕ := ∑ j ∈ Finset.range 6, p ^ (j + 1)

/-- Gross's mass of `G₂` over `ℤ`, `|ζ(−1) ζ(−5)| / 4`, with `ζ(1 − 2k) = −B_{2k}/(2k)` and Mathlib's Bernoulli
numbers. -/
noncomputable def g2Mass : ℚ := |bernoulli 2 / 2| * |bernoulli 6 / 6| / 4

/-- **The octonion genus** (`G₂` over `ℤ`): one class of weight `|G₂(𝔽₂)|`, gluing at `p` the Hecke degree
`p + ⋯ + p⁶` of the small coweight, rank 7 (the dimension of its holonomy), and `E8`'s theta series (the octavians' norm
form). On the proof path it is the octonion member of the glued genera, after `E8` (rank 8) and the quaternion genera. -/
abbrev octGenus : GluedGenus where
  ι := Fin 1
  rank := 7
  aut _ := g2F2Order
  aut_pos _ := by decide
  nbr p _ _ := g2Degree p
  theta := rank8.theta

/-- **Gross's mass formula for `G₂`**: the mass `1/12096` of the octonion genus is `|ζ(−1) ζ(−5)| / 4`. On the proof path
it is the mass identity of the octonion genus, as `mass_rank8` is `E8`'s. -/
theorem mass_octGenus : mass octGenus = g2Mass := by
  rw [g2Mass, bernoulli_two_eq, bernoulli_six_eq]
  simp only [mass, octGenus, g2F2Order]
  norm_num

/-- One class: the octonion genus is balanced at every prime. -/
theorem balanced_octGenus : Balanced octGenus := fun _ _ i j => by
  rw [Subsingleton.elim i j]

/-- The constant function is a common eigenvector, with eigenvalue `g2Degree p` at `p`. -/
theorem isHeckeEigen_octGenus : IsHeckeEigen octGenus (fun _ => 1) (fun p => (g2Degree p : ℚ)) := by
  refine ⟨fun h => by simpa using congrFun h 0, fun p _ => ?_⟩
  funext i
  simp [heckeAt, Matrix.mulVec, dotProduct]

/-- The first theta coefficient of the octonion genus, `240`, is the number of unit octavians (the list `Omega` of
`RH.Connect.Octavians`, `Omega_length`). On the proof path it ties the genus to the octonion algebra of the record. -/
theorem theta_octGenus_one : octGenus.theta 0 1 = RH.Connect.Octavians.Omega.length := by
  rw [RH.Connect.Octavians.Omega_length]
  decide

/-- The exponents `0, 1, …, 6` of the octonion holonomy `ε⁰ ⊕ ⋯ ⊕ ε⁶`. -/
def g2Exps : Fin 7 → ℕ := fun i => i

/-- `∑ᵢ p^{g2Exps i} = 1 + (p + ⋯ + p⁶)`: the trace is the Hecke degree plus one. -/
theorem sum_g2Exps (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) :
    ∑ i, (p : PadicAlgCl ℓ) ^ g2Exps i = algebraMap ℚ (PadicAlgCl ℓ) ((g2Degree p : ℚ) + 1) := by
  rw [map_add, map_one, map_natCast]
  simp [g2Exps, g2Degree, Fin.sum_univ_seven, Finset.sum_range_succ]
  ring

/-- **The octonion holonomy.** `ε⁰ ⊕ ε¹ ⊕ ⋯ ⊕ ε⁶` (at `ℓ = 2`, away from `{2}`) is a continuous 7-dimensional `ℓ`-adic
representation of `Gal(ℚ̄/ℚ)` whose Frobenius trace at `p` is `g2Degree p + 1`. On the proof path it is the Galois side
of the octonion genus, the analogue of `hasGaloisRep_e8`. -/
theorem hasGaloisRep_octGenus : HasGaloisRep 7 (fun p => (g2Degree p : ℚ) + 1) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, h2, diagCyc 2 g2Exps, {2}, continuous_diagCyc 2 g2Exps, fun p hp hS σ hσ => ?_⟩
  rw [trace_diagCyc_frob 2 g2Exps hp (by simpa using hS) hσ, sum_g2Exps]

/-- **Every eigen-system of the octonion genus, shifted by one, is a 7-dimensional Galois holonomy.** If `f` is an
eigenvector of the gluing with eigenvalues `a`, then `p ↦ a p + 1` is the Frobenius trace system of a continuous
7-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. On the proof path it is `GlobalHolonomy` for `G₂` with the Satake
shift of a quasi-minuscule coweight (the zero weight of `V₇`), where `E8` (minuscule) needs none. -/
theorem holonomy_octGenus {f : octGenus.ι → ℚ} {a : ℕ → ℚ} (h : IsHeckeEigen octGenus f a) :
    HasGaloisRep 7 (fun p => a p + 1) := by
  obtain ⟨hf, ha⟩ := h
  have h0 : f 0 ≠ 0 := by
    intro h0
    apply hf
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  refine HasGaloisRep.congr (fun p hp => ?_) hasGaloisRep_octGenus
  have := congrFun (ha p hp) 0
  simp [heckeAt, octGenus, Matrix.mulVec, dotProduct] at this
  rw [this.resolve_right h0]

end RH.GluedGenus

#print axioms RH.GluedGenus.g2F2Order_eq
#print axioms RH.GluedGenus.mass_octGenus
#print axioms RH.GluedGenus.balanced_octGenus
#print axioms RH.GluedGenus.isHeckeEigen_octGenus
#print axioms RH.GluedGenus.theta_octGenus_one
#print axioms RH.GluedGenus.sum_g2Exps
#print axioms RH.GluedGenus.hasGaloisRep_octGenus
#print axioms RH.GluedGenus.holonomy_octGenus
