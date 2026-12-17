import Plans.Dec12.E8Holonomy

/-!
# The 691 of the rank-16 genus

The two classes of rank 16 have `|Aut (E8 ⊕ E8)| : |Aut D16⁺| = 405 : 286`, and `405 + 286 = 691`, the numerator of
`B₁₂` in Siegel's mass. If at a prime `p` every class has `N` neighbours and the gluing is reciprocal, the gluing matrix
is `[[N - 405t, 405t], [286t, N - 286t]]` for an integer `t`. So `(405, -286)` is an eigenvector with eigenvalue
`N - 691t`, and the cusp eigenvalue is congruent to the Eisenstein one modulo 691 at every prime
(`cuspEigen_rank16`). That is Ramanujan's congruence `τ(p) ≡ 1 + p¹¹ (mod 691)` seen in the genus: in Chenevier–Lannes'
parameters, `N - μ = (1 + p + p² + p³)(1 + p¹¹ - τ(p))`. At `p = 2`, `t = 45`: `32895 - 1800 = 691 · 45`.

With the open field as a hypothesis (`ramanujan691_of_holonomy`): the cusp eigen-system's representation has Frobenius
traces that differ from those of `ε⁰ ⊕ ⋯ ⊕ ε¹⁴ ⊕ ε⁷` by `691 t(p)` at every prime outside a finite set.
-/

namespace RH.GluedGenus

/-- The number of isotropic lines of a split quadratic space of dimension 16 over `𝔽_p`, `(p⁸ - 1)(p⁷ + 1)/(p - 1)`:
the number of `p`-neighbours of an even unimodular lattice of rank 16. -/
def d16Neighbours (p : ℕ) : ℕ := ∑ j ∈ Finset.range 15, p ^ j + p ^ 7

/-- At every prime the rank-16 gluing has `d16Neighbours p` neighbours per class and is reciprocal. This holds at 2 by
the receipt (`ward_rank16_two`, `balancedAt_rank16_two`); at the odd primes it is a hypothesis on `nbrOdd`. -/
def WardBalanced16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : Prop :=
  ∀ p, p.Prime → (∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = d16Neighbours p) ∧ BalancedAt (rank16 nbrOdd) p

/-- The multiplier `t(p)`: the number of `p`-neighbours of `E8 ⊕ E8` that are `D16⁺`, over 405. -/
def cuspT (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) : ℕ := (rank16 nbrOdd).nbr p 0 1 / 405

/-- The cusp eigen-system of rank 16: `d16Neighbours p - 691 t(p)`. -/
def cuspEigen (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) : ℚ := (d16Neighbours p : ℚ) - 691 * (cuspT nbrOdd p : ℚ)

/-- **The 691 congruence.** If at `p` every class of rank 16 has `N` neighbours and the gluing is reciprocal, then
`(405, -286)` is a gluing eigenvector at `p` with eigenvalue `N - 691 t(p)`, `t(p) = nbr p 0 1 / 405`, and `405 ∣ nbr p 0 1`.
The cusp eigenvalue is congruent to the Eisenstein one modulo 691. -/
theorem cuspEigen_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) {p N : ℕ}
    (hw : ∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = N) (hb : BalancedAt (rank16 nbrOdd) p) :
    405 ∣ (rank16 nbrOdd).nbr p 0 1 ∧
    (heckeAt (rank16 nbrOdd) p).mulVec ![405, -286] =
      ((N : ℚ) - 691 * ((rank16 nbrOdd).nbr p 0 1 / 405 : ℕ)) • ![405, -286] := by
  set n00 := (rank16 nbrOdd).nbr p 0 0
  set n01 := (rank16 nbrOdd).nbr p 0 1
  set n10 := (rank16 nbrOdd).nbr p 1 0
  set n11 := (rank16 nbrOdd).nbr p 1 1
  have h0 : n00 + n01 = N := by simpa [Fin.sum_univ_two] using hw 0
  have h1 : n10 + n11 = N := by simpa [Fin.sum_univ_two] using hw 1
  have hK1 : (rank16 nbrOdd).aut 1 = 286 * 2397195730944000 := by
    simp; decide
  have hK0 : (rank16 nbrOdd).aut 0 = 405 * 2397195730944000 := by
    simp
  have hb' := hb 0 1
  rw [hK1, hK0] at hb'
  have hr : n01 * 286 = n10 * 405 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2397195730944000 by norm_num)
    calc n01 * 286 * 2397195730944000 = n01 * (286 * 2397195730944000) := by ring
      _ = n10 * (405 * 2397195730944000) := hb'
      _ = n10 * 405 * 2397195730944000 := by ring
  have hd : 405 ∣ n01 := by omega
  refine ⟨hd, ?_⟩
  obtain ⟨t, ht⟩ := hd
  have ht' : n01 / 405 = t := by omega
  have h10 : n10 = 286 * t := by omega
  rw [ht']
  have e00 : (n00 : ℚ) = N - 405 * t := by
    have : n00 = N - 405 * t := by omega
    rw [this, Nat.cast_sub (by omega)]
    push_cast; ring
  have e01 : (n01 : ℚ) = 405 * t := by rw [ht]; push_cast; ring
  have e10 : (n10 : ℚ) = 286 * t := by rw [h10]; push_cast; ring
  have e11 : (n11 : ℚ) = N - 286 * t := by
    have : n11 = N - 286 * t := by omega
    rw [this, Nat.cast_sub (by omega)]
    push_cast; ring
  ext i
  fin_cases i
  · simp only [heckeAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    simp [n00, n01] at e00 e01 ⊢
    rw [e00, e01]
    ring
  · simp only [heckeAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    simp [n10, n11] at e10 e11 ⊢
    rw [e10, e11]
    ring

/-- With the gluing hypotheses at every prime, `(405, -286)` is a common eigenvector of all the gluing operators, with
eigen-system `cuspEigen`. -/
theorem isHeckeEigen_cusp16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (h : WardBalanced16 nbrOdd) :
    IsHeckeEigen (rank16 nbrOdd) ![405, -286] (cuspEigen nbrOdd) := by
  refine ⟨fun h0 => by simpa using congrFun h0 0, fun p hp => ?_⟩
  obtain ⟨hw, hb⟩ := h p hp
  exact (cuspEigen_rank16 nbrOdd hw hb).2

/-- The exponents of the Eisenstein representation of rank 16: `ε⁰, …, ε¹⁴, ε⁷`. -/
def d16Exps : Fin 16 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 7]

theorem sum_d16Exps (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) :
    ∑ i, (p : PadicAlgCl ℓ) ^ d16Exps i = algebraMap ℚ (PadicAlgCl ℓ) (d16Neighbours p : ℚ) := by
  rw [map_natCast]
  simp [d16Exps, d16Neighbours, Fin.sum_univ_succ, Finset.sum_range_succ]
  ring

/-- **Ramanujan's congruence from the holonomy.** Given the gluing hypotheses at every prime and the open field
`GlobalHolonomy` for rank 16, the cusp eigen-system is the Frobenius traces of a continuous 16-dimensional `ℓ`-adic
representation `ρ`, and at every prime `p ∉ S`, `p ≠ ℓ`, the trace of `ε⁰ ⊕ ⋯ ⊕ ε¹⁴ ⊕ ε⁷` minus that of `ρ` at a
Frobenius element is `691 t(p)`. -/
theorem ramanujan691_of_holonomy (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (h : WardBalanced16 nbrOdd)
    (hG : GlobalHolonomy (rank16 nbrOdd)) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime)
      (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 16) (PadicAlgCl ℓ)) (S : Finset ℕ),
      Continuous (fun σ => (ρ σ : Matrix (Fin 16) (Fin 16) (PadicAlgCl ℓ))) ∧
      ∀ p, p.Prime → p ∉ S → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p →
        Matrix.trace (diagCyc ℓ d16Exps σ : Matrix (Fin 16) (Fin 16) (PadicAlgCl ℓ)) -
          Matrix.trace (ρ σ : Matrix (Fin 16) (Fin 16) (PadicAlgCl ℓ)) =
            algebraMap ℚ (PadicAlgCl ℓ) (691 * (cuspT nbrOdd p : ℚ)) := by
  obtain ⟨ℓ, hℓ, ρ, S, hc, htr⟩ := hG _ _ (isHeckeEigen_cusp16 nbrOdd h)
  refine ⟨ℓ, hℓ, ρ, S, hc, fun p hp hS hpl σ hσ => ?_⟩
  rw [trace_diagCyc_frob ℓ d16Exps hp hpl hσ, sum_d16Exps, htr p hp hS σ hσ, ← map_sub]
  simp [cuspEigen]

/-- The congruence at 2 from the receipt: `t(2) = 45`, cusp eigenvalue `32895 - 691 · 45 = 1800`. -/
theorem cuspT_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : cuspT nbrOdd 2 = 45 ∧ cuspEigen nbrOdd 2 = 1800 := by
  refine ⟨by simp [cuspT, nbr16Two], ?_⟩
  simp [cuspEigen, cuspT, nbr16Two, d16Neighbours, Finset.sum_range_succ]
  norm_num

end RH.GluedGenus

#print axioms RH.GluedGenus.cuspEigen_rank16
#print axioms RH.GluedGenus.isHeckeEigen_cusp16
#print axioms RH.GluedGenus.sum_d16Exps
#print axioms RH.GluedGenus.ramanujan691_of_holonomy
#print axioms RH.GluedGenus.cuspT_two
