import Vendor.Whole.Dec18.TurokCmHartnollMp.SelbergHalf

/-!
# The glue: one vector on the genus carries every place

Hartnoll–Yang (arXiv:2502.02661, §7.1) have a local character at every place: `χ_∞(x) = sgn(x)|x|^{s+iε}` and
`χ_p(x) = |x|_p^s e^{iθ_p ord_p x}` (their eq. 117). They write that they do not know how to combine them into a global
character.

**A character cannot glue a cusp form** (`gl1_glue`). At `x = p` the product over places is `p^{iε}e^{iθ_p}`. A global
character trivial on `ℚ^×` forces `e^{iθ_p} = p^{−iε}`, so `cos θ_p = cos(ε log p)`: the Eisenstein (photon) trace at every
`p`. Their Dirichlet wall removes exactly that mode, so their waveforms need a different glue.

**The genus glues** (`RH.GluedGenus`). A common eigenvector `f` of the gluing operators at every prime is one function on
the finitely many classes:
* it fixes its eigenvalue at every prime (`eigen_unique`);
* every word in the operators acts on it by the product of the eigenvalues, in any order (`word_mulVec`, `word_perm`).

This is the global object: a character of the whole Hecke algebra, carried by one vector.

**Each place.**
* A tempered eigenvalue `a² < 4q` is `2√q cos θ` with `sin θ ≠ 0`, and its local factor `1 − aX + qX²` is the product of
  the two chiralities `(1 − √q e^{iθ}X)(1 − √q e^{−iθ}X)` (`satake`): Hartnoll–Yang's chemical potential `e^{iθ_p}`.
* Over any finite set of places the glued `Γ = ∏ Γ_p` is a pure phase on `Re s = ½` (`glued_phase`).
* Conjugation turns the glued `+` chirality at `s` into the glued `−` chirality at `1 − s` (`glued_chirality`).

**Rank 16.** Under `CLSpectrum`, `(405, −286)` is a common eigenvector at every prime with eigenvalue `mu16 p`
(`cusp16_glue`). So the one vector reads `τ(p)` at every prime (`glue_reads_tau`). Where `τ(p)² < 4p¹¹` (proved at
`p ≤ 11`, Deligne's bound in general, cited), its glued `Γ` over those places is a pure phase on the half line
(`delta_glued_phase`, `delta_small`).

**Rank 24.** Under `NiemeierOdd`, each `eₖ` is a common eigenvector at every prime, fixed by it, with Chenevier–Lannes'
`ψₖ(2)` at 2 (`rank24_glue`).
-/

set_option autoImplicit false

namespace RH.Glue

open Complex Matrix
open RH.GluedGenus

/-! ## 1. A character cannot glue a cusp form -/

/-- **A GL₁ glue forces the Eisenstein trace.** Hartnoll–Yang's local characters at `x = p` multiply to
`p^{s+iε}·p^{−s}e^{iθ}`. This is `1` iff `e^{iθ} = p^{−iε}`, and then `cos θ = cos(ε log p)`. -/
theorem gl1_glue {ε θ p : ℝ} (hp : 0 < p) (s : ℂ) :
    ((p : ℂ) ^ (s + ε * I) * ((p : ℂ) ^ (-s) * exp (θ * I)) = 1 ↔ exp (θ * I) = (p : ℂ) ^ (-(ε * I))) ∧
      (exp (θ * I) = (p : ℂ) ^ (-(ε * I)) → Real.cos θ = Real.cos (ε * Real.log p)) := by
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hs : (p : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h' => hp0 h'.1
  have hε : (p : ℂ) ^ (ε * I) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h' => hp0 h'.1
  have h1 : (p : ℂ) ^ (s + ε * I) * ((p : ℂ) ^ (-s) * exp (θ * I)) = (p : ℂ) ^ (ε * I) * exp (θ * I) := by
    rw [cpow_add _ _ hp0, cpow_neg]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [h1, cpow_neg]
    constructor
    · intro h
      exact eq_inv_of_mul_eq_one_right h
    · intro h
      rw [h, mul_inv_cancel₀ hε]
  · intro h
    have h2 : (p : ℂ) ^ (-(ε * I)) = exp (((-(ε * Real.log p) : ℝ) : ℂ) * I) := by
      rw [cpow_def_of_ne_zero hp0, ← ofReal_log hp.le]
      congr 1
      push_cast
      ring
    rw [h2] at h
    have hre := congrArg Complex.re h
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg] at hre
    exact hre

/-! ## 2. The genus glues: one vector carries every place -/

/-- **One vector fixes every place**: two eigen-systems of the same common eigenvector agree at every prime. -/
theorem eigen_unique {G : GluedGenus} {f : G.ι → ℚ} {a b : ℕ → ℚ} (ha : IsHeckeEigen G f a)
    (hb : IsHeckeEigen G f b) {p : ℕ} (hp : p.Prime) : a p = b p := by
  have h : a p • f = b p • f := (ha.2 p hp).symm.trans (hb.2 p hp)
  have h0 : (a p - b p) • f = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 ha.1

/-- The word `T_{p₁} ⋯ T_{pₙ}` in the gluing operators. -/
def word (G : GluedGenus) (l : List ℕ) : Matrix G.ι G.ι ℚ := (l.map (heckeAt G)).prod

/-- **The global character**: a word in the gluing operators at any primes acts on a common eigenvector by the product
of its eigenvalues. -/
theorem word_mulVec {G : GluedGenus} {f : G.ι → ℚ} {a : ℕ → ℚ} (ha : IsHeckeEigen G f a) :
    ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → word G l *ᵥ f = (l.map a).prod • f
  | [], _ => by simp [word]
  | p :: l, hl => by
    have hp : p.Prime := hl p (List.mem_cons_self ..)
    have ih := word_mulVec ha l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [word, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mulVec_mulVec, ih, mulVec_smul, ha.2 p hp, smul_smul]
    congr 1
    exact mul_comm _ _

/-- **On the glued vector the places commute**: words with the same primes in any order act the same way. -/
theorem word_perm {G : GluedGenus} {f : G.ι → ℚ} {a : ℕ → ℚ} (ha : IsHeckeEigen G f a) {l₁ l₂ : List ℕ}
    (hperm : l₁.Perm l₂) (hl : ∀ p ∈ l₁, p.Prime) : word G l₁ *ᵥ f = word G l₂ *ᵥ f := by
  rw [word_mulVec ha l₁ hl, word_mulVec ha l₂ (fun p hp => hl p (hperm.symm.subset hp)),
    (hperm.map a).prod_eq]

/-! ## 3. Each place: the Satake phase, and the glued product on the half line -/

/-- `1 − 2√q cos θ·X + qX² = (1 − √q e^{iθ}X)(1 − √q e^{−iθ}X)`. -/
theorem split_cos {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (X : ℂ) :
    1 - ((2 * √q * Real.cos θ : ℝ) : ℂ) * X + (q : ℂ) * X ^ 2 =
      (1 - (√q : ℂ) * exp (θ * I) * X) * (1 - (√q : ℂ) * exp (-(θ * I)) * X) := by
  have h1 : exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : exp ((θ : ℂ) * I) + exp (-((θ : ℂ) * I)) = 2 * Complex.cos θ := by
    rw [show -((θ : ℂ) * I) = (-(θ : ℂ)) * I by ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  have h3 : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← ofReal_pow, Real.sq_sqrt hq]
  push_cast
  linear_combination ((√q : ℂ) * X) * h2 - (X ^ 2 * ((√q : ℂ)) ^ 2) * h1 - X ^ 2 * h3

/-- **A tempered eigenvalue is a Satake phase**: if `a² < 4q` there is `θ` with `sin θ ≠ 0`, `a = 2√q cos θ`, and the local
factor `1 − aX + qX²` is the product of the two chiralities. -/
theorem satake {a q : ℝ} (hq : 0 < q) (h : a ^ 2 < 4 * q) :
    ∃ θ : ℝ, Real.sin θ ≠ 0 ∧ a = 2 * √q * Real.cos θ ∧
      ∀ X : ℂ, 1 - (a : ℂ) * X + (q : ℂ) * X ^ 2 =
        (1 - (√q : ℂ) * exp (θ * I) * X) * (1 - (√q : ℂ) * exp (-(θ * I)) * X) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hss : √q ^ 2 = q := Real.sq_sqrt hq.le
  have habs : |a| < 2 * √q := by
    have : a ^ 2 < (2 * √q) ^ 2 := by rw [mul_pow, hss]; linarith
    exact abs_lt_of_sq_lt_sq this (by positivity)
  have hlo : -1 < a / (2 * √q) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [neg_abs_le a]
  have hhi : a / (2 * √q) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [le_abs_self a]
  have ha : a = 2 * √q * Real.cos (Real.arccos (a / (2 * √q))) := by
    rw [Real.cos_arccos hlo.le hhi.le]
    field_simp
  refine ⟨Real.arccos (a / (2 * √q)), ?_, ha, fun X => ?_⟩
  · rw [Real.sin_arccos]
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith
  · conv_lhs => rw [ha]
    exact split_cos hq.le _ X

/-- Hartnoll–Yang's local `Γ_p(s) = (1 − e^{−iθ}p^{s−1})/(1 − e^{iθ}p^{−s})` (their eq. 118). -/
noncomputable def gammaP (θ p : ℝ) (s : ℂ) : ℂ :=
  (1 - exp (-(θ * I)) * (p : ℂ) ^ (s - 1)) / (1 - exp (θ * I) * (p : ℂ) ^ (-s))

/-- **The glued chiralities**: over any finite set of places, conjugation turns `∏ (1 − e^{iθ_p}p^{−s})` into
`∏ (1 − e^{−iθ_p}p^{s−1})` on `Re s = ½`. -/
theorem glued_chirality (S : Finset ℕ) (θ : ℕ → ℝ) (hS : ∀ p ∈ S, 0 < p) {s : ℂ} (h : s.re = 1 / 2) :
    (starRingEnd ℂ) (∏ p ∈ S, (1 - exp (θ p * I) * ((p : ℝ) : ℂ) ^ (-s))) =
      ∏ p ∈ S, (1 - exp (-(θ p * I)) * ((p : ℝ) : ℂ) ^ (s - 1)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun p hp => RH.SelbergHalf.chirality_swap (by exact_mod_cast hS p hp) h

/-- **The glued `Γ` is a pure phase on the half line**: `‖∏_{p ∈ S} Γ_p(s)‖ = 1` for `Re s = ½`, real `θ_p` and
non-vanishing denominators. -/
theorem glued_phase (S : Finset ℕ) (θ : ℕ → ℝ) (hS : ∀ p ∈ S, 0 < p) {s : ℂ} (h : s.re = 1 / 2)
    (hd : ∀ p ∈ S, 1 - exp (θ p * I) * ((p : ℝ) : ℂ) ^ (-s) ≠ 0) :
    ‖∏ p ∈ S, gammaP (θ p) p s‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun p hp => RH.SelbergHalf.gammaP_phase (by exact_mod_cast hS p hp) h (hd p hp)

/-! ## 4. Rank 16: one vector reads `τ(p)` at every prime -/

section Rank16

open RH.Rank16Holonomy

/-- **The rank-16 cusp vector is glued**: under `CLSpectrum`, `(405, −286)` is a common eigenvector of the gluing at
every prime, with eigenvalue `mu16 p = τ(p)(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`. -/
theorem cusp16_glue (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) :
    IsHeckeEigen (rank16 nbrOdd) ![405, -286] mu16 := by
  refine ⟨fun h => by have := congrFun h 0; norm_num at this, fun p hp => ?_⟩
  by_cases h2 : p = 2
  · subst h2
    rw [mu16_two]
    ext i
    fin_cases i <;> simp [heckeAt, nbr16Two, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · exact (hCL p hp h2).2

/-- **The glued vector reads `τ(p)`**: any eigen-system of `(405, −286)` is `mu16` at every prime. -/
theorem glue_reads_tau (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) {a : ℕ → ℚ}
    (ha : IsHeckeEigen (rank16 nbrOdd) ![405, -286] a) {p : ℕ} (hp : p.Prime) :
    a p = (tau p : ℚ) * (1 + p + p ^ 2 + p ^ 3) + ∑ j ∈ Finset.range 7, (p : ℚ) ^ (j + 4) + (p : ℚ) ^ 7 :=
  eigen_unique ha (cusp16_glue nbrOdd hCL) hp

/-- **Δ's places glue to a pure phase**: on any finite set of primes where `τ(p)² < 4p¹¹`, there are Satake angles
`θ_p` with `τ(p) = 2p^{11/2} cos θ_p`, `sin θ_p ≠ 0`, and the glued `Γ` is a pure phase on `Re s = ½`. -/
theorem delta_glued_phase (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hRam : ∀ p ∈ S, ((tau p : ℤ) : ℝ) ^ 2 < 4 * (p : ℝ) ^ 11) :
    ∃ θ : ℕ → ℝ, (∀ p ∈ S, ((tau p : ℤ) : ℝ) = 2 * √((p : ℝ) ^ 11) * Real.cos (θ p) ∧ Real.sin (θ p) ≠ 0) ∧
      ∀ s : ℂ, s.re = 1 / 2 → (∀ p ∈ S, 1 - exp (θ p * I) * ((p : ℝ) : ℂ) ^ (-s) ≠ 0) →
        ‖∏ p ∈ S, gammaP (θ p) p s‖ = 1 := by
  have hex : ∀ p : ℕ, ∃ t : ℝ, p ∈ S →
      ((tau p : ℤ) : ℝ) = 2 * √((p : ℝ) ^ 11) * Real.cos t ∧ Real.sin t ≠ 0 := by
    intro p
    by_cases hp : p ∈ S
    · have hq : (0 : ℝ) < (p : ℝ) ^ 11 := by
        have : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
        positivity
      obtain ⟨t, ht, ha, -⟩ := satake hq (hRam p hp)
      exact ⟨t, fun _ => ⟨ha, ht⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose θ hθ using hex
  refine ⟨θ, fun p hp => hθ p hp, fun s h hd => glued_phase S θ (fun p hp => (hS p hp).pos) h hd⟩

/-- **At `p ≤ 11` with no hypothesis**: any set of the primes `2, 3, 5, 7, 11` glues to a pure phase. -/
theorem delta_small (S : Finset ℕ) (hS : S ⊆ {2, 3, 5, 7, 11}) :
    ∃ θ : ℕ → ℝ, (∀ p ∈ S, ((tau p : ℤ) : ℝ) = 2 * √((p : ℝ) ^ 11) * Real.cos (θ p) ∧ Real.sin (θ p) ≠ 0) ∧
      ∀ s : ℂ, s.re = 1 / 2 → (∀ p ∈ S, 1 - exp (θ p * I) * ((p : ℝ) : ℂ) ^ (-s) ≠ 0) →
        ‖∏ p ∈ S, gammaP (θ p) p s‖ = 1 := by
  have hmem : ∀ p ∈ S, p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    intro p hp
    have := hS hp
    simpa using this
  apply delta_glued_phase S
  · intro p hp
    rcases hmem p hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro p hp
    have hl : p ∈ [2, 3, 5, 7, 11] := by
      rcases hmem p hp with rfl | rfl | rfl | rfl | rfl <;> simp
    have := RH.LadderHoles.tau_small p hl
    exact_mod_cast this

end Rank16

/-! ## 5. Rank 24: each of the 24 eigen-systems is one glued vector -/

/-- **The 24 eigen-systems are glued**: under `NiemeierOdd`, each `eₖ` is a common eigenvector at every prime, fixes its
eigen-system, and takes Chenevier–Lannes' `ψₖ(2)` at 2. -/
theorem rank24_glue (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : RH.ShtukaThree.NiemeierOdd nbrOdd) (k : Fin 24) :
    ∃ a : ℕ → ℚ, IsHeckeEigen (RH.ShtukaThree.rank24 nbrOdd) (RH.ShtukaThree.eQ k) a ∧
      a 2 = ((RH.Rank24Params.psi RH.Rank24Params.eigTwo (2 : ℤ) k : ℤ) : ℚ) ∧
      ∀ b : ℕ → ℚ, IsHeckeEigen (RH.ShtukaThree.rank24 nbrOdd) (RH.ShtukaThree.eQ k) b →
        ∀ p, p.Prime → b p = a p := by
  obtain ⟨a, ha, h2⟩ := RH.ShtukaThree.heckeEigen_systems nbrOdd hodd k
  exact ⟨a, ha, by rw [h2, RH.Rank24Params.psi_two], fun b hb p hp => eigen_unique hb ha hp⟩

/-! ## 6. The seam -/

/-- **The glue.**
- A GL₁ glue of Hartnoll–Yang's local characters forces the Eisenstein trace `cos θ_p = cos(ε log p)`.
- A common eigenvector of a glued genus fixes its eigenvalue at every prime, and every word in the gluing acts on it by
  the product of eigenvalues: one vector, every place.
- A tempered eigenvalue is a Satake phase, and the glued `Γ` over any finite set of places is a pure phase on `Re s = ½`.
- Rank 16: the cusp vector reads `τ(p)` at every prime and glues `2, 3, 5, 7, 11` to a pure phase.
- Rank 24: each `eₖ` is one glued eigen-system with `ψₖ(2)` at 2. -/
theorem glue :
    (∀ {ε θ p : ℝ}, 0 < p → ∀ s : ℂ,
      (((p : ℂ) ^ (s + ε * I) * ((p : ℂ) ^ (-s) * exp (θ * I)) = 1 ↔ exp (θ * I) = (p : ℂ) ^ (-(ε * I))) ∧
        (exp (θ * I) = (p : ℂ) ^ (-(ε * I)) → Real.cos θ = Real.cos (ε * Real.log p)))) ∧
      (∀ {G : GluedGenus} {f : G.ι → ℚ} {a b : ℕ → ℚ}, IsHeckeEigen G f a → IsHeckeEigen G f b →
        ∀ p, p.Prime → a p = b p) ∧
      (∀ {G : GluedGenus} {f : G.ι → ℚ} {a : ℕ → ℚ}, IsHeckeEigen G f a →
        ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → word G l *ᵥ f = (l.map a).prod • f) ∧
      (∀ (S : Finset ℕ) (θ : ℕ → ℝ), (∀ p ∈ S, 0 < p) → ∀ {s : ℂ}, s.re = 1 / 2 →
        (∀ p ∈ S, 1 - exp (θ p * I) * ((p : ℝ) : ℂ) ^ (-s) ≠ 0) → ‖∏ p ∈ S, gammaP (θ p) p s‖ = 1) ∧
      (∀ nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ, RH.Rank16Holonomy.CLSpectrum nbrOdd →
        IsHeckeEigen (RH.GluedGenus.rank16 nbrOdd) ![405, -286] RH.Rank16Holonomy.mu16) ∧
      (∀ nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ, RH.ShtukaThree.NiemeierOdd nbrOdd → ∀ k : Fin 24,
        ∃ a : ℕ → ℚ, IsHeckeEigen (RH.ShtukaThree.rank24 nbrOdd) (RH.ShtukaThree.eQ k) a ∧
          a 2 = ((RH.Rank24Params.psi RH.Rank24Params.eigTwo (2 : ℤ) k : ℤ) : ℚ)) :=
  ⟨fun hp s => gl1_glue hp s, fun ha hb _ hp => eigen_unique ha hb hp, fun ha l hl => word_mulVec ha l hl,
    fun S θ hS _ h hd => glued_phase S θ hS h hd, cusp16_glue,
    fun nbrOdd hodd k => (rank24_glue nbrOdd hodd k).elim fun a h => ⟨a, h.1, h.2.1⟩⟩

end RH.Glue
