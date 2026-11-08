import RootFibers

open Finset Complex

namespace DesertRoot

/-- One color step at every retained desert prime, evaluated on the actual
integer factorization. -/
noncomputable def rootColor (D : Finset ℕ) (d n : ℕ) : ℂ :=
  ∏ p ∈ D, Generations.rootOf d ^ n.factorization p

theorem rootColor_mul (D : Finset ℕ) (d : ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    rootColor D d (a * b) = rootColor D d a * rootColor D d b := by
  simp only [rootColor, Nat.factorization_mul ha hb, Finsupp.add_apply,
    pow_add, Finset.prod_mul_distrib]

theorem rootColor_pow (D : Finset ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    rootColor D d (k ^ d) = 1 := by
  have hζ : IsPrimitiveRoot (Generations.rootOf d) d :=
    Complex.isPrimitiveRoot_exp d hd.ne'
  simp only [rootColor, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    pow_mul, hζ.pow_eq_one, one_pow, Finset.prod_const_one]

theorem rootOf_norm (d : ℕ) : ‖Generations.rootOf d‖ = 1 := by
  simp [Generations.rootOf, Complex.norm_exp, Complex.div_re, Complex.mul_re]

theorem rootColor_norm (D : Finset ℕ) (d n : ℕ) : ‖rootColor D d n‖ = 1 := by
  simp [rootColor, norm_prod, norm_pow, rootOf_norm]

theorem rootColor_complement {D : Finset ℕ} {d a b k : ℕ}
    (hd : 0 < d) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = k ^ d) :
    rootColor D d b = (starRingEnd ℂ) (rootColor D d a) := by
  have hne : rootColor D d a ≠ 0 := by
    intro h
    have := rootColor_norm D d a
    rw [h, norm_zero] at this
    norm_num at this
  apply mul_left_cancel₀ hne
  rw [← rootColor_mul D d ha hb, hab, rootColor_pow D hd k,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, rootColor_norm]
  norm_num

open scoped Classical in
/-- Both factors retain the original integer cut and the partial-family
admissibility condition. Their product is a perfect d-th power. -/
noncomputable def rootCutPairs (D : Finset ℕ) (d N k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter fun ab =>
    ab.1 * ab.2 = k ^ d ∧
      (∀ p, p ∉ D → d ∣ ab.1.factorization p) ∧
      (∀ p, p ∉ D → d ∣ ab.2.factorization p)

/-- The real coefficient at the restored full-height frequency k. The
opposite color convention is its conjugate and gives the same coefficient. -/
noncomputable def rootCutCoefficient (D : Finset ℕ) (d N k : ℕ) : ℂ :=
  ∑ ab ∈ rootCutPairs D d N k, rootColor D d ab.1

theorem rootCutPairs_swap {D : Finset ℕ} {d N k : ℕ} {ab : ℕ × ℕ}
    (h : ab ∈ rootCutPairs D d N k) : ab.swap ∈ rootCutPairs D d N k := by
  classical
  rcases ab with ⟨a, b⟩
  change (b, a) ∈ rootCutPairs D d N k
  have h' := Finset.mem_filter.mp h
  have hab := Finset.mem_product.mp h'.1
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨hab.2, hab.1⟩, ?_, h'.2.2.2, h'.2.2.1⟩
  simpa only [mul_comm] using h'.2.1

/-- Universal conjugation symmetry on the actual finite arithmetic pairs.
No height bound or positivity is asserted. -/
theorem rootCutCoefficient_conj (D : Finset ℕ) {d : ℕ} (hd : 0 < d) (N k : ℕ) :
    (starRingEnd ℂ) (rootCutCoefficient D d N k) = rootCutCoefficient D d N k := by
  classical
  unfold rootCutCoefficient
  rw [map_sum]
  apply Finset.sum_bij (fun ab _ => ab.swap)
  · intro ab hab
    exact rootCutPairs_swap hab
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro ab hab
    exact ⟨ab.swap, rootCutPairs_swap hab, Prod.swap_swap ab⟩
  · intro ab hab
    rcases ab with ⟨a, b⟩
    have h := Finset.mem_filter.mp hab
    have hab' := Finset.mem_product.mp h.1
    have ha := (Finset.mem_Icc.mp hab'.1).1
    have hb := (Finset.mem_Icc.mp hab'.2).1
    exact (rootColor_complement hd (by omega : a ≠ 0)
      (by omega : b ≠ 0) h.2.1).symm

theorem rootCutCoefficient_im (D : Finset ℕ) {d : ℕ} (hd : 0 < d) (N k : ℕ) :
    (rootCutCoefficient D d N k).im = 0 :=
  Complex.conj_eq_iff_im.mp (rootCutCoefficient_conj D hd N k)

/-- Perfect-power pairs restore the full exponent at every complex s. -/
theorem rootCutPair_cpow {d a b k : ℕ} (hd : 0 < d)
    (hab : a * b = k ^ d) (s : ℂ) :
    ((a : ℝ) : ℂ) ^ (-(s / d)) * ((b : ℝ) : ℂ) ^ (-(s / d)) =
      ((k : ℝ) : ℂ) ^ (-s) := by
  calc
    _ = (((a * b : ℕ) : ℝ) : ℂ) ^ (-(s / d)) := by
      rw [Nat.cast_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    _ = _ := by
      rw [hab, Generations.natPow_cpow]
      congr 1
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp

/-- The coefficient's exact finite weighted sum has the restored height.
The further link from a shifted-family correlation is not asserted here. -/
theorem rootCutCoefficient_clock (D : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (N k : ℕ) (s : ℂ) :
    (∑ ab ∈ rootCutPairs D d N k, rootColor D d ab.1 *
        (((ab.1 : ℝ) : ℂ) ^ (-(s / d)) * ((ab.2 : ℝ) : ℂ) ^ (-(s / d)))) =
      rootCutCoefficient D d N k * ((k : ℝ) : ℂ) ^ (-s) := by
  classical
  unfold rootCutCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [rootCutPair_cpow hd (Finset.mem_filter.mp hab).2.1]

end DesertRoot
