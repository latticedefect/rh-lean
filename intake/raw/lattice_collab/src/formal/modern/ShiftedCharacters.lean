import CutCoefficients

open Complex Finset

namespace DesertRoot

open scoped Classical in
/-- Actual positive integers at the original cutoff, with outside-D
factorization exponents divisible by d. -/
noncomputable def rootAdmissibleIntegers (D : Finset ℕ) (d N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ p, p ∉ D → d ∣ n.factorization p)

open scoped Classical in
/-- Actual ordered pairs whose product has every factorization exponent
divisible by d. Each factor retains its own original cutoff. -/
noncomputable def rootAdmissiblePairs (D : Finset ℕ) (d N : ℕ) : Finset (ℕ × ℕ) :=
  ((rootAdmissibleIntegers D d N).product (rootAdmissibleIntegers D d N)).filter
    (fun ab => ∀ p, d ∣ (ab.1 * ab.2).factorization p)

theorem mem_rootAdmissibleIntegers {D : Finset ℕ} {d N n : ℕ} :
    n ∈ rootAdmissibleIntegers D d N ↔
      n ∈ Finset.Icc 1 N ∧ (∀ p, p ∉ D → d ∣ n.factorization p) := by
  classical
  simp only [rootAdmissibleIntegers, Finset.mem_filter]

theorem mem_rootAdmissiblePairs {D : Finset ℕ} {d N : ℕ} {ab : ℕ × ℕ} :
    ab ∈ rootAdmissiblePairs D d N ↔
      (ab.1 ∈ Finset.Icc 1 N ∧ ∀ p, p ∉ D → d ∣ ab.1.factorization p) ∧
      (ab.2 ∈ Finset.Icc 1 N ∧ ∀ p, p ∉ D → d ∣ ab.2.factorization p) ∧
      (∀ p, d ∣ (ab.1 * ab.2).factorization p) := by
  classical
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    have hab := Finset.mem_product.mp h'.1
    exact ⟨mem_rootAdmissibleIntegers.mp hab.1,
      mem_rootAdmissibleIntegers.mp hab.2, h'.2⟩
  · rintro ⟨ha, hb, hab⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_rootAdmissibleIntegers.mpr ha, mem_rootAdmissibleIntegers.mpr hb⟩, hab⟩

/-- Add one to each retained root choice, including wraparound modulo d. -/
def shiftColors {ι : Type*} {d : ℕ} (hd : 0 < d) (ε : ι → Fin d) : ι → Fin d :=
  fun p => ⟨((ε p : ℕ) + 1) % d, Nat.mod_lt _ hd⟩

theorem lamN_mul {D : Finset ℕ} (d : ℕ) (ε : D → Fin d) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Generations.lamN d ε (a * b) =
      Generations.lamN d ε a * Generations.lamN d ε b := by
  simp only [Generations.lamN, Nat.factorization_mul ha hb,
    Finsupp.add_apply, Nat.mul_add, pow_add, Finset.prod_mul_distrib]

/-- A single shift supplies the positive root color of the actual integer. -/
theorem lamN_shiftColors {D : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (ε : D → Fin d) (n : ℕ) :
    Generations.lamN d (shiftColors hd ε) n =
      Generations.lamN d ε n * rootColor D d n := by
  have hc : rootColor D d n = ∏ p : D, Generations.rootOf d ^ n.factorization p := by
    exact (Finset.prod_coe_sort D (fun p : ℕ => Generations.rootOf d ^ n.factorization p)).symm
  rw [hc]
  unfold Generations.lamN
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  change Generations.rootOf d ^ ((((ε p : ℕ) + 1) % d) * n.factorization p) = _
  rw [pow_mul, ← rootOf_pow_mod hd, ← pow_mul, Nat.add_mul,
    one_mul, pow_add]

/-- Averaging the shifted character pair retains a perfect-power product
condition on D and the color of the shifted (second) integer. -/
theorem shifted_character_pair_sum {D : Finset ℕ} {d a b : ℕ}
    (hd : 0 < d) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ ε : D → Fin d,
        Generations.lamN d ε a * Generations.lamN d (shiftColors hd ε) b =
      if (∀ p : D, d ∣ (a * b).factorization p)
      then (d : ℂ) ^ D.card * rootColor D d b else 0 := by
  have ht : ∀ ε : D → Fin d,
      Generations.lamN d ε a * Generations.lamN d (shiftColors hd ε) b =
        Generations.lamN d ε (a * b) * rootColor D d b := by
    intro ε
    rw [lamN_shiftColors hd, lamN_mul d ε ha hb]
    ring
  simp only [ht, ← Finset.sum_mul, Generations.lamN_avg hd]
  split_ifs <;> simp

end DesertRoot
