import OAI.NumberTheory.DirichletL.Detector.GramCanonical

/-!
# (A2), arithmetic side: OpenAI's exceptional Gram kernel has bounded rank (2026-10-23)

After the Möbius/lattice step (`LowGramTwoTimeLattice`) every Gram block is
`Σ_m canonicalJoint(d m₁, d m₂) · shellProfile(x_{m₁}, x_{m₂})`: an arithmetic kernel in the two column variables
times the archimedean shell profile. A photon family can carry the exceptional blocks only if both kernels are sums of
few rank-one (photon-shaped) terms. This file proves it for the **arithmetic** kernel, from OpenAI's own definitions:

* `localCorrelation_rankTwo` (any finite field): OpenAI's local correlation is
  `χ(u)·[c₀ conj χ(v) + 1_{v=0} S conj χ(−k)] + 1_{u=0}·χ(k) conj χ(v) conj S` for all `u, v` (off `u = v = 0`),
  with `c₀` the shift correlation (constant off `0`, OpenAI's `shiftCorrelation_scale`) and `S = Σ χ`.
  So `localExtension_rankTwo`: each local factor has rank `≤ 2`.
* `sexticReciprocityPhase_lowRank`: OpenAI's reciprocity phase factors through `residue : O → Coord`,
  `Coord = ZMod 4 × ZMod 4`, so it has rank `≤ 16`. (The phase does couple the two columns, as recorded on
  2026-10-23, but only through 16 residue classes.)
* **`canonicalJoint_lowRank`**: OpenAI's joint kernel has rank `≤ 16 · 2^{ω(C)}`, `ω(C)` = number of prime factors
  of the common divisor `C` (`≪ N(C)^ε`).

So each exceptional block is a sum of at most `16 · 2^{ω(C)}` arithmetic photon terms. Still open for (A2): the
archimedean side, the time-integrated shell kernel (the `J₀` kernel). It is low rank and PSD up to a small part only
numerically (`euler_half/kernel_time_decay.py`).
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators ComplexConjugate

namespace Bridge.ExceptionalRank

/-! ## Low rank -/

/-- A kernel of rank at most `R`: a sum of at most `R` products `p_i(a) q_i(b)`. -/
def LowRank {α : Type*} (R : ℕ) (f : α → α → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ R ∧ ∃ p q : ι → α → ℂ, ∀ a b, f a b = ∑ i, p i a * q i b

namespace LowRank
variable {α : Type*}

theorem rankOne (p q : α → ℂ) : LowRank 1 (fun a b => p a * q b) :=
  ⟨Unit, inferInstance, by simp, fun _ => p, fun _ => q, by simp⟩

theorem congr {R : ℕ} {f g : α → α → ℂ} (h : ∀ a b, f a b = g a b) (hg : LowRank R g) : LowRank R f := by
  obtain ⟨ι, _, hc, p, q, hpq⟩ := hg
  exact ⟨ι, inferInstance, hc, p, q, fun a b => (h a b).trans (hpq a b)⟩

theorem mono {R R' : ℕ} {f : α → α → ℂ} (hR : R ≤ R') (hf : LowRank R f) : LowRank R' f := by
  obtain ⟨ι, _, hc, p, q, hpq⟩ := hf
  exact ⟨ι, inferInstance, hc.trans hR, p, q, hpq⟩

theorem mul {R S : ℕ} {f g : α → α → ℂ} (hf : LowRank R f) (hg : LowRank S g) :
    LowRank (R*S) (fun a b => f a b * g a b) := by
  obtain ⟨ι, _, hc, p, q, hpq⟩ := hf
  obtain ⟨κ, _, hc', p', q', hpq'⟩ := hg
  refine ⟨ι × κ, inferInstance, ?_, fun i a => p i.1 a * p' i.2 a, fun i b => q i.1 b * q' i.2 b, ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hc hc'
  · intro a b
    dsimp only
    rw [hpq, hpq', Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem prod {κ : Type} [Fintype κ] {R : ℕ} (f : κ → α → α → ℂ) (hf : ∀ i, LowRank R (f i)) :
    LowRank (R ^ Fintype.card κ) (fun a b => ∏ i, f i a b) := by
  choose ι hι hc p q hpq using hf
  refine ⟨(i : κ) → ι i, inferInstance, ?_, fun σ a => ∏ i, p i (σ i) a, fun σ b => ∏ i, q i (σ i) b, ?_⟩
  · rw [Fintype.card_pi]
    calc ∏ i, Fintype.card (ι i) ≤ ∏ _i : κ, R := Finset.prod_le_prod' (fun i _ => hc i)
      _ = R ^ Fintype.card κ := by simp
  · intro a b
    simp_rw [hpq]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl; intro σ _
    rw [Finset.prod_mul_distrib]

theorem of_factor {β : Type} [Fintype β] (g : α → β) (F : β → β → ℂ) :
    LowRank (Fintype.card β) (fun a b => F (g a) (g b)) := by
  refine ⟨β, inferInstance, le_rfl, fun c a => if g a = c then 1 else 0, fun c b => F c (g b), ?_⟩
  intro a b
  simp

end LowRank

/-! ## The local correlation has rank two -/

section FiniteField
open SevenEighths.CenteredMomentCorrelation
variable {F : Type*} [Field F] [Fintype F]

lemma char_inv_eq_star (χ : MulChar F ℂ) {v : F} (hv : v ≠ 0) : χ v⁻¹ = star (χ v) := by
  have h1 : χ v * star (χ v) = 1 := character_mul_star χ hv
  have h2 : χ v * χ v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hv, map_one]
  have hne : χ v ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

/-- **OpenAI's local correlation has rank two** (`u, v` the two column residues, `k` the frequency). -/
theorem localCorrelation_rankTwo (χ : MulChar F ℂ) (k u v : F) :
    (if u = 0 ∧ v = 0 then 0 else localCorrelation χ u v k) =
      χ u * ((if k = 0 then shiftCorrelation χ 0 else shiftCorrelation χ 1) * star (χ v) +
        (if v = 0 then 1 else 0) * ((∑ x, χ x) * star (χ (-k)))) +
      (if u = 0 then 1 else 0) * (χ k * star (χ v) * star (∑ x, χ x)) := by
  rcases eq_or_ne u 0 with hu | hu <;> rcases eq_or_ne v 0 with hv | hv
  · subst hu; subst hv; simp [MulChar.map_zero]
  · subst hu
    have hcor : localCorrelation χ 0 v k = χ (k / v) * star (∑ x, χ x) := by
      unfold localCorrelation fullCorrelation
      simp only [zero_mul, sub_zero]
      have hsolve (x : F) : (v * x = k) ↔ x = k / v := by
        rw [eq_div_iff hv]; constructor <;> intro h <;> linear_combination h
      simp_rw [hsolve]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [star_sum, Finset.mul_sum]
    simp only [hv, and_false, ite_false, true_and, ite_true, MulChar.map_zero, zero_mul, zero_add,
      one_mul, hcor]
    rw [div_eq_mul_inv, map_mul, char_inv_eq_star χ hv]
  · subst hv
    have hcor : localCorrelation χ u 0 k = (∑ x, χ x) * star (χ (-k / u)) := by
      unfold localCorrelation fullCorrelation
      simp only [zero_mul, zero_sub]
      have hsolve (y : F) : (-(u * y) = k) ↔ y = -k / u := by
        rw [eq_div_iff hu]; constructor <;> intro h <;> linear_combination -h
      simp_rw [hsolve]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_mul]
    simp only [hu, false_and, ite_false, ite_true, MulChar.map_zero, star_zero, mul_zero, zero_add,
      one_mul, add_zero, hcor]
    rw [div_eq_mul_inv, map_mul, char_inv_eq_star χ hu, star_mul, star_star]
    ring
  · simp only [hu, hv, and_false, ite_false, zero_mul, add_zero, mul_zero]
    rw [localCorrelation_eq_shift χ hu hv k, div_eq_mul_inv, map_mul, char_inv_eq_star χ hv]
    have hs : shiftCorrelation χ (k * u⁻¹) = if k = 0 then shiftCorrelation χ 0 else shiftCorrelation χ 1 := by
      split_ifs with hk
      · rw [hk, zero_mul]
      · exact shiftCorrelation_scale χ (mul_ne_zero hk (inv_ne_zero hu))
    rw [div_eq_mul_inv] at *
    rw [hs]
    ring

end FiniteField

/-! ## OpenAI's local and global extensions -/

section Extension
open ActualEisensteinCubic CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open ConcreteTraceCRT ConcretePrimeRowBridge SevenEighths.CenteredMomentCorrelation QuadraticAllOddCRT
open SevenEighths.ProbeGramCommon
local notation "O" => ActualEisensteinCubic.O

/-- **Each local factor of OpenAI's joint kernel has rank `≤ 2`.** -/
theorem localExtension_rankTwo (P : Ideal O) [P.IsMaximal] (hg : goodLambda∉P) (c : ℕ) (k : O) :
    LowRank 2 (fun n₁ n₂ => localExtension P hg c n₁ n₂ k) := by
  letI : Fintype (O⧸P) := Fintype.ofFinite _
  letI : Field (O⧸P) := Ideal.Quotient.field P
  refine ⟨Fin 2, inferInstance, by simp,
    ![fun n => (actualSextic P hg ^ c) (Ideal.Quotient.mk P n),
      fun n => if Ideal.Quotient.mk P n = 0 then 1 else 0],
    ![fun n => (Ideal.absNorm P:ℂ)^(c-1) *
        ((if Ideal.Quotient.mk P k = 0 then shiftCorrelation (actualSextic P hg ^ c) 0
          else shiftCorrelation (actualSextic P hg ^ c) 1) *
          star ((actualSextic P hg ^ c) (Ideal.Quotient.mk P n)) +
        (if Ideal.Quotient.mk P n = 0 then 1 else 0) *
          ((∑ x, (actualSextic P hg ^ c) x) * star ((actualSextic P hg ^ c) (-Ideal.Quotient.mk P k)))),
      fun n => (Ideal.absNorm P:ℂ)^(c-1) *
        ((actualSextic P hg ^ c) (Ideal.Quotient.mk P k) * star ((actualSextic P hg ^ c) (Ideal.Quotient.mk P n)) *
          star (∑ x, (actualSextic P hg ^ c) x))], ?_⟩
  intro n₁ n₂
  have key := localCorrelation_rankTwo (actualSextic P hg ^ c) (Ideal.Quotient.mk P k)
    (Ideal.Quotient.mk P n₁) (Ideal.Quotient.mk P n₂)
  have hcond : (n₁ ∈ P ∧ n₂ ∈ P) ↔ (Ideal.Quotient.mk P n₁ = 0 ∧ Ideal.Quotient.mk P n₂ = 0) := by
    simp only [Ideal.Quotient.eq_zero_iff_mem]
  have hext : localExtension P hg c n₁ n₂ k = (Ideal.absNorm P:ℂ)^(c-1) *
      (if Ideal.Quotient.mk P n₁ = 0 ∧ Ideal.Quotient.mk P n₂ = 0 then 0 else
        localCorrelation (actualSextic P hg ^ c) (Ideal.Quotient.mk P n₁) (Ideal.Quotient.mk P n₂)
          (Ideal.Quotient.mk P k)) := by
    unfold localExtension
    by_cases h : n₁ ∈ P ∧ n₂ ∈ P
    · rw [if_pos h, if_pos (hcond.mp h), mul_zero]
    · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [hext, key]
  ring

/-- **OpenAI's reciprocity phase has rank `≤ 16`**: it factors through `residue : O → ZMod 4 × ZMod 4`. -/
theorem sexticReciprocityPhase_lowRank :
    LowRank 16 (fun a b => sexticReciprocityPhase a b) := by
  unfold sexticReciprocityPhase
  exact (LowRank.of_factor _ (fun r s => ((quadraticRaySign r s : ℤ) : ℂ))).mono (by
    simp [Fintype.card_prod, ZMod.card])

/-- **OpenAI's joint kernel has rank `≤ 16 · 2^{ω(C)}`.** -/
theorem canonicalJoint_lowRank (S : Finset (Ideal O)) (hS : ∀p∈S,p.IsMaximal) (σ : RayFourExpansion.RayRing)
    (C : SupportedIdeal) (k : GramFrequency) :
    LowRank (1 * 16 * 2 ^ Fintype.card (GramPrime C)) (fun n m => canonicalJoint S hS σ C k n m) := by
  set f := gramNumeratorData k
  have h1 := LowRank.rankOne
    (fun n => primaryCoefficient S hS σ (primaryGenerator C.val*n) *
      numeratorBadTwist f.unit f.lambdaExponent f.twoExponent f.good f.supported n *
      idealRowHom n (Ideal.span {f.good}))
    (fun m => star (primaryCoefficient S hS σ (primaryGenerator C.val*m)) *
      star (numeratorBadTwist (-f.unit) f.lambdaExponent f.twoExponent f.good f.supported m) *
      star (idealRowHom m (Ideal.span {f.good})))
  have h2 := sexticReciprocityPhase_lowRank
  have h3 := LowRank.prod (fun i n m => localExtension (gramPrime C i) (gramPrime_good C i) (gramExponent C i) n m k.val)
    (fun i => localExtension_rankTwo (gramPrime C i) (gramPrime_good C i) (gramExponent C i) k.val)
  refine LowRank.congr ?_ ((h1.mul h2).mul h3)
  intro n m
  simp only [canonicalJoint, jointExtension, jointFixed, globalExtension, f]
  ring

end Extension

end Bridge.ExceptionalRank

end

end OAI

#print axioms OAI.Bridge.ExceptionalRank.canonicalJoint_lowRank
