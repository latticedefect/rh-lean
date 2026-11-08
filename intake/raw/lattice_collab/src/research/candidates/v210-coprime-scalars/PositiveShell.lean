import CoprimeScalar
import PositiveFiber
import MMPCoprime

namespace DesertOctavian.V210
noncomputable section

/-- Rational-coordinate lifts retain a rational proportionality witness. -/
theorem rational_positive_fiber_iff (x y : VecQ)
    (hx : 0 < normSq (castQ x)) (hy : 0 < normSq (castQ y)) :
    V205.linkedTransport (castQ x) (castQ y)
      (normSq (castQ x)) (normSq (castQ y)) true true ↔
    (∃ a : ℚ, a ≠ 0 ∧ y = a • x) ∨ V209.samePlane (castQ x) (castQ y) := by
  rw [V209.actual_all_positive_fiber_iff _ _ hx hy]
  constructor
  · rintro (⟨a, ha, h⟩ | hp)
    · have hx0 : x ≠ 0 := by
        intro he
        subst x
        norm_num [castQ, normSq] at hx
      obtain ⟨q, hq, he⟩ := rational_scalar x y a hx0 h
      have hq0 : q ≠ 0 := by
        intro hz
        rw [hz, Rat.cast_zero] at hq
        exact ha hq.symm
      exact Or.inl ⟨q, hq0, he⟩
    · exact Or.inr hp
  · rintro (⟨a, ha, rfl⟩ | hp)
    · left
      refine ⟨(a : ℝ), by exact_mod_cast ha, ?_⟩
      funext k
      simp [castQ, Pi.smul_apply, smul_eq_mul]
    · exact Or.inr hp

/-- The all-positive branch on coprime actual shells has no scalar alternative.
No exceptional prime or prime-power hypothesis occurs in this endpoint. -/
theorem actual_positive_coprime_iff_samePlane (p n m : ℕ)
    (hp : p.Prime) (hpn : p ∣ n) (hcop : Nat.Coprime n m)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (i : ShellIndex n) (j : ShellIndex m)
    (c : VecZ) (hc_eq : latticeVec c = i.1) (hc : ∃ k, ¬ (p : ℤ) ∣ c k) :
    V205.linkedTransport (physicalVec i.1) (physicalVec j.1) (n : ℝ) (m : ℝ) true true ↔
      V209.samePlane (physicalVec i.1) (physicalVec j.1) := by
  have hx := physicalVec_norm_pos hn i.property
  have hy := physicalVec_norm_pos hm j.property
  have hi := physicalVec_norm_shell i.property
  have hj := physicalVec_norm_shell j.property
  have hiff := V209.actual_all_positive_fiber_iff _ _ hx hy
  rw [hi, hj] at hiff
  constructor
  · intro ht
    rcases hiff.mp ht with ⟨a, _, he⟩ | hplane
    · exact (actual_not_proportional p n m hp hpn hcop i j c hc_eq hc ⟨a, he⟩).elim
    · exact hplane
  · intro hplane
    exact hiff.mpr (Or.inr hplane)

/-- Explicit alignment of the V209 four plane labels with the V206 predicate. -/
theorem inPlane_knownPlane (r : Fin 4) (x : VecR) (hx : V209.inPlane r x) :
    V206.knownPlane x := by
  fin_cases r
  · exact Or.inl ⟨⟨hx 1 (by decide), hx 2 (by decide), hx 4 (by decide), hx 5 (by decide)⟩,
      Or.inr ⟨hx 3 (by decide), hx 6 (by decide)⟩⟩
  · exact Or.inr ⟨⟨hx 0 (by decide), hx 3 (by decide), hx 6 (by decide), hx 7 (by decide)⟩,
      Or.inr ⟨hx 2 (by decide), hx 4 (by decide)⟩⟩
  · exact Or.inr ⟨⟨hx 0 (by decide), hx 3 (by decide), hx 6 (by decide), hx 7 (by decide)⟩,
      Or.inl ⟨hx 1 (by decide), hx 5 (by decide)⟩⟩
  · exact Or.inl ⟨⟨hx 1 (by decide), hx 2 (by decide), hx 4 (by decide), hx 5 (by decide)⟩,
      Or.inl ⟨hx 0 (by decide), hx 7 (by decide)⟩⟩

theorem prime_dvd_power_of_five_le (p e : ℕ) (hn : 5 ≤ p ^ e) : p ∣ p ^ e := by
  cases e with
  | zero => norm_num at hn
  | succ e => exact ⟨p ^ e, by simp [pow_succ, mul_comm]⟩

/-- All four linked signs, retaining the nontrivial branches' arithmetic scope. -/
theorem actual_all_signs_primitive_coprime_obstruction
    (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hn : 5 ≤ p ^ e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p ^ e) m)
    (i : ShellIndex (p ^ e)) (j : ShellIndex m)
    (c : VecZ) (hc_eq : latticeVec c = i.1) (hc : ∃ k, ¬ (p : ℤ) ∣ c k)
    (s2 s3 : Bool)
    (ht : V205.linkedTransport (physicalVec i.1) (physicalVec j.1)
      ((p ^ e : ℕ) : ℝ) (m : ℝ) s2 s3) : V206.knownPlane (physicalVec i.1) := by
  cases s2 <;> cases s3
  · exact V208.actual_nontrivial_primitive_coprime_obstruction p e m hp hp2 hp3 hn hm hcop
      i j c hc_eq hc false false (Or.inl rfl) ht
  · exact V208.actual_nontrivial_primitive_coprime_obstruction p e m hp hp2 hp3 hn hm hcop
      i j c hc_eq hc false true (Or.inl rfl) ht
  · exact V208.actual_nontrivial_primitive_coprime_obstruction p e m hp hp2 hp3 hn hm hcop
      i j c hc_eq hc true false (Or.inr rfl) ht
  · have hplane := (actual_positive_coprime_iff_samePlane p (p ^ e) m hp
        (prime_dvd_power_of_five_le p e hn) hcop (by omega) hm i j c hc_eq hc).mp ht
    obtain ⟨r, hi, _⟩ := hplane
    exact inPlane_knownPlane r _ hi

/-- Whole actual sphere-profile equality supplies its uniform sign pair. -/
theorem actual_profile_primitive_coprime_obstruction
    (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hn : 5 ≤ p ^ e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p ^ e) m)
    (i : ShellIndex (p ^ e)) (j : ShellIndex m)
    (c : VecZ) (hc_eq : latticeVec c = i.1) (hc : ∃ k, ¬ (p : ℤ) ∣ c k)
    (h : ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (p ^ e) (by omega) i y) =
      sphereFieldNorm (V158.shellMap m hm j y)) : V206.knownPlane (physicalVec i.1) := by
  obtain ⟨s2, s3, ht, _, _⟩ :=
    V205.actual_shell_profile_sign_support (p ^ e) m (by omega) hm i j h
  exact actual_all_signs_primitive_coprime_obstruction p e m hp hp2 hp3 hn hm hcop
    i j c hc_eq hc s2 s3 ht

end
end DesertOctavian.V210
