import SliceAdmission

/-! Rational arithmetic already stated in the V134 paper argument, and its
consequences for the reviewed V155/V156 full field-unit equations. -/
namespace DesertOctavian.V157

private theorem integer_conic_divisibility (k x y z : ℤ) (hk : k=1 ∨ k=2)
    (he : 2*x^2+3*k*y^2=z^2) :
    (3:ℤ) ∣ x ∧ (3:ℤ) ∣ y ∧ (3:ℤ) ∣ z := by
  have hm := congrArg (fun t : ℤ => t%3) he
  dsimp only at hm
  have hx : x^2%3=(x%3)^2%3 := by simpa only [pow_two] using Int.mul_emod x x 3
  have hz : z^2%3=(z%3)^2%3 := by simpa only [pow_two] using Int.mul_emod z z 3
  rw [Int.add_emod, Int.mul_emod 2 (x^2) 3,
    Int.mul_emod (3*k) (y^2) 3, Int.mul_emod 3 k 3, hx, hz] at hm
  norm_num at hm
  have hxlo : 0 ≤ x%3 := Int.emod_nonneg _ (by norm_num)
  have hxhi : x%3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hzlo : 0 ≤ z%3 := Int.emod_nonneg _ (by norm_num)
  have hzhi : z%3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hres : x%3=0 ∧ z%3=0 := by
    generalize x%3=X at *
    generalize z%3=Z at *
    interval_cases X <;> interval_cases Z
    all_goals first | exact ⟨rfl,rfl⟩ | norm_num at hm
  have hdx : (3:ℤ) ∣ x := Int.dvd_of_emod_eq_zero hres.1
  have hdz : (3:ℤ) ∣ z := Int.dvd_of_emod_eq_zero hres.2
  obtain ⟨u, hu⟩ := hdx
  obtain ⟨v, hv⟩ := hdz
  have hy : (3:ℤ) ∣ k*y^2 := by
    refine ⟨v^2-2*u^2, ?_⟩
    rw [hu,hv] at he
    nlinarith [he]
  have hy2 : (3:ℤ) ∣ y^2 := by
    rcases hk with rfl | rfl
    · simpa using hy
    · have hp : Prime (3:ℤ) := by norm_num
      exact (hp.dvd_mul.mp hy).resolve_left (by norm_num)
  have hdy : (3:ℤ) ∣ y := (by norm_num : Prime (3:ℤ)).dvd_of_dvd_pow hy2
  exact ⟨⟨u,hu⟩,hdy,⟨v,hv⟩⟩

/-- Descent of the common denominator for the two known anisotropic forms. -/
private theorem integer_conic_denominator_zero (k : ℤ) (hk : k=1 ∨ k=2)
    (x y z : ℤ) (he : 2*x^2+3*k*y^2=z^2) : z=0 := by
  suffices h : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs=n →
      2*x^2+3*k*y^2=z^2 → z=0 from h z.natAbs x y z rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y z hn he
    by_contra hz
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := integer_conic_divisibility k x y z hk he
    have he' : 2*u^2+3*k*v^2=w^2 := by
      rw [hu,hv,hw] at he
      nlinarith [he]
    have hw0 : w≠0 := by intro h; apply hz; simp [hw,h]
    have hwabs : 0<w.natAbs := Int.natAbs_pos.mpr hw0
    have hlt : w.natAbs<n := by
      rw [hw,Int.natAbs_mul] at hn
      norm_num at hn
      omega
    have hwzero := ih w.natAbs hlt u v w rfl he'
    exact hw0 hwzero

private theorem no_rational_conic (k : ℤ) (hk : k=1 ∨ k=2) (x y : ℚ) :
    2*x^2+3*(k:ℚ)*y^2≠1 := by
  intro he
  have hxd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have hyd : (y.den:ℚ)≠0 := by exact_mod_cast y.den_ne_zero
  have he' : 2*(x.num*(y.den:ℤ))^2+
      3*k*(y.num*(x.den:ℤ))^2=((x.den:ℤ)*(y.den:ℤ))^2 := by
    apply Rat.intCast_injective
    push_cast
    rw [← Rat.num_div_den x,← Rat.num_div_den y] at he
    field_simp at he
    nlinarith [he]
  have hz := integer_conic_denominator_zero k hk _ _ _ he'
  have hden : (x.den:ℤ)*(y.den:ℤ)≠0 := mul_ne_zero
    (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
  exact hden hz

/-- The V134 paper exclusion, now over the exact rational coefficients. -/
theorem no_rational_two_three (x y : ℚ) : 2*x^2+3*y^2≠1 := by
  simpa using no_rational_conic 1 (Or.inl rfl) x y

/-- The second V134 paper exclusion. -/
theorem no_rational_two_six (x y : ℚ) : 2*x^2+6*y^2≠1 := by
  convert no_rational_conic 2 (Or.inr rfl) x y using 1
  norm_num

/-- Every rational full field unit on the pure support has nonzero scalar part. -/
theorem pure_fieldUnit_scalar_ne_zero (a : Fin 8 → ℚ)
    (hp : V155.PureSupport a) (hu : V138.FieldUnit a) : a 0≠0 := by
  intro h0
  obtain ⟨hn,hc⟩ := (V155.pure_fieldUnit_iff a hp).mp hu
  rw [V155.pure_normSq a hp,h0] at hn
  have hyw : a 6*a 7=0 := by rw [h0] at hc; nlinarith [hc]
  rcases mul_eq_zero.mp hyw with h6 | h7
  · apply no_rational_two_six (a 1) (a 7)
    simpa [h6] using hn
  · apply no_rational_two_three (a 1) (a 6)
    simpa [h7] using hn

/-- On the nonzero outer-coordinate stratum, the full rational unit has only
its scalar and e₆ coordinates. The zero outer-coordinate cases stay separate. -/
theorem slice_rational_generic_support (b a : Fin 8 → ℚ)
    (hk : V156.SliceKernel b a) (hu : V138.FieldUnit a) (hrs : b 0*b 2≠0) :
    a 1=0 ∧ a 7=0 := by
  have h0 := pure_fieldUnit_scalar_ne_zero a hk.1 hu
  have h7 : a 7=0 := by
    have he : a 7*(b 0*b 2)=0 := by nlinarith [hk.2]
    exact (mul_eq_zero.mp he).resolve_right hrs
  have hc := ((V156.slice_fieldUnit_iff b a hk).mp hu).2
  have h01 : a 0*a 1=0 := by simpa [h7] using hc
  exact ⟨(mul_eq_zero.mp h01).resolve_left h0,h7⟩

end DesertOctavian.V157
