import ContentScale

namespace DesertOctavian.V211

/-- Original coefficient-content descent retains every prime and the norm-one endpoint. -/
theorem content_exists (p e : ℕ) (hp : p.Prime) (c : VecZ)
    (hc : latticeN c = (p : ℤ) ^ e) :
    ∃ r d, 2 * r ≤ e ∧ PPrimitive p d ∧ c = (p : ℤ) ^ r • d ∧
      latticeN d = (p : ℤ) ^ (e - 2 * r) := by
  classical
  induction e using Nat.strong_induction_on generalizing c with
  | h e ih =>
    by_cases hprim : PPrimitive p c
    · exact ⟨0, c, by omega, hprim, by simp, by simpa using hc⟩
    have hall : ∀ k, (p : ℤ) ∣ c k := by simpa [PPrimitive] using hprim
    choose d hd using hall
    have hcd : c = (p : ℤ) • d := by
      funext k
      exact hd k
    have hn : (p : ℤ) ^ 2 * latticeN d = (p : ℤ) ^ e := by
      simpa only [hcd, latticeN_zsmul] using hc
    have hdiv : p ^ 2 ∣ p ^ e := by
      exact_mod_cast (show (p : ℤ) ^ 2 ∣ (p : ℤ) ^ e from ⟨latticeN d, hn.symm⟩)
    have htwo : 2 ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdiv
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hrem : latticeN d = (p : ℤ) ^ (e - 2) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hpz)
      calc
        (p : ℤ) ^ 2 * latticeN d = (p : ℤ) ^ e := hn
        _ = (p : ℤ) ^ 2 * (p : ℤ) ^ (e - 2) := by
          rw [← pow_add]
          congr 1
          omega
    obtain ⟨r, f, hr, hf, hdf, hnf⟩ := ih (e - 2) (by omega) d hrem
    refine ⟨r + 1, f, by omega, hf, ?_, ?_⟩
    · rw [hcd, hdf, smul_smul, ← pow_succ']
    · convert hnf using 1
      congr 1
      omega

/-- Primitive original coefficients determine the removed power and the residual vector. -/
theorem content_unique (p : ℕ) (hp : p.Prime) (r s : ℕ) (d f : VecZ)
    (hd : PPrimitive p d) (hf : PPrimitive p f)
    (h : (p : ℤ) ^ r • d = (p : ℤ) ^ s • f) : r = s ∧ d = f := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hle : ∀ (a b : ℕ) (u v : VecZ), PPrimitive p u →
      (p : ℤ) ^ a • u = (p : ℤ) ^ b • v → b ≤ a := by
    intro a b u v hu huv
    by_contra hba
    have hab : a < b := by omega
    obtain ⟨k, hk⟩ := hu
    apply hk
    have hk_eq := congrFun huv k
    simp only [Pi.smul_apply, smul_eq_mul] at hk_eq
    have hcancel : u k = (p : ℤ) ^ (b - a) * v k := by
      apply mul_left_cancel₀ (pow_ne_zero a hpz)
      calc
        (p : ℤ) ^ a * u k = (p : ℤ) ^ b * v k := hk_eq
        _ = (p : ℤ) ^ a * ((p : ℤ) ^ (b - a) * v k) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : a ≤ b)]
    rw [hcancel]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b - a ≠ 0)) _
  have hrs : r = s := Nat.le_antisymm (hle s r f d hf h.symm) (hle r s d f hd h)
  refine ⟨hrs, ?_⟩
  subst s
  funext k
  have hk := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact mul_left_cancel₀ (pow_ne_zero r hpz) hk

end DesertOctavian.V211
