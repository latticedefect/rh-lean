import ContentShell
import PositiveShell

/-! V212 actual content-coprime whole-profile obstruction.
Every original index of the complete shell `ShellIndex (p ^ e)` is decomposed by
V211 content descent into a removed square power `p ^ r` and a p-primitive original
residual coefficient vector of norm `p ^ (e - 2 * r)`. When the residual exponent is
positive, V210 primitive coprime full-profile confinement applies to the residual
shell index; the literal physical k/12 lift of the original index is the real
multiple `(p : ℝ) ^ r` of the residual lift, and the V206 support condition is a
set of coordinate zeros. The residual norm-one layer (exponent zero) is retained as
an explicit alternative. No primitivity premise is placed on the original index and
no primitivity or prime-power premise is placed on the partner index. -/
namespace DesertOctavian.V212
noncomputable section

/-- The V206 known-plane support condition consists only of coordinate zeros, so it
is preserved by every real scalar (including zero and negative scalars). -/
theorem knownPlane_smul (a : ℝ) (x : VecR) (hx : V206.knownPlane x) :
    V206.knownPlane (a • x) := by
  have hz : ∀ k, x k = 0 → (a • x) k = 0 := by
    intro k hk
    rw [Pi.smul_apply, hk, smul_zero]
  unfold V206.knownPlane V206.inA V206.inB at hx ⊢
  rcases hx with ⟨⟨h1, h2, h4, h5⟩, ⟨h0, h7⟩ | ⟨h3, h6⟩⟩ |
      ⟨⟨h0, h3, h6, h7⟩, ⟨h1, h5⟩ | ⟨h2, h4⟩⟩
  · exact Or.inl ⟨⟨hz 1 h1, hz 2 h2, hz 4 h4, hz 5 h5⟩, Or.inl ⟨hz 0 h0, hz 7 h7⟩⟩
  · exact Or.inl ⟨⟨hz 1 h1, hz 2 h2, hz 4 h4, hz 5 h5⟩, Or.inr ⟨hz 3 h3, hz 6 h6⟩⟩
  · exact Or.inr ⟨⟨hz 0 h0, hz 3 h3, hz 6 h6, hz 7 h7⟩, Or.inl ⟨hz 1 h1, hz 5 h5⟩⟩
  · exact Or.inr ⟨⟨hz 0 h0, hz 3 h3, hz 6 h6, hz 7 h7⟩, Or.inr ⟨hz 2 h2, hz 4 h4⟩⟩

/-- A prime other than 2 and 3 is at least 5. -/
theorem five_le_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by
    rintro rfl
    have h := hp.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩
    omega
  omega

/-- Every positive power of such a prime is at least 5. -/
theorem five_le_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hk : 1 ≤ k) : 5 ≤ p ^ k :=
  calc
    5 ≤ p := five_le_prime p hp hp2 hp3
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk

/-- Coprimality with the original norm descends to every smaller residual norm. -/
theorem coprime_residual (p e k m : ℕ) (hk : k ≤ e) (hcop : Nat.Coprime (p ^ e) m) :
    Nat.Coprime (p ^ k) m :=
  Nat.Coprime.coprime_dvd_left (pow_dvd_pow p hk) hcop

/-- Whole-sphere profile equality transfers from an original content-decomposed index
to its residual index, with the same partner and the same ClockSphere quantifier. -/
theorem residual_profile (p e m : ℕ) (hp : p.Prime) (hm : 1 ≤ m)
    (z : V211.ContentIndex p e) (j : ShellIndex m)
    (h : ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (p ^ e) (V211.primePower_one_le p hp e)
        (V211.contentShellEquiv p e hp z) y) =
      sphereFieldNorm (V158.shellMap m hm j y)) :
    ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (p ^ (e - 2 * z.1.val))
        (V211.primePower_one_le p hp _) (V211.residualShell p e z) y) =
      sphereFieldNorm (V158.shellMap m hm j y) := by
  intro y
  exact (V211.content_profile p e hp z y).symm.trans (h y)

/-- The residual norm-one layer as an actual `ShellIndex 1` element, built directly
from the original residual coefficient vector; membership comes from
`latticeN = p ^ 0 = 1`, not from a type cast. -/
def unitResidual (p e : ℕ) (z : V211.ContentIndex p e) (hk : e - 2 * z.1.val = 0) :
    ShellIndex 1 :=
  V171.coefficientShellEquiv 1
    ⟨z.2.val.val, by
      have hpow : ((p ^ (e - 2 * z.1.val) : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by
        simp [hk]
      exact z.2.val.property.trans hpow⟩

@[simp] theorem unitResidual_val (p e : ℕ) (z : V211.ContentIndex p e)
    (hk : e - 2 * z.1.val = 0) :
    (unitResidual p e z hk).val = latticeVec z.2.val.val := rfl

/-- In the norm-one residual layer the original index is the literal integer multiple
`(p : ℤ) ^ r` of the unit residual index. -/
theorem assemble_unitResidual (p e : ℕ) (z : V211.ContentIndex p e)
    (hk : e - 2 * z.1.val = 0) :
    (V211.assemble p e z).val = (p : ℤ) ^ z.1.val • (unitResidual p e z hk).val := by
  rw [V211.assemble_val, unitResidual_val]
  exact V211.latticeVec_zsmul ((p : ℤ) ^ z.1.val) z.2.val.val

/-- Main V212 endpoint. For a prime `p ≠ 2, 3`, every exponent `e` (including 0),
every partner norm `m ≥ 1` coprime to `p ^ e`, every original index
`i : ShellIndex (p ^ e)` and every partner index `j : ShellIndex m` with equal
whole-sphere field-norm profiles, either the physical lift of `i` lies in a V206
known plane, or `e` is even and `i` is `(p : ℤ) ^ (e / 2)` times an element of the
norm-one shell. -/
theorem actual_content_coprime_profile_obstruction
    (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p ^ e) m)
    (i : ShellIndex (p ^ e)) (j : ShellIndex m)
    (h : ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (p ^ e) (V211.primePower_one_le p hp e) i y) =
      sphereFieldNorm (V158.shellMap m hm j y)) :
    V206.knownPlane (physicalVec i.val) ∨
      (Even e ∧ ∃ u : ShellIndex 1, i.val = (p : ℤ) ^ (e / 2) • u.val) := by
  obtain ⟨z, rfl⟩ := (V211.contentShellEquiv p e hp).surjective i
  have hres := residual_profile p e m hp hm z j h
  have hbound := V211.contentExponent_bound e z.1
  by_cases hk : e - 2 * z.1.val = 0
  · right
    have hr : e / 2 = z.1.val := by omega
    refine ⟨⟨z.1.val, by omega⟩, unitResidual p e z hk, ?_⟩
    have hpow : (p : ℤ) ^ (e / 2) = (p : ℤ) ^ z.1.val := congrArg (fun n => (p : ℤ) ^ n) hr
    rw [hpow, V211.contentShellEquiv_apply]
    exact assemble_unitResidual p e z hk
  · left
    have hk1 : 1 ≤ e - 2 * z.1.val := by omega
    have hplane := V210.actual_profile_primitive_coprime_obstruction p (e - 2 * z.1.val) m
      hp hp2 hp3 (five_le_prime_pow p _ hp hp2 hp3 hk1) hm
      (coprime_residual p e _ m (by omega) hcop)
      (V211.residualShell p e z) j z.2.val.val rfl z.2.property hres
    rw [V211.contentShellEquiv_apply, V211.assemble_physical]
    exact knownPlane_smul _ _ hplane

/-- Odd-exponent corollary: the norm-one alternative is impossible, so the physical lift
of every profile-matched original index lies in a V206 known plane. -/
theorem actual_content_coprime_odd_profile_obstruction
    (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (he : Odd e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p ^ e) m)
    (i : ShellIndex (p ^ e)) (j : ShellIndex m)
    (h : ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (p ^ e) (V211.primePower_one_le p hp e) i y) =
      sphereFieldNorm (V158.shellMap m hm j y)) :
    V206.knownPlane (physicalVec i.val) := by
  rcases actual_content_coprime_profile_obstruction p e m hp hp2 hp3 hm hcop i j h with
    hplane | ⟨heven, _⟩
  · exact hplane
  · obtain ⟨r, hr⟩ := heven
    obtain ⟨s, hs⟩ := he
    omega

end
end DesertOctavian.V212
