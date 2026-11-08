import NegativeRankOne
import NegativeAxis
import NegativeFactors

namespace DesertOctavian.V148
open V134 V138 V146 V147

/-- Every admitted rational negative-epsilon operator in the nonzero balanced full4
domain has rational ordered factors with equal positive physical norms.
The original multiplier, both Galois labels, and the literal operator are retained. -/
theorem negative_balanced_rational_factors (d k : Bool) (s u t w : ℚ)
    (a : Fin 8 → ℚ) (hb : s^2+t^2=2*(u^2+w^2))
    (hn : quaternion s u t w ≠ 0) (hu : FieldUnit a)
    (hk : ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) :
    ∃ I J : Fin 8 → ℚ, I≠0 ∧ 0<normSq I ∧ normSq J=normSq I ∧
      ∀ v, (normSq I)⁻¹ • star J (star I v)=
        negativeOperator d k (quaternion s u t w) a v := by
  have hU := rational_balanced_U_ne_zero s u t w hb hn
  cases k
  · by_cases hs : s=0
    · subst s
      have hb' : t^2=2*(u^2+w^2) := by simpa using hb
      have ht : t≠0 := by
        intro ht
        apply hU
        rw [ht] at hb'
        nlinarith
      cases d
      · obtain ⟨I,J,hi,_,hp,hj,hv⟩ :=
          negative_B5_rational_factor_exists false t u w a hb' ht hu hk
        exact ⟨I,J,hi,hp,hj,hv⟩
      · simpa [rankOuter] using
          negative_rank_rational_factors true false t u w a hb' ht hu hk
    · by_cases ht : t=0
      · subst t
        have hb' : s^2=2*(u^2+w^2) := by simpa using hb
        cases d
        · simpa [rankOuter] using
            negative_rank_rational_factors false false s u w a hb' hs hu hk
        · obtain ⟨I,J,hi,_,hp,hj,hv⟩ :=
            negative_B5_rational_factor_exists true s u w a hb' hs hu hk
          exact ⟨I,J,hi,hp,hj,hv⟩
      · obtain ⟨b,c,z,_,_,hi,hj,hv⟩ :=
          negative_actual_factorization d s u t w a hb hU hs ht hu hk
        have hp : 0<s^2+t^2 :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg t)
        refine ⟨negativeI d b s t,negativeJ d b c z,?_,by rwa [hi],hj.trans hi.symm,hv⟩
        intro hz
        have hnz : normSq (negativeI d b s t)=0 := by rw [hz]; simp [normSq]
        linarith
  · have had := (negative_rational_admission_iff d true s u t w hb hn).mp ⟨a,hu,hk⟩
    cases d
    · have ht : t=0 := by simpa using had
      subst t
      have hb' : s^2=2*(u^2+w^2) := by simpa using hb
      have hs : s≠0 := by
        intro hs
        apply hU
        rw [hs] at hb'
        nlinarith
      simpa [rankOuter] using
        negative_rank_rational_factors false true s u w a hb' hs hu hk
    · have hs : s=0 := by simpa using had
      subst s
      have hb' : t^2=2*(u^2+w^2) := by simpa using hb
      have ht : t≠0 := by
        intro ht
        apply hU
        rw [ht] at hb'
        nlinarith
      simpa [rankOuter] using
        negative_rank_rational_factors true true t u w a hb' ht hu hk

/-- Both ordered factors are nonzero. Positivity is the physical norm, not a
field-norm condition or a statement about an averaged reader. -/
theorem negative_balanced_rational_factors_nonzero (d k : Bool) (s u t w : ℚ)
    (a : Fin 8 → ℚ) (hb : s^2+t^2=2*(u^2+w^2))
    (hn : quaternion s u t w ≠ 0) (hu : FieldUnit a)
    (hk : ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) :
    ∃ I J : Fin 8 → ℚ, I≠0 ∧ J≠0 ∧ 0<normSq I ∧ normSq J=normSq I ∧
      ∀ v, (normSq I)⁻¹ • star J (star I v)=
        negativeOperator d k (quaternion s u t w) a v := by
  obtain ⟨I,J,hi,hp,he,hv⟩ := negative_balanced_rational_factors d k s u t w a hb hn hu hk
  refine ⟨I,J,hi,?_,hp,he,hv⟩
  intro hj
  have hz : normSq J=0 := by rw [hj]; simp [normSq]
  linarith

end DesertOctavian.V148
