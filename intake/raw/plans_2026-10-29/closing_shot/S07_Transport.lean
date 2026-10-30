/-- **Positivity transport (Route 1).** A norm limit of self-adjoint operators that are each `≥ 1/4` is self-adjoint
and `≥ 1/4`. -/
theorem transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (Alim : E →L[ℂ] E) (hlim : Filter.Tendsto A Filter.atTop (nhds Alim))
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hpos : ∀ n v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A n v⟫_ℂ).re) :
    IsSelfAdjoint Alim ∧ ∀ v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, Alim v⟫_ℂ).re := by
  constructor
  · have hclosed : IsClosed {B : E →L[ℂ] E | IsSelfAdjoint B} := isClosed_eq continuous_star continuous_id
    exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hsa)
  · intro v
    have hc : Continuous fun B : E →L[ℂ] E => (⟪v, B v⟫_ℂ).re :=
      Complex.continuous_re.comp (continuous_const.inner ((ContinuousLinearMap.apply ℂ E v).continuous))
    exact ge_of_tendsto (hc.continuousAt.tendsto.comp hlim) (Filter.Eventually.of_forall fun n => hpos n v)

/-- **Route 1 closes the leaf, given the limit realises the zeros.** Level operators: self-adjoint, `≥ 1/4` (the graph's
RH at each level), converging in norm; if the limit has every zero of ζ right of the line as an eigenvalue `ρ(1 − ρ)`,
then `riemannZeta s ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (Alim : E →L[ℂ] E) (hlim : Filter.Tendsto A Filter.atTop (nhds Alim))
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hpos : ∀ n v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A n v⟫_ℂ).re)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ Alim v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  let ⟨hA, hP⟩ := transport A Alim hlim hsa hpos
  zeta_ne_zero_of_HSP Alim hA hP hspec s hs

end RH.Shot
