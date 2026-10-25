import OAI.Bridge.BrandtProbe
import OAI.Bridge.HalfFill

/-!
# Work package O1: the contract from the two clauses (statements fixed; proofs to fill)

Glue between `BrandtProbe.ProbeClauses` and OpenAI's contract. `HalfFill.contract_of_probePair` already fills the mask
and Euler clauses with `χ = η`, `H = 1`; `ForceHalf.beta_le_of_probe_at` is everything after the contract. Nothing here
is an "RH from X" spine: the boundary `θ` is a parameter, to be set by the measured exponents of the Brandt probe.

Items (LIVE_PROOF §7.10, O1.1–O1.4):
* `probePair_of_clauses`: clauses for every primitive `η` ⇒ `HalfFill.ProbePairAt θ c ω σ`.
* `beta_le_of_clauses`: the clauses, with OpenAI's quantifier pattern on `ω, σ`, give `β ≤ θ`.
* `rows_short_sum_of_sieve`: `RowSieve` ⇒ a bound on `Σ_r ‖shortSum‖` by Cauchy–Schwarz over the rows.
* `rows_pairing_total`: summed over the rows, the photon term survives only through the principal row.
-/

namespace OAI

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace Bridge.BrandtProbe
open Bridge.BrandtTower Bridge.ForceHalf Bridge.HalfFill SevenEighths SevenEighths.HeckeFamily
  SevenEighths.HeckeSignal

variable {p : ℕ} {B : BrandtTower p} {η : Character}

/-- **O1.1** Clauses for every primitive target give OpenAI's probe pair (`H = 1`, `χ = η`). -/
theorem probePair_of_clauses {θ c ω σ : ℝ}
    (h : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
      ∃ J : ℝ → ℂ, ProbeClauses θ c ω σ η (fun _ => (1 : ℂ)) J) :
    ProbePairAt θ c ω σ := by
  intro η hη
  obtain ⟨J, hJ⟩ := h η hη
  exact ⟨J, hJ.low, hJ.high⟩

/-- **O1.2** Everything after the clauses: `β ≤ θ`, for every `½ ≤ θ ≤ 41999/48000`. -/
theorem beta_le_of_clauses {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999/48000)
    (h : θ < HeckeZeroSupremum.beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < HeckeZeroSupremum.beta - θ ∧ 0 < σ ∧
      ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
        ∃ J : ℝ → ℂ, ProbeClauses θ c ω σ η (fun _ => (1 : ℂ)) J) :
    HeckeZeroSupremum.beta ≤ θ := by
  by_contra hlt
  rw [not_le] at hlt
  have hU : UniformCommonProbeAt θ c := by
    intro hb
    obtain ⟨ω, σ, h1, h2, h3, h4⟩ := h hb
    exact ⟨ω, σ, h1, h2, h3, contract_of_probePair (probePair_of_clauses h4)⟩
  exact absurd (beta_le_of_probe_at hθ0 hθ hU) (not_le.2 hlt)

/-- **O1.3** The sieve bounds the sum of the short sums (Cauchy–Schwarz over the rows). -/
theorem rows_short_sum_of_sieve (F : RowFamily B η) {C ε : ℝ} (hs : RowSieve F C ε) (K : ℕ) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      Real.sqrt ((Fintype.card F.R : ℝ) *
        (C * ((p : ℝ) + K) ^ (1 + ε) * (∑ n ∈ Finset.Ico 1 K, ‖a n‖ ^ 2) * ∑ r, F.cuspMass r ^ 2)) := by
  have hnn : 0 ≤ ∑ r, ‖F.shortSum r a K‖ ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hcs : (∑ r, ‖F.shortSum r a K‖) ^ 2 ≤ (Fintype.card F.R : ℝ) * ∑ r, ‖F.shortSum r a K‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset F.R) (fun _ => (1 : ℝ)) (fun r => ‖F.shortSum r a K‖)
    simpa [mul_comm] using this
  have h0 : 0 ≤ ∑ r, ‖F.shortSum r a K‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
  apply Real.le_sqrt_of_sq_le
  calc (∑ r, ‖F.shortSum r a K‖) ^ 2 ≤ (Fintype.card F.R : ℝ) * ∑ r, ‖F.shortSum r a K‖ ^ 2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs K a) (Nat.cast_nonneg _)

/-- **O1.4** Summed over the rows, the photon enters only through the principal row. -/
theorem rows_pairing_total (F : RowFamily B η) (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p)
    (hnp : ∀ r, r ≠ F.principal → (F.rowChar r).residue ≠ 1) :
    ∑ r, B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r) =
      ((sigma n * ‖B.ip (photon B.H) (F.rowVec F.principal)‖ ^ 2 / B.mass : ℝ) : ℂ) +
        ∑ r, B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r) := by
  have h1 : ∀ r, B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r) =
      ((sigma n * ‖B.ip (photon B.H) (F.rowVec r)‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r) := fun r => B.ip_mulVec_split hH n hn (F.rowVec r)
  rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single F.principal]
  · intro r _ hr
    rw [F.photon_free r (hnp r hr)]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end Bridge.BrandtProbe

end

end OAI

#print axioms OAI.Bridge.BrandtProbe.probePair_of_clauses
#print axioms OAI.Bridge.BrandtProbe.beta_le_of_clauses
#print axioms OAI.Bridge.BrandtProbe.rows_short_sum_of_sieve
#print axioms OAI.Bridge.BrandtProbe.rows_pairing_total
