import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Bochner_exists_measure_of_tendsto_charFun -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)

open MeasureTheory Filter
open scoped Topology

theorem solution
    (μ : ℕ → Measure ℝ) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (g : ℝ → ℂ) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, Filter.Tendsto (fun n => charFun (μ n) t) Filter.atTop (nhds (g t))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t : ℝ, charFun ν t = g t := by
  have _hμ : ∀ n, IsProbabilityMeasure (μ n) := hμ
  -- the sequence, packaged as probability measures
  set P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ n, hμ n⟩ with hP
  have hPcoe : ∀ n, ((P n : Measure ℝ)) = μ n := fun n => rfl
  -- tightness from the convergence of characteristic functions
  have htight : IsTightMeasureSet (Set.range μ) :=
    isTightMeasureSet_of_tendsto_charFun hg h
  have hset : {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range P} = Set.range μ := by
    ext m
    constructor
    · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨P n, ⟨n, rfl⟩, rfl⟩
  -- Prokhorov: the closure is compact
  have hcompact : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [hset]; exact htight)
  -- extract a weakly convergent subsequence
  obtain ⟨P₀, -, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq (x := P) (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨(P₀ : Measure ℝ), P₀.2, fun t => ?_⟩
  -- along the subsequence the characteristic functions converge both ways
  have h1 : Tendsto (fun k => charFun ((P (φ k) : Measure ℝ)) t) atTop
      (𝓝 (charFun (P₀ : Measure ℝ) t)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim) t
  have h2 : Tendsto (fun k => charFun ((P (φ k) : Measure ℝ)) t) atTop (𝓝 (g t)) := by
    simpa [hPcoe, Function.comp_def] using (h t).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h1 h2
