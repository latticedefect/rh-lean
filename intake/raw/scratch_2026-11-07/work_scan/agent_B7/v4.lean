import Scan.plans_2026_11_01.bostconnes.BCPartition
import Scan.plans_2026_11_01.bostconnes.BCGNS
open Filter Topology Nat Complex RH.BostConnes
example {s : ℂ} (h : 1 < s.re) : Tendsto (fun N => ∏ p ∈ Nat.primesBelow N, (1 - (p:ℂ) ^ (-s))⁻¹) atTop (nhds (riemannZeta s)) := riemannZeta_eulerProduct h
example {s : ℂ} (h : 1 < s.re) : Tendsto (fun N => ∏ p ∈ Nat.primesBelow N, (1 - (p:ℂ) ^ (-s))⁻¹) atTop (nhds (riemannZeta s)) := bcEuler h
example (σ : ℝ) : (Summable fun p : Nat.Primes => ((p:ℕ):ℝ) ^ (-σ)) ↔ 1 < σ := by
  rw [Nat.Primes.summable_rpow]; constructor <;> intro h <;> linarith
example (σ : ℝ) : (Summable fun p : Nat.Primes => ((p:ℕ):ℝ) ^ (-σ)) ↔ 1 < σ := primes_gas_summable_iff σ
