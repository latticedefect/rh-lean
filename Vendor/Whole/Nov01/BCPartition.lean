-- VENDORED from intake/raw/plans_2026-11-01/bostconnes/BCPartition.lean@19e73a2e (whole file, sealed as it is; source sha256 8fb40fd27884cddb0934ccdabb05317105ae127fe575c3c56c2daddbd5188946): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.PSeries

/-!
# Bost–Connes partition function: what is reachable without operator algebras (2026-11-01)

The Bost–Connes system lives on `ℓ²(ℕ^×)` with `H e_n = log n · e_n`.  Mathlib has no KMS states, but every statement about the
*partition function* `Z(β) = Tr e^{-βH} = Σ_{n ≥ 1} e^{-β log n}` is a statement about a series, and those are here.

* `bcZ_summable_iff` : `e^{-βH}` is trace class iff `β > 1` (the trace-class threshold = where KMS states exist).
* `bcZ_eq_zeta` : for `β > 1`, `Z(β) = ζ(β)`.
* `bcZ_tendsto_atTop` : `Z(β) → ∞` as `β ↓ 1` (the pole; `(β-1) Z(β) → 1` is Mathlib's residue).
* `bc_local_factor` / `bcEuler` : the free (bosonic) primon gas, `Z = ∏ (1 - p^{-β})^{-1}`.
* `fermiGas_tendsto` : the spin-1/2 gas of Tom's ferromagnet at `J = 0`: `∏_{p<N} (1 + p^{-s}) → ζ(s)/ζ(2s)`.
* `primes_gas_summable_iff` : the one-species-per-prime fugacity series `Σ_p p^{-σ}` converges iff `σ > 1`.
-/

open Filter Topology Nat Complex

namespace RH.BostConnes

noncomputable section

/-- The Bost–Connes Boltzmann weight of the level `e_{n+1}` (energy `log (n+1)`): `e^{-β log (n+1)}`. -/
def bcWeight (β : ℝ) (n : ℕ) : ℝ := Real.exp (-β * Real.log ((n : ℝ) + 1))

/-- The partition function `Z(β) = Σ_{n ≥ 1} e^{-β log n} = Tr e^{-βH}`. -/
def bcZ (β : ℝ) : ℝ := ∑' n : ℕ, bcWeight β n

lemma bcWeight_eq (β : ℝ) (n : ℕ) : bcWeight β n = 1 / ((n : ℝ) + 1) ^ β := by
  unfold bcWeight
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.rpow_def_of_pos hn, one_div, ← Real.exp_neg]
  congr 1
  ring

/-- **Trace-class threshold.** `e^{-βH}` is trace class on `ℓ²(ℕ)` iff `β > 1`. -/
theorem bcZ_summable_iff (β : ℝ) : Summable (bcWeight β) ↔ 1 < β := by
  have h : (fun n : ℕ => bcWeight β n) = fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ β)⁻¹ := by
    funext n; rw [bcWeight_eq]; push_cast; simp
  have h' : bcWeight β = fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ β)⁻¹ := h
  rw [h', summable_nat_add_iff 1 (f := fun n : ℕ => ((n : ℝ) ^ β)⁻¹)]
  exact Real.summable_nat_rpow_inv

/-- At the critical point `β = 1` (and below) the trace diverges: no Gibbs state. -/
theorem not_summable_of_le_one {β : ℝ} (h : β ≤ 1) : ¬ Summable (bcWeight β) :=
  fun hs => absurd ((bcZ_summable_iff β).1 hs) (not_lt.2 h)

/-- `Z(β) = ζ(β)` for `β > 1`: the partition function of Bost–Connes is Riemann's zeta. -/
theorem bcZ_eq_zeta {β : ℝ} (hβ : 1 < β) : ((bcZ β : ℝ) : ℂ) = riemannZeta (β : ℂ) := by
  have hre : 1 < (β : ℂ).re := by simpa using hβ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, bcZ, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [bcWeight_eq]
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_cpow (by positivity)]

/-- `Z(β) = Σ 1/n^β` in Mathlib's real `rpow` form (the `n = 0` term is `0`). -/
lemma bcZ_eq_tsum_nat {β : ℝ} (hβ : 1 < β) : bcZ β = ∑' n : ℕ, 1 / (n : ℝ) ^ β := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ β) := Real.summable_one_div_nat_rpow.2 hβ
  rw [Summable.tsum_eq_zero_add hs]
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ β = 0 := by
    simp [Real.zero_rpow (by linarith : β ≠ 0)]
  rw [h0, zero_add, bcZ]
  refine tsum_congr fun n => ?_
  rw [bcWeight_eq]
  push_cast
  rfl

/-- **The transition at `β = 1`: the pole.** `Z(β) → +∞` as `β ↓ 1`; the rate is exactly `1/(β-1)`
(Mathlib's residue `(β-1) ζ(β) → 1`). -/
theorem bcZ_residue : Tendsto (fun β : ℝ => (β - 1) * bcZ β) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_sub_mul_tsum_nat_rpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [bcZ_eq_tsum_nat hβ]

theorem bcZ_tendsto_atTop : Tendsto bcZ (𝓝[>] 1) atTop := by
  have h1 : Tendsto (fun β : ℝ => (β - 1)⁻¹) (𝓝[>] 1) atTop := by
    have : Tendsto (fun β : ℝ => β - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun β : ℝ => β - 1) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_id.sub continuous_const).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with β hβ
        simpa using hβ
    exact tendsto_inv_nhdsGT_zero.comp this
  have h2 := h1.atTop_mul_pos (zero_lt_one) bcZ_residue
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have : (β - 1) ≠ 0 := by have : (1:ℝ) < β := hβ; linarith
  field_simp

/-- The local (one-prime) factor: a single bosonic mode of energy `log p`, `Σ_k p^{-kβ} = (1 - p^{-β})⁻¹`. -/
theorem bc_local_factor {β : ℝ} (hβ : 0 < β) {p : ℕ} (hp : 2 ≤ p) :
    ∑' k : ℕ, Real.exp (-β * ((k : ℝ) * Real.log p)) = (1 - Real.exp (-β * Real.log p))⁻¹ := by
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hr : Real.exp (-β * Real.log p) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have : ∀ k : ℕ, Real.exp (-β * ((k : ℝ) * Real.log p)) = (Real.exp (-β * Real.log p)) ^ k := by
    intro k; rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [this]
  exact tsum_geometric_of_lt_one (Real.exp_pos _).le hr

/-- **The free primon gas.** The partition function is the Euler product: `∏_{p < N} (1 - p^{-s})⁻¹ → ζ(s)` for `Re s > 1`. -/
theorem bcEuler {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∏ p ∈ primesBelow N, (1 - (p : ℂ) ^ (-s))⁻¹) atTop (𝓝 (riemannZeta s)) :=
  riemannZeta_eulerProduct hs

/-- The fermionic (spin-1/2, hard-core) gas on the primes: `(1 + x)` is `(1 - x)⁻¹ / (1 - x²)⁻¹`. -/
lemma one_add_eq_div {x : ℂ} (hx : ‖x‖ < 1) :
    1 + x = (1 - x)⁻¹ / (1 - x ^ 2)⁻¹ := by
  have h1 : (1 - x) ≠ 0 := fun h => by
    have : x = 1 := by linear_combination -h
    simp [this] at hx
  have h2 : (1 - x ^ 2) ≠ 0 := fun h => by
    have : x ^ 2 = 1 := by linear_combination -h
    have : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, this]; simp
    nlinarith [norm_nonneg x]
  field_simp
  ring

lemma norm_prime_cpow_lt_one {s : ℂ} (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  simp only [Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- **Tom's `J = 0` gas, thermodynamic limit.** `∏_{p<N} (1 + p^{-s}) → ζ(s)/ζ(2s)` for `Re s > 1`. -/
theorem fermiGas_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∏ p ∈ primesBelow N, (1 + (p : ℂ) ^ (-s))) atTop
      (𝓝 (riemannZeta s / riemannZeta (2 * s))) := by
  have h2 : 1 < (2 * s).re := by simp; linarith
  have hA := riemannZeta_eulerProduct hs
  have hB := riemannZeta_eulerProduct h2
  have hz : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2
  have := hA.div hB hz
  refine this.congr fun N => ?_
  simp only [Pi.div_apply]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := (mem_primesBelow.1 hp).2
  have hx := norm_prime_cpow_lt_one hs hpp
  rw [one_add_eq_div hx]
  congr 3
  rw [show -(2 * s) = (-s) * (2 : ℕ) by push_cast; ring, Complex.cpow_mul_nat]

/-- The fugacity series `Σ_p p^{-σ}` converges iff `σ > 1`: the thermodynamic limit of the primon gas exists
exactly above the Bost–Connes transition. -/
theorem primes_gas_summable_iff (σ : ℝ) :
    Summable (fun p : Nat.Primes => (p : ℝ) ^ (-σ)) ↔ 1 < σ := by
  rw [Nat.Primes.summable_rpow]; constructor <;> intro h <;> linarith

end

end RH.BostConnes
