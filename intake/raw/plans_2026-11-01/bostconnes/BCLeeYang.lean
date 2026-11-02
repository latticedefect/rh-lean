import Plans.Nov01.Ruelle.PrimonFerromagnet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Bost–Connes `β` against the Lee–Yang normalisation of the primon ferromagnet (2026-11-01)

Compile (ruelle build on the path, as `doors/door3/LEDGER.md`):
`lake env sh -c "LEAN_PATH=\$LEAN_PATH:.lake/ruelle/build lean intake/raw/plans_2026-11-01/bostconnes/BCLeeYang.lean"`.

Stands on the ported `RHClose.PrimonFerromagnet` (`primeFugacity`, `primonZ`, `primonZ_zero_re`, `primonZ_zero_coupling`)
and on `BCPartition.lean` (restated here where one line is needed so this file imports only the ruelle build).

The dictionary in one line: Tom's normalised fugacity is `ẑ_p = p^{1/2 - s}`; Bost–Connes' is `z_p = p^{-β}` with `β = Re s`
(and the dynamics `σ_t` turning `β` into `β + it`).  So `ẑ_p = z_p(β') ` at `β' = s - 1/2`: **the Lee–Yang circle `Re s = 1/2`
is the line `β' = 0` of the shifted Bost–Connes gas, and the Bost–Connes pole `β' = 1` is `Re s = 3/2`.**
-/

open Filter Topology Nat Complex RHClose.PrimonFerromagnet

namespace RH.BostConnes

noncomputable section

/-- The normalised prime fugacity is the Bost–Connes fugacity at the shifted inverse temperature `s - 1/2`. -/
theorem primeFugacity_eq_bc {n : ℕ} (p : Fin n → ℝ) (s : ℂ) (i : Fin n) :
    primeFugacity p s i = ((p i : ℝ) : ℂ) ^ (-(s - 1 / 2)) := by
  unfold primeFugacity
  congr 1
  ring

/-- The `J = 0` ferromagnet is the (fermionic) Bost–Connes primon gas at `β' = s - 1/2`. -/
theorem primonZ_zero_eq_bcFermi (n : ℕ) (β : ℝ) (p : Fin n → ℝ) (s : ℂ) :
    primonZ n (fun _ _ => 0) β p s = ∏ i, (1 + ((p i : ℝ) : ℂ) ^ (-(s - 1 / 2))) := by
  rw [primonZ_zero_coupling]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3
  ring

/-- Finite gas on an arbitrary finite set of primes, indexed through `Finset.equivFin`. -/
def primesOn (S : Finset ℕ) : Fin S.card → ℝ := fun i => (((S.equivFin.symm i : S) : ℕ) : ℝ)

theorem prod_primesOn (S : Finset ℕ) (f : ℝ → ℂ) :
    ∏ i : Fin S.card, f (primesOn S i) = ∏ q ∈ S, f (q : ℝ) := by
  unfold primesOn
  rw [← Finset.prod_coe_sort S (fun q : ℕ => f (q : ℝ))]
  exact Fintype.prod_equiv S.equivFin.symm _ _ (fun i => rfl)

/-- **Every ferromagnet on any finite set of primes is Lee–Yang on `Re s = 1/2`** (this is `primonZ_zero_re`, for a `Finset`). -/
theorem primeGas_zero_re (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (J : Fin S.card → Fin S.card → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i) (s : ℂ)
    (h : primonZ S.card J β (primesOn S) s = 0) : s.re = 1 / 2 := by
  refine primonZ_zero_re S.card J β hβ hJnn hJsymm (primesOn S) (fun i => ?_) s h
  have := (hS _ (S.equivFin.symm i).2).one_lt
  show (1 : ℝ) < (((S.equivFin.symm i : S) : ℕ) : ℝ)
  exact_mod_cast this

/-- **Thermodynamic limit of the free gas, in Tom's normalisation.** For `Re s > 3/2`:
`∏_{p<N} (1 + p^{1/2-s}) → ζ(s - 1/2) / ζ(2s - 1)`. -/
theorem fermiGas_tendsto_lee_yang {s : ℂ} (hs : 3 / 2 < s.re) :
    Tendsto (fun N : ℕ => ∏ p ∈ primesBelow N, (1 + (p : ℂ) ^ ((1 / 2 : ℂ) - s))) atTop
      (𝓝 (riemannZeta (s - 1 / 2) / riemannZeta (2 * s - 1))) := by
  have hs' : 1 < (s - 1 / 2).re := by simp; linarith
  have key : ∀ p : ℕ, (p : ℂ) ^ ((1 / 2 : ℂ) - s) = (p : ℂ) ^ (-(s - 1 / 2)) := fun p => by
    congr 1; ring
  simp_rw [key]
  have h2 : 2 * (s - 1 / 2) = 2 * s - 1 := by ring
  have := fermiGas_tendsto' hs'
  rwa [h2] at this
where
  fermiGas_tendsto' {s : ℂ} (hs : 1 < s.re) :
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
    have hx : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos]
      simp only [Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
    have h1 : (1 - (p : ℂ) ^ (-s)) ≠ 0 := fun h => by
      have : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
      rw [this] at hx; simp at hx
    have hsq : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [show -(2 * s) = (-s) * (2 : ℕ) by push_cast; ring, Complex.cpow_mul_nat]
    rw [hsq]
    have h2' : (1 - ((p : ℂ) ^ (-s)) ^ 2) ≠ 0 := fun h => by
      have : ((p : ℂ) ^ (-s)) ^ 2 = 1 := by linear_combination -h
      have : ‖(p : ℂ) ^ (-s)‖ ^ 2 = 1 := by rw [← norm_pow, this]; simp
      nlinarith [norm_nonneg ((p : ℂ) ^ (-s))]
    field_simp
    ring

/-- The limit is non-zero: consistent with `ruelle_core` (zero-free for `Re s > 1/2`), and the gas has no zero in
its region of absolute convergence. -/
theorem fermiGas_limit_ne_zero {s : ℂ} (hs : 3 / 2 < s.re) :
    riemannZeta (s - 1 / 2) / riemannZeta (2 * s - 1) ≠ 0 := by
  have h1 : 1 < (s - 1 / 2).re := by simp; linarith
  have h2 : 1 < (2 * s - 1).re := by simp; linarith
  exact div_ne_zero (riemannZeta_ne_zero_of_one_lt_re h1) (riemannZeta_ne_zero_of_one_lt_re h2)

/-- **Where the infinite primon gas stops existing, in Tom's normalisation.** The fugacity series `Σ_p ‖p^{1/2-σ}‖` converges
iff `σ > 3/2` (= Bost–Connes `β' > 1`).  Between `1/2 < σ ≤ 3/2` each finite volume is Lee–Yang zero-free but the limit gas
has no meaning as a trace. -/
theorem primon_fugacity_summable_iff (σ : ℝ) :
    Summable (fun p : Nat.Primes => (p : ℝ) ^ (1 / 2 - σ)) ↔ 3 / 2 < σ := by
  rw [Nat.Primes.summable_rpow]; constructor <;> intro h <;> linarith

end

end RH.BostConnes
