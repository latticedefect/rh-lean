-- VENDORED from intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean@ce2b80e2 (whole file, sealed as it is; source sha256 ef731de0f319aaf6f9fe025d89691566c838ca564a559ffea535c18510ae6637): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_LevyEnergy
import Theorems.Thm_RH_Thesis_LevyEnergy_weilForm_eq_ground_state
import Definitions.Def_RH_Golden_Chi5
import Definitions.Def_RH_PhotonSector_Leta0

/-!
# KnotsPrimes: Connes–Consani, "Knots, primes and class field theory" (Contemp. Math. 842, 2026)

Tom: "save the paper read it extract the math into lean and compare it with the proof we are workin gon".
Paper: `literature/papers/connes2026knotsprimes.pdf`, note `literature/papers/connes2026knotsprimes.md`.

What is extracted, by the paper's numbering:
* §A (Introduction, p. 106): the place `v` enters Weil's explicit formula through the trace of the kernel `δ(y − λx)`,
  `∫ δ(x − λx) dx = 1/|1 − λ|`. Real place (`trace_real`), the `p`-adic place (`padic_norm_one_sub`, `padic_halfTrace`),
  and the half-density trace on the periodic orbit `C_p` of length `log p` (`orbit_weight`). Tied to our sealed Weil form:
  `primeComb_eq_orbits` (the prime comb is the sum of the orbit terms), `levy_density_hasSum` (the sealed Lévy density
  `Σ_n 2e^{−(2n+½)u}` is the real-place trace summed over the sign group `{±1}`), `weilForm_eq_places` (the sealed
  ground-state identity written place by place).
* §B, the quadratic routes (`GoldenRH` on `ζ·L(χ₅)`, the photon door on `ζ·L(χ₋₃)`, `GRHchi4` on `ζ·L(χ₋₄)`): the
  paper's double cover for a quadratic `χ` has fibre `{±1}` and monodromy `χ(p)` at `C_p` (Thm 2.9). Its closed lifts on
  the `k`-th winding weigh `Λ(p^k)(1 + χ(p^k))/√(p^k)` (`fix_card_units`, `quadCover_weight`), the Dirichlet coefficients
  of `−(ζ·L(χ))′/(ζ·L(χ))` for `Re s > 1` (`LSeries_vonMangoldt_one_add_char`). The golden and photon instances are
  `chi5_monodromy`, `golden_logDeriv`, `chiNeg3_monodromy` and `photon_logDeriv`.
* §2: Def 2.1 and Lemma 2.2 (`coverSetoid`, `fiber_transitive`, `stabilizer_eq`, `free_iff` = (2.8)); Prop 2.4's arithmetic
  (`eq_zpow_of_unit_off`, `monodromy_unit`, `monodromy_injective`); Remark 2.13 (`eq_one_or_neg_one`); Thm 2.9 and 2.12(iv),
  the mapping torus and its components (`MappingTorus`, `connectedComponent_eq`, `card_components_mul_orderOf`), checked
  against the splitting of `p` in `ℚ(ζ_m)` (`primesOver_eq_components`); Cor 2.10 (`infinite_primes_nontrivial`).
* §4: the `S`-units (4.1) (`sUnit_eq_prod`); Lemma 4.1 (`factor_iff`); Lemma 4.6 (`crossMat_mul`, `diag_aU`); the
  hexagon step of §4.4, `K₀(A) ≅ ℤ³`, `K₁(A) ≅ ℤ²` from the stated `K`-groups of the strata (`hexagon`).
* §C, the golden orbit (Tom: "yes add it test it"): the half-density trace `√λ/|1 − λ|` of the Introduction's local trace
  equals `1` at `λ = φ⁻²`, and only there among `λ = μ⁻²`, `μ > 1` (`golden_halfTrace`, `golden_halfTrace_unique`); the same
  identity as Selberg's denominator `2 sinh(log φ) = 1` at length `2 log φ`, the determinant `−1` matrix `[[1,1],[1,0]]`
  (`golden_selberg`); its square `[[2,1],[1,1]]` has trace `φ² + φ⁻² = 3` (`golden_trace`), length `4 log φ` and Selberg
  denominator `√5` (`golden_selberg_sq`).

Not extracted (no Mathlib support at the pin): Prop 3.1 (Kronecker–Weber, `π₁ᵉᵗ(Spec ℤ_(p))ᵃᵇ`), Prop 4.2 and Thm 4.3 (the
sheaf on `Spec ℤ`), the `K`-groups of the strata themselves (Lemma 4.5), Prop 5.1 (dimension of `Y_S`), and the adelic
instances of Lemma 2.2 (the stabiliser `∏_{v ∈ Z(x)} ℤ_v^*` inside `𝔸_ℚ`), which here are stated for an abstract action.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean`.
-/

namespace RH.KnotsPrimes

open MeasureTheory NumberField
open scoped ArithmeticFunction

/-! ## §A. The local trace `1/|1 − λ|` at each place, and our Weil form -/

/-- The trace of `δ(y − λx)` at the real place, smeared: `∫ φ(x − λx) dx = |1 − λ|⁻¹ ∫ φ`. -/
theorem trace_real (φ : ℝ → ℝ) (l : ℝ) :
    ∫ x, φ (x - l * x) = |1 - l|⁻¹ * ∫ x, φ x := by
  have h : (fun x => φ (x - l * x)) = fun x => φ ((1 - l) * x) := by
    funext x; ring_nf
  rw [h, Measure.integral_comp_mul_left, abs_inv, smul_eq_mul]

/-- At a `p`-adic place, off the unit sphere: `|1 − u|_p = max(1, |u|_p)`. -/
theorem padic_norm_one_sub {p : ℕ} [Fact p.Prime] {u : ℚ_[p]} (hu : ‖u‖ ≠ 1) :
    ‖1 - u‖ = max 1 ‖u‖ := by
  have h : ‖(1 : ℚ_[p])‖ ≠ ‖-u‖ := by rw [norm_neg, norm_one]; exact hu.symm
  have := Padic.add_eq_max_of_ne h
  rwa [← sub_eq_add_neg, norm_one, norm_neg] at this

/-- The half-density trace on the shell `|u|_p = p^{−m}`, `m ≠ 0`: `|u|_p^{1/2} / |1 − u|_p = p^{−|m|/2}`. -/
theorem padic_halfTrace {p : ℕ} [hp : Fact p.Prime] {u : ℚ_[p]} {m : ℤ} (hm : m ≠ 0)
    (hu : ‖u‖ = (p : ℝ) ^ (-m)) :
    ‖u‖ ^ (1 / 2 : ℝ) / ‖1 - u‖ = (p : ℝ) ^ (-(|m| : ℝ) / 2) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hu' : ‖u‖ = (p : ℝ) ^ ((-m : ℤ) : ℝ) := by rw [hu, Real.rpow_intCast]
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hgt : 1 < ‖u‖ := by
      rw [hu]; exact one_lt_zpow₀ hp1 (by omega)
    rw [padic_norm_one_sub hgt.ne', max_eq_right hgt.le, hu', ← Real.rpow_mul hp0.le,
      ← Real.rpow_sub hp0, abs_of_neg (by exact_mod_cast hneg : (m : ℝ) < 0)]
    congr 1; push_cast; ring
  · have hlt : ‖u‖ < 1 := by
      rw [hu]; exact zpow_lt_one_of_neg₀ hp1 (by omega)
    rw [padic_norm_one_sub hlt.ne, max_eq_left hlt.le, div_one, hu', ← Real.rpow_mul hp0.le,
      abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < m)]
    congr 1; push_cast; ring

/-- The orbit `C_p` has length `log p`; its `m`-th winding (`|u|_p = p^{−m}`, `m ≠ 0`) carries
`log p · |u|_p^{1/2} / |1 − u|_p = Λ(p^{|m|}) / √(p^{|m|})`, the coefficient of `n = p^{|m|}` in `primeComb`. -/
theorem orbit_weight {p : ℕ} [hp : Fact p.Prime] {u : ℚ_[p]} {m : ℤ} (hm : m ≠ 0)
    (hu : ‖u‖ = (p : ℝ) ^ (-m)) :
    Real.log p * (‖u‖ ^ (1 / 2 : ℝ) / ‖1 - u‖)
      = Λ (p ^ m.natAbs) / Real.sqrt ((p ^ m.natAbs : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [padic_halfTrace hm hu, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp.out, Real.sqrt_eq_rpow, Nat.cast_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, div_eq_mul_inv (Real.log p), ← Real.rpow_neg hp0.le]
  congr 2
  rw [Nat.cast_natAbs, Int.cast_abs]; ring

/-- The windings `m` and `−m` of `C_p` carry the same weight: the factor `2` in `−2·primeComb`. -/
theorem orbit_two_windings {p : ℕ} [Fact p.Prime] {u v : ℚ_[p]} {m : ℤ} (hm : m ≠ 0)
    (hu : ‖u‖ = (p : ℝ) ^ (-m)) (hv : ‖v‖ = (p : ℝ) ^ (-(-m))) :
    Real.log p * (‖u‖ ^ (1 / 2 : ℝ) / ‖1 - u‖) = Real.log p * (‖v‖ ^ (1 / 2 : ℝ) / ‖1 - v‖) := by
  rw [orbit_weight hm hu, orbit_weight (neg_ne_zero.mpr hm) hv, Int.natAbs_neg]

/-- The orbit weight of `n`: for `n = p^k` the length `log p` of `C_p` times the `p`-adic half-trace
`|n|_p^{1/2} / |1 − n|_p`; zero when `n` is not a prime power. -/
noncomputable def orbitWeight (n : ℕ) : ℝ :=
  if IsPrimePow n then
    Real.log n.minFac * (((padicNorm n.minFac (n : ℚ) : ℚ) : ℝ) ^ (1 / 2 : ℝ)
      / ((padicNorm n.minFac (1 - (n : ℚ)) : ℚ) : ℝ))
  else 0

/-- `Λ(n)/√n` is the orbit weight of `n`, for every `n`. -/
theorem vonMangoldt_div_sqrt_eq_orbitWeight (n : ℕ) :
    Λ n / Real.sqrt (n : ℝ) = orbitWeight n := by
  unfold orbitWeight
  split_ifs with h
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    have : Fact p.Prime := ⟨hp⟩
    rw [hp.pow_minFac hk.ne']
    set u : ℚ_[p] := (((p ^ k : ℕ) : ℚ) : ℚ_[p])
    have hu : ‖u‖ = (p : ℝ) ^ (-(k : ℤ)) := by
      simp only [u, Nat.cast_pow, Rat.cast_natCast]
      exact Padic.norm_p_pow k
    have h1 : ((padicNorm p ((p ^ k : ℕ) : ℚ) : ℚ) : ℝ) = ‖u‖ := (Padic.eq_padicNorm _).symm
    have h2 : ((padicNorm p (1 - ((p ^ k : ℕ) : ℚ)) : ℚ) : ℝ) = ‖1 - u‖ := by
      rw [← Padic.eq_padicNorm]; simp [u]
    rw [h1, h2, orbit_weight (m := (k : ℤ)) (by omega) hu]
    simp
  · rw [ArithmeticFunction.vonMangoldt_apply, if_neg h, zero_div]

/-- **Our prime comb is the sum of the orbit terms**: `primeComb x g = Σ_{n ≤ x} w(n) A_g(log n)`, `w` the orbit weight. -/
theorem primeComb_eq_orbits (x : ℝ) (g : ℝ → ℝ) :
    RH.Thesis.primeComb x g
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, orbitWeight n * RH.Thesis.autocorr g (Real.log (n : ℝ)) := by
  unfold RH.Thesis.primeComb
  exact Finset.sum_congr rfl fun n _ => by rw [vonMangoldt_div_sqrt_eq_orbitWeight]

/-- The real place's half-density trace summed over the sign group: `|λ|^{1/2} (1/|1 − λ| + 1/|1 + λ|)`. -/
noncomputable def realTrace (l : ℝ) : ℝ := |l| ^ (1 / 2 : ℝ) * (1 / |1 - l| + 1 / |1 + l|)

/-- At `λ = e^{−u}`, `u > 0`: `realTrace = 2e^{−u/2} / (1 − e^{−2u})`. -/
theorem realTrace_exp {u : ℝ} (hu : 0 < u) :
    realTrace (Real.exp (-u)) = 2 * Real.exp (-u / 2) * (1 - Real.exp (-2 * u))⁻¹ := by
  have he : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsq : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hhalf : |Real.exp (-u)| ^ (1 / 2 : ℝ) = Real.exp (-u / 2) := by
    rw [abs_of_pos he, ← Real.exp_mul]; congr 1; ring
  unfold realTrace
  rw [hhalf, abs_of_pos (by linarith : (0:ℝ) < 1 - Real.exp (-u)),
    abs_of_pos (by linarith : (0:ℝ) < 1 + Real.exp (-u)), hsq]
  have h1 : (1 : ℝ) - Real.exp (-u) ≠ 0 := by linarith
  have h2 : (1 : ℝ) + Real.exp (-u) ≠ 0 := by linarith
  have h3 : (1 : ℝ) - Real.exp (-u) ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **The sealed Lévy density is the real-place trace**: `Σ_n 2e^{−(2n+½)u} = realTrace(e^{−u})` for `u > 0`. -/
theorem levy_density_hasSum {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) (realTrace (Real.exp (-u))) := by
  have hr0 : 0 ≤ Real.exp (-2 * u) := (Real.exp_pos _).le
  have hr1 : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (2 * Real.exp (-u / 2))
  have hfun : (fun n : ℕ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u))
      = fun n : ℕ => 2 * Real.exp (-u / 2) * Real.exp (-2 * u) ^ n := by
    funext n
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hfun, realTrace_exp hu]
  exact hgeo

/-- `levyTerm g n` is the `n`-th summand of that density against `‖g‖² − A_g(u)`. -/
theorem levyTerm_eq (g : ℝ → ℝ) (n : ℕ) :
    RH.Thesis.LevyEnergy.levyTerm g n
      = ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)
          * ((∫ w, g w ^ 2) - RH.Thesis.autocorr g u) := rfl

/-- **The sealed ground-state identity, place by place**: on a window,
`W_x(g) = 2M₀² + E_∞(g) + Σ_{n ≤ x} 2w(n)(‖g‖² − A_g(log n)) + (k(0) − 2Σ_{n ≤ x} w(n))‖g‖²`,
`E_∞` the real place's jump energy and `w` the orbit weights of the `C_p`. -/
theorem weilForm_eq_places {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    RH.Thesis.weilForm x g
      = 2 * RH.Thesis.poleMoment g ^ 2 + RH.Thesis.LevyEnergy.levyEnergy g
        + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 2 * orbitWeight n
            * ((∫ w, g w ^ 2) - RH.Thesis.autocorr g (Real.log (n : ℝ)))
        + (RH.Thesis.archKernel 0 - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, orbitWeight n) * (∫ w, g w ^ 2) := by
  rw [RH.Thesis.LevyEnergy.weilForm_eq_ground_state hg]
  unfold RH.Thesis.LevyEnergy.combEnergy RH.Thesis.LevyEnergy.combMass
  simp only [vonMangoldt_div_sqrt_eq_orbitWeight]

/-- Every orbit weight is nonnegative. -/
theorem orbitWeight_nonneg (n : ℕ) : 0 ≤ orbitWeight n := by
  rw [← vonMangoldt_div_sqrt_eq_orbitWeight]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-! ## §B. The quadratic routes: the double cover of a quadratic character and `ζ·L(χ)` -/

/-- Fixed points of translation by `ε` on the fibre `ℤˣ = {±1}`: their number is `1 + ε`. -/
theorem fix_card_units (ε : ℤˣ) : (Nat.card {y : ℤˣ // ε * y = y} : ℂ) = 1 + ((ε : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have : Nat.card {y : ℤˣ // (1 : ℤˣ) * y = y} = 2 := by
      rw [Nat.card_eq_fintype_card]
      simp only [one_mul]
      rw [Fintype.card_subtype_true]; rfl
    rw [this]; norm_num
  · have : Nat.card {y : ℤˣ // (-1 : ℤˣ) * y = y} = 0 := by
      rw [Nat.card_eq_zero]; left
      constructor; rintro ⟨y, hy⟩
      rcases Int.units_eq_one_or y with rfl | rfl <;> simp at hy
    rw [this]; push_cast; ring

/-- `log p · p^{−k/2} = Λ(p^k)/√(p^k)` for `k ≠ 0`. -/
theorem log_mul_rpow_eq {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Real.log p * (p : ℝ) ^ (-(k : ℝ) / 2) = Λ (p ^ k) / Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp,
    Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
    div_eq_mul_inv (Real.log p), ← Real.rpow_neg hp0.le]
  congr 2; ring

/-- The double cover with monodromy `ε = χ(p)` at `C_p`: on the `k`-th winding the closed lifts weigh
`log p · p^{−k/2} · #Fix(ε^k) = Λ(p^k)(1 + χ(p^k))/√(p^k)`. -/
theorem quadCover_weight {N : ℕ} (χ : DirichletCharacter ℂ N) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (ε : ℤˣ) (hε : ((ε : ℤ) : ℂ) = χ (p : ZMod N)) :
    ((Real.log p * (p : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (Nat.card {y : ℤˣ // ε ^ k * y = y} : ℂ)
      = ((Λ (p ^ k) / Real.sqrt ((p ^ k : ℕ) : ℝ) : ℝ) : ℂ) * (1 + χ ((p ^ k : ℕ) : ZMod N)) := by
  rw [fix_card_units, log_mul_rpow_eq hp hk]
  congr 2
  push_cast
  rw [map_pow, ← hε]

/-- For `Re s > 1`: `Σ_n Λ(n)(1 + χ(n)) n^{−s} = −(ζ·L(χ))′/(ζ·L(χ))`. -/
theorem LSeries_vonMangoldt_one_add_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (Λ n : ℂ) * (1 + χ (n : ZMod N))) s
      = -deriv (fun z => riemannZeta z * DirichletCharacter.LFunction χ z) s
          / (riemannZeta s * DirichletCharacter.LFunction χ s) := by
  have hcoef : (fun n : ℕ => (Λ n : ℂ) * (1 + χ (n : ZMod N)))
      = (fun n : ℕ => (Λ n : ℂ)) + ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => (Λ n : ℂ)) := by
    funext n; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds s] LSeries (fun n : ℕ => χ (n : ZMod N)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hs) fun z hz => DirichletCharacter.LFunction_eq_LSeries χ hz
  have hLs : DirichletCharacter.LFunction χ s = LSeries (fun n : ℕ => χ (n : ZMod N)) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  have hdL : deriv (DirichletCharacter.LFunction χ) s
      = deriv (LSeries (fun n : ℕ => χ (n : ZMod N))) s := hev.deriv_eq
  have hζ0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hL0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  have hprod : deriv (fun z => riemannZeta z * DirichletCharacter.LFunction χ z) s
      = deriv riemannZeta s * DirichletCharacter.LFunction χ s
        + riemannZeta s * deriv (DirichletCharacter.LFunction χ) s :=
    deriv_mul (differentiableAt_riemannZeta hs1)
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs1))
  rw [hcoef, LSeries_add (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, hprod, hdL, hLs]
  field_simp
  ring

/-- A quadratic character mod a prime `q` takes `±1` at a prime `p ≠ q`: the monodromy `ε` of its double cover. -/
theorem quadraticChar_monodromy {q : ℕ} [Fact q.Prime] {p : ℕ} (hp : p.Prime) (hpq : p ≠ q) :
    ∃ ε : ℤˣ, ((ε : ℤ) : ℂ) = ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)) (p : ZMod q) := by
  have h0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).mp h).symm
  rcases quadraticChar_dichotomy h0 with h | h
  · exact ⟨1, by simp [MulChar.ringHomComp_apply, h]⟩
  · exact ⟨-1, by simp [MulChar.ringHomComp_apply, h]⟩

/-- The golden double cover (`ℚ(√5)`): at a prime `p ≠ 5` its monodromy is `χ₅(p) = ±1`. -/
theorem chi5_monodromy {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    ∃ ε : ℤˣ, ((ε : ℤ) : ℂ) = RH.Golden.chi5 (p : ZMod 5) :=
  quadraticChar_monodromy hp hp5

/-- The golden cover's orbit weights are the coefficients of `−(ζ·L(χ₅))′/(ζ·L(χ₅))`, the log-derivative of the
function `GoldenRH` asks to be zero-free on `Re s > ½` (here on `Re s > 1`). -/
theorem golden_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (Λ n : ℂ) * (1 + RH.Golden.chi5 (n : ZMod 5))) s
      = -deriv (fun z => riemannZeta z * DirichletCharacter.LFunction RH.Golden.chi5 z) s
          / (riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s) :=
  LSeries_vonMangoldt_one_add_char RH.Golden.chi5 hs

/-- The photon double cover (`ℚ(√−3)`): at a prime `p ≠ 3` its monodromy is `χ₋₃(p) = ±1`. -/
theorem chiNeg3_monodromy {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ∃ ε : ℤˣ, ((ε : ℤ) : ℂ) = RH.PhotonSector.chiNeg3 (p : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact quadraticChar_monodromy hp hp3

/-- The photon cover's orbit weights are the coefficients of `−L(η₀)′/L(η₀)`, `L(η₀) = ζ·L(χ₋₃)` (`Re s > 1`). -/
theorem photon_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (Λ n : ℂ) * (1 + RH.PhotonSector.chiNeg3 (n : ZMod 3))) s
      = -deriv RH.PhotonSector.Leta0 s / RH.PhotonSector.Leta0 s :=
  LSeries_vonMangoldt_one_add_char RH.PhotonSector.chiNeg3 hs

/-! ## §2. Finite abelian covers of `X_ℚ`, their fibres and the periodic orbits -/

section Cover
variable {W G Y : Type*} [CommGroup W] [CommGroup G] [MulAction W Y] (χ : W →* G)

/-- `Y ×_W G` of Def 2.1: `(y, g) ~ (w • y, χ(w) g)`. -/
def coverSetoid : Setoid (Y × G) where
  r a b := ∃ w : W, b.1 = w • a.1 ∧ b.2 = χ w * a.2
  iseqv := {
    refl := fun a => ⟨1, by simp, by simp⟩
    symm := fun {a b} ⟨w, h1, h2⟩ => ⟨w⁻¹, by rw [h1, inv_smul_smul], by rw [h2, map_inv, inv_mul_cancel_left]⟩
    trans := fun {a b c} ⟨w, h1, h2⟩ ⟨v, h3, h4⟩ =>
      ⟨v * w, by rw [h3, h1, mul_smul], by rw [h4, h2, map_mul, mul_assoc]⟩ }

/-- **Lemma 2.2(i)**: every point of `Y ×_W G` over the `W`-orbit of `y` is `[(y, k)]` for some `k ∈ G`. -/
theorem fiber_transitive {y y' : Y} (hy : ∃ w : W, y' = w • y) (g' : G) :
    ∃ k : G, (Quotient.mk (coverSetoid χ) (y', g')) = Quotient.mk _ (y, k) := by
  obtain ⟨w, rfl⟩ := hy
  exact ⟨χ w⁻¹ * g', Quotient.sound ⟨w⁻¹, by simp, rfl⟩⟩

/-- **Lemma 2.2(ii)**: `k ∈ G` fixes `[(y, g)]` iff `k ∈ χ(Stab_W y)`. -/
theorem stabilizer_eq (y : Y) (g k : G) :
    Quotient.mk (coverSetoid χ) (y, g * k) = Quotient.mk _ (y, g) ↔
      k ∈ (MulAction.stabilizer W y).map χ := by
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := Quotient.exact h
    simp only at h1 h2
    refine ⟨w⁻¹, by simp [MulAction.mem_stabilizer_iff, ← h1], ?_⟩
    rw [map_inv]
    have hg : g * (χ w * k) = g * 1 := by rw [mul_one, mul_left_comm, ← h2]
    exact inv_eq_of_mul_eq_one_right (mul_left_cancel hg)
  · rintro ⟨w, hw, rfl⟩
    have hw' : w • y = y := hw
    refine Quotient.sound ⟨w⁻¹, ?_, ?_⟩
    · show y = w⁻¹ • y
      rw [eq_comm, inv_smul_eq_iff, hw']
    · show g = χ w⁻¹ * (g * χ w)
      rw [map_inv, mul_comm g, inv_mul_cancel_left]

/-- **(2.8)**: `G` acts freely on the fibre over `y` iff `χ(Stab_W y)` is trivial. -/
theorem free_iff (y : Y) :
    (∀ g k : G, Quotient.mk (coverSetoid χ) (y, g * k) = Quotient.mk _ (y, g) → k = 1) ↔
      (MulAction.stabilizer W y).map χ = ⊥ := by
  rw [eq_bot_iff]
  constructor
  · intro h k hk
    exact (Subgroup.mem_bot).mpr (h 1 k ((stabilizer_eq χ y 1 k).mpr hk))
  · intro h g k hk
    exact (Subgroup.mem_bot).mp (h ((stabilizer_eq χ y g k).mp hk))

end Cover

/-- A rational with zero `ℓ`-adic valuation has `ℓ` dividing neither its numerator nor its denominator. -/
theorem not_dvd_of_padicValRat_eq_zero {ℓ : ℕ} (hℓ : ℓ.Prime) {q : ℚ} (hq : q ≠ 0)
    (h : padicValRat ℓ q = 0) : ¬ ℓ ∣ q.den ∧ ¬ ℓ ∣ q.num.natAbs := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcop : q.num.natAbs.Coprime q.den := q.reduced
  have hboth : ∀ (hn : ℓ ∣ q.num.natAbs) (hd : ℓ ∣ q.den), False := fun hn hd => by
    have := Nat.dvd_gcd hn hd
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact hℓ.ne_one (Nat.eq_one_of_dvd_one this)
  rw [padicValRat_def] at h
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  constructor
  · intro hd
    have h0 : padicValInt ℓ q.num = 0 := by
      rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd fun hn => hboth hn hd
    have h1 : 1 ≤ padicValNat ℓ q.den := one_le_padicValNat_of_dvd q.den_ne_zero hd
    rw [h0] at h; omega
  · intro hn
    have h0 : padicValNat ℓ q.den = 0 := padicValNat.eq_zero_of_not_dvd fun hd => hboth hn hd
    have h1 : 1 ≤ padicValInt ℓ q.num := by
      rw [padicValInt]; exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hnum0) hn
    rw [h0] at h; omega

/-- **Prop 2.4**, the step in (i): a positive rational with zero valuation at every prime `ℓ ≠ p` is `pⁿ`. -/
theorem eq_zpow_of_unit_off {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : 0 < q)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → padicValRat ℓ q = 0) : ∃ n : ℤ, q = (p : ℚ) ^ n := by
  have hq0 : q ≠ 0 := hq.ne'
  obtain ⟨b, hb⟩ : ∃ b : ℕ, q.den = p ^ b :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd q.den_ne_zero fun {d} hdp hdd => by
      by_contra hne; exact (not_dvd_of_padicValRat_eq_zero hdp hq0 (h d hdp hne)).1 hdd⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, q.num.natAbs = p ^ a :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0))
      fun {d} hdp hdd => by
        by_contra hne; exact (not_dvd_of_padicValRat_eq_zero hdp hq0 (h d hdp hne)).2 hdd⟩
  refine ⟨(a : ℤ) - b, ?_⟩
  have hpos : 0 < q.num := Rat.num_pos.mpr hq
  have hnumeq : (q.num : ℚ) = ((q.num.natAbs : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : q = ((q.num.natAbs : ℕ) : ℚ) / ((q.den : ℕ) : ℚ) := by
    rw [← hnumeq]; exact (Rat.num_div_den q).symm
  rw [e, ha, hb, zpow_sub₀ hp0]; push_cast; rfl

/-- **Remark 2.13**: a nonzero rational with zero valuation at every prime is `±1`. -/
theorem eq_one_or_neg_one {q : ℚ} (hq : q ≠ 0) (h : ∀ ℓ : ℕ, ℓ.Prime → padicValRat ℓ q = 0) :
    q = 1 ∨ q = -1 := by
  have hd : q.den = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact (not_dvd_of_padicValRat_eq_zero hℓ hq (h ℓ hℓ)).1 hdvd
  have hn : q.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact (not_dvd_of_padicValRat_eq_zero hℓ hq (h ℓ hℓ)).2 hdvd
  have hq' : q = q.num := by
    rw [← Rat.num_div_den q, hd]; simp
  rcases Int.natAbs_eq_iff.mp hn with h1 | h1
  · left; rw [hq', h1]; simp
  · right; rw [hq', h1]; simp

/-- **Prop 2.4(iii)**: for primes `p ≠ q`, `p` is a unit of `ℚ_q`. -/
theorem monodromy_unit {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hpq : p ≠ q) :
    ‖(p : ℚ_[q])‖ = 1 := by
  rw [← Rat.cast_natCast, Padic.eq_padicNorm]
  have : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).mp h).symm
  rw [(padicNorm.nat_eq_one_iff p).mpr this]; simp

/-- **Prop 2.4(iii)**: `n ↦ pⁿ` is injective into `ℚ_q`, so the monodromy of `C_p` is nontrivial. -/
theorem monodromy_injective {p q : ℕ} [Fact q.Prime] (hp : p.Prime) :
    Function.Injective (fun n : ℤ => (p : ℚ_[q]) ^ n) := by
  intro a b h
  have h' : (((p : ℚ) ^ a : ℚ) : ℚ_[q]) = (((p : ℚ) ^ b : ℚ) : ℚ_[q]) := by
    simpa [Rat.cast_zpow] using h
  have h'' : (p : ℚ) ^ a = (p : ℚ) ^ b := Rat.cast_injective h'
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  exact zpow_right_injective₀ (by linarith) h1.ne' h''

section Torus
variable {G : Type*} [CommGroup G]

/-- The mapping-torus relation of multiplication by `g` on `G`: `(y, t) ~ (gⁿy, t + n)`. -/
def torusSetoid (g : G) : Setoid (G × ℝ) where
  r a b := ∃ n : ℤ, b.1 = g ^ n * a.1 ∧ b.2 = a.2 + n
  iseqv := {
    refl := fun a => ⟨0, by simp, by simp⟩
    symm := fun {a b} ⟨n, h1, h2⟩ => ⟨-n, by rw [h1, ← mul_assoc, ← zpow_add]; simp, by rw [h2]; push_cast; ring⟩
    trans := fun {a b c} ⟨n, h1, h2⟩ ⟨k, h3, h4⟩ =>
      ⟨k + n, by rw [h3, h1, ← mul_assoc, ← zpow_add], by rw [h4, h2]; push_cast; ring⟩ }

/-- The mapping torus of multiplication by `g` (Prop 2.4(i), Thm 2.9(ii)). -/
abbrev MappingTorus (g : G) : Type _ := Quotient (torusSetoid g)

/-- The coset of the `G`-coordinate modulo `⟨g⟩`. -/
def label (g : G) : MappingTorus g → G ⧸ Subgroup.zpowers g :=
  Quotient.lift (fun a : G × ℝ => (a.1 : G ⧸ Subgroup.zpowers g)) fun a b ⟨n, h1, _⟩ => by
    show (a.1 : G ⧸ Subgroup.zpowers g) = b.1
    rw [h1, QuotientGroup.eq]
    exact ⟨n, by show g ^ n = _; rw [mul_comm (g ^ n) a.1, inv_mul_cancel_left]⟩

theorem label_surjective (g : G) : Function.Surjective (label g) := by
  intro c
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨Quotient.mk _ (y, 0), rfl⟩

/-- **Thm 2.12(iv)**: for discrete `G`, the connected component of a point of the mapping torus is its
fibre over `G ⧸ ⟨g⟩`. -/
theorem connectedComponent_eq [TopologicalSpace G] [DiscreteTopology G] (g : G) (x : MappingTorus g) :
    connectedComponent x = label g ⁻¹' {label g x} := by
  obtain ⟨⟨y0, t0⟩, rfl⟩ := Quotient.exists_rep x
  have hq : Topology.IsQuotientMap (Quotient.mk (torusSetoid g)) := isQuotientMap_quotient_mk'
  set F := label g ⁻¹' {label g (Quotient.mk _ (y0, t0))}
  have hpre : Quotient.mk (torusSetoid g) ⁻¹' F
      = Prod.fst ⁻¹' {y : G | (y : G ⧸ Subgroup.zpowers g) = y0} := by
    ext ⟨y, t⟩; rfl
  have hclopen : IsClopen F := by
    rw [← hq.isClopen_preimage, hpre]
    exact (isClopen_discrete _).preimage continuous_fst
  have himg : F = Quotient.mk (torusSetoid g) '' ({y0} ×ˢ Set.univ) := by
    ext z
    obtain ⟨⟨y, t⟩, rfl⟩ := Quotient.exists_rep z
    constructor
    · intro hz
      have hz' : (y : G ⧸ Subgroup.zpowers g) = y0 := hz
      obtain ⟨k, hk⟩ := QuotientGroup.eq.mp hz'
      refine ⟨(y0, t + k), ⟨rfl, trivial⟩, Quotient.sound ⟨-k, ?_, by simp⟩⟩
      simp only at hk ⊢
      rw [zpow_neg, hk, mul_inv_rev, inv_inv, mul_comm y0⁻¹ y, mul_assoc, inv_mul_cancel, mul_one]
    · rintro ⟨⟨y', t'⟩, ⟨hy', -⟩, he⟩
      simp only [Set.mem_singleton_iff] at hy'
      subst hy'
      show label g _ = label g _
      rw [← he]; rfl
  have hconn : IsPreconnected F := by
    rw [himg]
    exact (isPreconnected_singleton.prod isPreconnected_univ).image _
      hq.continuous.continuousOn
  have hmem : Quotient.mk _ (y0, t0) ∈ F := rfl
  exact Set.Subset.antisymm (hclopen.connectedComponent_subset hmem)
    (hconn.subset_connectedComponent hmem)

/-- The number of components times the order of `g` is `#G`. -/
theorem card_components_mul_orderOf [Finite G] (g : G) :
    Nat.card (G ⧸ Subgroup.zpowers g) * orderOf g = Nat.card G := by
  rw [← Nat.card_zpowers, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

end Torus

/-- In `ℚ(ζ_m)` with `p ∤ m`: `#{primes over p} · ord_m(p) = φ(m)` (Mathlib's cyclotomic splitting). -/
theorem primesOver_mul_orderOf (m p : ℕ) [NeZero m] [Fact p.Prime] (hpm : ¬ p ∣ m) (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (p : ZMod m) = m.totient := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have hG := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (Ideal.span {(p : ℤ)})
    (𝓞 K) Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hpm,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hpm, one_mul] at hG
  rw [hG, IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank m K]

/-- `Frob_p ∈ Gal(ℚ(ζ_m)/ℚ) = (ℤ/m)ˣ` is the class of `p` (Fact 2.11). -/
def frob (m p : ℕ) [hp : Fact p.Prime] (hpm : ¬ p ∣ m) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime (n := m) p ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm)

/-- **Thm 2.12(iv) for `L = ℚ(ζ_m)`**: the primes of `L` over `p ∤ m` are as many as the components of the
mapping torus of `Frob_p` on `(ℤ/m)ˣ`. -/
theorem primesOver_eq_components (m p : ℕ) [NeZero m] [hp : Fact p.Prime] (hpm : ¬ p ∣ m)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard
      = Nat.card ((ZMod m)ˣ ⧸ Subgroup.zpowers (frob m p hpm)) := by
  have h1 := primesOver_mul_orderOf m p hpm K
  have h2 := card_components_mul_orderOf (frob m p hpm)
  have hu : orderOf (p : ZMod m) = orderOf (frob m p hpm) := by
    rw [← orderOf_units, frob, ZMod.coe_unitOfCoprime]
  have hcard : Nat.card (ZMod m)ˣ = m.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [hu] at h1
  rw [hcard, ← h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right (orderOf_pos _) h2).symm

/-- **Cor 2.10**: a nontrivial character `χ` of `(ℤ/m)ˣ` has `χ(p) ≠ 1` for infinitely many primes `p`. -/
theorem infinite_primes_nontrivial {m : ℕ} [NeZero m] {G : Type*} [Group G] (χ : (ZMod m)ˣ →* G)
    (hχ : χ ≠ 1) :
    {p : ℕ | p.Prime ∧ ∃ h : IsUnit (p : ZMod m), χ h.unit ≠ 1}.Infinite := by
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
    by_contra h
    exact hχ (MonoidHom.ext fun a => not_not.mp fun ha => h ⟨a, ha⟩)
  refine (Nat.infinite_setOfPred_prime_and_eq_mod (q := m) (a := (a : ZMod m)) a.isUnit).mono ?_
  rintro p ⟨hp, hpa⟩
  have hu : IsUnit (p : ZMod m) := by rw [hpa]; exact a.isUnit
  refine ⟨hp, hu, ?_⟩
  have : hu.unit = a := Units.ext (by simp [hpa])
  rw [this]; exact ha

/-! ## §4. The semilocal setup -/

theorem nat_eq_prod_of_primeFactors_subset {N : ℕ} (hN : N ≠ 0) {S : Finset ℕ} (hS : N.primeFactors ⊆ S) :
    N = ∏ p ∈ S, p ^ N.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_subset hS fun p _ hp => ?_
  rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]

/-- **(4.1)**: a nonzero rational with zero valuation at every prime outside `S` is `±∏_{p ∈ S} p^{n_p}`. -/
theorem sUnit_eq_prod (S : Finset ℕ) {q : ℚ} (hq : q ≠ 0)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → padicValRat ℓ q = 0) :
    ∃ (ε : ℚ) (n : ℕ → ℤ), (ε = 1 ∨ ε = -1) ∧ q = ε * ∏ p ∈ S, (p : ℚ) ^ n p := by
  have hsub : ∀ N : ℕ, (∀ ℓ, ℓ.Prime → ℓ ∣ N → ℓ ∈ S) → N.primeFactors ⊆ S := fun N hN ℓ hℓ =>
    hN ℓ (Nat.prime_of_mem_primeFactors hℓ) (Nat.dvd_of_mem_primeFactors hℓ)
  have hd := nat_eq_prod_of_primeFactors_subset q.den_ne_zero (hsub _ fun ℓ hℓ hdv => by
    by_contra hne; exact (not_dvd_of_padicValRat_eq_zero hℓ hq (h ℓ hℓ hne)).1 hdv)
  have hn := nat_eq_prod_of_primeFactors_subset (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
    (hsub _ fun ℓ hℓ hdv => by
      by_contra hne; exact (not_dvd_of_padicValRat_eq_zero hℓ hq (h ℓ hℓ hne)).2 hdv)
  refine ⟨if 0 < q.num then 1 else -1,
    fun p => (q.num.natAbs.factorization p : ℤ) - q.den.factorization p, by split_ifs <;> simp, ?_⟩
  have hsign : (q.num : ℚ) = (if 0 < q.num then 1 else -1) * ((q.num.natAbs : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos (by exact_mod_cast hpos)]
    · have : q.num < 0 := lt_of_le_of_ne (not_lt.mp hpos) (Rat.num_ne_zero.mpr hq)
      rw [abs_of_neg (by exact_mod_cast this)]; ring
  have hprod : ∏ p ∈ S, (p : ℚ) ^ ((q.num.natAbs.factorization p : ℤ) - q.den.factorization p)
      = ((q.num.natAbs : ℕ) : ℚ) / ((q.den : ℕ) : ℚ) := by
    conv_rhs => rw [hn, hd]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0; simp
    · rw [zpow_sub₀ (by exact_mod_cast hpos.ne'), zpow_natCast, zpow_natCast]
  rw [hprod, ← mul_div_assoc, ← hsign]
  exact (Rat.num_div_den q).symm

/-- **Lemma 4.1**: `f = 1_{ℤ_p} ⊗ g` iff `f` vanishes for `|x|_p > 1` (4.2) and is invariant under
translation by `ℤ_p` (4.3). -/
theorem factor_iff {p : ℕ} [Fact p.Prime] {B R : Type*} [Zero R] (f : ℚ_[p] × B → R) :
    (∃ g : B → R, ∀ x y, f (x, y) = if ‖x‖ ≤ 1 then g y else 0) ↔
      ((∀ x y, 1 < ‖x‖ → f (x, y) = 0) ∧ (∀ x α y, ‖α‖ ≤ 1 → f (x + α, y) = f (x, y))) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun x y hx => by rw [hg, if_neg (not_le.mpr hx)], fun x α y hα => ?_⟩
    rw [hg, hg]
    have hiff : ‖x + α‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
      constructor
      · intro h
        have := Padic.nonarchimedean (x + α) (-α)
        rw [add_neg_cancel_right, norm_neg] at this
        exact this.trans (max_le h hα)
      · intro h; exact (Padic.nonarchimedean x α).trans (max_le h hα)
    simp only [hiff]
  · rintro ⟨h42, h43⟩
    refine ⟨fun y => f (0, y), fun x y => ?_⟩
    split_ifs with hx
    · simpa using h43 0 x y hx
    · exact h42 x y (not_le.mp hx)

/-- The matrix picture of `f + gU ∈ C₀(ℝ) ⋊ ℤ/2` (Lemma 4.6): `x ↦ [[f(x), g(x)], [g(−x), f(−x)]]`. -/
def crossMat {R : Type*} [CommRing R] (f g : ℝ → R) (x : ℝ) : Matrix (Fin 2) (Fin 2) R :=
  !![f x, g x; g (-x), f (-x)]

/-- **Lemma 4.6**, the product rule `(f + gU)(h + kU) = (fh + g kˢ) + (fk + g hˢ)U`. -/
theorem crossMat_mul {R : Type*} [CommRing R] (f g h k : ℝ → R) (x : ℝ) :
    crossMat f g x * crossMat h k x
      = crossMat (fun t => f t * h t + g t * k (-t)) (fun t => f t * k t + g t * h (-t)) x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [crossMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Lemma 4.6**, the diagonalisation of `a + bU`. -/
theorem diag_aU (a b : ℚ) :
    !![(1 : ℚ), 1; -1, 1] * !![a, b; b, a] * !![(1 / 2 : ℚ), -1 / 2; 1 / 2, 1 / 2] = !![a + b, 0; 0, a - b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **§4.4**, the hexagon step: from `0 → K₀(A) → ℤ⁴ →δ₀ ℤ → K₁(A) → ℤ² → 0` exact with `δ₀` onto,
`rank K₀(A) = 3` and `K₁(A) ≃ ℤ²`. -/
theorem hexagon {K0 K1 : Type*} [AddCommGroup K0] [AddCommGroup K1]
    (ρ0 : K0 →ₗ[ℤ] (Fin 4 → ℤ)) (δ0 : (Fin 4 → ℤ) →ₗ[ℤ] ℤ) (ι : ℤ →ₗ[ℤ] K1) (ρ1 : K1 →ₗ[ℤ] (Fin 2 → ℤ))
    (hρ0 : Function.Injective ρ0) (h1 : LinearMap.range ρ0 = LinearMap.ker δ0)
    (h2 : LinearMap.ker ι = LinearMap.range δ0) (h3 : LinearMap.ker ρ1 = LinearMap.range ι)
    (hρ1 : Function.Surjective ρ1) (hδ0 : Function.Surjective δ0) :
    Module.finrank ℤ K0 = 3 ∧ Nonempty (K1 ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
  constructor
  · have e : K0 ≃ₗ[ℤ] LinearMap.ker δ0 := (LinearEquiv.ofInjective ρ0 hρ0).trans (LinearEquiv.ofEq _ _ h1)
    rw [e.finrank_eq]
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker δ0)
    rw [(δ0.quotKerEquivOfSurjective hδ0).finrank_eq, Module.finrank_self, Module.finrank_fin_fun] at hq
    omega
  · have hι : ι = 0 := by
      rw [LinearMap.range_eq_top.mpr hδ0, LinearMap.ker_eq_top] at h2; exact h2
    have hinj : Function.Injective ρ1 := by
      rw [← LinearMap.ker_eq_bot, h3, hι, LinearMap.range_zero]
    exact ⟨LinearEquiv.ofBijective ρ1 ⟨hinj, hρ1⟩⟩

/-! ## §C. The golden orbit: the local trace of `λ = φ⁻²` is exactly `1` -/

/-- `φ` is the only scaling `μ > 1` whose orbit `λ = μ⁻²` has half-density trace `1`:
`√λ / |1 − λ| = 1 ↔ μ = φ`. -/
theorem golden_halfTrace_unique {μ : ℝ} (hμ : 1 < μ) :
    Real.sqrt ((μ ^ 2)⁻¹) / |1 - (μ ^ 2)⁻¹| = 1 ↔ μ = Real.goldenRatio := by
  have hp : 0 < μ := by linarith
  have hs : Real.sqrt ((μ ^ 2)⁻¹) = μ⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hp.le]
  have hlt : (μ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hden : μ ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hs, abs_of_pos (by linarith)]
  have key : μ⁻¹ / (1 - (μ ^ 2)⁻¹) = μ / (μ ^ 2 - 1) := by
    field_simp
  rw [key, div_eq_one_iff_eq hden]
  constructor
  · intro h
    have hq : (μ - Real.goldenRatio) * (μ - Real.goldenConj) = 0 := by
      have := Real.goldenRatio_add_goldenConj
      have := Real.goldenRatio_mul_goldenConj
      nlinarith
    rcases mul_eq_zero.mp hq with h' | h'
    · linarith
    · have := Real.goldenConj_neg; linarith
  · intro h; subst h; nlinarith [Real.goldenRatio_sq]

/-- The golden scaling `λ = φ⁻²` has half-density trace exactly `1`: `√λ / |1 − λ| = 1`, from `φ² = φ + 1`. -/
theorem golden_halfTrace :
    Real.sqrt ((Real.goldenRatio ^ 2)⁻¹) / |1 - (Real.goldenRatio ^ 2)⁻¹| = 1 :=
  (golden_halfTrace_unique Real.one_lt_goldenRatio).mpr rfl

/-- Selberg's denominator `2 sinh(ℓ/2)` at `ℓ = 2 log φ` is `1`: `2 sinh(log φ) = φ − φ⁻¹ = 1`. `2 log φ` is the
translation length of `[[1,1],[1,0]]` (eigenvalues `φ, −φ⁻¹`, determinant `−1 = φ · ψ`), whose eigenvalue ratio is the
`φ⁻²` of `golden_halfTrace`. -/
theorem golden_selberg : 2 * Real.sinh (Real.log Real.goldenRatio) = 1 := by
  have hp : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp, Real.inv_goldenRatio]
  have := Real.goldenRatio_add_goldenConj
  linarith

/-- The square `[[2,1],[1,1]]` (determinant `1`, discriminant `5`) has trace `3`: `φ² + φ⁻² = 3`. -/
theorem golden_trace : Real.goldenRatio ^ 2 + (Real.goldenRatio ^ 2)⁻¹ = 3 := by
  rw [← inv_pow, Real.inv_goldenRatio, neg_sq, Real.goldenRatio_sq, Real.goldenConj_sq]
  have := Real.goldenRatio_add_goldenConj
  linarith

/-- Selberg's denominator for the trace-3 class, of length `4 log φ`, is `√5`: `2 sinh(2 log φ) = φ² − φ⁻² = √5`. -/
theorem golden_selberg_sq : 2 * Real.sinh (2 * Real.log Real.goldenRatio) = Real.sqrt 5 := by
  have hp : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [Real.sinh_eq, Real.exp_neg, ← Real.log_rpow hp, Real.exp_log (Real.rpow_pos_of_pos hp _)]
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow, Real.inv_goldenRatio, neg_sq]
  have h1 := Real.goldenRatio_sub_goldenConj
  have h2 := Real.goldenRatio_add_goldenConj
  nlinarith [h1, h2]

end RH.KnotsPrimes

#print axioms RH.KnotsPrimes.trace_real
#print axioms RH.KnotsPrimes.padic_halfTrace
#print axioms RH.KnotsPrimes.orbit_weight
#print axioms RH.KnotsPrimes.orbit_two_windings
#print axioms RH.KnotsPrimes.vonMangoldt_div_sqrt_eq_orbitWeight
#print axioms RH.KnotsPrimes.primeComb_eq_orbits
#print axioms RH.KnotsPrimes.levy_density_hasSum
#print axioms RH.KnotsPrimes.weilForm_eq_places
#print axioms RH.KnotsPrimes.orbitWeight_nonneg
#print axioms RH.KnotsPrimes.fix_card_units
#print axioms RH.KnotsPrimes.quadCover_weight
#print axioms RH.KnotsPrimes.LSeries_vonMangoldt_one_add_char
#print axioms RH.KnotsPrimes.chi5_monodromy
#print axioms RH.KnotsPrimes.golden_logDeriv
#print axioms RH.KnotsPrimes.chiNeg3_monodromy
#print axioms RH.KnotsPrimes.photon_logDeriv
#print axioms RH.KnotsPrimes.fiber_transitive
#print axioms RH.KnotsPrimes.stabilizer_eq
#print axioms RH.KnotsPrimes.free_iff
#print axioms RH.KnotsPrimes.eq_zpow_of_unit_off
#print axioms RH.KnotsPrimes.eq_one_or_neg_one
#print axioms RH.KnotsPrimes.monodromy_unit
#print axioms RH.KnotsPrimes.monodromy_injective
#print axioms RH.KnotsPrimes.connectedComponent_eq
#print axioms RH.KnotsPrimes.card_components_mul_orderOf
#print axioms RH.KnotsPrimes.primesOver_eq_components
#print axioms RH.KnotsPrimes.infinite_primes_nontrivial
#print axioms RH.KnotsPrimes.sUnit_eq_prod
#print axioms RH.KnotsPrimes.factor_iff
#print axioms RH.KnotsPrimes.crossMat_mul
#print axioms RH.KnotsPrimes.diag_aU
#print axioms RH.KnotsPrimes.hexagon
#print axioms RH.KnotsPrimes.golden_halfTrace_unique
#print axioms RH.KnotsPrimes.golden_halfTrace
#print axioms RH.KnotsPrimes.golden_selberg
#print axioms RH.KnotsPrimes.golden_trace
#print axioms RH.KnotsPrimes.golden_selberg_sq
