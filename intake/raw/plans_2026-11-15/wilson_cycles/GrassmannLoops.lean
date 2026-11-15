-- rh-lean's own. The join of three statements of one shape, at every level: the Grassmann determinant over a finite set of
-- primes (`RH.Sections.grass`, `eulerDet`, 2026-11-14) is `det(1 − W)` for the diagonal matrix `W` of the `p^{−s}`; its terms
-- by degree are the elementary symmetric functions of `W`; the traces of the powers of `W` are the loop sums `Σ_p p^{−ks}`;
-- Newton's identities and the cycle expansion of `WilsonCycles` hold for it; and the sealed level kernel `Ex x` is the
-- archimedean kernel minus twice the sum over the loops `(p, k)`, `p ≤ x`, of `log p · p^{−k/2} cos(k τ log p)`; the
-- sealed certificate doors restated with that loop kernel.
import Mathlib
import SectionsLevel
import NewtonBridge

set_option autoImplicit false
noncomputable section

namespace RH.Sections

open Matrix Finset Polynomial RH.Thesis RH.Hammer.WeilCohnElkies

section General

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial `det(1 − X M)` evaluates at `u` to `det(1 − u M)`. -/
theorem eval_charpolyRev (M : Matrix ι ι R) (u : R) : M.charpolyRev.eval u = (1 - u • M).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext a b
  by_cases h : a = b <;> simp [h] <;> exact mul_comm _ _

/-- `Σ_{t ⊆ s} (−1)^{#t} ∏_{i ∈ t} g i = ∏_{i ∈ s} (1 − g i)`, for any index type (the `ℕ`-indexed form is
`sum_powerset_neg_one_pow_mul_prod`). -/
theorem sum_powerset_signed_prod {α : Type*} [DecidableEq α] {A : Type*} [CommRing A] (s : Finset α) (g : α → A) :
    ∑ t ∈ s.powerset, (-1 : A) ^ t.card * ∏ i ∈ t, g i = ∏ i ∈ s, (1 - g i) := by
  have h := Finset.prod_add (fun i => -g i) (fun _ => (1 : A)) s
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ i ∈ s, (1 - g i)) = ∏ i ∈ s, (-g i + 1) from Finset.prod_congr rfl (fun i _ => by ring), h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_neg]

/-- For a diagonal matrix, `det(1 − X M) = ∏_i (1 − d_i X)`. -/
theorem charpolyRev_diagonal (d : ι → R) :
    (diagonal d).charpolyRev = ∏ i, (1 - (X : R[X]) * C (d i)) := by
  rw [Matrix.charpolyRev]
  have h : (1 : Matrix ι ι R[X]) - (X : R[X]) • (diagonal d).map C = diagonal fun i => 1 - (X : R[X]) * C (d i) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [h, det_diagonal]

/-- **The terms of the Grassmann determinant by degree.** For a diagonal matrix the `k`-th elementary symmetric
function `esym` (read off `det(1 − X M)`) is the sum over the `k`-element subsets of the products of the entries. -/
theorem esym_diagonal (d : ι → R) (k : ℕ) :
    RH.WalkCounts.esym (diagonal d) k = ∑ t ∈ powersetCard k (univ : Finset ι), ∏ i ∈ t, d i := by
  have hprod : (diagonal d).charpolyRev =
      ∑ t ∈ (univ : Finset ι).powerset, C ((-1 : R) ^ t.card * ∏ i ∈ t, d i) * (X : R[X]) ^ t.card := by
    rw [charpolyRev_diagonal, ← sum_powerset_signed_prod]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_pow, map_neg, map_one, map_prod]
    ring
  rw [RH.WalkCounts.esym, hprod, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [← Finset.sum_filter, Finset.mul_sum, Finset.powersetCard_eq_filter]
  refine Finset.sum_congr ?_ fun t ht => ?_
  · ext t
    simp [eq_comm]
  · have hk : t.card = k := (Finset.mem_filter.mp ht).2
    rw [hk, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp

/-- The traces of the powers of a diagonal matrix are the power sums of its entries. -/
theorem trace_diagonal_pow (d : ι → R) (k : ℕ) : trace ((diagonal d) ^ k) = ∑ i, d i ^ k := by
  rw [diagonal_pow, trace_diagonal]
  rfl

end General

/-! ### The Grassmann determinant as `det(1 − W)` -/

/-- The diagonal matrix of a finite set `S` of primes at `s`: one entry `p^{−s}` per prime. -/
def primeDiag (S : Finset ℕ) (s : ℂ) : Matrix S S ℂ := diagonal fun p : S => ((p : ℕ) : ℂ) ^ (-s)

/-- **The Grassmann determinant's multiplier is `det(1 − W)`**, `W` the diagonal matrix of the `p^{−s}`. -/
theorem eulerDet_eq_det (S : Finset ℕ) (s : ℂ) : eulerDet S s = (1 - primeDiag S s).det := by
  have h : (1 : Matrix S S ℂ) - primeDiag S s = diagonal fun p : S => 1 - ((p : ℕ) : ℂ) ^ (-s) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [primeDiag]
    · simp [primeDiag, hab]
  rw [h, det_diagonal, eulerDet]
  exact (Finset.prod_coe_sort S fun p => 1 - ((p : ℕ) : ℂ) ^ (-s)).symm

/-- **On Mellin transforms the Grassmann determinant over `S` is multiplication by `det(1 − W(s))`.** The sealed-side
statement `hasMellin_grass_eulerDet` with the multiplier written as the determinant. -/
theorem hasMellin_grass_det (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {f : ℝ → ℝ} {s m : ℂ}
    (hf : HasMellin (fun u => ((f u : ℝ) : ℂ)) s m) :
    HasMellin (fun u => ((grass S f u : ℝ) : ℂ)) s ((1 - primeDiag S s).det * m) := by
  rw [← eulerDet_eq_det]
  exact hasMellin_grass_eulerDet S hS hf

/-- The same through the polynomial `det(1 − X W)`: its value at `1`. -/
theorem eulerDet_eq_eval (S : Finset ℕ) (s : ℂ) : eulerDet S s = (primeDiag S s).charpolyRev.eval 1 := by
  rw [eval_charpolyRev, one_smul, eulerDet_eq_det]

/-- **The loop sums.** `Tr(W^k) = Σ_{p ∈ S} (p^{−s})^k`: one loop of `k` turns for each prime. -/
theorem trace_primeDiag_pow (S : Finset ℕ) (s : ℂ) (k : ℕ) :
    trace ((primeDiag S s) ^ k) = ∑ p ∈ S, (((p : ℕ) : ℂ) ^ (-s)) ^ k := by
  rw [primeDiag, trace_diagonal_pow]
  exact Finset.sum_coe_sort S fun p => (((p : ℕ) : ℂ) ^ (-s)) ^ k

/-- **The Grassmann terms by degree** for the primes: `e_k(W) = Σ_{T ⊆ S, #T = k} ∏_{p ∈ T} p^{−s}`, the part of the
signed sum over subsets (the expansion `grass` is defined by) with `k` primes. -/
theorem esym_primeDiag (S : Finset ℕ) (s : ℂ) (k : ℕ) :
    RH.WalkCounts.esym (primeDiag S s) k = ∑ T ∈ powersetCard k S, ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s) := by
  rw [primeDiag, esym_diagonal]
  have hS : S = (univ : Finset S).map (Function.Embedding.subtype _) := by
    ext p
    simp
  conv_rhs => rw [hS, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Finset.prod_map]

/-- **The cycle expansion at every finite set of primes.** With `P = det(1 − X W)`, whose value at `1` is the Grassmann
determinant's multiplier (`eulerDet_eq_eval`), and the loop sums `Σ_p (p^{−s})^k`: `P′ + P · Σ_{j < N} (Σ_p (p^{−s})^{j+1}) X^j`
is divisible by `X^N`, for every `N`. From `RH.IharaKM.charpolyRev_logDeriv`. -/
theorem eulerDet_cycle_expansion (S : Finset ℕ) (s : ℂ) (N : ℕ) :
    ∃ Q : ℂ[X], derivative (primeDiag S s).charpolyRev +
      (primeDiag S s).charpolyRev * ∑ j ∈ range N, C (∑ p ∈ S, (((p : ℕ) : ℂ) ^ (-s)) ^ (j + 1)) * (X : ℂ[X]) ^ j =
        (X : ℂ[X]) ^ N * Q := by
  refine ⟨-trace (adjugate (1 - (X : ℂ[X]) • (primeDiag S s).map C) * ((primeDiag S s).map C) ^ (N + 1)), ?_⟩
  simp_rw [← trace_primeDiag_pow]
  exact RH.IharaKM.charpolyRev_logDeriv _ N

/-- **Newton's identities at every finite set of primes**: the Grassmann terms `e_k` and the loop sums satisfy
`(k + 1) e_{k+1} = Σ_{i ≤ k} (−1)^i e_{k−i} Σ_p (p^{−s})^{i+1}`. From `RH.WalkCounts.newton_esym`. -/
theorem eulerDet_newton (S : Finset ℕ) (s : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * ∑ T ∈ powersetCard (k + 1) S, ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s) =
      ∑ i ∈ range (k + 1), (-1) ^ i * (∑ T ∈ powersetCard (k - i) S, ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s)) *
        ∑ p ∈ S, (((p : ℕ) : ℂ) ^ (-s)) ^ (i + 1) := by
  have h := RH.WalkCounts.newton_esym (primeDiag S s) k
  simp_rw [esym_primeDiag, trace_primeDiag_pow] at h
  exact h

/-! ### The level kernel as a sum over loops -/

/-- The Poisson series: for `0 ≤ r < 1`, `Σ_{k ≥ 1} r^k cos(kθ) = (r cos θ − r²)/(1 − 2r cos θ + r²)`. -/
theorem hasSum_pow_mul_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))
      ((r * Real.cos θ - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hz
  have hnz : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hgeo : HasSum (fun n : ℕ => z * z ^ n) (z * (1 - z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hnz).mul_left z
  have hre := Complex.reCLM.hasSum hgeo
  have hterm : ∀ n : ℕ, Complex.reCLM (z * z ^ n) = r ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
    intro n
    have h1 : z * z ^ n = ((r ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((n + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← pow_succ', hz, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [Complex.reCLM_apply, h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hzre : z.re = r * Real.cos θ := by
    rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hzim : z.im = r * Real.sin θ := by
    rw [hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hden : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
    nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ, sq_nonneg (1 - r), mul_nonneg hr0 (sub_nonneg.mpr (Real.cos_le_one θ))]
  have hnorm : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hzre, hzim]
    linear_combination (r ^ 2) * hsc
  have hval : Complex.reCLM (z * (1 - z)⁻¹) = (r * Real.cos θ - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    rw [Complex.reCLM_apply, ← div_eq_mul_inv, Complex.div_re, hnorm, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hzre, hzim, ← add_div]
    congr 1
    linear_combination (-(r ^ 2)) * hsc
  rw [hval] at hre
  refine hre.congr_fun ?_ |>.mono_left le_rfl
  intro n
  exact (hterm n).symm

/-- **The level kernel as loops, at every level.** For every `x` and `τ`, the sealed Euler-completed kernel is
`Ex x τ = archKernel τ − 2 Σ_{k ≥ 1} Σ_{p ≤ x} log p · p^{−k/2} cos(k τ log p)`: each prime `p ≤ x` and each number of turns
`k` contributes one cosine, at the frequency `k log p` that is the loop's length. -/
theorem Ex_loops (x τ : ℝ) :
    HasSum (fun k : ℕ => ∑ p ∈ primesLe x,
        Real.log p * ((1 / Real.sqrt p) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (τ * Real.log p))))
      ((archKernel τ - Ex x τ) / 2) := by
  have hE : (archKernel τ - Ex x τ) / 2 = ∑ p ∈ primesLe x, Real.log p *
      (((1 / Real.sqrt p) * Real.cos (τ * Real.log p) - (1 / Real.sqrt p) ^ 2) /
        (1 - 2 * (1 / Real.sqrt p) * Real.cos (τ * Real.log p) + (1 / Real.sqrt p) ^ 2)) := by
    have hterm : ∀ p ∈ primesLe x, Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p)) =
        -2 * (Real.log p * (((1 / Real.sqrt p) * Real.cos (τ * Real.log p) - (1 / Real.sqrt p) ^ 2) /
          (1 - 2 * (1 / Real.sqrt p) * Real.cos (τ * Real.log p) + (1 / Real.sqrt p) ^ 2))) := by
      intro p hp
      have hpp : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem_primesLe hp).pos
      set r : ℝ := 1 / Real.sqrt p with hr
      have hr0 : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hpp)
      have hr1 : r < 1 := by
        rw [hr, div_lt_one (Real.sqrt_pos.mpr hpp)]
        have h1 : (1 : ℝ) < p := by exact_mod_cast (prime_of_mem_primesLe hp).one_lt
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt p := Real.sqrt_lt_sqrt (by norm_num) h1
      have hden : 0 < 1 - 2 * r * Real.cos (τ * Real.log p) + r ^ 2 := by
        nlinarith [Real.cos_le_one (τ * Real.log p), Real.neg_one_le_cos (τ * Real.log p), sq_nonneg (1 - r),
          mul_nonneg hr0.le (sub_nonneg.mpr (Real.cos_le_one (τ * Real.log p)))]
      unfold poissonK
      have hD := hden.ne'
      have h1 : 1 - (1 - r ^ 2) / (1 - 2 * r * Real.cos (τ * Real.log p) + r ^ 2) =
          -2 * ((r * Real.cos (τ * Real.log p) - r ^ 2) / (1 - 2 * r * Real.cos (τ * Real.log p) + r ^ 2)) := by
        rw [one_sub_div hD, ← mul_div_assoc]
        ring
      rw [h1]
      ring
    unfold Ex
    rw [show (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = primesLe x from rfl, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [hE]
  refine hasSum_sum fun p hp => ?_
  have hpp : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem_primesLe hp).pos
  have hr0 : 0 ≤ 1 / Real.sqrt p := (one_div_pos.mpr (Real.sqrt_pos.mpr hpp)).le
  have hr1 : 1 / Real.sqrt p < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hpp)]
    have h1 : (1 : ℝ) < p := by exact_mod_cast (prime_of_mem_primesLe hp).one_lt
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt p := Real.sqrt_lt_sqrt (by norm_num) h1
  exact (hasSum_pow_mul_cos hr0 hr1 (τ * Real.log p)).mul_left (Real.log p)

/-! ### The level doors in loop form -/

/-- The loop kernel of level `x`: the sum over the loops `(p, k)`, `p ≤ x` prime and `k ≥ 1` turns, of
`log p · p^{−k/2} cos(k τ log p)`. -/
def loopKernel (x τ : ℝ) : ℝ :=
  ∑' k : ℕ, ∑ p ∈ primesLe x,
    Real.log p * ((1 / Real.sqrt p) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (τ * Real.log p)))

/-- The sealed level kernel is the archimedean kernel minus twice the loop kernel, at every level. -/
theorem Ex_eq_archKernel_sub_loopKernel (x τ : ℝ) : Ex x τ = archKernel τ - 2 * loopKernel x τ := by
  have h := (Ex_loops x τ).tsum_eq
  unfold loopKernel
  rw [h]
  ring

/-- **A level from a completion of its loop kernel.** For `x > 1`: frequencies `s_j > log x` with weights `d_j` and a
multiple `c` of the photon kernel such that `archKernel τ − 2 · loopKernel x τ + Σ_j d_j cos(τ s_j) + c · photonK (log x) τ ≥ 0`
for every `τ > 0` give photon-free positivity at level `x`.
Proof path: the sealed certificate door `pfLevel_of_magicP`, with the level's prime side written as its loops. -/
theorem pfLevel_of_loop_completion {x : ℝ} (hx : 1 < x) {M : ℕ} (d s : Fin M → ℝ) (hs : ∀ j, Real.log x < s j)
    (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * loopKernel x τ
      + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    RH.Thesis.Transfer.PFLevel x :=
  pfLevel_of_magicP hx
    { M := M, d := d, s := s, farS := hs, c := c
      lift := fun τ hτ => by rw [Ex_eq_archKernel_sub_loopKernel]; exact h τ hτ }

/-- **Every level from its loops.** If at every level `x > 2` the kernel `archKernel τ − 2 · loopKernel x τ` becomes
nonnegative after adding frequencies beyond `log x` and a multiple of the photon kernel, the Riemann hypothesis holds.
Proof path: the sealed door `riemannHypothesis_of_magicP`; its one input at each level is a completion of the loop kernel
of the primes up to that level. -/
theorem riemannHypothesis_of_loop_completions
    (H : ∀ x : ℝ, 2 < x → ∃ (M : ℕ) (d s : Fin M → ℝ) (c : ℝ), (∀ j, Real.log x < s j) ∧
      ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * loopKernel x τ
        + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_magicP fun x hx => by
    obtain ⟨M, d, s, c, hs, h⟩ := H x hx
    exact ⟨{ M := M, d := d, s := s, farS := hs, c := c
             lift := fun τ hτ => by rw [Ex_eq_archKernel_sub_loopKernel]; exact h τ hτ }⟩

end RH.Sections

#print axioms RH.Sections.esym_diagonal
#print axioms RH.Sections.eulerDet_eq_det
#print axioms RH.Sections.hasMellin_grass_det
#print axioms RH.Sections.trace_primeDiag_pow
#print axioms RH.Sections.esym_primeDiag
#print axioms RH.Sections.eulerDet_cycle_expansion
#print axioms RH.Sections.eulerDet_newton
#print axioms RH.Sections.hasSum_pow_mul_cos
#print axioms RH.Sections.Ex_loops
#print axioms RH.Sections.Ex_eq_archKernel_sub_loopKernel
#print axioms RH.Sections.pfLevel_of_loop_completion
#print axioms RH.Sections.riemannHypothesis_of_loop_completions
