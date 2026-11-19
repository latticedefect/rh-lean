-- VENDORED from intake/raw/plans_2026-11-16/thesis_holonomy/BrandtSeries.lean@c44ec74e4 (whole file, sealed as it is; source sha256 0ba4c35342a347dc7f2a812bbb62be7eaac679d557cb2b007df9eddaaae3151b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov12.CertTowerGap
import Theorems.Thm_RH_BrandtTower_T_level_pow_mul
import Theorems.Thm_RH_FoldOrbits_rh_iff_strip
import Theorems.Thm_RH_FoldOrbits_rungDefinite_iff
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_gt_four
import Theorems.Thm_RH_FoldOrbits_rungDefinite_four

/-!
# The Brandt series of a level: all primes at once

For a Brandt tower `B` at a prime level `p`, with a Hecke matrix `B.T n` for every `n`, the Brandt series is
`∑ n, n^(−s) • B.T n`. For `Re s > 2` the photon, the constant vector, is an eigenvector of the series with eigenvalue

    (1 − p^(1−s)) · ζ(s) ζ(s − 1) = (1 − p^(1−s)) · rungM 4 s,

the rung function at `D = 4` times the level's factor, and every row of the series sums to it (`photon_hasSum`,
`photon_hasSum_rung`, `rowSum_hasSum`). More generally a simultaneous eigenvector of the `B.T n` is an eigenvector of
the series, with the Dirichlet series of its eigenvalues as eigenvalue (`hasSum_of_eigen`, `eigen_hasSum`).

The door is `rh_iff_eisEigen_zeros`: the Riemann hypothesis holds exactly when, in the strip `0 < Re s < 2`, the
function `(1 − p^(1−s)) · rungM 4 s` vanishes only on the lines `Re s = ½`, `1` and `3/2`. It applies
`RH.FoldOrbits.rh_iff_strip`, `RH.FoldOrbits.rungDefinite_of_gt_four` and `RH.FoldOrbits.rungDefinite_iff`. The series
equals that function for `Re s > 2`; the door speaks of the function, and its input is the place of the function's
zeros with `0 < Re s < 1`.
-/

namespace RH.BrandtSeries

open Complex Matrix RH.BrandtTower

/-! ### The Dirichlet series of `n ↦ n` away from the multiples of `q` -/

/-- The sequence `n ↦ n` with the multiples of `q` removed: `n` when `q ∤ n`, and `0` when `q ∣ n`. On the Brandt
series route: its Dirichlet series is the level's factor times `ζ(s − 1)`. -/
noncomputable def awayFrom (q n : ℕ) : ℂ := if q ∣ n then 0 else (n : ℂ)

/-- The sequence `n ↦ n` on the multiples of `q`: `n` when `q ∣ n`, and `0` otherwise. On the Brandt series route: the
part taken out of `n ↦ n` to leave `awayFrom q`. -/
noncomputable def onMult (q n : ℕ) : ℂ := if q ∣ n then (n : ℂ) else 0

/-- The Dirichlet series of `n ↦ n` converges absolutely for `Re s > 2`. On the Brandt series route: the series behind
the factor `ζ(s − 1)`. -/
lemma LSeriesSummable_id {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (fun n : ℕ => (n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
  simp [show (2 : ℝ) - 1 = ((1 : ℕ) : ℝ) by norm_num]

/-- For `Re s > 2` the Dirichlet series of `n ↦ n` is `ζ(s − 1)`. On the Brandt series route: the factor `ζ(s − 1)` of
the photon's eigenvalue. -/
lemma LSeries_id_eq_riemannZeta {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n : ℕ => (n : ℂ)) s = riemannZeta (s - 1) := by
  have hs1 : 1 < (s - 1).re := by rw [Complex.sub_re]; norm_num; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
    have h4 : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr hn)
    have h5 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp

/-- For `Re s > 2` the terms `n · n^(−s)` sum to `ζ(s − 1)`. On the Brandt series route: the factor `ζ(s − 1)` of the
photon's eigenvalue. -/
lemma hasSum_term_id {s : ℂ} (hs : 2 < s.re) :
    HasSum (LSeries.term (fun n : ℕ => (n : ℂ)) s) (riemannZeta (s - 1)) := by
  have := (LSeriesSummable_id hs).LSeriesHasSum
  rwa [LSeries_id_eq_riemannZeta hs] at this

/-- For `q > 0` the term of `onMult q` at `q m` is `q^(1−s)` times the term of `n ↦ n` at `m`. On the Brandt series
route: the multiples of the level in the series of `n ↦ n`. -/
lemma term_onMult_mul {q : ℕ} (hq : 0 < q) {s : ℂ} (m : ℕ) :
    LSeries.term (onMult q) s (q * m) = (q : ℂ) ^ (1 - s) * LSeries.term (fun n : ℕ => (n : ℂ)) s m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [LSeries.term_zero]
  · have hqm : q * m ≠ 0 := Nat.mul_ne_zero hq.ne' hm
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [LSeries.term_of_ne_zero hqm, LSeries.term_of_ne_zero hm]
    have e1 : onMult q (q * m) = (q : ℂ) * (m : ℂ) := by
      unfold onMult; rw [if_pos (dvd_mul_right q m)]; push_cast; ring
    have e2 : (((q * m : ℕ) : ℂ)) ^ s = (q : ℂ) ^ s * (m : ℂ) ^ s := by
      push_cast
      exact Complex.natCast_mul_natCast_cpow q m s
    rw [e1, e2, Complex.cpow_sub _ _ hq0, Complex.cpow_one]
    have h4 : (q : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h hq0
    have h5 : (m : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr hm)
    field_simp

/-- For `q > 0` and `Re s > 2` the Dirichlet series of `onMult q` sums to `q^(1−s) ζ(s − 1)`. On the Brandt series
route: the multiples of the level in the series of `n ↦ n`. -/
lemma hasSum_term_onMult {q : ℕ} (hq : 0 < q) {s : ℂ} (hs : 2 < s.re) :
    HasSum (LSeries.term (onMult q) s) ((q : ℂ) ^ (1 - s) * riemannZeta (s - 1)) := by
  have h1 := (hasSum_term_id hs).mul_left ((q : ℂ) ^ (1 - s))
  have hinj : Function.Injective (fun m : ℕ => q * m) := fun a b h => Nat.eq_of_mul_eq_mul_left hq h
  rw [← hinj.hasSum_iff]
  · refine h1.congr_fun fun m => ?_
    exact term_onMult_mul hq m
  · intro n hn
    have : ¬ q ∣ n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, rfl⟩
    rcases eq_or_ne n 0 with rfl | h0
    · exact absurd (dvd_zero q) this
    · rw [LSeries.term_of_ne_zero h0]
      simp [onMult, this]

/-- For `q > 0` and `Re s > 2` the Dirichlet series of `awayFrom q` sums to `(1 − q^(1−s)) ζ(s − 1)`. On the Brandt
series route: the level's factor of the photon's eigenvalue. -/
theorem hasSum_term_awayFrom {q : ℕ} (hq : 0 < q) {s : ℂ} (hs : 2 < s.re) :
    LSeriesHasSum (awayFrom q) s ((1 - (q : ℂ) ^ (1 - s)) * riemannZeta (s - 1)) := by
  have h := (hasSum_term_id hs).sub (hasSum_term_onMult hq hs)
  have e : LSeries.term (awayFrom q) s =
      fun n => LSeries.term (fun n : ℕ => (n : ℂ)) s n - LSeries.term (onMult q) s n := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ← sub_div]
      congr 1
      unfold awayFrom onMult
      split_ifs <;> simp
  unfold LSeriesHasSum
  rw [e]
  have e2 : (1 - (q : ℂ) ^ (1 - s)) * riemannZeta (s - 1) =
      riemannZeta (s - 1) - (q : ℂ) ^ (1 - s) * riemannZeta (s - 1) := by ring
  rw [e2]
  exact h

/-! ### The photon's eigenvalue at every `n` -/

/-- The sum of the divisors of `n` that are prime to `p`: the photon's eigenvalue under the Brandt matrix `B.T n` at
level `p` (`T_photon_all`). On the Brandt series route: the coefficients of the photon's Dirichlet series. -/
def photonCoeff (p n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => ¬ p ∣ d), d

/-- The Dirichlet convolution of the constant sequence `1` with `awayFrom p` is `photonCoeff p`. On the Brandt series
route: the photon's coefficients as the product of `ζ(s)` with the series of `awayFrom p`. -/
lemma conv_eq (p n : ℕ) :
    LSeries.convolution (1 : ℕ → ℂ) (awayFrom p) n = ((photonCoeff p n : ℕ) : ℂ) := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (1 : ℕ → ℂ) x * awayFrom p y)]
  unfold photonCoeff
  rw [Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [awayFrom]

/-- For a prime `p` and `p ∤ m`, the sum of the divisors of `p^e · m` prime to `p` is the divisor sum `σ₁(m)`. On the
Brandt series route: the photon's eigenvalue at a power of the level times a coprime `m`. -/
lemma photonCoeff_pow_mul {p : ℕ} (hp : p.Prime) (e : ℕ) {m : ℕ} (hm : ¬ p ∣ m) :
    photonCoeff p (p ^ e * m) = ArithmeticFunction.sigma 1 m := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [ArithmeticFunction.sigma_one_apply]
  unfold photonCoeff
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hpd⟩
    have hcop : Nat.Coprime d (p ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
    exact ⟨hcop.dvd_of_dvd_mul_left hd, hm0⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨hd.mul_left _, Nat.mul_ne_zero (pow_ne_zero e hp.ne_zero) hm0⟩, fun hpd => hm (hpd.trans hd)⟩

/-- Every power of the level's Hecke matrix `B.T p` fixes the photon. On the Brandt series route: the level's
multiples in the photon law. -/
lemma level_pow_photon {p : ℕ} (B : BrandtTower p) (e : ℕ) :
    B.T p ^ e *ᵥ photon B.H = photon B.H := by
  induction e with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, B.photon_level, ih]

/-- For every `n ≠ 0` the photon is an eigenvector of the Hecke matrix `B.T n`, the level's multiples included, with
eigenvalue the sum of the divisors of `n` prime to the level. On the Brandt series route: the photon law at every `n`,
which the series sums. -/
theorem T_photon_all {p : ℕ} (B : BrandtTower p) {n : ℕ} (hn : n ≠ 0) :
    B.T n *ᵥ photon B.H = ((photonCoeff p n : ℕ) : ℂ) • photon B.H := by
  have hp := B.level_prime
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hcop : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm
  rw [B.T_level_pow_mul e m, ← Matrix.mulVec_mulVec, B.photon_eigen m hcop, Matrix.mulVec_smul,
    level_pow_photon, photonCoeff_pow_mul hp e hm]
  norm_cast

/-! ### The series on an eigenvector -/

/-- If `v` is an eigenvector of every `B.T n`, `n ≠ 0`, with eigenvalue `a n`, and the Dirichlet series of `a` sums to
`A` at `s ≠ 0`, then the Brandt series applied to `v` sums to `A • v`. On the Brandt series route: the series on a
simultaneous eigenvector. -/
theorem hasSum_of_eigen {p : ℕ} (B : BrandtTower p) {v : Fin B.H → ℂ} {a : ℕ → ℂ}
    (hv : ∀ n, n ≠ 0 → B.T n *ᵥ v = a n • v) {s : ℂ} (hs0 : s ≠ 0) {A : ℂ} (h : LSeriesHasSum a s A) :
    HasSum (fun n : ℕ => ((n : ℂ) ^ (-s)) • (B.T n *ᵥ v)) (A • v) := by
  have h' : HasSum (fun n : ℕ => LSeries.term a s n • v) (A • v) := HasSum.smul_const h v
  refine h'.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have : -s ≠ 0 := neg_ne_zero.mpr hs0
    simp [LSeries.term_zero, Complex.zero_cpow this]
  · rw [LSeries.term_of_ne_zero hn, hv n hn, smul_smul, Complex.cpow_neg, div_eq_mul_inv, mul_comm]

/-- The same for a summable eigenvalue sequence: the Brandt series applied to `v` sums to `LSeries a s • v`. On the
Brandt series route: the series on a simultaneous eigenvector. -/
theorem eigen_hasSum {p : ℕ} (B : BrandtTower p) {v : Fin B.H → ℂ} {a : ℕ → ℂ}
    (hv : ∀ n, n ≠ 0 → B.T n *ᵥ v = a n • v) {s : ℂ} (hs0 : s ≠ 0) (ha : LSeriesSummable a s) :
    HasSum (fun n : ℕ => ((n : ℂ) ^ (-s)) • (B.T n *ᵥ v)) (LSeries a s • v) :=
  hasSum_of_eigen B hv hs0 ha.LSeriesHasSum

/-- For `Re s > 2` the Brandt series applied to the photon sums to `ζ(s) (1 − p^(1−s)) ζ(s − 1)` times the photon. On
the Brandt series route: the photon's eigenvalue under the series. -/
theorem photon_hasSum {p : ℕ} (B : BrandtTower p) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) ^ (-s)) • (B.T n *ᵥ photon B.H))
      ((riemannZeta s * ((1 - (p : ℂ) ^ (1 - s)) * riemannZeta (s - 1))) • photon B.H) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  have hz := LSeriesHasSum_one (show 1 < s.re by linarith)
  have h2 := hz.convolution (hasSum_term_awayFrom B.level_prime.pos hs)
  have hf : LSeries.convolution (1 : ℕ → ℂ) (awayFrom p) = fun n => ((photonCoeff p n : ℕ) : ℂ) :=
    funext (conv_eq p)
  rw [hf] at h2
  exact hasSum_of_eigen B (fun n hn => T_photon_all B hn) hs0 h2

/-- For `Re s > 2` every row of the Brandt series, the sum over `n` of `n^(−s)` times the row sum of `B.T n`, sums to
`ζ(s) (1 − p^(1−s)) ζ(s − 1)`. On the Brandt series route: the photon's eigenvalue read row by row. -/
theorem rowSum_hasSum {p : ℕ} (B : BrandtTower p) {s : ℂ} (hs : 2 < s.re) (i : Fin B.H) :
    HasSum (fun n : ℕ => (n : ℂ) ^ (-s) * ∑ j, B.T n i j)
      (riemannZeta s * ((1 - (p : ℂ) ^ (1 - s)) * riemannZeta (s - 1))) := by
  have h := (Pi.hasSum.mp (photon_hasSum B hs)) i
  have e : (fun n : ℕ => (((n : ℂ) ^ (-s)) • (B.T n *ᵥ photon B.H)) i) =
      fun n : ℕ => (n : ℂ) ^ (-s) * ∑ j, B.T n i j := by
    funext n
    simp [Matrix.mulVec, dotProduct, photon]
  rw [e] at h
  simpa [photon] using h

/-! ### The eigenvalue is the photon rung's function times the level's factor -/

/-- The Eisenstein eigenvalue at level `p` as a function on the whole plane: `(1 − p^(1−s)) · rungM 4 s`. On the
Brandt series route: the function whose zeros the door `rh_iff_eisEigen_zeros` places. -/
noncomputable def eisEigen (p : ℕ) (s : ℂ) : ℂ := (1 - (p : ℂ) ^ (1 - s)) * RH.FoldOrbits.rungM 4 s

/-- At every `s` the Eisenstein eigenvalue is `ζ(s) · ((1 − p^(1−s)) ζ(s − 1))`. On the Brandt series route: it
identifies the door's function with the photon's eigenvalue. -/
theorem eisEigen_eq (p : ℕ) (s : ℂ) :
    eisEigen p s = riemannZeta s * ((1 - (p : ℂ) ^ (1 - s)) * riemannZeta (s - 1)) := by
  unfold eisEigen RH.FoldOrbits.rungM
  rw [show s - ((4 : ℝ) : ℂ) / 2 + 1 = s - 1 by push_cast; ring]
  ring

/-- For `Re s > 2` the Brandt series applied to the photon sums to `eisEigen p s` times the photon: the rung function
at `D = 4` times the level's factor. On the Brandt series route: the series meets the door's function. -/
theorem photon_hasSum_rung {p : ℕ} (B : BrandtTower p) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) ^ (-s)) • (B.T n *ᵥ photon B.H)) (eisEigen p s • photon B.H) := by
  rw [eisEigen_eq]; exact photon_hasSum B hs

/-- The same at the Brandt tower `RH.CertTower.tower11` of level 11. On the Brandt series route: the photon's
eigenvalue at a constructed tower. -/
theorem photon_hasSum_tower11 {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) ^ (-s)) • (RH.CertTower.tower11.T n *ᵥ photon RH.CertTower.tower11.H))
      (eisEigen 11 s • photon RH.CertTower.tower11.H) :=
  photon_hasSum_rung RH.CertTower.tower11 hs

/-- The same at the Brandt tower `RH.CertTower.tower167` of level 167. On the Brandt series route: the photon's
eigenvalue at a constructed tower. -/
theorem photon_hasSum_tower167 {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) ^ (-s)) • (RH.CertTower.tower167.T n *ᵥ photon RH.CertTower.tower167.H))
      (eisEigen 167 s • photon RH.CertTower.tower167.H) :=
  photon_hasSum_rung RH.CertTower.tower167 hs

/-! ### The door -/

/-- `ζ` has no zero with real part strictly between `−1` and `0`, by the definiteness of the rungs with `D > 4`. On
the Brandt series route: in the door it rules out zeros of `ζ(s − 1)` with `0 < Re s < 1`. -/
lemma zeta_ne_zero_of_neg {w : ℂ} (h1 : -1 < w.re) (h0 : w.re < 0) : riemannZeta w ≠ 0 := by
  have hD : (4 : ℝ) < 4 * (1 - w.re) := by linarith
  have hdef := RH.FoldOrbits.rungDefinite_of_gt_four hD (fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    intro h; linarith)
  have h := ((RH.FoldOrbits.rungDefinite_iff (4 * (1 - w.re))).mp hdef w.im).2
  have e : 1 - ((4 * (1 - w.re) : ℝ) : ℂ) / 4 + (w.im : ℂ) * I = w := by
    apply Complex.ext <;> simp
  rwa [e] at h

/-- For a prime `p` the level's factor `1 − p^(1−s)` vanishes only on the line `Re s = 1`. On the Brandt series route:
the middle line of the door. -/
lemma levelFactor_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (h : 1 - (p : ℂ) ^ (1 - s) = 0) : s.re = 1 := by
  have h1 : (p : ℂ) ^ (1 - s) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(p : ℂ) ^ (1 - s)‖ = 1 := by rw [h1]; simp
  rw [Complex.norm_natCast_cpow_of_pos hp.pos] at hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn' : (p : ℝ) ^ (1 - s).re = (p : ℝ) ^ (0 : ℝ) := by rw [hn]; simp
  have a := (Real.rpow_le_rpow_left_iff hp1).mp hn'.le
  have b := (Real.rpow_le_rpow_left_iff hp1).mp hn'.ge
  simp only [Complex.sub_re, Complex.one_re] at a b
  linarith

/-- For a prime `p` the Riemann hypothesis holds exactly when every zero of `(1 − p^(1−s)) · rungM 4 s` in the strip
`0 < Re s < 2` lies on `Re s = ½` (the zeros of `ζ(s)`), on `Re s = 1` (the level's factor) or on `Re s = 3/2` (the
zeros of `ζ(s − 1)`). The door of the Brandt series route. -/
theorem rh_iff_eisEigen_zeros {p : ℕ} (hp : p.Prime) :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 2 → eisEigen p s = 0 →
      s.re = 1 / 2 ∨ s.re = 1 ∨ s.re = 3 / 2 := by
  rw [RH.FoldOrbits.rh_iff_strip]
  constructor
  · intro hRH s h0 h2 hs
    rw [eisEigen_eq] at hs
    rcases mul_eq_zero.mp hs with hζ | hrest
    · rcases lt_or_ge s.re 1 with h1 | h1
      · exact Or.inl (hRH s ⟨hζ, h0, h1⟩)
      · exact absurd hζ (riemannZeta_ne_zero_of_one_le_re h1)
    · rcases mul_eq_zero.mp hrest with hl | hζ
      · exact Or.inr (Or.inl (levelFactor_zero hp hl))
      · rcases lt_trichotomy s.re 1 with h1 | h1 | h1
        · exact absurd hζ (zeta_ne_zero_of_neg (by simp; linarith) (by simp; linarith))
        · exact Or.inr (Or.inl h1)
        · have := hRH (s - 1) ⟨hζ, by simp; linarith, by simp; linarith⟩
          simp only [Complex.sub_re, Complex.one_re] at this
          exact Or.inr (Or.inr (by linarith))
  · intro h ρ hρ
    obtain ⟨hz, h0, h1⟩ := hρ
    rcases h ρ h0 (by linarith) (by rw [eisEigen_eq, hz, zero_mul]) with h' | h' | h'
    · exact h'
    · linarith
    · linarith

end RH.BrandtSeries
