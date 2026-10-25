import OAI.Bridge.WilsonPencil
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The level's 2-isogeny determinant, its prime flip-orbits, and whether it carries across primes (2026-10-22)

Thesis: Ch11 §11.5.1 (`11_qm_brandt_arithmetic/chapter.md`, receipts 163, 164, 170). For the Brandt 2-isogeny matrix `B`
of a level (`H` vertices, eigenvalues `3` (the photon, Eisenstein) and the cusp `a_f(2)`):

* the quadratic pencil `det(I − tB + 2t²I) = (1 − t)(1 − 2t) ∏_f (1 − a_f(2) t + 2t²)`;
* the change of variable `u = t/(1 + 2t²)`: `det(I − uB)·(1 + 2t²)^H = det(I − tB + 2t²I)`;
* the Bowen–Lanford Euler product over prime flip-orbits: `1/det(I − uB) = ∏_γ (1 − u^{|γ|})^{−1}`,
  `tr Bᵏ = Σ_{d | k} d π_d`.

Here, on the Bridge's site polynomial (`WilsonPencil.pencil`, `PhotonRenorm.heckePoly`):

* `det_scalar_sub_eq_prod`, `pencil_det` (**proved**, any complex matrix): `det((1 + 2t²)I − tB) = ∏_λ p_λ(t)` over the
  eigenvalues: the level determinant is the product of the QED Wilson pencils.
* `change_of_variable` (**proved**).
* `level_det_split`, `cusp_det_ne_zero` (**proved**): if the spectrum is the photon `3` plus a real cusp part with `λ² ≤ 8`,
  the determinant at `t = 2^{−s}` is `photonPoly 2 s · ∏_f heckePoly λ_f 2 s`, and the cusp part is zero-free on `Re s > ½`
  (`WilsonPencil.ramanujan_of_metric`).
* `orbitCount`, `trace_pow_eq_sum_orbits` (**proved**): the prime flip-orbit counts by Möbius inversion and
  `tr Bᵏ = Σ_{d | k} d π_d`, the logarithmic form of the Euler product. Not proved here: that `π_d` are nonnegative integers
  for a nonnegative integer `B` (Bowen–Lanford; the thesis checks it at 167, 197, 263, 349).

**The test: does it carry across primes?** Every factor is a function of `u` or `t = 2^{−s}`, and so is every prime flip-orbit
term `(1 − 2^{−s|γ|})^{−1}`. A flip-orbit of length `d` has weight `2^{−sd}`: its "prime" is the rational prime `2`, raised to
`d`.
* `two_pow_periodic`, `periodic_of_two_pow` (**proved**): every such function has period `P = 2πi/log 2`.
* `zeta_not_periodic` (**proved**): no `P`-periodic function equals `ζ` off `s = 1` (the pole at `1` would recur at `1 + P`,
  where `ζ` is analytic).
* `regL_not_periodic`, `not_tower_of_periodic` (**proved**): no `P`-periodic function equals the photon target
  `regularizedL η₀` on `Re s = 3` (it grows like `|s − 1|` there), so no tower of 2-isogeny determinants converges to it.

So the 2-isogeny determinant and its Bowen–Lanford product, at any level, live at the prime `2`. They do not carry across
rational primes. What does is the product over all Hecke primes `ℓ` of the level determinants
`det(I − ℓ^{−s}B_ℓ + ℓ^{1−2s}I)` (the Hasse–Weil product of `X₀(p)`, thesis receipt 193), which converges only where its
Euler product does.
-/

namespace OAI

noncomputable section
open Complex Matrix Polynomial

namespace Bridge.BowenLanford
open SevenEighths Bridge.PhotonRenorm Bridge.WilsonPencil

variable {n : ℕ}

theorem roots_card (B : Matrix (Fin n) (Fin n) ℂ) : Multiset.card B.charpoly.roots = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- `det(xI − B) = ∏_λ (x − λ)` over the eigenvalues. -/
theorem det_scalar_sub_eq_prod (B : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :
    (Matrix.scalar (Fin n) x - B).det = (B.charpoly.roots.map (fun l => x - l)).prod := by
  rw [← Matrix.eval_charpoly]
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic B)
    (by rw [roots_card, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  conv_lhs => rw [← h]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro l _
  simp

/-- **The level determinant is the product of the Wilson pencils.** -/
theorem pencil_det (B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    ((1 + 2 * t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) - t • B).det =
      (B.charpoly.roots.map (fun l => pencil l t)).prod := by
  by_cases ht : t = 0
  · subst ht
    simp [pencil]
  · have e : (1 + 2 * t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) - t • B =
        t • (Matrix.scalar (Fin n) ((1 + 2 * t ^ 2) / t) - B) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> field_simp <;> ring
    rw [e, Matrix.det_smul, Fintype.card_fin, det_scalar_sub_eq_prod]
    have ht' : t ^ n = (B.charpoly.roots.map (fun _ => t)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, roots_card]
    rw [ht', ← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro l _
    unfold pencil
    field_simp
    ring

/-- **The change of variable `u = t/(1 + 2t²)`.** -/
theorem change_of_variable (B : Matrix (Fin n) (Fin n) ℂ) {t : ℂ} (h : 1 + 2 * t ^ 2 ≠ 0) :
    (1 - (t / (1 + 2 * t ^ 2)) • B).det * (1 + 2 * t ^ 2) ^ n =
      ((1 + 2 * t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) - t • B).det := by
  have e : (1 + 2 * t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) - t • B =
      (1 + 2 * t ^ 2) • (1 - (t / (1 + 2 * t ^ 2)) • B) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ h]
  rw [e, Matrix.det_smul, Fintype.card_fin, mul_comm]

/-- **Photon times cusp at `t = 2^{−s}`.** -/
theorem level_det_split (B : Matrix (Fin n) (Fin n) ℂ) (cusp : Multiset ℂ)
    (hspec : B.charpoly.roots = 3 ::ₘ cusp) (s : ℂ) :
    ((1 + 2 * ((2 : ℂ) ^ (-s)) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) - (2 : ℂ) ^ (-s) • B).det =
      photonPoly 2 s * (cusp.map (fun l => pencil l ((2 : ℂ) ^ (-s)))).prod := by
  rw [pencil_det, hspec, Multiset.map_cons, Multiset.prod_cons, pencil_massless_photonPoly]

/-- **The cusp part is zero-free on `Re s > ½`** when the cusp spectrum is real and Ramanujan. -/
theorem cusp_det_ne_zero (cusp : Multiset ℂ) (hR : ∀ l ∈ cusp, l.im = 0 ∧ l.re ^ 2 ≤ 8)
    {s : ℂ} (hs : 1 / 2 < s.re) : (cusp.map (fun l => pencil l ((2 : ℂ) ^ (-s)))).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨l, hl, h0⟩
  obtain ⟨him, hre⟩ := hR l hl
  have hl' : l = ((l.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hl', pencil_eq_heckePoly] at h0
  exact ramanujan_of_metric (l := l.re) (by rw [det_metric]; linarith) hs h0

/-! ## Prime flip-orbits -/

/-- The prime-orbit count `π_d = (1/d) Σ_{e | d} μ(d/e) tr Bᵉ`. -/
def orbitCount (B : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) : ℂ :=
  (1 / (d : ℂ)) * ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * (B ^ x.2).trace

/-- **`tr Bᵏ = Σ_{d | k} d π_d`**, the logarithmic form of the Euler product over prime flip-orbits. -/
theorem trace_pow_eq_sum_orbits (B : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 0 < k) :
    (B ^ k).trace = ∑ d ∈ k.divisors, (d : ℂ) * orbitCount B d := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (d : ℂ) * orbitCount B d) (g := fun k => (B ^ k).trace)).mpr (fun m hm => by
      simp only [orbitCount]
      rw [← mul_assoc, mul_one_div_cancel (by exact_mod_cast hm.ne'), one_mul])
  exact (h k hk).symm

/-! ## The test: functions of `2^{−s}` are periodic, and the targets are not -/

/-- The period `P = 2πi/log 2`. -/
def P : ℂ := 2 * Real.pi * I / (Real.log 2 : ℂ)

theorem log_two_ne : (Real.log 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.log_pos one_lt_two).ne'

theorem two_pow_periodic (s : ℂ) : (2 : ℂ) ^ (-(s + P)) = (2 : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, Complex.cpow_def_of_ne_zero two_ne_zero]
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  rw [hlog]
  have hLP : (Real.log 2 : ℂ) * P = 2 * Real.pi * I := by
    unfold P; rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ log_two_ne
  have : (Real.log 2 : ℂ) * -(s + P) = (Real.log 2 : ℂ) * -s + -(2 * Real.pi * I) := by
    rw [neg_add, mul_add, mul_neg _ P, hLP]
  rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- **Every function of `2^{−s}` has period `P`.** -/
theorem periodic_of_two_pow (F : ℂ → ℂ) (s : ℂ) :
    F ((2 : ℂ) ^ (-(s + P))) = F ((2 : ℂ) ^ (-s)) := by
  rw [two_pow_periodic]

theorem P_ne_zero : P ≠ 0 := by
  unfold P
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
    log_two_ne

theorem P_eq : P = ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * I := by
  unfold P; push_cast; ring

theorem P_re : P.re = 0 := by
  rw [P_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem P_im : P.im = 2 * Real.pi / Real.log 2 := by
  rw [P_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- **No `P`-periodic function is `ζ`:** the pole at `1` would recur at `1 + P`. -/
theorem zeta_not_periodic :
    ¬ ∃ G : ℂ → ℂ, (∀ s, G (s + P) = G s) ∧ ∀ s, s ≠ 1 → G s = riemannZeta s := by
  rintro ⟨G, hper, hG⟩
  have hP1 : 1 + P ≠ 1 := fun h => P_ne_zero (by linear_combination h)
  have hc : ContinuousAt riemannZeta (1 + P) := (differentiableAt_riemannZeta hP1).continuousAt
  -- `(s − 1)ζ(s) = (s − 1)ζ(s + P)` near `1`
  have heq : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, (s - 1) * riemannZeta s = (s - 1) * riemannZeta (s + P) := by
    have hne : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, s + P ≠ 1 := by
      have : ContinuousAt (fun s : ℂ => s + P) 1 := by fun_prop
      have h2 := this.eventually (isOpen_ne.mem_nhds hP1)
      exact nhdsWithin_le_nhds h2
    filter_upwards [hne, self_mem_nhdsWithin] with s hs hs1
    rw [← hG s hs1, ← hG (s + P) hs, hper]
  have h1 := riemannZeta_residue_one
  have h2 : Filter.Tendsto (fun s => (s - 1) * riemannZeta (s + P)) (nhdsWithin (1 : ℂ) {1}ᶜ)
      (nhds ((1 - 1) * riemannZeta (1 + P))) := by
    have hcz : ContinuousAt (fun s => riemannZeta (s + P)) 1 :=
      hc.comp (f := fun s : ℂ => s + P) (by fun_prop)
    exact ((continuousAt_id.sub continuousAt_const).mul hcz).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self, zero_mul] at h2
  have h3 := h1.congr' heq
  exact one_ne_zero (tendsto_nhds_unique h3 h2)

/-- **No `P`-periodic function is the photon target `regularizedL η₀` on `Re s = 3`:** there
`‖regL η₀ s‖ = |s − 1|·‖L(η₀, s)‖ ≥ |s − 1|/bound(3)`, which is unbounded along `3 + kP`. -/
theorem regL_not_periodic :
    ¬ ∃ G : ℂ → ℂ, (∀ s, G (s + P) = G s) ∧
      ∀ s : ℂ, s.re = 3 → G s = HeckeReciprocal.regularizedL Bridge.Hurwitz.η₀ s := by
  rintro ⟨G, hper, hG⟩
  have hb := Bridge.PhotonLevelSignal.bound_three_pos
  have hPre : P.re = 0 := P_re
  have hPim : P.im = 2 * Real.pi / Real.log 2 := P_im
  have hPim0 : 0 < P.im := by rw [hPim]; exact div_pos (by positivity) (Real.log_pos one_lt_two)
  have hk : ∀ k : ℕ, G (3 + k * P) = G 3 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
  obtain ⟨k, hkbig⟩ := exists_nat_gt (‖G 3‖ * HeckeReciprocalBound.bound 3 / P.im)
  set s : ℂ := 3 + k * P
  have hre : s.re = 3 := by simp [s, hPre]
  have him : s.im = k * P.im := by simp [s, hPre]
  have h0 : s ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have h1 : s ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
  have hL := Bridge.PhotonLevelSignal.LFunction_eta0_lower hre
  have hval : ‖G 3‖ = ‖s - 1‖ * ‖HeckeFamily.LFunction Bridge.Hurwitz.η₀ s‖ := by
    rw [← hk k, hG s hre, HeckeReciprocal.regularizedL_eq _ h0 h1, norm_mul]
  have him_le : k * P.im ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero, him] at this
    exact (le_abs_self _).trans this
  have hbinv : 0 < (HeckeReciprocalBound.bound 3)⁻¹ := inv_pos.mpr hb
  have : k * P.im * (HeckeReciprocalBound.bound 3)⁻¹ ≤ ‖G 3‖ := by
    rw [hval]
    exact mul_le_mul him_le hL hbinv.le (norm_nonneg _)
  rw [div_lt_iff₀ hPim0] at hkbig
  have : ‖G 3‖ * HeckeReciprocalBound.bound 3 < ‖G 3‖ * HeckeReciprocalBound.bound 3 := by
    calc ‖G 3‖ * HeckeReciprocalBound.bound 3 < k * P.im := by linarith
      _ = (k * P.im * (HeckeReciprocalBound.bound 3)⁻¹) * HeckeReciprocalBound.bound 3 := by field_simp
      _ ≤ ‖G 3‖ * HeckeReciprocalBound.bound 3 := by gcongr
  exact lt_irrefl _ this

/-- **No tower of 2-isogeny determinants converges to the photon target**: a pointwise limit of `P`-periodic functions
is `P`-periodic, and `regularizedL η₀` is not, on `Re s = 3`. -/
theorem not_tower_of_periodic (F : ℕ → ℂ → ℂ) (hper : ∀ k s, F k (s + P) = F k s) :
    ¬ ∀ s : ℂ, s.re = 3 → Filter.Tendsto (fun k => F k s) Filter.atTop
      (nhds (HeckeReciprocal.regularizedL Bridge.Hurwitz.η₀ s)) := by
  intro hconv
  apply regL_not_periodic
  classical
  refine ⟨fun s => if s.re = 3 then HeckeReciprocal.regularizedL Bridge.Hurwitz.η₀ s else 0, ?_, ?_⟩
  · intro s
    have hre : (s + P).re = s.re := by simp [P_re]
    by_cases hs : s.re = 3
    · have hs' : (s + P).re = 3 := by rw [hre, hs]
      simp only [hs, hs', ite_true]
      have h1 := hconv s hs
      have h2 := hconv (s + P) hs'
      simp_rw [hper] at h2
      exact tendsto_nhds_unique h2 h1
    · have hs' : ¬ (s + P).re = 3 := by rw [hre]; exact hs
      show (if (s + P).re = 3 then _ else _) = (if s.re = 3 then _ else _)
      rw [if_neg hs, if_neg hs']
  · intro s hs
    simp [hs]

end Bridge.BowenLanford

end

end OAI

#print axioms OAI.Bridge.BowenLanford.pencil_det
#print axioms OAI.Bridge.BowenLanford.cusp_det_ne_zero
#print axioms OAI.Bridge.BowenLanford.trace_pow_eq_sum_orbits
#print axioms OAI.Bridge.BowenLanford.zeta_not_periodic
#print axioms OAI.Bridge.BowenLanford.not_tower_of_periodic
