-- VENDORED from intake/raw/plans_2026-11-01/doors/door3/Gas_scratch.lean@eb68545b (whole file, sealed as it is; source sha256 ccce20dceb4610a739b456433e249a047802328b42591d4642f6f6be732a5e92): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.NoGoXi

open Complex Filter Topology

noncomputable section

/-- local copy of `ClassicalRH.LeeYang.NSpinFull.isingZ` (verbatim body). -/
def isingZ (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : Fin n → ℂ) : ℂ :=
  (Finset.univ : Finset (Finset (Fin n))).sum fun S =>
    (S.prod fun i => z i) *
    ↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)))

theorem isingWeight_nonneg_le_one (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ : ∀ i j, 0 ≤ J i j) (S : Finset (Fin n)) :
    0 ≤ Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ∧
    Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [Real.exp_le_one_iff]
  have : 0 ≤ S.sum fun i => (Finset.univ \ S).sum fun j => J i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hJ i j
  nlinarith

theorem isingZ_empty_term (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) :
    ((∅ : Finset (Fin n)).prod fun i => (1:ℂ)) *
      ↑(Real.exp (-2 * β * ((∅ : Finset (Fin n)).sum fun i => (Finset.univ \ ∅).sum fun j => J i j))) = 1 := by
  simp

/-- **Perturbative bound**: `‖Z - 1‖ ≤ ∏(1+‖z_i‖) - 1` for any ferromagnet. -/
theorem norm_isingZ_sub_one_le (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ : ∀ i j, 0 ≤ J i j) (z : Fin n → ℂ) :
    ‖isingZ n J β z - 1‖ ≤ ∏ i, (1 + ‖z i‖) - 1 := by
  have h1 : ∏ i, (1 + ‖z i‖) = ∑ S : Finset (Fin n), ∏ i ∈ S, ‖z i‖ := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hempty : isingZ n J β z = 1 + ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (S.prod fun i => z i) * ↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) := by
    unfold isingZ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp
  have h2 : ∏ i, (1 + ‖z i‖) - 1 = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, ∏ i ∈ S, ‖z i‖ := by
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp
  rw [hempty, add_sub_cancel_left, h2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  obtain ⟨h0, h1'⟩ := isingWeight_nonneg_le_one n J β hβ hJ S
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => norm_nonneg _) h1'

/-- For nonnegative real fugacities the ferromagnet is `≥ 1`. -/
theorem one_le_isingZ_of_nonneg (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ : ∀ i j, 0 ≤ J i j) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    isingZ n J β (fun i => (z i : ℂ)) = ((∑ S : Finset (Fin n), (∏ i ∈ S, z i) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) : ℝ) : ℂ) ∧
    1 ≤ ∑ S : Finset (Fin n), (∏ i ∈ S, z i) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) := by
  constructor
  · unfold isingZ; push_cast; rfl
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul]
    have : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (∏ i ∈ S, z i) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Finset.prod_nonneg fun i _ => hz i) (Real.exp_pos _).le
    linarith

/-- local copies of the ruelle-folder definitions. -/
def primeFugacity {n : ℕ} (p : Fin n → ℝ) (s : ℂ) : Fin n → ℂ :=
  fun i => (p i : ℂ) ^ ((1 / 2 : ℂ) - s)

def primonZ (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (p : Fin n → ℝ) (s : ℂ) : ℂ :=
  isingZ n J β (primeFugacity p s)

theorem primeFugacity_real {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (σ : ℝ) :
    primeFugacity p (σ : ℂ) = fun i => (((p i) ^ (1 / 2 - σ) : ℝ) : ℂ) := by
  funext i
  unfold primeFugacity
  rw [show ((1 / 2 : ℂ) - (σ : ℂ)) = (((1 / 2 - σ : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (hp i).le]

/-- the summable majorant constant. -/
def Kgas : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(7 / 2 : ℝ))

theorem summable_Kgas : Summable (fun m : ℕ => (m : ℝ) ^ (-(7 / 2 : ℝ))) :=
  Real.summable_nat_rpow.2 (by norm_num)

theorem sum_fug_le {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q)
    {σ : ℝ} (hσ : 4 ≤ σ) :
    ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ Kgas := by
  have h1 : ∀ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := fun i =>
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by linarith [hq i] : 1 ≤ q i)) (by linarith)
  calc ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ ∑ i, ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ m ∈ Finset.univ.image q, (m : ℝ) ^ (-(7 / 2 : ℝ)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ Kgas := summable_Kgas.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)

theorem prod_one_add_le_exp {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, (1 + f i) ≤ Real.exp (∑ i, f i) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => by linarith [hf i]) fun i _ => ?_
  linarith [Real.add_one_le_exp (f i)]

/-- On the real ray `σ ≥ 4` every prime ferromagnet is real, `≥ 1`, and `≤ exp K`. -/
theorem primonZ_real_ray {n : ℕ} (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β) (hJ : ∀ i j, 0 ≤ J i j)
    (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q) {σ : ℝ} (hσ : 4 ≤ σ) :
    1 ≤ ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ∧
    ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ≤ Real.exp Kgas := by
  have hp : ∀ i, 0 < (q i : ℝ) := fun i => by exact_mod_cast (by linarith [hq i] : 0 < q i)
  unfold primonZ
  rw [primeFugacity_real _ hp]
  have hz : ∀ i, 0 ≤ ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => Real.rpow_nonneg (hp i).le _
  obtain ⟨he, hge⟩ := one_le_isingZ_of_nonneg n J β hβ hJ (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨hge, ?_⟩
  have hA := norm_isingZ_sub_one_le n J β hβ hJ (fun i => (((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ))
  rw [he] at hA
  have hnorm : ∀ i, ‖(((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ)‖ = ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hz i)]
  simp only [hnorm] at hA
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at hA
  have hp1 := prod_one_add_le_exp (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  have hp2 := sum_fug_le q hq hinj hσ
  have : ∑ S : Finset (Fin n), (∏ i ∈ S, ((q i : ℝ)) ^ (1 / 2 - σ)) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ≤ ∏ i, (1 + ((q i : ℝ)) ^ (1 / 2 - σ)) := by
    linarith
  exact this.trans (hp1.trans (Real.exp_le_exp.mpr hp2))

open RH.ConnectLeeYang in
/-- ξ is unbounded on the even integers (from the vendored NoGoXi lemmas). -/
theorem xi_unbounded (B : ℝ) : ∃ m : ℕ, 4 ≤ m ∧ B < ‖RH.Thesis.Xi.xi (m : ℂ)‖ := by
  obtain ⟨n, hn1, hn2⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_atTop.1 factorial_div_pow_tendsto) (B + 1))).exists
  refine ⟨2 * (n + 1), by omega, ?_⟩
  have := hn2.trans (xi_even_ge n)
  linarith

theorem strip_mem_of_ge {σ : ℝ} (h : 4 ≤ σ) : (σ : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
  show (1 : ℝ) / 2 < (σ : ℂ).re
  rw [Complex.ofReal_re]; linarith

/-- **NG (scalar gauge).**  No sequence of ferromagnetic prime-site partition functions, with arbitrary couplings
`J ≥ 0`, arbitrary `β > 0`, arbitrary (distinct, `≥ 2`) site bases and ARBITRARY constants `c_k`, converges to ξ. -/
theorem no_scalar_gauge (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ)
    (q : ∀ k, Fin (n k) → ℕ) (hβ : ∀ k, 0 < β k) (hJ : ∀ k i j, 0 ≤ J k i j)
    (hq : ∀ k i, 2 ≤ q k i) (hinj : ∀ k, Function.Injective (q k)) (c : ℕ → ℂ) :
    ¬ TendstoLocallyUniformlyOn (fun k s => c k * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s)
        RH.Thesis.Xi.xi atTop {s : ℂ | 1 / 2 < s.re} := by
  intro h
  have hpt : ∀ σ : ℝ, 4 ≤ σ → Tendsto (fun k => ‖c k‖ * ‖primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) (σ : ℂ)‖)
      atTop (𝓝 ‖RH.Thesis.Xi.xi (σ : ℂ)‖) := fun σ hσ => by
    have := (h.tendsto_at (strip_mem_of_ge hσ)).norm
    simpa [norm_mul] using this
  -- the constants are bounded
  have hM : ∀ᶠ k in atTop, ‖c k‖ ≤ ‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖ + 1 := by
    have := (hpt 4 le_rfl).eventually (gt_mem_nhds (lt_add_one ‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖))
    filter_upwards [this] with k hk
    have h1 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) (le_refl (4:ℝ))).1
    nlinarith [norm_nonneg (c k)]
  obtain ⟨m, hm4, hm⟩ := xi_unbounded (((‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖ + 1) * Real.exp Kgas))
  have hσ : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hle : ‖RH.Thesis.Xi.xi ((m : ℝ) : ℂ)‖ ≤ (‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖ + 1) * Real.exp Kgas := by
    refine le_of_tendsto (hpt m hσ) ?_
    filter_upwards [hM] with k hk
    have h2 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).2
    exact mul_le_mul hk h2 (norm_nonneg _) (by positivity)
  rw [Complex.ofReal_natCast] at hle
  linarith

/-- **NG (gauge law).**  If `c · Z_k → ξ` for ANY fixed gauge `c` and any ferromagnetic prime-site `Z_k`, then on the
real ray `σ ≥ 4`: `‖c σ‖ ≤ ‖ξ σ‖ ≤ e^K ‖c σ‖`. -/
theorem gauge_law (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ)
    (q : ∀ k, Fin (n k) → ℕ) (hβ : ∀ k, 0 < β k) (hJ : ∀ k i j, 0 ≤ J k i j)
    (hq : ∀ k i, 2 ≤ q k i) (hinj : ∀ k, Function.Injective (q k)) (c : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun k s => c s * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s)
        RH.Thesis.Xi.xi atTop {s : ℂ | 1 / 2 < s.re}) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖c σ‖ ≤ ‖RH.Thesis.Xi.xi σ‖ ∧ ‖RH.Thesis.Xi.xi σ‖ ≤ Real.exp Kgas * ‖c σ‖ := by
  have hpt : Tendsto (fun k => ‖c σ‖ * ‖primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) (σ : ℂ)‖)
      atTop (𝓝 ‖RH.Thesis.Xi.xi (σ : ℂ)‖) := by
    have := (h.tendsto_at (strip_mem_of_ge hσ)).norm
    simpa [norm_mul] using this
  constructor
  · refine ge_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h1 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).1
    nlinarith [norm_nonneg (c σ)]
  · refine le_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h2 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).2
    nlinarith [norm_nonneg (c σ)]

theorem sum_fug_le' {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q)
    {σ : ℝ} (hσ : 4 ≤ σ) :
    ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ (2 : ℝ) ^ (4 - σ) * Kgas := by
  have h1 : ∀ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ (2 : ℝ) ^ (4 - σ) * ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := fun i => by
    have hqi : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
    have e : ((q i : ℝ)) ^ (1 / 2 - σ) = ((q i : ℝ)) ^ (4 - σ) * ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hqi (by linarith)
  calc ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ ∑ i, (2 : ℝ) ^ (4 - σ) * ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (2 : ℝ) ^ (4 - σ) * ∑ m ∈ Finset.univ.image q, (m : ℝ) ^ (-(7 / 2 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ (2 : ℝ) ^ (4 - σ) * Kgas := by
        gcongr
        exact summable_Kgas.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- On the real ray `σ ≥ 4` every prime ferromagnet is real, `≥ 1`, and `≤ exp K`. -/
theorem primonZ_real_ray' {n : ℕ} (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β) (hJ : ∀ i j, 0 ≤ J i j)
    (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q) {σ : ℝ} (hσ : 4 ≤ σ) :
    1 ≤ ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ∧
    ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ≤ Real.exp ((2 : ℝ) ^ (4 - σ) * Kgas) := by
  have hp : ∀ i, 0 < (q i : ℝ) := fun i => by exact_mod_cast (by linarith [hq i] : 0 < q i)
  unfold primonZ
  rw [primeFugacity_real _ hp]
  have hz : ∀ i, 0 ≤ ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => Real.rpow_nonneg (hp i).le _
  obtain ⟨he, hge⟩ := one_le_isingZ_of_nonneg n J β hβ hJ (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨hge, ?_⟩
  have hA := norm_isingZ_sub_one_le n J β hβ hJ (fun i => (((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ))
  rw [he] at hA
  have hnorm : ∀ i, ‖(((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ)‖ = ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hz i)]
  simp only [hnorm] at hA
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at hA
  have hp1 := prod_one_add_le_exp (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  have hp2 := sum_fug_le' q hq hinj hσ
  have : ∑ S : Finset (Fin n), (∏ i ∈ S, ((q i : ℝ)) ^ (1 / 2 - σ)) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ≤ ∏ i, (1 + ((q i : ℝ)) ^ (1 / 2 - σ)) := by
    linarith
  exact this.trans (hp1.trans (Real.exp_le_exp.mpr hp2))


/-- **NG (sharp gauge law).**  The gauge must equal ξ on the real ray up to a factor `exp(K 2^{4-σ}) → 1`. -/
theorem gauge_law_sharp (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ)
    (q : ∀ k, Fin (n k) → ℕ) (hβ : ∀ k, 0 < β k) (hJ : ∀ k i j, 0 ≤ J k i j)
    (hq : ∀ k i, 2 ≤ q k i) (hinj : ∀ k, Function.Injective (q k)) (c : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun k s => c s * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s)
        RH.Thesis.Xi.xi atTop {s : ℂ | 1 / 2 < s.re}) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖c σ‖ ≤ ‖RH.Thesis.Xi.xi σ‖ ∧
      ‖RH.Thesis.Xi.xi σ‖ ≤ Real.exp ((2 : ℝ) ^ (4 - σ) * Kgas) * ‖c σ‖ := by
  have hpt : Tendsto (fun k => ‖c σ‖ * ‖primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) (σ : ℂ)‖)
      atTop (𝓝 ‖RH.Thesis.Xi.xi (σ : ℂ)‖) := by
    have := (h.tendsto_at (strip_mem_of_ge hσ)).norm
    simpa [norm_mul] using this
  constructor
  · refine ge_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h1 := (primonZ_real_ray' (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).1
    nlinarith [norm_nonneg (c σ)]
  · refine le_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h2 := (primonZ_real_ray' (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).2
    nlinarith [norm_nonneg (c σ)]
