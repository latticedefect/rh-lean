import Vendor.Whole.Dec18.SethWilsonNotes.WilsonLoops
import Vendor.Whole.Dec14.GapSurvival.GapSurvival

/-!
# The Brandt graph's Hecke operators as Wilson-loop characters, against the 2D Wilson string

On a `(q + 1)`-regular Hecke matrix `T`, `T_{q^k} = heckeMat q T k` (`RH.GapSurvival`) acts on an eigenvector of
Satake angle `θ` (`λ = 2√q cos θ`) by `q^{k/2} U_k(cos θ) = q^{k/2} χ_k(θ)` (`heckeSeq_satake`,
`heckeMat_mulVec_eigen`): the spin-`k/2` character of the angle, the same character whose ratio the Wilson loops of
`RH.WilsonLoops` multiply. On the vacuum (`λ = q + 1`, the boost `η = ½ log q`) it acts by `q^{k/2} B_k(η)`
(`heckeSeq_vacuum`), at the Ramanujan edge (`λ = 2√q`) by `q^{k/2}(k + 1)` (`heckeSeq_edge`).

* **Every Ramanujan cusp mode is suppressed at least as much as the edge**: `|a_k(λ)|/a_k(q + 1) ≤ H_k(η)` for
  `|λ| ≤ 2√q` (`cusp_over_vacuum`, from `|U_k(c)| ≤ k + 1` on `|c| ≤ 1`, `abs_cu_le`), with equality at the edge
  (`edge_over_vacuum`).
* **Against the 2D Wilson loops at the bridge coupling** `β*(q)`: the cusp suppression is strictly below the fundamental
  area law, `|a_k(λ)|/a_k(q + 1) < W₁(β*)ᵏ`, and the edge is strictly above the spin-`k/2` loop,
  `W_k(β*) < a_k(2√q)/a_k(q + 1)` (`cusp_below_wilson`, `wilson_below_edge_brandt`; `k ≥ 2`).
* **The Ihara cycle weights.** Ihara–Bass's per-mode factor is `1 − λu + qu² = (1 − αu)(1 − βu)` (`ihara_factor`), and
  the cycle expansion's weight of the mode at length `m` is `p_m = αᵐ + βᵐ` (`ihPow`, `ihPow_roots`), with
  `p_m = a_m − q a_{m−2}` (`ihPow_eq_hecke`). The vacuum gives `qᵐ + 1`, a Ramanujan mode `2q^{m/2} cos mθ`
  (`ihPow_cos`). So every cusp weight is at most `sech(mη)` of the vacuum's, and that is at most `W₁(β*)ᵐ`
  (`ihara_cusp_le_wilson`).
* **At level 167** (`q = 2`, the Brandt matrix `B₂(167)` of `RH.EsTower.L167data`, Ramanujan by
  `L167_ramanujan_abs_vendored`): the vacuum row sums of `T_{2^k}` are `a_k(3)` (`brandt167_vacuum`), and every cusp
  eigenvector obeys both bounds (`brandt167_cusp`, `brandt167_ihara`).

On the proof path: these join the class–gauge bridge's Wilson side (`RH.WilsonLoops`, `RH.WilsonEdgeODE`) to the Brandt
graph's Hecke operators and Ihara cycles (`RH.GapSurvival`, `RH.IharaKM`'s cycle expansion, per mode).
-/

set_option autoImplicit false

noncomputable section

namespace RH.BrandtLoops

open Real Matrix RH.BoostRotation RH.ClassGaugeBridge RH.HeckeAngleLaw RH.WilsonHecke RH.WilsonEdgeODE RH.WilsonLoops
  RH.GapSurvival

/-! ## The Hecke operators at a Satake angle -/

/-- **`a_k(2√q c) = q^{k/2} U_k(c)`**: Hecke's recursion is the Chebyshev recursion scaled by `√q`. -/
theorem heckeSeq_satake (q c : ℝ) (hq : 0 ≤ q) : ∀ k : ℕ, heckeSeq q (2 * √q * c) k = √q ^ k * cu k c
  | 0 => by show (1 : ℝ) = _; rw [cu_zero]; ring
  | 1 => by show 2 * √q * c = _; rw [cu_one]; ring
  | k + 2 => by
    have h0 := heckeSeq_satake q c hq k
    have h1 := heckeSeq_satake q c hq (k + 1)
    have hs : √q ^ 2 = q := sq_sqrt hq
    show 2 * √q * c * heckeSeq q (2 * √q * c) (k + 1) - q * heckeSeq q (2 * √q * c) k = _
    rw [h0, h1, cu_succ_succ]
    linear_combination (√q ^ k * cu k c) * hs

/-- **`T_{q^k}` on an eigenvector**: if `T v = λ v` then `heckeMat q T k v = a_k(λ) v`. -/
theorem heckeMat_mulVec_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (T : Matrix ι ι ℝ) (v : ι → ℝ)
    (lam : ℝ) (hv : T *ᵥ v = lam • v) : ∀ k : ℕ, heckeMat q T k *ᵥ v = heckeSeq q lam k • v
  | 0 => by
    show (1 : Matrix ι ι ℝ) *ᵥ v = (1 : ℝ) • v
    rw [one_mulVec, one_smul]
  | 1 => hv
  | k + 2 => by
    have h0 := heckeMat_mulVec_eigen q T v lam hv k
    have h1 := heckeMat_mulVec_eigen q T v lam hv (k + 1)
    show (T * heckeMat q T (k + 1) - q • heckeMat q T k) *ᵥ v =
      (lam * heckeSeq q lam (k + 1) - q * heckeSeq q lam k) • v
    rw [sub_mulVec, ← mulVec_mulVec, h1, mulVec_smul, hv, smul_mulVec, h0]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem two_sqrt_mul_cosh {q : ℝ} (hq : 0 < q) : q + 1 = 2 * √q * cosh (rapidity q) := by
  have hs : √q ≠ 0 := (sqrt_pos.2 hq).ne'
  rw [cosh_rapidity hq]
  field_simp

/-- **The vacuum**: `a_k(q + 1) = q^{k/2} B_k(η)`, `η = ½ log q`. -/
theorem heckeSeq_vacuum {q : ℝ} (hq : 0 < q) (k : ℕ) : heckeSeq q (q + 1) k = √q ^ k * boostChar k (rapidity q) := by
  rw [two_sqrt_mul_cosh hq, heckeSeq_satake q _ hq.le, cu_cosh]

theorem heckeSeq_vacuum_pos {q : ℝ} (hq : 0 < q) (k : ℕ) : 0 < heckeSeq q (q + 1) k := by
  rw [heckeSeq_vacuum hq]
  exact mul_pos (pow_pos (sqrt_pos.2 hq) k) (boostChar_pos k _)

/-- **The Ramanujan edge**: `a_k(2√q) = q^{k/2}(k + 1)`. -/
theorem heckeSeq_edge {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : heckeSeq q (2 * √q) k = √q ^ k * ((k : ℝ) + 1) := by
  rw [show 2 * √q = 2 * √q * 1 by ring, heckeSeq_satake q 1 hq, cu_at_one]

/-- **`|U_k(c)| ≤ k + 1` on `|c| ≤ 1`**. -/
theorem abs_cu_le {c : ℝ} (hc : |c| ≤ 1) (k : ℕ) : |cu k c| ≤ (k : ℝ) + 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have e : c = cos (arccos c) := (cos_arccos h1 h2).symm
  rw [e, ← su2Char_eq_cu]
  unfold su2Char
  calc |∑ j ∈ Finset.range (k + 1), cos (((k : ℝ) - 2 * j) * arccos c)|
      ≤ ∑ j ∈ Finset.range (k + 1), |cos (((k : ℝ) - 2 * j) * arccos c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => abs_cos_le_one _
    _ = (k : ℝ) + 1 := by simp

/-- **A Ramanujan mode**: `|λ| ≤ 2√q` gives `|a_k(λ)| ≤ q^{k/2}(k + 1)`. -/
theorem abs_heckeSeq_le {q lam : ℝ} (hq : 0 < q) (hlam : |lam| ≤ 2 * √q) (k : ℕ) :
    |heckeSeq q lam k| ≤ √q ^ k * ((k : ℝ) + 1) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have h2s : 0 < 2 * √q := by positivity
  have hc : |lam / (2 * √q)| ≤ 1 := by
    rw [abs_div, abs_of_pos h2s, div_le_one h2s]; exact hlam
  have e : lam = 2 * √q * (lam / (2 * √q)) := by field_simp
  rw [e, heckeSeq_satake q _ hq.le, abs_mul, abs_pow, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (abs_cu_le hc k) (pow_pos hs k).le

/-- **Every Ramanujan cusp mode is suppressed at least as much as the edge**: `|a_k(λ)|/a_k(q + 1) ≤ H_k(η)`. -/
theorem cusp_over_vacuum {q lam : ℝ} (hq : 0 < q) (hlam : |lam| ≤ 2 * √q) (k : ℕ) :
    |heckeSeq q lam k| / heckeSeq q (q + 1) k ≤ heckeEdge k (rapidity q) := by
  rw [heckeSeq_vacuum hq]
  unfold heckeEdge
  have hB := boostChar_pos k (rapidity q)
  have hs : 0 < √q ^ k := pow_pos (sqrt_pos.2 hq) k
  rw [div_le_div_iff₀ (mul_pos hs hB) hB]
  have := abs_heckeSeq_le hq hlam k
  calc |heckeSeq q lam k| * boostChar k (rapidity q) ≤ √q ^ k * ((k : ℝ) + 1) * boostChar k (rapidity q) :=
        mul_le_mul_of_nonneg_right this hB.le
    _ = ((k : ℝ) + 1) * (√q ^ k * boostChar k (rapidity q)) := by ring

/-- **The edge attains it**: `a_k(2√q)/a_k(q + 1) = H_k(η)`. -/
theorem edge_over_vacuum {q : ℝ} (hq : 0 < q) (k : ℕ) :
    heckeSeq q (2 * √q) k / heckeSeq q (q + 1) k = heckeEdge k (rapidity q) := by
  rw [← heckePow_eq_heckeSeq, ← heckePow_eq_heckeSeq, edge_ratio hq k]
  rfl

/-! ## Against the 2D Wilson loops at the bridge coupling -/

/-- **The cusp is suppressed strictly below the fundamental area law at `β*(q)`**: for `|λ| ≤ 2√q`, `k ≥ 2`,
`|a_k(λ)|/a_k(q + 1) < W₁(β*(q))ᵏ`. -/
theorem cusp_below_wilson {q lam : ℝ} (hq : 1 < q) (hlam : |lam| ≤ 2 * √q) {k : ℕ} (hk : 2 ≤ k) :
    |heckeSeq q lam k| / heckeSeq q (q + 1) k < decayRatio 1 (couplingStar q) ^ k :=
  (cusp_over_vacuum (by linarith) hlam k).trans_lt
    (edge_lt_decayRatio_one_pow (rapidity_pos hq) (couplingStar_spec hq).2 hk)

/-- **The spin-`k/2` Wilson loop is strictly below the edge at `β*(q)`**: `W_k(β*) < a_k(2√q)/a_k(q + 1)`. -/
theorem wilson_below_edge_brandt {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 2 ≤ k) :
    decayRatio k (couplingStar q) < heckeSeq q (2 * √q) k / heckeSeq q (q + 1) k := by
  have h := (wilson_lt_edge_couplingStar hq hk).1
  rw [edge_ratio (by linarith) k] at h
  rw [edge_over_vacuum (by linarith) k]
  exact h

/-! ## The Ihara cycle weights, per mode -/

/-- **Ihara–Bass's factor of one mode**: `(1 − αu)(1 − βu) = 1 − (α + β)u + αβu²`. -/
theorem ihara_factor (α β u : ℝ) : (1 - α * u) * (1 - β * u) = 1 - (α + β) * u + α * β * u ^ 2 := by ring

/-- **The cycle-expansion weight of one mode at length `m`**: `p₀ = 2`, `p₁ = λ`, `p_{m+2} = λ p_{m+1} − q p_m`. -/
def ihPow (q lam : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => lam
  | m + 2 => lam * ihPow q lam (m + 1) - q * ihPow q lam m

/-- **It is the power sum `αᵐ + βᵐ`** of the roots of `x² − λx + q`. -/
theorem ihPow_roots (α β : ℝ) : ∀ m : ℕ, ihPow (α * β) (α + β) m = α ^ m + β ^ m
  | 0 => by show (2 : ℝ) = _; ring
  | 1 => by show α + β = _; ring
  | m + 2 => by
    show (α + β) * ihPow (α * β) (α + β) (m + 1) - α * β * ihPow (α * β) (α + β) m = _
    rw [ihPow_roots α β m, ihPow_roots α β (m + 1)]
    ring

/-- **In Hecke terms**: `p_{m+2} = a_{m+2} − q a_m`. -/
theorem ihPow_eq_hecke (q lam : ℝ) : ∀ m : ℕ, ihPow q lam (m + 2) = heckeSeq q lam (m + 2) - q * heckeSeq q lam m
  | 0 => by
    show lam * lam - q * 2 = lam * lam - q * 1 - q * 1
    ring
  | 1 => by
    show lam * (lam * lam - q * 2) - q * lam = lam * (lam * lam - q * 1) - q * lam - q * lam
    ring
  | m + 2 => by
    have h0 := ihPow_eq_hecke q lam m
    have h1 := ihPow_eq_hecke q lam (m + 1)
    show lam * ihPow q lam (m + 3) - q * ihPow q lam (m + 2) =
      (lam * heckeSeq q lam (m + 3) - q * heckeSeq q lam (m + 2)) -
        q * (lam * heckeSeq q lam (m + 1) - q * heckeSeq q lam m)
    rw [h1, h0]
    have e : heckeSeq q lam (m + 3) = lam * heckeSeq q lam (m + 2) - q * heckeSeq q lam (m + 1) := rfl
    ring

/-- **The vacuum's weight** `qᵐ + 1`. -/
theorem ihPow_vacuum (q : ℝ) (m : ℕ) : ihPow q (q + 1) m = q ^ m + 1 := by
  have h := ihPow_roots q 1 m
  rw [mul_one, one_pow] at h
  exact h

/-- **A Satake mode's weight** `2q^{m/2} cos mθ`. -/
theorem ihPow_cos (q θ : ℝ) (hq : 0 ≤ q) : ∀ m : ℕ, ihPow q (2 * √q * cos θ) m = 2 * √q ^ m * cos (m * θ)
  | 0 => by show (2 : ℝ) = _; simp
  | 1 => by show 2 * √q * cos θ = _; simp
  | m + 2 => by
    have h0 := ihPow_cos q θ hq m
    have h1 := ihPow_cos q θ hq (m + 1)
    have hs : √q ^ 2 = q := sq_sqrt hq
    show 2 * √q * cos θ * ihPow q (2 * √q * cos θ) (m + 1) - q * ihPow q (2 * √q * cos θ) m = _
    rw [h0, h1]
    have hc : cos (((m + 2 : ℕ) : ℝ) * θ) = 2 * cos θ * cos (((m + 1 : ℕ) : ℝ) * θ) - cos ((m : ℝ) * θ) := by
      have e1 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have e2 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, cos_add, cos_sub]; ring
    rw [hc]
    linear_combination (2 * √q ^ m * cos ((m : ℝ) * θ)) * hs

/-- **A Ramanujan mode's weight is at most `2q^{m/2}`**. -/
theorem abs_ihPow_le {q lam : ℝ} (hq : 0 < q) (hlam : |lam| ≤ 2 * √q) (m : ℕ) : |ihPow q lam m| ≤ 2 * √q ^ m := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have h2s : 0 < 2 * √q := by positivity
  have hc : |lam / (2 * √q)| ≤ 1 := by
    rw [abs_div, abs_of_pos h2s, div_le_one h2s]; exact hlam
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have e : lam = 2 * √q * cos (arccos (lam / (2 * √q))) := by rw [cos_arccos h1 h2]; field_simp
  rw [e, ihPow_cos q _ hq.le, abs_mul, abs_mul, abs_two, abs_of_pos (pow_pos hs m)]
  calc 2 * √q ^ m * |cos (m * arccos (lam / (2 * √q)))| ≤ 2 * √q ^ m * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
    _ = 2 * √q ^ m := mul_one _

/-- **`cosh(mη) ≥ cosh(η)ᵐ`** for `η ≥ 0`. -/
theorem cosh_pow_le {η : ℝ} (hη : 0 ≤ η) : ∀ m : ℕ, cosh η ^ m ≤ cosh (m * η)
  | 0 => by simp
  | m + 1 => by
    have ih := cosh_pow_le hη m
    have hs : 0 ≤ sinh ((m : ℝ) * η) * sinh η :=
      mul_nonneg (sinh_nonneg_iff.2 (by positivity)) (sinh_nonneg_iff.2 hη)
    have hc : 0 ≤ cosh η := (cosh_pos η).le
    rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * η = (m : ℝ) * η + η by push_cast; ring, cosh_add]
    nlinarith [mul_le_mul_of_nonneg_right ih hc]

/-- **Every Ramanujan cusp mode's cycle weight is below the fundamental area law at `β*(q)`**:
`|p_m(λ)|/p_m(q + 1) ≤ sech(mη) ≤ W₁(β*)ᵐ`. -/
theorem ihara_cusp_le_wilson {q lam : ℝ} (hq : 1 < q) (hlam : |lam| ≤ 2 * √q) (m : ℕ) :
    |ihPow q lam m| / ihPow q (q + 1) m ≤ decayRatio 1 (couplingStar q) ^ m := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 hq0
  have hη := (rapidity_pos hq).le
  rw [ihPow_vacuum, show decayRatio 1 (couplingStar q) = r1 (couplingStar q) from rfl, (couplingStar_spec hq).2,
    div_pow, one_pow]
  have hcm : cosh (m * rapidity q) = (q ^ m + 1) / (2 * √q ^ m) := by
    have e1 : exp ((m : ℝ) * rapidity q) = √q ^ m := by rw [exp_nat_mul, exp_rapidity hq0]
    have hsm : 0 < √q ^ m := pow_pos hs m
    rw [cosh_eq, exp_neg, e1]
    have hq' : q ^ m = √q ^ m * √q ^ m := by rw [← mul_pow, mul_self_sqrt hq0.le]
    rw [hq']
    field_simp
  have hpos : 0 < q ^ m + 1 := by positivity
  have hcpos : 0 < cosh (rapidity q) ^ m := pow_pos (cosh_pos _) m
  rw [div_le_div_iff₀ hpos hcpos, one_mul]
  have h1 := abs_ihPow_le hq0 hlam m
  have h2 := cosh_pow_le hη m
  rw [hcm] at h2
  have h3 : cosh (rapidity q) ^ m * (2 * √q ^ m) ≤ q ^ m + 1 := by
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  calc |ihPow q lam m| * cosh (rapidity q) ^ m ≤ 2 * √q ^ m * cosh (rapidity q) ^ m :=
        mul_le_mul_of_nonneg_right h1 hcpos.le
    _ ≤ q ^ m + 1 := by linarith

/-! ## At level 167 -/

/-- **The vacuum of `B₂(167)`**: every row of `T_{2^k}` sums to `a_k(3)`. -/
theorem brandt167_vacuum (k : ℕ) (i : Fin 15) :
    ∑ j, heckeMat (2 : ℝ) (RH.EsTower.L167data.B 2) k i j = heckeSeq (2 : ℝ) 3 k := by
  have hr : ∀ i, ∑ j, RH.EsTower.L167data.B 2 i j = 3 := by
    intro i
    have h := RH.EsTower.L167data.facts.rowSum 2 (Set.mem_singleton 2) i
    rw [h]; norm_num
  exact heckeMat_rowsum (2 : ℝ) _ 3 hr k i

/-- **Every cusp eigenvector of `B₂(167)`**: `T_{2^k}` acts by `a_k(λ)`, and for `k ≥ 2`
`|a_k(λ)|/a_k(3) < W₁(β*(2))ᵏ`. -/
theorem brandt167_cusp (v : Fin 15 → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : RH.EsTower.L167data.m ⬝ᵥ v = 0)
    (hev : RH.EsTower.L167data.B 2 *ᵥ v = lam • v) {k : ℕ} (hk : 2 ≤ k) :
    heckeMat (2 : ℝ) (RH.EsTower.L167data.B 2) k *ᵥ v = heckeSeq (2 : ℝ) lam k • v ∧
      |heckeSeq (2 : ℝ) lam k| / heckeSeq (2 : ℝ) 3 k < decayRatio 1 (couplingStar 2) ^ k := by
  refine ⟨heckeMat_mulVec_eigen 2 _ v lam hev k, ?_⟩
  have h := cusp_below_wilson (q := 2) (by norm_num) (RH.EsTower.L167_ramanujan_abs_vendored v lam hv hperp hev) hk
  rwa [show (2 : ℝ) + 1 = 3 by norm_num] at h

/-- **Every cusp eigenvector of `B₂(167)`, Ihara's weights**: `|p_m(λ)|/p_m(3) ≤ W₁(β*(2))ᵐ`. -/
theorem brandt167_ihara (v : Fin 15 → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : RH.EsTower.L167data.m ⬝ᵥ v = 0)
    (hev : RH.EsTower.L167data.B 2 *ᵥ v = lam • v) (m : ℕ) :
    |ihPow 2 lam m| / ihPow 2 3 m ≤ decayRatio 1 (couplingStar 2) ^ m := by
  have h := ihara_cusp_le_wilson (q := 2) (by norm_num) (RH.EsTower.L167_ramanujan_abs_vendored v lam hv hperp hev) m
  rwa [show (2 : ℝ) + 1 = 3 by norm_num] at h

end RH.BrandtLoops
