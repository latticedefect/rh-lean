import Vendor.Whole.Dec18.SethWilsonNotes.WilsonLoops
import Vendor.Whole.Dec18.SethWilsonNotes.TorusTwoD

/-!
# The 2D torus of ym_gap carried by the one-link Wilson law and by the Hecke law

`YangMills.TorusTwoD` (ym_gap, `YMGap/TorusTwoD.lean` @ `8fa5111551`, here unchanged) is two-dimensional SU(2) lattice
gauge theory on a torus. Its partition function is Migdal's character expansion `Z(A) = Σ_j a_j^A`, with weights
`a₀ = 1`, `0 ≤ a_j ≤ q < 1` and `Σ a_j < ∞` (`Weights`). On it ym_gap proves:
- the chessboard;
- the vacuum term;
- the time defect `P(L) ≤ 2 q^{L²−1} s(1)`;
- exact compression `a_j ↦ a_j⁴`.

Here the weights come from the record's class laws.

* **The Wilson torus** (`wilsonWeights`). Migdal's weights for the Wilson action are the one-link decay ratios,
  `a_j = W_j(β)`. Their axioms come from Seth Schultz's chain (`RH.WilsonEdgeODE.wilson_sandwich`):
  `W₀ = 1`, `W_j > 0`, and `W_j ≤ W₁ʲ` at every positive coupling (`wilson_le_pow`, through `matched`). That gives
  `q = W₁ < 1` and summability.
* **The torus is a sum of Wilson loops** (`wilson_Z_eq_loops`). `Z(n + 1) = Σ_j ratio_j` of the `(n + 1)`-fold
  composition of the one-link law (`RH.WilsonLoops.ClassLaw.pow`).
* **Compression is composition** (`wilson_compress_a`, `wilson_compressN_a`). After `k` compressions the weights are
  the ratios of the `4ᵏ`-fold composition.
* **Its time defect falls with the string tension.** `P(L) ≤ 2 e^{−σ₁(β)(L² − 1)} s(1)`, with `σ₁ = −log W₁`
  (`wilson_torus_P_le`). At the bridge coupling it is `2 sech(η)^{L² − 1} s(1)`, `η = ½ log q`
  (`wilson_torus_P_couplingStar`).
* **The Hecke torus** (`heckeWeights`). The Hecke angle law gives weights `e^{−jη}/(j + 1)` at even `j` and `0` at odd
  `j`: an SO(3) torus with `q = 1/(3q)`. Its time defect falls at `log 3q` per unit area (`hecke_torus_P_le`), the
  rate of `RH.HeckeGauge.strip_gap`.

On the proof path: this joins ym_gap's 2D torus (the two-dimensional instance of its time-defect and compression doors) to
the class–gauge bridge's one-link Wilson law (`RH.ClassGaugeBridge`, `RH.WilsonEdgeODE`) and to the Hecke angle law
(`RH.HeckeAngleLaw`), through the area law of `RH.WilsonLoops`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WilsonTorus

open Real RH.BoostRotation RH.ClassGaugeBridge RH.HeckeAngleLaw RH.WilsonHecke RH.WilsonBessel RH.WilsonEdgeODE
  RH.WilsonLoops YangMills.TorusTwoD

/-! ## Every positive coupling is matched at spin ½ -/

/-- **`cosh` is onto `(1, ∞)`**: `η = log(c + √(c² − 1))`. -/
theorem exists_cosh_eq {c : ℝ} (hc : 1 < c) : ∃ η, 0 < η ∧ cosh η = c := by
  set s := √(c ^ 2 - 1) with hsdef
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = c ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hy : 1 < c + s := by linarith
  refine ⟨Real.log (c + s), Real.log_pos hy, ?_⟩
  rw [cosh_eq, exp_neg, exp_log (by linarith)]
  have hinv : (c + s)⁻¹ = c - s := by
    have hprod : (c + s) * (c - s) = 1 := by nlinarith [hs2]
    exact inv_eq_of_mul_eq_one_right hprod
  rw [hinv]
  ring

/-- **Every positive coupling is matched at spin ½**: `r1 β = sech η` for some `η > 0`. -/
theorem matched {β : ℝ} (hβ : 0 < β) : ∃ η, 0 < η ∧ r1 β = 1 / cosh η := by
  have h0 := r1_pos hβ
  have h1 := r1_lt_one β
  obtain ⟨η, hη, hc⟩ := exists_cosh_eq (c := 1 / r1 β) (by rw [lt_div_iff₀ h0]; linarith)
  exact ⟨η, hη, by rw [hc, one_div_one_div]⟩

/-- **The bridge coupling is positive** for `q > 1`. -/
theorem couplingStar_pos {q : ℝ} (hq : 1 < q) : 0 < couplingStar q := by
  have hb := (couplingStar_bounds hq).1
  have : 0 < 3 / 2 * (1 / cosh (rapidity q)) := by positivity
  linarith

theorem decayRatio_zero_eq {β : ℝ} (hβ : 0 < β) : decayRatio 0 β = 1 := by
  rw [decayRatio_eq 0 hβ]
  exact div_self (bJ_pos 1 (by positivity)).ne'

/-- **`W_j ≤ W₁ʲ` at every positive coupling** (Seth's chain, `j ≥ 2`). -/
theorem wilson_le_pow {β : ℝ} (hβ : 0 < β) (j : ℕ) : decayRatio j β ≤ decayRatio 1 β ^ j := by
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j
    · rw [decayRatio_zero_eq hβ, pow_zero]
    · rw [pow_one]
  · obtain ⟨η, hη, hr⟩ := matched hβ
    obtain ⟨-, h1, h2⟩ := wilson_sandwich hβ hη hr h
    exact (h1.trans h2).le

/-! ## The Wilson torus -/

/-- **The one-link Wilson law as a 2D torus**: Migdal's weights `a_j = W_j(β)`, `q = W₁(β)`. -/
def wilsonWeights (β : ℝ) (hβ : 0 < β) : Weights where
  a j := decayRatio j β
  a_zero := decayRatio_zero_eq hβ
  nonneg j := (decayRatio_pos j hβ).le
  q := decayRatio 1 β
  q_lt_one := r1_lt_one β
  le_q j := by
    have h0 := decayRatio_pos 1 hβ
    have h1 : decayRatio 1 β < 1 := r1_lt_one β
    calc decayRatio (j + 1) β ≤ decayRatio 1 β ^ (j + 1) := wilson_le_pow hβ (j + 1)
      _ ≤ decayRatio 1 β := pow_le_of_le_one h0.le h1.le (by omega)
  summable :=
    Summable.of_nonneg_of_le (fun j => (decayRatio_pos j hβ).le) (wilson_le_pow hβ)
      (summable_geometric_of_lt_one (decayRatio_pos 1 hβ).le (r1_lt_one β))

/-- **The torus is a sum of Wilson loops**: `Z(n + 1) = Σ_j ratio_j((n + 1)-fold composition)`. -/
theorem wilson_Z_eq_loops {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (wilsonWeights β hβ).Z (n + 1) = ∑' j, ((wilsonLaw β).pow n).ratio j := by
  show (∑' j, decayRatio j β ^ (n + 1)) = _
  simp_rw [wilson_area_law]

/-- **One compression is the composition of four plaquettes**. -/
theorem wilson_compress_a {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    (wilsonWeights β hβ).compress.a j = ((wilsonLaw β).pow 3).ratio j := by
  show decayRatio j β ^ 4 = _
  rw [wilson_area_law]

theorem compressN_a (W : Weights) (k j : ℕ) : (W.compressN k).a j = W.a j ^ (4 ^ k) := by
  induction k with
  | zero => simp [Weights.compressN]
  | succ k ih =>
    show (W.compressN k).a j ^ 4 = _
    rw [ih, ← pow_mul, ← pow_succ]

/-- **`k` compressions are the composition of `4ᵏ` plaquettes**. -/
theorem wilson_compressN_a {β : ℝ} (hβ : 0 < β) (k j : ℕ) :
    ((wilsonWeights β hβ).compressN k).a j = ((wilsonLaw β).pow (4 ^ k - 1)).ratio j := by
  rw [compressN_a, wilson_area_law, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))]
  rfl

/-- **The Wilson torus's time defect falls with the string tension**:
`P(L) ≤ 2 e^{−σ₁(β)(L² − 1)} s(1)`, `σ₁ = −log W₁`. -/
theorem wilson_torus_P_le {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L) :
    (wilsonWeights β hβ).P L ≤ 2 * (exp (-(tension 1 β * ((L * L - 1 : ℕ) : ℝ))) * (wilsonWeights β hβ).s 1) := by
  have h := (wilsonWeights β hβ).P_le hL
  have e : (wilsonWeights β hβ).q ^ (L * L - 1) = exp (-(tension 1 β * ((L * L - 1 : ℕ) : ℝ))) := by
    show decayRatio 1 β ^ (L * L - 1) = _
    unfold tension
    rw [neg_mul, neg_neg, mul_comm, ← exp_log (decayRatio_pos 1 hβ), ← exp_nat_mul, exp_log (decayRatio_pos 1 hβ)]
    rw [mul_comm]
  rw [e] at h
  exact h

/-- **At the bridge coupling**: `P(L) ≤ 2 sech(η)^{L² − 1} s(1)`, `η = ½ log q`. -/
theorem wilson_torus_P_couplingStar {q : ℝ} (hq : 1 < q) {L : ℕ} (hL : 1 ≤ L) :
    (wilsonWeights (couplingStar q) (couplingStar_pos hq)).P L ≤
      2 * ((1 / cosh (rapidity q)) ^ (L * L - 1) * (wilsonWeights (couplingStar q) (couplingStar_pos hq)).s 1) := by
  have h := (wilsonWeights (couplingStar q) (couplingStar_pos hq)).P_le hL
  have e : (wilsonWeights (couplingStar q) (couplingStar_pos hq)).q = 1 / cosh (rapidity q) :=
    (couplingStar_spec hq).2
  rw [e] at h
  exact h

/-! ## The Hecke torus -/

theorem exp_neg_rapidity_mul {q : ℝ} (hq : 1 < q) (j : ℕ) :
    exp (-((j : ℝ) * rapidity q)) = (1 / √q) ^ j := by
  rw [show -((j : ℝ) * rapidity q) = (j : ℝ) * (-rapidity q) by ring, exp_nat_mul, exp_neg,
    exp_rapidity (by linarith), one_div]

/-- **The Hecke angle law as a 2D torus**: weights `e^{−jη}/(j + 1)` at even `j`, `0` at odd `j`; `q = 1/(3q)`. -/
def heckeWeights (q : ℝ) (hq : 1 < q) : Weights where
  a j := (heckeLaw q).ratio j
  a_zero := by rw [heckeLaw_ratio hq]; simp
  nonneg j := by
    rw [heckeLaw_ratio hq]
    split_ifs
    · positivity
    · exact le_rfl
  q := 1 / (3 * q)
  q_lt_one := by rw [div_lt_one (by linarith)]; linarith
  le_q j := by
    rw [heckeLaw_ratio hq]
    split_ifs with he
    · obtain ⟨m, hm⟩ := he
      have hm1 : 1 ≤ m := by omega
      rw [exp_neg_rapidity_mul hq]
      have hs : 0 < √q := sqrt_pos.2 (by linarith)
      have hsq : √q ^ 2 = q := sq_sqrt (by linarith)
      have e : (1 / √q) ^ (j + 1) = (1 / q) ^ m := by
        rw [show j + 1 = 2 * m by omega, pow_mul, one_div_pow, one_div_pow, hsq, one_div_pow]
      rw [e]
      have h1 : (1 / q) ^ m ≤ 1 / q := pow_le_of_le_one (by positivity)
        (by rw [div_le_one (by linarith)]; linarith) (by omega)
      have h3 : (3 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
        have : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
        linarith
      calc (1 / q) ^ m / (((j + 1 : ℕ) : ℝ) + 1) ≤ (1 / q) / 3 :=
            div_le_div₀ (by positivity) h1 (by norm_num) h3
        _ = 1 / (3 * q) := by field_simp
    · positivity
  summable := by
    have hs : 0 < √q := sqrt_pos.2 (by linarith)
    have hlt : 1 / √q < 1 := by
      rw [div_lt_one hs]
      have : (1 : ℝ) < √q := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) hq
      exact this
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      (summable_geometric_of_lt_one (by positivity) hlt)
    · rw [heckeLaw_ratio hq]; split_ifs
      · positivity
      · exact le_rfl
    · rw [heckeLaw_ratio hq]
      split_ifs
      · rw [exp_neg_rapidity_mul hq]
        exact div_le_self (by positivity) (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)
      · positivity

/-- **The Hecke torus's time defect falls at `log 3q` per unit area**: `P(L) ≤ 2 (1/(3q))^{L² − 1} s(1)`. -/
theorem hecke_torus_P_le {q : ℝ} (hq : 1 < q) {L : ℕ} (hL : 1 ≤ L) :
    (heckeWeights q hq).P L ≤ 2 * ((1 / (3 * q)) ^ (L * L - 1) * (heckeWeights q hq).s 1) :=
  (heckeWeights q hq).P_le hL

/-- **The Hecke torus is a sum of Hecke loops**: `Z(n + 1) = Σ_j ratio_j((n + 1)-fold composition)`. -/
theorem hecke_Z_eq_loops {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (heckeWeights q hq).Z (n + 1) = ∑' j, ((heckeLaw q).pow n).ratio j := by
  show (∑' j, (heckeLaw q).ratio j ^ (n + 1)) = _
  simp_rw [ClassLaw.ratio_pow]

end RH.WilsonTorus
