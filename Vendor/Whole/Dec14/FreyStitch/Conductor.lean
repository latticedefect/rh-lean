import Vendor.Whole.Dec14.FreyStitch.FreyStitch
import Vendor.Whole.Dec13.AlpogeStatements.SzpiroConjecture

/-!
# The conductor of the Frey curve, in Alpöge's definitions

Alpöge's `conductorExponent E` (`SzpiroConjecture.Corollaries.ConductorCount`) is the least `f` with
`f + components(κ) = v(Δ_W) + 1`, taken over the integral models `W` of `E` over `ℤ_p` that are in Tate form `κ` (Ogg's
formula). `conductor E = ∏ p ^ conductorExponent`.

* `componentCount_le`: in every Tate form but `I₀`, `κ` has at most `v(Δ_W)` components (ten Kodaira cases, from the
  coefficient orders through `b₂, b₄, b₆, b₈`). So every exponent off `I₀` is at least `1`.
* `norm_Δ_le`: if one integral model has `p ∤ c₄`, every integral model has `‖Δ‖` at most its `‖Δ‖`.
* `conductorExponent_eq_one` (a model with `p ∣ Δ`, `p ∤ c₄`) and `conductorExponent_eq_zero` (a model with `p ∤ Δ`).
* For the FLT tree's Frey curve:
  - `freyCurveInt_baseChange`: `freyCurveInt` is integral (`4 ∣ bᵖ − 1 − aᵖ`, `16 ∣ aᵖbᵖ`);
  - `2⁸ Δ = (abc)^{2p}`, `c₄ = a^{2p} + aᵖbᵖ + b^{2p}`;
  - `ℓ ∣ Δ ⇔ ℓ ∣ abc`, and `ℓ ∤ c₄` there;
  - `conductorExponent_frey`: the exponent is `1` at `ℓ ∣ abc` and `0` elsewhere;
  - **`conductor_freyCurve`: `conductor (freyCurve P) = rad(abc)`.**
* `isGloballyMinimal_frey`: `freyCurveInt` is globally minimal in Alpöge's sense.
* `szpiro_frey_of_overRationals`: Alpöge's `OverRationals` on the Frey curve, with its conductor `rad(abc)`.
* `freyPackage_szpiro`: `|Δ| ≤ K · conductor^{6+ε}` for every Frey package, from OpenAI's abc.
-/

set_option autoImplicit false

open Alpoge.SzpiroConjecture.Corollaries.ConductorCount

namespace RH.FreyStitch

/-! ## Divisibility of `b₂, b₄, b₆, b₈, Δ` from the coefficients -/

section Orders

variable {R : Type*} [CommRing R] (π : R) {W : WeierstrassCurve R}

theorem dvd_b₂ {i1 i2 e : ℕ} (h1 : π ^ i1 ∣ W.a₁) (h2 : π ^ i2 ∣ W.a₂) (he1 : e ≤ 2 * i1) (he2 : e ≤ i2) :
    π ^ e ∣ W.b₂ := by
  rw [WeierstrassCurve.b₂]
  refine dvd_add ((pow_dvd_pow π (by omega : e ≤ i1 * 2)).trans ?_) ((pow_dvd_pow π he2).trans (h2.mul_left _))
  rw [pow_mul]; exact pow_dvd_pow_of_dvd h1 2

theorem dvd_b₄ {i1 i3 i4 e : ℕ} (h1 : π ^ i1 ∣ W.a₁) (h3 : π ^ i3 ∣ W.a₃) (h4 : π ^ i4 ∣ W.a₄)
    (he1 : e ≤ i1 + i3) (he2 : e ≤ i4) : π ^ e ∣ W.b₄ := by
  rw [WeierstrassCurve.b₄]
  refine dvd_add ((pow_dvd_pow π he2).trans (h4.mul_left _)) ((pow_dvd_pow π he1).trans ?_)
  rw [pow_add]; exact mul_dvd_mul h1 h3

theorem dvd_b₆ {i3 i6 e : ℕ} (h3 : π ^ i3 ∣ W.a₃) (h6 : π ^ i6 ∣ W.a₆) (he1 : e ≤ 2 * i3) (he2 : e ≤ i6) :
    π ^ e ∣ W.b₆ := by
  rw [WeierstrassCurve.b₆]
  refine dvd_add ((pow_dvd_pow π (by omega : e ≤ i3 * 2)).trans ?_) ((pow_dvd_pow π he2).trans (h6.mul_left _))
  rw [pow_mul]; exact pow_dvd_pow_of_dvd h3 2

theorem dvd_b₈ {i1 i2 i3 i4 i6 e : ℕ} (h1 : π ^ i1 ∣ W.a₁) (h2 : π ^ i2 ∣ W.a₂) (h3 : π ^ i3 ∣ W.a₃)
    (h4 : π ^ i4 ∣ W.a₄) (h6 : π ^ i6 ∣ W.a₆) (he1 : e ≤ 2 * i1 + i6) (he2 : e ≤ i2 + i6)
    (he3 : e ≤ i1 + i3 + i4) (he4 : e ≤ i2 + 2 * i3) (he5 : e ≤ 2 * i4) : π ^ e ∣ W.b₈ := by
  rw [WeierstrassCurve.b₈]
  have t1 : π ^ e ∣ W.a₁ ^ 2 * W.a₆ := (pow_dvd_pow π (by omega : e ≤ i1 * 2 + i6)).trans
    (by rw [pow_add, pow_mul]; exact mul_dvd_mul (pow_dvd_pow_of_dvd h1 2) h6)
  have t2 : π ^ e ∣ 4 * W.a₂ * W.a₆ := (pow_dvd_pow π he2).trans
    (by rw [pow_add, mul_assoc]; exact (mul_dvd_mul h2 h6).mul_left _)
  have t3 : π ^ e ∣ W.a₁ * W.a₃ * W.a₄ := (pow_dvd_pow π he3).trans
    (by rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul h1 h3) h4)
  have t4 : π ^ e ∣ W.a₂ * W.a₃ ^ 2 := (pow_dvd_pow π (by omega : e ≤ i2 + i3 * 2)).trans
    (by rw [pow_add, pow_mul]; exact mul_dvd_mul h2 (pow_dvd_pow_of_dvd h3 2))
  have t5 : π ^ e ∣ W.a₄ ^ 2 := (pow_dvd_pow π (by omega : e ≤ i4 * 2)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h4 2)
  exact dvd_sub (dvd_add (dvd_sub (dvd_add t1 t2) t3) t4) t5

theorem dvd_Δ {e2 e4 e6 e8 c : ℕ} (h2 : π ^ e2 ∣ W.b₂) (h4 : π ^ e4 ∣ W.b₄) (h6 : π ^ e6 ∣ W.b₆)
    (h8 : π ^ e8 ∣ W.b₈) (c1 : c ≤ 2 * e2 + e8) (c2 : c ≤ 3 * e4) (c3 : c ≤ 2 * e6)
    (c4 : c ≤ e2 + e4 + e6) : π ^ c ∣ W.Δ := by
  rw [WeierstrassCurve.Δ]
  have t1 : π ^ c ∣ W.b₂ ^ 2 * W.b₈ := (pow_dvd_pow π (by omega : c ≤ e2 * 2 + e8)).trans
    (by rw [pow_add, pow_mul]; exact mul_dvd_mul (pow_dvd_pow_of_dvd h2 2) h8)
  have t2 : π ^ c ∣ W.b₄ ^ 3 := (pow_dvd_pow π (by omega : c ≤ e4 * 3)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h4 3)
  have t3 : π ^ c ∣ W.b₆ ^ 2 := (pow_dvd_pow π (by omega : c ≤ e6 * 2)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h6 2)
  have t4 : π ^ c ∣ W.b₂ * W.b₄ * W.b₆ := (pow_dvd_pow π c4).trans
    (by rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul h2 h4) h6)
  rw [neg_mul]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.mpr t1) (t2.mul_left _)) (t3.mul_left _))
    ((t4.mul_left 9).trans (by rw [mul_assoc, mul_assoc, mul_assoc]))

end Orders

/-! ## Ogg's count: every Tate form but `I₀` has at least as many components as `v(Δ)` allows -/

section Kodaira

variable {p : ℕ} [hp : Fact p.Prime]

theorem le_valuation_of_dvd {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).mp (Ideal.mem_span_singleton.mpr h)

theorem dvd_Δ_of_orders {W : WeierstrassCurve ℤ_[p]} {i1 i2 i3 i4 i6 e2 e4 e6 e8 c : ℕ}
    (h : HasCoefficientOrders W i1 i2 i3 i4 i6)
    (h21 : e2 ≤ 2 * i1) (h22 : e2 ≤ i2) (h41 : e4 ≤ i1 + i3) (h42 : e4 ≤ i4) (h61 : e6 ≤ 2 * i3)
    (h62 : e6 ≤ i6) (h81 : e8 ≤ 2 * i1 + i6) (h82 : e8 ≤ i2 + i6) (h83 : e8 ≤ i1 + i3 + i4)
    (h84 : e8 ≤ i2 + 2 * i3) (h85 : e8 ≤ 2 * i4) (c1 : c ≤ 2 * e2 + e8) (c2 : c ≤ 3 * e4)
    (c3 : c ≤ 2 * e6) (c4 : c ≤ e2 + e4 + e6) : (p : ℤ_[p]) ^ c ∣ W.Δ := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := h
  exact dvd_Δ _ (dvd_b₂ _ a1 a2 h21 h22) (dvd_b₄ _ a1 a3 a4 h41 h42) (dvd_b₆ _ a3 a6 h61 h62)
    (dvd_b₈ _ a1 a2 a3 a4 a6 h81 h82 h83 h84 h85) c1 c2 c3 c4

/-- **Ogg's count is positive off `I₀`.** If `W` over `ℤ_p` with `Δ ≠ 0` is in Tate form `κ ≠ I₀`, then `κ` has at
most `v(Δ_W)` components, so `v(Δ) + 1 − components ≥ 1`. On the Frey stitch: no Tate form but `I₀` gives exponent `0`. -/
theorem componentCount_le {W : WeierstrassCurve ℤ_[p]} (hΔ : W.Δ ≠ 0) {κ : KodairaSymbol}
    (h : IsTateForm W κ) (hκ : κ ≠ .typeI 0) : κ.componentCount ≤ W.Δ.valuation := by
  have o : (p : ℤ_[p]) ^ 0 ∣ W.a₁ := by simp
  have o2 : (p : ℤ_[p]) ^ 0 ∣ W.a₂ := by simp
  cases κ with
  | typeI n =>
    obtain ⟨hn, -, -⟩ := h
    have : n ≠ 0 := fun h0 => hκ (by rw [h0])
    simp only [KodairaSymbol.componentCount]
    rw [max_eq_left (by omega)]
    exact le_valuation_of_dvd hΔ hn
  | typeII =>
    obtain ⟨⟨h3, h4, h6, h2⟩, -⟩ := h
    simp only [KodairaSymbol.componentCount]
    rw [← pow_one (p : ℤ_[p])] at h3 h4 h6 h2
    exact le_valuation_of_dvd hΔ (dvd_Δ _ h2 (dvd_b₄ _ o h3 h4 (by omega) le_rfl) (dvd_b₆ _ h3 h6 (by omega) le_rfl)
      (dvd_b₈ _ o o2 h3 h4 h6 (e := 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega))
  | typeIII =>
    obtain ⟨⟨h3, h4, -, h2⟩, h6, -⟩ := h
    simp only [KodairaSymbol.componentCount]
    rw [← pow_one (p : ℤ_[p])] at h3 h4 h2
    exact le_valuation_of_dvd hΔ (dvd_Δ _ h2 (dvd_b₄ _ o h3 h4 (by omega) le_rfl)
      (dvd_b₆ _ h3 h6 (e := 2) (by omega) le_rfl)
      (dvd_b₈ _ o o2 h3 h4 h6 (e := 2) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega))
  | typeIV =>
    obtain ⟨⟨h3, h4, -, h2⟩, h6, h8, -⟩ := h
    simp only [KodairaSymbol.componentCount]
    rw [← pow_one (p : ℤ_[p])] at h3 h4 h2
    exact le_valuation_of_dvd hΔ (dvd_Δ _ h2 (dvd_b₄ _ o h3 h4 (by omega) le_rfl)
      (dvd_b₆ _ h3 h6 (e := 2) (by omega) le_rfl) h8 (by omega) (by omega) (by omega) (by omega))
  | typeIStar n =>
    cases n with
    | zero =>
      obtain ⟨h, -⟩ := h
      exact le_valuation_of_dvd hΔ (dvd_Δ_of_orders h (e2 := 1) (e4 := 2) (e6 := 3) (e8 := 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount])
        (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount]))
    | succ n =>
      obtain ⟨⟨h, -⟩, -⟩ := h
      simp only [KodairaSymbol.componentCount]
      exact le_valuation_of_dvd hΔ (dvd_Δ_of_orders h (e2 := 1) (e4 := (n + 1 + 5) / 2) (e6 := n + 1 + 3)
        (e8 := n + 1 + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  | typeIVStar =>
    obtain ⟨h, -⟩ := h
    exact le_valuation_of_dvd hΔ (dvd_Δ_of_orders h (e2 := 2) (e4 := 3) (e6 := 4) (e8 := 6)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount])
      (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount]))
  | typeIIIStar =>
    obtain ⟨h, -⟩ := h
    exact le_valuation_of_dvd hΔ (dvd_Δ_of_orders h (e2 := 2) (e4 := 3) (e6 := 5) (e8 := 6)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount])
      (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount]))
  | typeIIStar =>
    obtain ⟨h, -⟩ := h
    exact le_valuation_of_dvd hΔ (dvd_Δ_of_orders h (e2 := 2) (e4 := 4) (e6 := 5) (e8 := 7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount])
      (by simp [KodairaSymbol.componentCount]) (by simp [KodairaSymbol.componentCount]))

end Kodaira

/-! ## The exponent: `1` at a multiplicative model, `0` at a good one -/

section Exponent

variable {p : ℕ} [hp : Fact p.Prime]

theorem baseChange_Δ (W : WeierstrassCurve ℤ_[p]) : (W.baseChange ℚ_[p]).Δ = (W.Δ : ℚ_[p]) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

theorem baseChange_c₄ (W : WeierstrassCurve ℤ_[p]) : (W.baseChange ℚ_[p]).c₄ = (W.c₄ : ℚ_[p]) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]

/-- An integral model of a curve with `Δ ≠ 0` has `Δ ≠ 0`. -/
theorem Δ_ne_zero_of_isModelOf {W : WeierstrassCurve ℤ_[p]} {E : WeierstrassCurve ℚ_[p]} (hE : E.Δ ≠ 0)
    (h : IsModelOf W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := h
  have : (W.baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [← hC, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE
  rw [baseChange_Δ] at this
  exact fun h0 => this (by rw [h0]; simp)

/-- **Integral models of a curve with a model where `c₄` is a unit.** If `W₀` and `W` are integral models of `E` and
`p ∤ c₄(W₀)`, then `‖Δ_W‖ ≤ ‖Δ_{W₀}‖`: the change of variables from `W₀` to `W` has `‖u⁻¹‖ ≤ 1`, from
`c₄(W) = u⁻⁴ c₄(W₀)`. -/
theorem norm_Δ_le {W₀ W : WeierstrassCurve ℤ_[p]} {E : WeierstrassCurve ℚ_[p]} (h₀ : IsModelOf W₀ E)
    (h : IsModelOf W E) (hc : ¬ (p : ℤ_[p]) ∣ W₀.c₄) : ‖W.Δ‖ ≤ ‖W₀.Δ‖ := by
  obtain ⟨C₀, hC₀⟩ := h₀
  obtain ⟨C, hC⟩ := h
  have hW : W.baseChange ℚ_[p] = (C * C₀⁻¹) • W₀.baseChange ℚ_[p] := by
    rw [← hC₀, ← hC, mul_smul, inv_smul_smul]
  have hc4 := congrArg WeierstrassCurve.c₄ hW
  have hΔ := congrArg WeierstrassCurve.Δ hW
  rw [WeierstrassCurve.variableChange_c₄, baseChange_c₄, baseChange_c₄] at hc4
  rw [WeierstrassCurve.variableChange_Δ, baseChange_Δ, baseChange_Δ] at hΔ
  set v : ℚ_[p] := (((C * C₀⁻¹).u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])
  have hn₀ : ‖W₀.c₄‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp fun h1 => hc ((PadicInt.norm_lt_one_iff_dvd _).mp h1))
  have hv : ‖v‖ ≤ 1 := by
    have h4 : ‖(W.c₄ : ℚ_[p])‖ = ‖v‖ ^ 4 * ‖(W₀.c₄ : ℚ_[p])‖ := by rw [hc4, norm_mul, norm_pow]
    rw [PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt, hn₀, mul_one] at h4
    have := PadicInt.norm_le_one W.c₄
    rw [h4] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg v) (by norm_num)).mp this
  have h12 : ‖(W.Δ : ℚ_[p])‖ = ‖v‖ ^ 12 * ‖(W₀.Δ : ℚ_[p])‖ := by rw [hΔ, norm_mul, norm_pow]
  rw [PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt] at h12
  rw [h12]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg v) hv)

theorem pow_valuation_dvd (x : ℤ_[p]) (hx : x ≠ 0) : (p : ℤ_[p]) ^ x.valuation ∣ x :=
  Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation x hx _).mpr le_rfl)

/-- **Exponent `1` at multiplicative reduction.** If `E` (with `Δ ≠ 0`) has an integral model `W₀` with `p ∣ Δ` and
`p ∤ c₄`, then Alpöge's `conductorExponent E = 1`. -/
theorem conductorExponent_eq_one {E : WeierstrassCurve ℚ_[p]} (hE : E.Δ ≠ 0) {W₀ : WeierstrassCurve ℤ_[p]}
    (h₀ : IsModelOf W₀ E) (hΔ : (p : ℤ_[p]) ∣ W₀.Δ) (hc : ¬ (p : ℤ_[p]) ∣ W₀.c₄) :
    conductorExponent E = 1 := by
  have hΔ₀ := Δ_ne_zero_of_isModelOf hE h₀
  have hv1 : 1 ≤ W₀.Δ.valuation := le_valuation_of_dvd hΔ₀ (by rwa [pow_one])
  have hmem : 1 ∈ oggValues E := by
    refine ⟨W₀, .typeI W₀.Δ.valuation, h₀, ⟨pow_valuation_dvd _ hΔ₀, fun hd => ?_, Or.inr hc⟩, ?_⟩
    · have := le_valuation_of_dvd hΔ₀ hd; omega
    · simp only [KodairaSymbol.componentCount]; rw [max_eq_left hv1]; omega
  have hall : ∀ f ∈ oggValues E, 1 ≤ f := by
    rintro f ⟨W, κ, hW, hT, hf⟩
    have hWΔ := Δ_ne_zero_of_isModelOf hE hW
    by_cases hκ : κ = .typeI 0
    · subst hκ
      exfalso
      obtain ⟨-, hnd, -⟩ := hT
      apply hnd
      rw [zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd]
      exact (norm_Δ_le h₀ hW hc).trans_lt ((PadicInt.norm_lt_one_iff_dvd _).mpr hΔ)
    · have := componentCount_le hWΔ hT hκ; omega
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ hall)

/-- **Exponent `0` at good reduction.** If `E` has an integral model with `p ∤ Δ`, `conductorExponent E = 0`. -/
theorem conductorExponent_eq_zero {E : WeierstrassCurve ℚ_[p]} {W₀ : WeierstrassCurve ℤ_[p]}
    (h₀ : IsModelOf W₀ E) (hΔ : ¬ (p : ℤ_[p]) ∣ W₀.Δ) : conductorExponent E = 0 := by
  have hΔ₀ : W₀.Δ ≠ 0 := fun h0 => hΔ (by rw [h0]; exact dvd_zero _)
  have hv : W₀.Δ.valuation = 0 := by
    by_contra hne
    exact hΔ (by have := pow_valuation_dvd _ hΔ₀; exact (dvd_pow_self _ hne).trans this)
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨W₀, .typeI 0, h₀, ⟨by simp, by rwa [zero_add, pow_one], Or.inl rfl⟩, ?_⟩
  simp [KodairaSymbol.componentCount, hv]

end Exponent

/-! ## The FLT tree's Frey curve over `ℤ` -/

section FreyInt

/-- `b` is even. -/
theorem two_dvd_b (P : FreyPackage) : (2 : ℤ) ∣ P.b := (ZMod.intCast_zmod_eq_zero_iff_dvd P.b 2).mp P.hb2

/-- `4 ∣ bᵖ − 1 − aᵖ`, so `freyCurveInt`'s `a₂` is an exact quotient. -/
theorem four_dvd_a₂ (P : FreyPackage) : (4 : ℤ) ∣ P.b ^ P.p - 1 - P.a ^ P.p := by
  obtain ⟨k, hk⟩ := two_dvd_b P
  obtain ⟨m, hm⟩ := P.hp_odd
  have h : ((P.b ^ P.p - 1 - P.a ^ P.p : ℤ) : ZMod 4) = 0 := by
    push_cast
    rw [P.ha4, hk, hm]
    push_cast
    rw [mul_pow, pow_succ (3 : ZMod 4), pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow,
      show (2 : ZMod 4) ^ (2 * m + 1) = 0 by
        rw [show 2 * m + 1 = 2 + (2 * m - 1) by have := P.hp5; omega, pow_add]
        simp [show (2 : ZMod 4) ^ 2 = 0 by decide]]
    rw [zero_mul, one_mul]
    decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h
  exact_mod_cast this

/-- `16 ∣ −aᵖbᵖ`, so `freyCurveInt`'s `a₄` is an exact quotient. -/
theorem sixteen_dvd_a₄ (P : FreyPackage) : (16 : ℤ) ∣ -(P.a ^ P.p * P.b ^ P.p) := by
  obtain ⟨k, hk⟩ := two_dvd_b P
  rw [hk, mul_pow]
  have : (16 : ℤ) ∣ 2 ^ P.p := by
    rw [show (16 : ℤ) = 2 ^ 4 by norm_num]; exact pow_dvd_pow 2 (by have := P.hp5; omega)
  exact dvd_neg.mpr ((this.mul_right _).mul_left _)

/-- The FLT tree's integral Frey curve is its rational one: `freyCurveInt P` over `ℚ` is `freyCurve P`. -/
theorem freyCurveInt_baseChange (P : FreyPackage) : P.freyCurveInt.baseChange ℚ = P.freyCurve := by
  ext <;> simp [FreyPackage.freyCurveInt, FreyPackage.freyCurve, WeierstrassCurve.baseChange,
    Int.cast_div (four_dvd_a₂ P) (by norm_num : ((4 : ℤ) : ℚ) ≠ 0),
    Int.cast_div (sixteen_dvd_a₄ P) (by norm_num : ((16 : ℤ) : ℚ) ≠ 0)]

/-- `c₄(freyCurveInt P) = a^{2p} + aᵖbᵖ + b^{2p}`. -/
theorem freyCurveInt_c₄ (P : FreyPackage) :
    P.freyCurveInt.c₄ = (P.a ^ P.p) ^ 2 + P.a ^ P.p * P.b ^ P.p + (P.b ^ P.p) ^ 2 := by
  have h := congrArg WeierstrassCurve.c₄ (freyCurveInt_baseChange P)
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, freyCurve_c₄] at h
  simp only [algebraMap_int_eq, eq_intCast] at h
  exact_mod_cast h

/-- `2⁸ Δ(freyCurveInt P) = (abc)^{2p}`. -/
theorem freyCurveInt_Δ (P : FreyPackage) : 2 ^ 8 * P.freyCurveInt.Δ = ((P.a * P.b * P.c) ^ P.p) ^ 2 := by
  have h := congrArg WeierstrassCurve.Δ (freyCurveInt_baseChange P)
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, freyCurve_Δ] at h
  simp only [algebraMap_int_eq, eq_intCast] at h
  have : ((2 ^ 8 * P.freyCurveInt.Δ : ℤ) : ℚ) = ((((P.a * P.b * P.c) ^ P.p) ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [h]; field_simp; ring
  exact_mod_cast this

/-- For a prime `ℓ`: `ℓ ∣ Δ(freyCurveInt P)` iff `ℓ ∣ abc`. At `2` this uses `2 ∣ b` and `2p ≥ 10 > 8`. -/
theorem dvd_freyΔ_iff (P : FreyPackage) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (ℓ : ℤ) ∣ P.freyCurveInt.Δ ↔ (ℓ : ℤ) ∣ P.a * P.b * P.c := by
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hΔ := freyCurveInt_Δ P
  constructor
  · intro h
    have : (ℓ : ℤ) ∣ ((P.a * P.b * P.c) ^ P.p) ^ 2 := by rw [← hΔ]; exact h.mul_left _
    exact hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow this)
  · intro h
    by_cases h2 : ℓ = 2
    · subst h2
      have hb : (2 : ℤ) ∣ P.a * P.b * P.c := ((two_dvd_b P).mul_left _).mul_right _
      have h10 : (2 : ℤ) ^ 10 ∣ ((P.a * P.b * P.c) ^ P.p) ^ 2 := by
        rw [← pow_mul]
        exact (pow_dvd_pow 2 (by have := P.hp5; omega)).trans (pow_dvd_pow_of_dvd hb _)
      rw [← hΔ, show (2 : ℤ) ^ 10 = 2 ^ 8 * 2 ^ 2 by norm_num] at h10
      have := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ^ 8 ≠ 0)).mp h10
      exact (dvd_pow_self 2 (by norm_num)).trans this
    · have h1 : (ℓ : ℤ) ∣ 2 ^ 8 * P.freyCurveInt.Δ := by
        rw [hΔ]; exact dvd_pow (dvd_pow h P.hp0) two_ne_zero
      rcases hpr.dvd_or_dvd h1 with h28 | h
      · exfalso
        have := hpr.dvd_of_dvd_pow h28
        have : ℓ ∣ 2 := by exact_mod_cast this
        exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
      · exact h

/-- For a prime `ℓ ∣ abc`, `ℓ ∤ c₄(freyCurveInt P)`: the Frey curve is semistable. -/
theorem not_dvd_freyc₄ (P : FreyPackage) {ℓ : ℕ} (hℓ : ℓ.Prime) (h : (ℓ : ℤ) ∣ P.a * P.b * P.c) :
    ¬ (ℓ : ℤ) ∣ P.freyCurveInt.c₄ := by
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hp0 : P.p ≠ 0 := P.hp0
  have hFLT := P.hFLT
  have hcop : ∀ x y : ℤ, gcd x y = 1 → (ℓ : ℤ) ∣ x → (ℓ : ℤ) ∣ y → False := fun x y hxy hx hy => by
    have := dvd_gcd hx hy
    rw [hxy] at this
    exact hpr.not_dvd_one this
  rw [freyCurveInt_c₄]
  intro hc
  rcases hpr.dvd_or_dvd h with hab | hc'
  · rcases hpr.dvd_or_dvd hab with ha | hb
    · -- ℓ ∣ a ⇒ ℓ ∣ b
      have hA : (ℓ : ℤ) ∣ P.a ^ P.p := dvd_pow ha hp0
      have : (ℓ : ℤ) ∣ (P.b ^ P.p) ^ 2 := by
        have := dvd_sub hc ((dvd_pow hA two_ne_zero).add (hA.mul_right (P.b ^ P.p)))
        simpa using this
      exact hcop _ _ P.hgcdab ha (hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow this))
    · have hB : (ℓ : ℤ) ∣ P.b ^ P.p := dvd_pow hb hp0
      have : (ℓ : ℤ) ∣ (P.a ^ P.p) ^ 2 := by
        have := dvd_sub hc ((hB.mul_left (P.a ^ P.p)).add (dvd_pow hB two_ne_zero))
        simpa [add_assoc] using this
      exact hcop _ _ P.hgcdab (hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow this)) hb
  · -- ℓ ∣ c: c₄ = C² − AB
    have hC : (ℓ : ℤ) ∣ P.c ^ P.p := dvd_pow hc' hp0
    have hAB : (ℓ : ℤ) ∣ P.a ^ P.p * P.b ^ P.p := by
      have h' : (P.a ^ P.p) ^ 2 + P.a ^ P.p * P.b ^ P.p + (P.b ^ P.p) ^ 2 =
          (P.c ^ P.p) ^ 2 - P.a ^ P.p * P.b ^ P.p := by rw [← hFLT]; ring
      rw [h'] at hc
      have := dvd_sub (dvd_pow hC two_ne_zero) hc
      simpa using this
    rcases hpr.dvd_or_dvd hAB with ha | hb
    · exact hcop _ _ P.hgcdac (hpr.dvd_of_dvd_pow ha) hc'
    · exact hcop _ _ P.hgcdbc (hpr.dvd_of_dvd_pow hb) hc'

end FreyInt

/-! ## The conductor of the FLT tree's Frey curve -/

section FreyConductor

/-- The Frey curve's `Δ` over `ℚ` is nonzero. -/
theorem freyCurve_Δ_ne_zero (P : FreyPackage) : P.freyCurve.Δ ≠ 0 := by
  rw [freyCurve_Δ]
  have : ((P.a : ℚ) * P.b * P.c) ≠ 0 := by exact_mod_cast P.habc0
  positivity

/-- Base change of `freyCurveInt` to `ℤ_ℓ` then `ℚ_ℓ` is base change of `freyCurve` to `ℚ_ℓ`. -/
theorem freyCurve_baseChange_padic (P : FreyPackage) (ℓ : ℕ) [Fact ℓ.Prime] :
    (P.freyCurveInt.baseChange ℤ_[ℓ]).baseChange ℚ_[ℓ] = P.freyCurve.baseChange ℚ_[ℓ] := by
  rw [← freyCurveInt_baseChange]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1

/-- **The exponent of the Frey curve's conductor at `ℓ`**, in Alpöge's definition: `1` if `ℓ ∣ abc`, else `0`. -/
theorem conductorExponent_frey (P : FreyPackage) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    conductorExponent (P.freyCurve.baseChange ℚ_[ℓ]) = if (ℓ : ℤ) ∣ P.a * P.b * P.c then 1 else 0 := by
  set W₀ := P.freyCurveInt.baseChange ℤ_[ℓ]
  have hmodel : IsModelOf W₀ (P.freyCurve.baseChange ℚ_[ℓ]) :=
    ⟨1, by rw [one_smul, freyCurve_baseChange_padic]⟩
  have hΔ0 : W₀.Δ = (P.freyCurveInt.Δ : ℤ_[ℓ]) := by
    simp [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc0 : W₀.c₄ = (P.freyCurveInt.c₄ : ℤ_[ℓ]) := by
    simp [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hdvd : ∀ n : ℤ, (ℓ : ℤ_[ℓ]) ∣ (n : ℤ_[ℓ]) ↔ (ℓ : ℤ) ∣ n := fun n => by
    simpa using PadicInt.pow_p_dvd_int_iff (p := ℓ) 1 n
  have hE : (P.freyCurve.baseChange ℚ_[ℓ]).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr (freyCurve_Δ_ne_zero P)
  split_ifs with h
  · exact conductorExponent_eq_one hE hmodel (by rw [hΔ0, hdvd]; exact (dvd_freyΔ_iff P hℓ.out).mpr h)
      (by rw [hc0, hdvd]; exact not_dvd_freyc₄ P hℓ.out h)
  · exact conductorExponent_eq_zero hmodel (by rw [hΔ0, hdvd]; exact fun h' => h ((dvd_freyΔ_iff P hℓ.out).mp h'))

/-- **The conductor of the FLT tree's Frey curve is `rad(abc)`**, in Alpöge's definition `conductor` (Ogg's formula
over Tate's forms at every prime). On the Frey stitch: the conductor that Szpiro's inequality asks for. -/
theorem conductor_freyCurve (P : FreyPackage) :
    Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor P.freyCurve =
      OAI.NumberTheory.ABC.radical (P.a * P.b * P.c).natAbs := by
  set N := (P.a * P.b * P.c).natAbs with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact Int.natAbs_ne_zero.mpr P.habc0
  unfold Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor
  have hf : ∀ ℓ : Nat.Primes, (haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩;
      (ℓ : ℕ) ^ conductorExponent (P.freyCurve.baseChange ℚ_[(ℓ : ℕ)])) =
      Set.mulIndicator {ℓ : Nat.Primes | (ℓ : ℕ) ∣ N} (fun ℓ : Nat.Primes => (ℓ : ℕ)) ℓ := by
    intro ℓ
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    rw [conductorExponent_frey, Set.mulIndicator_apply]
    simp only [Set.mem_ofPred_eq, hN, Int.natCast_dvd]
    split_ifs <;> simp
  rw [finprod_congr hf, ← finprod_mem_def]
  have himg : (fun ℓ : Nat.Primes => (ℓ : ℕ)) '' {ℓ : Nat.Primes | (ℓ : ℕ) ∣ N} = ↑N.primeFactors := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩; exact ⟨ℓ.2, hℓ, hN0⟩
    · rintro ⟨hq, hqN, -⟩; exact ⟨⟨q, hq⟩, hqN, rfl⟩
  have hinj : Set.InjOn (fun ℓ : Nat.Primes => (ℓ : ℕ)) {ℓ : Nat.Primes | (ℓ : ℕ) ∣ N} :=
    fun a _ b _ h => Subtype.ext h
  have himage := finprod_mem_image (f := fun n : ℕ => n) hinj
  rw [← himage, himg, finprod_mem_coe_finset]
  rfl

end FreyConductor

/-! ## Global minimality and Alpöge's Szpiro over `ℚ` -/

section Minimal

/-- `c₄` and `Δ` of `freyCurveInt P` share no prime. -/
theorem freyc₄_Δ_coprime (P : FreyPackage) {ℓ : ℕ} (hℓ : ℓ.Prime) (hc : (ℓ : ℤ) ∣ P.freyCurveInt.c₄)
    (hd : (ℓ : ℤ) ∣ P.freyCurveInt.Δ) : False :=
  not_dvd_freyc₄ P hℓ ((dvd_freyΔ_iff P hℓ).mp hd) hc

/-- **The FLT tree's integral Frey curve is globally minimal**, in Alpöge's sense: every integral model over `ℚ`-
isomorphic has `|Δ|` at least as large. `c₄` and `Δ` are coprime, so the change of variables has `u⁻¹ ∈ ℤ`. -/
theorem isGloballyMinimal_frey (P : FreyPackage) :
    Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal P.freyCurveInt := by
  intro C W' hW'
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hvdef
  have hc := congrArg WeierstrassCurve.c₄ hW'
  have hd := congrArg WeierstrassCurve.Δ hW'
  rw [WeierstrassCurve.variableChange_c₄] at hc
  rw [WeierstrassCurve.variableChange_Δ] at hd
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, algebraMap_int_eq,
    eq_intCast] at hc hd
  rw [← hvdef] at hc hd
  have hv0 : v ≠ 0 := Units.ne_zero _
  have hc' : W'.c₄ * (v.den : ℤ) ^ 4 = v.num ^ 4 * P.freyCurveInt.c₄ := by
    have : ((W'.c₄ * (v.den : ℤ) ^ 4 : ℤ) : ℚ) = ((v.num ^ 4 * P.freyCurveInt.c₄ : ℤ) : ℚ) := by
      push_cast; rw [hc, ← Rat.mul_den_eq_num v]; ring
    exact_mod_cast this
  have hd' : W'.Δ * (v.den : ℤ) ^ 12 = v.num ^ 12 * P.freyCurveInt.Δ := by
    have : ((W'.Δ * (v.den : ℤ) ^ 12 : ℤ) : ℚ) = ((v.num ^ 12 * P.freyCurveInt.Δ : ℤ) : ℚ) := by
      push_cast; rw [hd, ← Rat.mul_den_eq_num v]; ring
    exact_mod_cast this
  have hden : v.den = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hne
    have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hℓd' : (ℓ : ℤ) ∣ (v.den : ℤ) := by exact_mod_cast hℓd
    have hnum : ¬ (ℓ : ℤ) ∣ v.num := by
      intro hn
      have h1 : ℓ ∣ v.num.natAbs := Int.natCast_dvd.mp hn
      have := Nat.dvd_gcd h1 hℓd
      rw [v.reduced] at this
      exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
    apply freyc₄_Δ_coprime P hℓ
    · have : (ℓ : ℤ) ∣ v.num ^ 4 * P.freyCurveInt.c₄ := by
        rw [← hc']; exact (dvd_pow hℓd' (by norm_num)).mul_left _
      exact (hpr.dvd_or_dvd this).resolve_left (fun h => hnum (hpr.dvd_of_dvd_pow h))
    · have : (ℓ : ℤ) ∣ v.num ^ 12 * P.freyCurveInt.Δ := by
        rw [← hd']; exact (dvd_pow hℓd' (by norm_num)).mul_left _
      exact (hpr.dvd_or_dvd this).resolve_left (fun h => hnum (hpr.dvd_of_dvd_pow h))
  rw [hden] at hd'
  simp only [Nat.cast_one, one_pow, mul_one] at hd'
  rw [hd', abs_mul, abs_pow]
  have hnum0 : v.num ≠ 0 := Rat.num_ne_zero.mpr hv0
  have h1 : 1 ≤ |v.num| ^ 12 := one_le_pow₀ (Int.one_le_abs hnum0)
  nlinarith [abs_nonneg P.freyCurveInt.Δ]

/-- `Δ(freyCurveInt P) ≠ 0`. -/
theorem freyCurveInt_Δ_ne_zero (P : FreyPackage) : P.freyCurveInt.Δ ≠ 0 := by
  intro h
  have := freyCurveInt_Δ P
  rw [h, mul_zero] at this
  exact P.habc0 (pow_eq_zero_iff (n := P.p) P.hp0 |>.mp (pow_eq_zero_iff two_ne_zero |>.mp this.symm))

/-- **Alpöge's Szpiro over `ℚ` on the FLT tree's Frey curve.** His `SzpiroConjecture.OverRationals`, applied to the
globally minimal `freyCurveInt P`, whose conductor is `rad(abc)` (`conductor_freyCurve`):
`max(|c₄|³, c₆², 1728|Δ|) ≤ B¹²` with `B = sizeRoot(1/(n+6), integerConstant (n+5), rad(abc))`. On the Frey stitch: his
Szpiro with the true conductor of the Frey curve. -/
theorem szpiro_frey_of_overRationals (h : Alpoge.SzpiroConjecture.OverRationals) (n : ℕ) (P : FreyPackage) (B : ℝ)
    (hB : B = Alpoge.SzpiroConjecture.Corollaries.sizeRoot (1 / ((n + 5 : ℕ) + 1))
      (Alpoge.SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (OAI.NumberTheory.ABC.radical (P.a * P.b * P.c).natAbs)) :
    ((max (max (|P.freyCurveInt.c₄| ^ 3) (P.freyCurveInt.c₆ ^ 2)) (1728 * |P.freyCurveInt.Δ|) : ℤ) : ℝ) ≤
      B ^ 12 :=
  h n P.freyCurveInt (freyCurveInt_Δ_ne_zero P) (isGloballyMinimal_frey P) B
    (by rw [hB, freyCurveInt_baseChange, conductor_freyCurve])

end Minimal

/-! ## Szpiro with the true conductor, from OpenAI's abc -/

section TrueConductor

/-- `IsCoprime` on `ℤ` gives coprime absolute values. -/
theorem natCoprime_of_isCoprime {x y : ℤ} (h : IsCoprime x y) : Nat.Coprime x.natAbs y.natAbs :=
  Int.isCoprime_iff_gcd_eq_one.mp h

/-- A coprime `A + B = C` in nonzero integers is, up to order and sign, a positive coprime `x + y = z` with
`xyz = |ABC|`. -/
theorem exists_pos_triple {A B C : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h : A + B = C)
    (hAB : IsCoprime A B) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x + y = z ∧ Nat.Coprime x y ∧ x * y * z = (A * B * C).natAbs := by
  have hAC : IsCoprime A C := by
    have := hAB.add_mul_left_right 1; rw [← h]; simpa [add_comm] using this
  have hBC : IsCoprime B C := by
    have := hAB.symm.add_mul_left_right 1; rw [← h]; simpa [add_comm] using this
  have hprod : (A * B * C).natAbs = A.natAbs * B.natAbs * C.natAbs := by simp [Int.natAbs_mul]
  rw [hprod]
  rcases lt_or_gt_of_ne hA with hA' | hA' <;> rcases lt_or_gt_of_ne hB with hB' | hB' <;>
    rcases lt_or_gt_of_ne hC with hC' | hC'
  · exact ⟨A.natAbs, B.natAbs, C.natAbs, by omega, by omega, by omega, natCoprime_of_isCoprime hAB, rfl⟩
  · omega
  · -- A < 0, B > 0, C < 0: |A| = |C| + B
    exact ⟨C.natAbs, B.natAbs, A.natAbs, by omega, by omega, by omega, natCoprime_of_isCoprime hBC.symm,
      by ring⟩
  · -- A < 0, B > 0, C > 0: B = |A| + C
    exact ⟨A.natAbs, C.natAbs, B.natAbs, by omega, by omega, by omega, natCoprime_of_isCoprime hAC,
      by ring⟩
  · -- A > 0, B < 0, C < 0: |B| = A + |C|
    exact ⟨A.natAbs, C.natAbs, B.natAbs, by omega, by omega, by omega, natCoprime_of_isCoprime hAC,
      by ring⟩
  · -- A > 0, B < 0, C > 0: A = C + |B|
    exact ⟨C.natAbs, B.natAbs, A.natAbs, by omega, by omega, by omega, natCoprime_of_isCoprime hBC.symm,
      by ring⟩
  · omega
  · exact ⟨A.natAbs, B.natAbs, C.natAbs, by omega, by omega, by omega, natCoprime_of_isCoprime hAB, rfl⟩

/-- **Szpiro's inequality with the true conductor for the FLT tree's Frey curves.** For `ε > 0` there is `K` with
`|Δ(freyCurveInt P)| ≤ K · conductor(freyCurve P)^{6+ε}` for every Frey package, the conductor in Alpöge's definition.
On the Frey stitch: OpenAI's abc at `ε/6` on the positive triple behind `aᵖ + bᵖ = cᵖ`, with
`conductor = rad(abc)` (`conductor_freyCurve`). -/
theorem freyPackage_szpiro (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, ∀ P : FreyPackage,
    (|P.freyCurveInt.Δ| : ℝ) ≤
      K * (Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor P.freyCurve : ℝ) ^ (6 + ε) := by
  obtain ⟨K, hK0, hK⟩ := RH.AbcRow.conjecture (ε / 6) (by positivity)
  refine ⟨K ^ 6 / 256, fun P => ?_⟩
  rw [conductor_freyCurve]
  have hgab : IsCoprime P.a P.b := Int.isCoprime_iff_gcd_eq_one.mpr (by
    have := P.hgcdab; rw [← Int.coe_gcd] at this; exact_mod_cast this)
  obtain ⟨x, y, z, hx, hy, hxyz, hcop, hprod⟩ :=
    exists_pos_triple (pow_ne_zero _ P.ha0) (pow_ne_zero _ P.hb0) (pow_ne_zero _ P.hc0) P.hFLT
      (hgab.pow)
  have hz := hK x y z hx hy (by omega) hxyz hcop
  have hN : (P.a ^ P.p * P.b ^ P.p * P.c ^ P.p).natAbs = (P.a * P.b * P.c).natAbs ^ P.p := by
    rw [← mul_pow, ← mul_pow, Int.natAbs_pow]
  have hrad : OAI.NumberTheory.ABC.radical (x * y * z) =
      OAI.NumberTheory.ABC.radical (P.a * P.b * P.c).natAbs := by
    rw [hprod, hN]
    unfold OAI.NumberTheory.ABC.radical
    rw [Nat.primeFactors_pow _ P.hp0]
  rw [hrad] at hz
  set R : ℝ := (OAI.NumberTheory.ABC.radical (P.a * P.b * P.c).natAbs : ℝ)
  have hR : 0 < R := Nat.cast_pos.mpr (RH.AbcRow.radical_pos _)
  have hΔ : (|P.freyCurveInt.Δ| : ℝ) * 256 = ((x * y * z : ℕ) : ℝ) ^ 2 := by
    have h1 := freyCurveInt_Δ P
    have h2 : ((x * y * z : ℕ) : ℤ) = |P.a ^ P.p * P.b ^ P.p * P.c ^ P.p| := by
      rw [hprod, Int.natCast_natAbs]
    have hΔnn : 0 ≤ P.freyCurveInt.Δ := by
      have : 0 ≤ 2 ^ 8 * P.freyCurveInt.Δ := by rw [h1]; positivity
      linarith
    have h3 : (|P.freyCurveInt.Δ| : ℤ) * 256 = ((x * y * z : ℕ) : ℤ) ^ 2 := by
      rw [h2, sq_abs, ← mul_pow, ← mul_pow, ← h1, abs_of_nonneg hΔnn]; ring
    exact_mod_cast h3
  have hxz : (x : ℝ) ≤ z := by exact_mod_cast (show x ≤ z by omega)
  have hyz : (y : ℝ) ≤ z := by exact_mod_cast (show y ≤ z by omega)
  have hcube : ((x * y * z : ℕ) : ℝ) ≤ (z : ℝ) ^ 3 := by
    push_cast
    calc (x : ℝ) * y * z ≤ z * z * z := by gcongr
      _ = (z : ℝ) ^ 3 := by ring
  have h6 : ((z : ℝ)) ^ 6 ≤ K ^ 6 * R ^ (6 + ε) := by
    have := pow_le_pow_left₀ (by positivity) hz 6
    rw [mul_pow, rpow_six hR, show 6 + 6 * (ε / 6) = 6 + ε by ring] at this
    exact this
  have hsq : ((x * y * z : ℕ) : ℝ) ^ 2 ≤ (z : ℝ) ^ 6 := by
    calc ((x * y * z : ℕ) : ℝ) ^ 2 ≤ ((z : ℝ) ^ 3) ^ 2 := by gcongr
      _ = (z : ℝ) ^ 6 := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  linarith

end TrueConductor

end RH.FreyStitch
