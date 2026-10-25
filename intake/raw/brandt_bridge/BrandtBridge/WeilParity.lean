import Mathlib

/-!
# The thesis's Lee–Yang seam, concretely: the Weil form's parity split (2026-10-24)

The thesis (`thesis_final/14_number_theory/rh_proof/lean/RHProof/SchurClosure.lean`, `Main.lean`) closes RH through two
axioms: `weil_is_lee_yang_partition_holds` ("the Weil explicit-formula form, decomposed by the `s ↦ 1 − s` parity as
`Z = g + z·h`, is a ferromagnetic Lee–Yang partition function, `‖h‖ ≤ ‖g‖`"; receipt 209, computation-grade) and
`schur_closure_yields_lemmaL` (that partition structure gives Lemma L, hence Weil positivity, hence RH). Its own ledger
says "This is not an unconditional proof". Here the objects are concrete and the axioms are replaced by theorems or by
named hypotheses.

**The Weil distribution** (`weil`, prime side; Weil 1952, Iwaniec–Kowalski Thm 5.12, `h(r) = ∫ g(u) e^{iru} du`):
`W(g) = ∫ g(u)(e^{u/2} + e^{−u/2}) du − Σ_n Λ(n) n^{−1/2} (g(log n) + g(−log n))
        + (1/2π) ∫ (∫ g(u) cos(ru) du) · Re ψ(1/4 + ir/2) dr − g(0) log π`,
so that `W(g) = Σ_ρ h(γ_ρ)` (the explicit formula, not formalized here) and `W(g ⋆ g̃) = Σ_ρ |ĝ(γ_ρ)|²`.

**Proved (standard axioms):**
* `weil_comp_neg`: `W(g ∘ (−·)) = W(g)`. The Weil distribution is even: its pole kernel is even, its prime term is
  `g(log n) + g(−log n)`, its archimedean term sees only the cosine transform. This is the `s ↦ 1 − s` symmetry.
* `weil_odd`: `W` vanishes on odd functions; `weil_add_odd`: adding an odd function does not change `W`.
* `conv_*`: the convolution square `(g ⋆ g̃)(u) = ∫ g(y) g(y − u) dy` of `g = g_e + g_o` is
  `conv g_e g_e + conv g_o g_o` (even) plus the cross term `conv g_e g_o + conv g_o g_e`, which is **odd**.
* **`weil_parity_split`**: `W(g ⋆ g̃) = W(g_e ⋆ g̃_e + g_o ⋆ g̃_o)`. The cross-parity coupling of the Weil form is
  exactly zero.
* **`weil_lee_yang_partition`**: the parity partition function `Z(z) = W((g_e + z g_o) ⋆ (g_e + z g_o)~)` is
  `W(g_e ⋆ g̃_e + z²·g_o ⋆ g̃_o)`: written `Z = g(z²) + z·h(z²)`, its odd part `h` is identically `0`
  (`parity_oddPart_zero`). So the thesis's `weil_is_lee_yang_partition` holds, as a theorem, with `h = 0`, and the
  ratio bound `‖h‖ ≤ ‖g‖` is trivial. The thesis's ported Lee–Yang engine (`blaschke_identity`, `blaschke_norm_le`,
  `nonvanishing_of_ratio_bound`, all re-proved here) then applies with `h = 0` (`parity_nonvanishing`).

Receipt 209's "cross/√(ee·oo) = 1 at every prime" came from its `e^{y/2}` weight, which breaks this parity, and from
rank-one per-prime matrices (a rank-one matrix always has that ratio). In the critical-line normalization every prime
term is parity-even, so there is no per-prime coupling for Deligne/Ramanujan (`GraphRH`, `WilsonPencil`) to bound.

**What is left** (named hypotheses, no axioms): since `h = 0`, the Schur complement is the even block itself, so the
seam `schur_closure_yields_lemmaL` carries all of the content. Weil positivity splits into the two sectors
(`weilPositive_of_sectors`, given the archimedean integrability `ArchIntegrable` of convolution squares):
* `EvenSectorPositive`: `W(g ⋆ g̃) ≥ 0` for every even `g ∈ C_c^∞` — the sector where receipt 210 finds the mode
  "rides exactly zero";
* `OddSectorPositive`: the same for odd `g` (receipt 210: a 15× margin, numerically).
`WeilCriterion` (Weil 1952: Weil positivity implies RH) is the classical link, stated as a hypothesis.
-/

namespace BrandtBridge

noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace Bridge.WeilParity

/-! ## The Weil distribution, prime side -/

/-- The pole terms `h(i/2) + h(−i/2) = ∫ g(u)(e^{u/2} + e^{−u/2}) du`. -/
def poleTerm (g : ℝ → ℝ) : ℝ := ∫ u, g u * (Real.exp (u / 2) + Real.exp (-u / 2))

/-- The prime terms `Σ_n Λ(n) n^{−1/2} (g(log n) + g(−log n))` (a finite sum for compactly supported `g`). -/
def primeTerm (g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (g (Real.log n) + g (-Real.log n))

/-- The digamma function `Γ'/Γ`. -/
def digammaC (z : ℂ) : ℂ := deriv Complex.Gamma z / Complex.Gamma z

/-- The cosine transform `∫ g(u) cos(ru) du = Re h(r)` for real `g`. -/
def cosTransform (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ u, g u * Real.cos (r * u)

/-- The archimedean weight `Re ψ(1/4 + ir/2)`. -/
def archWeight (r : ℝ) : ℝ := (digammaC (1 / 4 + ((r / 2 : ℝ) : ℂ) * I)).re

/-- The archimedean term `(1/2π) ∫ Re h(r) Re ψ(1/4 + ir/2) dr − g(0) log π`. -/
def archTerm (g : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (∫ r, cosTransform g r * archWeight r) - Real.log Real.pi * g 0

/-- **The Weil distribution** `W(g) = Σ_ρ h(γ_ρ)` (explicit formula), prime side. -/
def weil (g : ℝ → ℝ) : ℝ := poleTerm g - primeTerm g + archTerm g

/-! ## The Weil distribution is even -/

/-- The integral of an odd function vanishes. -/
theorem integral_odd {F : ℝ → ℝ} (hF : ∀ u, F (-u) = -F u) : ∫ u, F u = 0 := by
  have h := integral_neg_eq_self F volume
  simp only [hF, integral_neg] at h
  linarith

theorem poleTerm_comp_neg (g : ℝ → ℝ) : poleTerm (fun u => g (-u)) = poleTerm g := by
  unfold poleTerm
  rw [← integral_neg_eq_self (fun u => g u * (Real.exp (u / 2) + Real.exp (-u / 2))) volume]
  congr 1
  funext u
  simp only [neg_neg]
  ring_nf

theorem primeTerm_comp_neg (g : ℝ → ℝ) : primeTerm (fun u => g (-u)) = primeTerm g := by
  unfold primeTerm
  congr 1
  funext n
  simp only [neg_neg]
  ring

theorem cosTransform_comp_neg (g : ℝ → ℝ) (r : ℝ) :
    cosTransform (fun u => g (-u)) r = cosTransform g r := by
  unfold cosTransform
  rw [← integral_neg_eq_self (fun u => g u * Real.cos (r * u)) volume]
  congr 1
  funext u
  simp only [mul_neg, Real.cos_neg]

theorem archTerm_comp_neg (g : ℝ → ℝ) : archTerm (fun u => g (-u)) = archTerm g := by
  unfold archTerm
  simp only [cosTransform_comp_neg, neg_zero]

/-- **The Weil distribution is even** (the `s ↦ 1 − s` symmetry). -/
theorem weil_comp_neg (g : ℝ → ℝ) : weil (fun u => g (-u)) = weil g := by
  unfold weil
  rw [poleTerm_comp_neg, primeTerm_comp_neg, archTerm_comp_neg]

theorem poleTerm_neg (g : ℝ → ℝ) : poleTerm (fun u => -g u) = -poleTerm g := by
  unfold poleTerm
  simp only [neg_mul, integral_neg]

theorem primeTerm_neg (g : ℝ → ℝ) : primeTerm (fun u => -g u) = -primeTerm g := by
  unfold primeTerm
  rw [← tsum_neg]
  congr 1
  funext n
  ring

theorem cosTransform_neg (g : ℝ → ℝ) (r : ℝ) : cosTransform (fun u => -g u) r = -cosTransform g r := by
  unfold cosTransform
  simp only [neg_mul, integral_neg]

theorem archTerm_neg (g : ℝ → ℝ) : archTerm (fun u => -g u) = -archTerm g := by
  unfold archTerm
  simp only [cosTransform_neg, neg_mul, integral_neg]
  ring

theorem weil_neg (g : ℝ → ℝ) : weil (fun u => -g u) = -weil g := by
  unfold weil
  rw [poleTerm_neg, primeTerm_neg, archTerm_neg]
  ring

/-- **`W` vanishes on odd functions.** -/
theorem weil_odd {g : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) : weil g = 0 := by
  have h1 := weil_comp_neg g
  have h2 : (fun u => g (-u)) = fun u => -g u := funext hg
  rw [h2, weil_neg] at h1
  linarith

/-- **Adding an odd function does not change `W`** (for continuous compactly supported functions). -/
theorem weil_add_odd {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hodd : ∀ u, k (-u) = -k u) :
    weil (fun u => f u + k u) = weil f := by
  have hE : Continuous fun u : ℝ => Real.exp (u / 2) + Real.exp (-u / 2) := by fun_prop
  have hk0 : k 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  have hpole : poleTerm (fun u => f u + k u) = poleTerm f := by
    unfold poleTerm
    have i1 : Integrable (fun u => f u * (Real.exp (u / 2) + Real.exp (-u / 2))) :=
      (hf.mul hE).integrable_of_hasCompactSupport (hfc.mul_right)
    have i2 : Integrable (fun u => k u * (Real.exp (u / 2) + Real.exp (-u / 2))) :=
      (hk.mul hE).integrable_of_hasCompactSupport (hkc.mul_right)
    simp only [add_mul]
    rw [integral_add i1 i2, integral_odd (F := fun u => k u * (Real.exp (u / 2) + Real.exp (-u / 2))), add_zero]
    intro u
    simp only [hodd, neg_neg]
    ring_nf
  have hprime : primeTerm (fun u => f u + k u) = primeTerm f := by
    unfold primeTerm
    congr 1
    funext n
    simp only [hodd]
    ring
  have hcos (r : ℝ) : cosTransform (fun u => f u + k u) r = cosTransform f r := by
    unfold cosTransform
    have hc : Continuous fun u : ℝ => Real.cos (r * u) := by fun_prop
    have i1 : Integrable (fun u => f u * Real.cos (r * u)) :=
      (hf.mul hc).integrable_of_hasCompactSupport (hfc.mul_right)
    have i2 : Integrable (fun u => k u * Real.cos (r * u)) :=
      (hk.mul hc).integrable_of_hasCompactSupport (hkc.mul_right)
    simp only [add_mul]
    rw [integral_add i1 i2, integral_odd (F := fun u => k u * Real.cos (r * u)), add_zero]
    intro u
    simp only [hodd, mul_neg, Real.cos_neg]
    ring
  have harch : archTerm (fun u => f u + k u) = archTerm f := by
    unfold archTerm
    simp only [hcos, hk0, add_zero]
  unfold weil
  rw [hpole, hprime, harch]

/-! ## Convolution squares and their parity -/

/-- `(g ⋆ k̃)(u) = ∫ g(y) k(y − u) dy`; `conv g g` is the convolution square `g ⋆ g̃` of Weil positivity. -/
def conv (g k : ℝ → ℝ) (u : ℝ) : ℝ := ∫ y, g y * k (y - u)

theorem conv_eq_convolution (g k : ℝ → ℝ) :
    conv g k = convolution g (fun t => k (-t)) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext u
  rw [convolution_def]
  unfold conv
  congr 1
  funext t
  simp [neg_sub, smul_eq_mul]

theorem conv_continuous {g k : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hk : Continuous k) :
    Continuous (conv g k) := by
  rw [conv_eq_convolution]
  exact hgc.continuous_convolution_left _ hg (hk.comp continuous_neg).locallyIntegrable

theorem hasCompactSupport_comp_neg {k : ℝ → ℝ} (hkc : HasCompactSupport k) :
    HasCompactSupport (fun t => k (-t)) :=
  hkc.comp_homeomorph (Homeomorph.neg ℝ)

theorem conv_hasCompactSupport {g k : ℝ → ℝ} (hgc : HasCompactSupport g) (hkc : HasCompactSupport k) :
    HasCompactSupport (conv g k) := by
  rw [conv_eq_convolution]
  exact hgc.convolution _ (hasCompactSupport_comp_neg hkc)

/-- even ⋆ odd~ is odd. -/
theorem conv_even_odd {g k : ℝ → ℝ} (hg : ∀ u, g (-u) = g u) (hk : ∀ u, k (-u) = -k u) (u : ℝ) :
    conv g k (-u) = -conv g k u := by
  unfold conv
  simp only [sub_neg_eq_add]
  rw [← integral_neg_eq_self (fun y => g y * k (y + u)) volume, ← integral_neg]
  congr 1
  funext y
  rw [hg, show -y + u = -(y - u) by ring, hk]
  ring

/-- odd ⋆ even~ is odd. -/
theorem conv_odd_even {g k : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) (hk : ∀ u, k (-u) = k u) (u : ℝ) :
    conv g k (-u) = -conv g k u := by
  unfold conv
  simp only [sub_neg_eq_add]
  rw [← integral_neg_eq_self (fun y => g y * k (y + u)) volume, ← integral_neg]
  congr 1
  funext y
  rw [hg, show -y + u = -(y - u) by ring, hk]
  ring

/-- `conv` is additive in its first argument (continuous compactly supported functions). -/
theorem conv_add_left {g₁ g₂ k : ℝ → ℝ} (h₁ : Continuous g₁) (hc₁ : HasCompactSupport g₁)
    (h₂ : Continuous g₂) (hc₂ : HasCompactSupport g₂) (hk : Continuous k) (u : ℝ) :
    conv (fun y => g₁ y + g₂ y) k u = conv g₁ k u + conv g₂ k u := by
  unfold conv
  have hku : Continuous fun y => k (y - u) := hk.comp (continuous_id.sub continuous_const)
  simp only [add_mul]
  exact integral_add ((h₁.mul hku).integrable_of_hasCompactSupport hc₁.mul_right)
    ((h₂.mul hku).integrable_of_hasCompactSupport hc₂.mul_right)

/-- `conv` is additive in its second argument (continuous compactly supported functions). -/
theorem conv_add_right {g k₁ k₂ : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (h₁ : Continuous k₁) (h₂ : Continuous k₂) (u : ℝ) :
    conv g (fun y => k₁ y + k₂ y) u = conv g k₁ u + conv g k₂ u := by
  unfold conv
  have h1u : Continuous fun y => k₁ (y - u) := h₁.comp (continuous_id.sub continuous_const)
  have h2u : Continuous fun y => k₂ (y - u) := h₂.comp (continuous_id.sub continuous_const)
  simp only [mul_add]
  exact integral_add ((hg.mul h1u).integrable_of_hasCompactSupport hgc.mul_right)
    ((hg.mul h2u).integrable_of_hasCompactSupport hgc.mul_right)

/-- The four parity blocks of the convolution square. -/
theorem conv_square_blocks {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (ho : Continuous go) (hoc : HasCompactSupport go) (u : ℝ) :
    conv (fun y => ge y + go y) (fun y => ge y + go y) u =
      (conv ge ge u + conv go go u) + (conv ge go u + conv go ge u) := by
  rw [conv_add_left (k := fun y => ge y + go y) he hec ho hoc (he.add ho), conv_add_right he hec he ho,
    conv_add_right ho hoc he ho]
  ring

/-- **The cross-parity coupling of the Weil form is zero:** `W(g ⋆ g̃) = W(g_e ⋆ g̃_e + g_o ⋆ g̃_o)`. -/
theorem weil_parity_split {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) :
    weil (conv (fun y => ge y + go y) (fun y => ge y + go y)) =
      weil (fun u => conv ge ge u + conv go go u) := by
  have hsq : conv (fun y => ge y + go y) (fun y => ge y + go y) =
      fun u => (conv ge ge u + conv go go u) + (conv ge go u + conv go ge u) :=
    funext (conv_square_blocks he hec ho hoc)
  rw [hsq]
  apply weil_add_odd
  · exact (conv_continuous he hec he).add (conv_continuous ho hoc ho)
  · exact (conv_hasCompactSupport hec hec).add (conv_hasCompactSupport hoc hoc)
  · exact (conv_continuous he hec ho).add (conv_continuous ho hoc he)
  · exact (conv_hasCompactSupport hec hoc).add (conv_hasCompactSupport hoc hec)
  · intro u
    rw [conv_even_odd heven hodd, conv_odd_even hodd heven]
    ring

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-- The parity partition function `Z(z) = W((g_e + z g_o) ⋆ (g_e + z g_o)~)`. -/
def parityZ (ge go : ℝ → ℝ) (z : ℝ) : ℝ :=
  weil (conv (fun y => ge y + z * go y) (fun y => ge y + z * go y))

/-- `conv (z g) (z g) = z² conv g g`. -/
theorem conv_smul_smul (g : ℝ → ℝ) (z u : ℝ) :
    conv (fun y => z * g y) (fun y => z * g y) u = z ^ 2 * conv g g u := by
  unfold conv
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- **The thesis's `weil_is_lee_yang_partition`, as a theorem:** `Z(z) = W(g_e ⋆ g̃_e + z²·g_o ⋆ g̃_o)`, an even
function of `z`. -/
theorem weil_lee_yang_partition {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) (z : ℝ) :
    parityZ ge go z = weil (fun u => conv ge ge u + z ^ 2 * conv go go u) := by
  unfold parityZ
  have hzo : Continuous fun y => z * go y := continuous_const.mul ho
  have hzoc : HasCompactSupport fun y => z * go y := hoc.mul_left
  have hzodd : ∀ u, z * go (-u) = -(z * go u) := fun u => by rw [hodd]; ring
  rw [weil_parity_split he hec heven hzo hzoc hzodd]
  simp only [conv_smul_smul]

/-- **The odd part of the parity partition function is zero:** `Z(z) = Z(−z)`. -/
theorem parity_oddPart_zero {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) (z : ℝ) :
    (parityZ ge go z - parityZ ge go (-z)) / 2 = 0 := by
  rw [weil_lee_yang_partition he hec heven ho hoc hodd, weil_lee_yang_partition he hec heven ho hoc hodd]
  simp

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

theorem ne_zero_of_norm_lt {a b : ℂ} (h : ‖a‖ < ‖b‖) : b + a ≠ 0 := by
  intro heq
  have h1 : b = -a := eq_neg_of_add_eq_zero_left heq
  rw [h1, norm_neg] at h
  exact lt_irrefl _ h

/-- The ratio engine: `g ≠ 0`, `‖w‖ < 1`, `‖h‖ ≤ ‖g‖` give `g + w·h ≠ 0`. -/
theorem nonvanishing_of_ratio_bound {g h w : ℂ} (hg : g ≠ 0) (hw : ‖w‖ < 1) (hratio : ‖h‖ ≤ ‖g‖) :
    g + w * h ≠ 0 := by
  apply ne_zero_of_norm_lt
  calc ‖w * h‖ = ‖w‖ * ‖h‖ := norm_mul w h
    _ ≤ ‖w‖ * ‖g‖ := mul_le_mul_of_nonneg_left hratio (norm_nonneg w)
    _ < 1 * ‖g‖ := mul_lt_mul_of_pos_right hw (norm_pos_iff.mpr hg)
    _ = ‖g‖ := one_mul ‖g‖

/-- The Blaschke identity. -/
theorem blaschke_identity (a z : ℂ) :
    Complex.normSq (starRingEnd ℂ a + z) - Complex.normSq (1 + a * z) =
      (Complex.normSq a - 1) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

/-- The Blaschke bound `‖ā + z‖ ≤ ‖1 + a z‖` for `|a|, |z| ≤ 1`. -/
theorem blaschke_norm_le {a z : ℂ} (ha : Complex.normSq a ≤ 1) (hz : Complex.normSq z ≤ 1) :
    ‖starRingEnd ℂ a + z‖ ≤ ‖1 + a * z‖ := by
  rw [show ‖starRingEnd ℂ a + z‖ = Real.sqrt (Complex.normSq (starRingEnd ℂ a + z)) from Complex.norm_def _,
    show ‖1 + a * z‖ = Real.sqrt (Complex.normSq (1 + a * z)) from Complex.norm_def _]
  apply Real.sqrt_le_sqrt
  have h1 : Complex.normSq a - 1 ≤ 0 := by linarith
  have h2 : (1 : ℝ) - Complex.normSq z ≥ 0 := by linarith
  nlinarith [blaschke_identity a z, mul_nonpos_of_nonpos_of_nonneg h1 h2, Complex.normSq_nonneg (1 + a * z)]

/-- **The engine on the Weil form:** written `Z = g + w·h` with `g = (Z(1) + Z(−1))/2` and `h = (Z(1) − Z(−1))/2`,
the ratio bound `‖h‖ ≤ ‖g‖` holds (`h = 0`), so `g + w·h ≠ 0` for `‖w‖ < 1` whenever `g ≠ 0`. -/
theorem parity_nonvanishing {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) {w : ℂ} (hw : ‖w‖ < 1)
    (hg : (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0) :
    (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) +
      w * (((parityZ ge go 1 - parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0 := by
  apply nonvanishing_of_ratio_bound hg hw
  rw [parity_oddPart_zero he hec heven ho hoc hodd 1]
  simp only [Complex.ofReal_zero, norm_zero]
  positivity

/-! ## What is left: the two sectors -/

/-- The test class `C_c^∞(ℝ)`. -/
def IsTest (g : ℝ → ℝ) : Prop := ContDiff ℝ ∞ g ∧ HasCompactSupport g

/-- **Weil positivity:** `W(g ⋆ g̃) ≥ 0` for every test function. -/
def WeilPositive : Prop := ∀ g : ℝ → ℝ, IsTest g → 0 ≤ weil (conv g g)

/-- **Weil's criterion** (Weil 1952; the classical link, not formalized): Weil positivity implies RH. -/
def WeilCriterion : Prop := WeilPositive → RiemannHypothesis

/-- **The even sector** (receipt 210: the mode rides exactly zero). -/
def EvenSectorPositive : Prop :=
  ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → 0 ≤ weil (conv g g)

/-- **The odd sector** (receipt 210: a numerical 15× margin). -/
def OddSectorPositive : Prop :=
  ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → 0 ≤ weil (conv g g)

/-- The archimedean integrand of `f` is integrable (true for `f ∈ C_c^∞`: its cosine transform decays faster than any
power, `Re ψ` grows like `log`; not formalized here). -/
def ArchIntegrable (f : ℝ → ℝ) : Prop := Integrable fun r => cosTransform f r * archWeight r

/-- `W` is additive on continuous compactly supported functions with integrable archimedean integrands. -/
theorem weil_add {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hk : Continuous k)
    (hkc : HasCompactSupport k) (haf : ArchIntegrable f) (hak : ArchIntegrable k)
    (hsum : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n)))
    (hsumk : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (k (Real.log n) + k (-Real.log n))) :
    weil (fun u => f u + k u) = weil f + weil k := by
  have hE : Continuous fun u : ℝ => Real.exp (u / 2) + Real.exp (-u / 2) := by fun_prop
  have hpole : poleTerm (fun u => f u + k u) = poleTerm f + poleTerm k := by
    unfold poleTerm
    simp only [add_mul]
    exact integral_add ((hf.mul hE).integrable_of_hasCompactSupport hfc.mul_right)
      ((hk.mul hE).integrable_of_hasCompactSupport hkc.mul_right)
  have hprime : primeTerm (fun u => f u + k u) = primeTerm f + primeTerm k := by
    unfold primeTerm
    rw [← hsum.tsum_add hsumk]
    congr 1
    funext n
    ring
  have hcos (r : ℝ) : cosTransform (fun u => f u + k u) r = cosTransform f r + cosTransform k r := by
    unfold cosTransform
    have hc : Continuous fun u : ℝ => Real.cos (r * u) := by fun_prop
    simp only [add_mul]
    exact integral_add ((hf.mul hc).integrable_of_hasCompactSupport hfc.mul_right)
      ((hk.mul hc).integrable_of_hasCompactSupport hkc.mul_right)
  have harch : archTerm (fun u => f u + k u) = archTerm f + archTerm k := by
    unfold archTerm
    simp only [hcos, add_mul]
    rw [integral_add haf hak]
    ring
  unfold weil
  rw [hpole, hprime, harch]
  ring

/-- For compactly supported `f` the prime sum is finite, hence summable. -/
theorem primeSummable {f : ℝ → ℝ} (hfc : HasCompactSupport f) :
    Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n)) := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  apply summable_of_ne_finset_zero (s := Finset.range (⌈Real.exp R⌉₊ + 1))
  intro n hn
  have hn' : ⌈Real.exp R⌉₊ + 1 ≤ n := by simpa using hn
  have hexp : Real.exp R < n := by
    have h1 : Real.exp R ≤ ⌈Real.exp R⌉₊ := Nat.le_ceil _
    have h2 : ((⌈Real.exp R⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2
    linarith
  have hnpos : (0 : ℝ) < n := lt_trans (Real.exp_pos R) hexp
  have hlog : R < Real.log n := (Real.lt_log_iff_exp_lt hnpos).mpr hexp
  have hout : ∀ x : ℝ, R < |x| → f x = 0 := fun x hx => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hn1 : 1 < n := by
    have := Nat.ceil_pos.mpr (Real.exp_pos R)
    omega
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  rw [hout _ (by rw [abs_of_pos hlogpos]; exact hlog),
    hout _ (by rw [abs_neg, abs_of_pos hlogpos]; exact hlog)]
  ring

/-- The even and odd parts of a test function are test functions. -/
theorem isTest_parts {g : ℝ → ℝ} (hg : IsTest g) :
    IsTest (fun u => (g u + g (-u)) / 2) ∧ IsTest (fun u => (g u - g (-u)) / 2) := by
  obtain ⟨hs, hc⟩ := hg
  have hsn : ContDiff ℝ ∞ (fun u => g (-u)) := hs.comp contDiff_neg
  have hcn : HasCompactSupport (fun u => g (-u)) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  refine ⟨⟨(hs.add hsn).div_const 2, ?_⟩, ⟨(hs.sub hsn).div_const 2, ?_⟩⟩
  · refine (hc.add hcn).mono fun x hx => ?_
    simp only [Function.mem_support, Pi.add_apply] at hx ⊢
    intro h
    apply hx
    rw [h, zero_div]
  · refine (hc.sub hcn).mono fun x hx => ?_
    simp only [Function.mem_support, Pi.sub_apply] at hx ⊢
    intro h
    apply hx
    rw [h, zero_div]

/-- **Weil positivity is the two sectors' positivity** (given the archimedean integrability of convolution squares of
test functions). -/
theorem weilPositive_of_sectors (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : WeilPositive := by
  intro g hg
  obtain ⟨hte, hto⟩ := isTest_parts hg
  set ge : ℝ → ℝ := fun u => (g u + g (-u)) / 2 with hge
  set go : ℝ → ℝ := fun u => (g u - g (-u)) / 2 with hgo
  have he : ∀ u, ge (-u) = ge u := fun u => by simp only [hge, neg_neg]; ring
  have ho : ∀ u, go (-u) = -go u := fun u => by simp only [hgo, neg_neg]; ring
  have hsum : g = fun y => ge y + go y := funext fun y => by simp only [hge, hgo]; ring
  have hce := hte.1.continuous
  have hco := hto.1.continuous
  rw [hsum, weil_parity_split hce hte.2 he hco hto.2 ho,
    weil_add (conv_continuous hce hte.2 hce) (conv_hasCompactSupport hte.2 hte.2)
      (conv_continuous hco hto.2 hco) (conv_hasCompactSupport hto.2 hto.2) (harch ge hte) (harch go hto)
      (primeSummable (conv_hasCompactSupport hte.2 hte.2)) (primeSummable (conv_hasCompactSupport hto.2 hto.2))]
  exact add_nonneg (heven ge hte he) (hodd go hto ho)

/-- Conversely Weil positivity gives both sectors. -/
theorem sectors_of_weilPositive (h : WeilPositive) : EvenSectorPositive ∧ OddSectorPositive :=
  ⟨fun g hg _ => h g hg, fun g hg _ => h g hg⟩

/-- **RH from the two sectors**, through Weil's criterion. The inputs are named: `WeilCriterion` (Weil 1952),
`ArchIntegrable` of convolution squares (classical), and the two sector positivities, which together are Weil
positivity (`sectors_of_weilPositive`), i.e. RH-strength. -/
theorem riemannHypothesis_of_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : RiemannHypothesis :=
  hW (weilPositive_of_sectors harch heven hodd)

end Bridge.WeilParity

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.WeilParity.weil_comp_neg
#print axioms BrandtBridge.Bridge.WeilParity.weil_odd
#print axioms BrandtBridge.Bridge.WeilParity.weil_parity_split
#print axioms BrandtBridge.Bridge.WeilParity.weil_lee_yang_partition
#print axioms BrandtBridge.Bridge.WeilParity.parity_oddPart_zero
#print axioms BrandtBridge.Bridge.WeilParity.parity_nonvanishing
#print axioms BrandtBridge.Bridge.WeilParity.blaschke_norm_le
#print axioms BrandtBridge.Bridge.WeilParity.weil_add
#print axioms BrandtBridge.Bridge.WeilParity.weilPositive_of_sectors
#print axioms BrandtBridge.Bridge.WeilParity.riemannHypothesis_of_sectors
