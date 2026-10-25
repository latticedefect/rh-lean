import OAI.Bridge.PhotonProbe
import OAI.Bridge.PhotonSignal
import OAI.Bridge.HalfFill
import OAI.Bridge.ContractSpine
import OAI.Bridge.GramPhotonSplit

/-!
# The gain-1 probe: its low clause is the signal bound (2026-10-24)

`PhotonProbe` built the gain-1 probe `J₁ = photonJ` (OpenAI's principal row with `N(L)^{−z}`, `x`-part `1/L(η, x)`)
and its high clause `J₁ − signal(η, 1, c₁) = O(Z^{a + c₁ − σ₁})` for every `β < a ≤ 3`, `c₁ = −l_x/2`.
This file does the low side and puts both against the contract, in `ContractSpine.PhotonSplitAt`'s four clauses.

**Low side (finite form).** OpenAI's low side is `J = Σ_σ ⟪A_σ, B_σ⟫` with rows `B_σ` (`ProbeBraid`), split at the
photon before Cauchy–Schwarz (`GramPhotonSplit.inner_eq_photon_add_cusp`). Untwisted rows have no sextic symbol: each
`B_σ` is a multiple `b • v` of one fixed unit vector (the normalized all-ones row, independent of `W₀` and `η`). Then
* `untwisted_cusp_zero`: the cusp part `B − P B` is `0`; the cusp pairing vanishes (`untwisted_split_exact`);
* `untwisted_rowPhoton_full`: the rows' photon energy is all of `‖B‖²`, so `GramPhotonSplit`'s input `κ` is `0`
  (`ρ = 1`), and `low_exponent_of_split` keeps the whole Gram cost (`b/2` at `n = 1`, `PhotonGainTest`);
* `untwisted_split_attained`, `untwisted_norm_eq`: Cauchy–Schwarz after the split is an **equality**,
  `|⟪A, B⟫| = |⟪v, A⟫|·‖B‖`. The low clause from the finite form is a bound on the photon coefficient `⟪v, A⟫`, the
  plain column sum of the `x`-part coefficients (`untwisted_lowClause_iff`).
* `PhotonPrincipalSplit` at gain 1 (`untwisted_defect_zero`): with no free rows and no cusp, the defect
  `photonLow − principal = free − cuspLow` is `0`: the photon half **is** the principal row, for the `W₀`-free family
  `{v}`. OpenAI's obstruction (`no_windowFree_photon`) is about the sextic free rows; gain 1 removes them, and with
  them everything but the photon.

**The low clause is the signal bound.** `lowClause_iff_signal_of_high`: a high clause with error exponent `≤ e`
makes `J = O(Z^e) ↔ signal = O(Z^e)`. At the geometry `l_x = 1/4`, `l_y = 3/4`, lines `cz = 101/100`, `aw = az = 1/10`
(`σ₁ = 267/400`, `c₁ = −1/8`), with `a = 22/25 > 41999/48000 ≥ β` (OpenAI's own `TailOpenAI.beta_le`), the
remainder is `O(Z^{7/80})`, unconditionally:
* `photon_low_iff_signal`: for every character `η` and every `e ≥ 7/80`: `J₁ = O(Z^e) ↔ signal(η, 1, −1/8) = O(Z^e)`.
* **`photon_low_iff_photonSignal`**: `(∀ ω > 0, J₁(η₀) = O(Z^{½ − 1/8 + ω})) ↔ PhotonSignalInput (−1/8)`, the
  hypothesis of `PhotonSignal.riemannHypothesis_of_eta0_signal`. `photonSignalInput_iff` (offset independence):
  `PhotonSignalInput c ↔ PhotonSignalInput c'`, so the low clause **is** PhotonSignal's open input at every offset.
  Neither direction needs any zero-free region beyond OpenAI's.

**`PhotonSplitAt` at gain 1** (`ContractSpine.PhotonSplitAt` has: Euler, low, photon principal vs signal, free rows):
* Euler: `H = 1` (`euler_one`, proved). The `x`-part is exactly `1/L(η, x)`; OpenAI's correction is sextic
  (`coordV Q z = Q^{−6z}`), and its motive coordinate at the photon pole is `A·Q^{−2−6x}` (`PhotonProbe.coordR_photon`).
* free rows: none (untwisted rows are all principal); the clause is `0 = O(·)` (`free_one`, proved).
* photon principal vs signal: `principal_one` (from `PhotonProbe.photon_high_clause`, i.e. the two named inputs
  `photonContour_holds`, `photon_remainder_isBigO`), against OpenAI's signal at `c₁ = −1/8` and `σ = σ₁/2`.
* low: **open, and equivalent to the signal bound** (`photon_low_iff_signal`).
`primitiveContractAt_of_photonOne` lands them in `ForceHalf.PrimitiveContractAt θ (−1/8) ω (267/800)` with the low
clause as the only hypothesis, and `photonOne_low_iff_signal_all` shows that hypothesis at `θ = ½` is exactly the input
of `HalfFill.probePair_of_signal_small` (`J := signal`). The gain-1 detector is HalfFill's filling, up to a remainder
`O(Z^{7/80})`: the design admits gain 1 (`PhotonGainTest.photon_half`), but the probe it gives has no low bound other
than the signal's.
-/

namespace OAI

noncomputable section
open Filter Asymptotics Complex
open scoped InnerProductSpace ComplexConjugate

namespace Bridge.PhotonProbeLow
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal SevenEighths.HeckeZeroSupremum
open Bridge.PhotonProbe Bridge.GramPhotonSplit
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-! ## 3. Low side: untwisted rows lie on the photon -/

section Split
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem single_orthonormal {v : E} (hv : ‖v‖ = 1) : Orthonormal ℂ (fun _ : Unit => v) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [show i = j from Subsingleton.elim i j, ite_true]
  rw [inner_self_eq_norm_sq_to_K, hv]
  norm_num

theorem untwisted_photon_self {v : E} (hv : ‖v‖ = 1) (b : ℂ) :
    photon (fun _ : Unit => v) (b • v) = b • v := by
  unfold photon
  rw [Fintype.sum_unique, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  simp

/-- **Untwisted rows have no cusp part.** -/
theorem untwisted_cusp_zero {v : E} (hv : ‖v‖ = 1) (b : ℂ) :
    b • v - photon (fun _ : Unit => v) (b • v) = 0 := by
  rw [untwisted_photon_self hv, sub_self]

/-- **The split is exact with nothing in the cusp**: the probe is its photon pairing. -/
theorem untwisted_split_exact {v : E} (hv : ‖v‖ = 1) (A : E) (b : ℂ) :
    ⟪A, b • v⟫_ℂ = ∑ c : Unit, ⟪A, (fun _ : Unit => v) c⟫_ℂ * ⟪(fun _ : Unit => v) c, b • v⟫_ℂ ∧
      ⟪A - photon (fun _ : Unit => v) A, b • v - photon (fun _ : Unit => v) (b • v)⟫_ℂ = 0 := by
  have h := inner_eq_photon_add_cusp (single_orthonormal hv) A (b • v)
  have hc : ⟪A - photon (fun _ : Unit => v) A, b • v - photon (fun _ : Unit => v) (b • v)⟫_ℂ = 0 := by
    rw [untwisted_cusp_zero hv, inner_zero_right]
  rw [hc, add_zero] at h
  exact ⟨h, hc⟩

/-- **The rows' photon energy is all of `‖B‖²`** (`ρ = 1`, `κ = 0` in `low_exponent_of_split`). -/
theorem untwisted_rowPhoton_full {v : E} (hv : ‖v‖ = 1) (b : ℂ) :
    ∑ c : Unit, ‖⟪(fun _ : Unit => v) c, b • v⟫_ℂ‖ ^ 2 = ‖b • v‖ ^ 2 := by
  rw [Fintype.sum_unique, inner_smul_right, inner_self_eq_norm_sq_to_K, hv, norm_smul, hv]
  simp

/-- **Cauchy–Schwarz on the untwisted Gram is an equality**: `|⟪A, B⟫| = |⟪v, A⟫|·‖B‖`. -/
theorem untwisted_norm_eq {v : E} (hv : ‖v‖ = 1) (A : E) (b : ℂ) :
    ‖⟪A, b • v⟫_ℂ‖ = ‖⟪v, A⟫_ℂ‖ * ‖b • v‖ := by
  rw [inner_smul_right, norm_mul, norm_smul, hv, mul_one, ← inner_conj_symm, Complex.norm_conj, mul_comm]

/-- **The split's bound (`norm_inner_le_split`) is attained** on untwisted rows. -/
theorem untwisted_split_attained {v : E} (hv : ‖v‖ = 1) (A : E) (b : ℂ) :
    Real.sqrt (∑ c : Unit, ‖⟪(fun _ : Unit => v) c, A⟫_ℂ‖ ^ 2) *
        Real.sqrt (∑ c : Unit, ‖⟪(fun _ : Unit => v) c, b • v⟫_ℂ‖ ^ 2) +
      ‖A - photon (fun _ : Unit => v) A‖ * ‖b • v - photon (fun _ : Unit => v) (b • v)‖ =
      ‖⟪A, b • v⟫_ℂ‖ := by
  rw [untwisted_rowPhoton_full hv, untwisted_cusp_zero hv, norm_zero, mul_zero, add_zero,
    Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), untwisted_norm_eq hv]

/-- **The low clause from the finite form is a bound on the photon coefficient** `⟪v, A⟫` times the row norm. -/
theorem untwisted_lowClause_iff {v : E} (hv : ‖v‖ = 1) (A : ℝ → E) (b : ℝ → ℂ) (f : ℝ → ℝ) :
    (fun Z => ⟪A Z, b Z • v⟫_ℂ) =O[atTop] f ↔ (fun Z => ‖⟪v, A Z⟫_ℂ‖ * ‖b Z • v‖) =O[atTop] f := by
  rw [← isBigO_norm_left]
  simp only [untwisted_norm_eq hv]

end Split

/-- **`PhotonPrincipalSplit`'s defect at gain 1.** With the joined identity `photonLow + cuspLow = principal + free`
(`photon_add_cusp_eq_split`), no free rows and no cusp give `photonLow = principal`. -/
theorem untwisted_defect_zero {photonLow cuspLow principal free : ℂ}
    (hjoin : photonLow + cuspLow = principal + free) (hcusp : cuspLow = 0) (hfree : free = 0) :
    photonLow = principal := by
  rw [hcusp, hfree] at hjoin; simpa using hjoin

/-! ## 4. The low clause against the signal -/

lemma rpow_isBigO_of_le {a b : ℝ} (h : a ≤ b) :
    (fun Z : ℝ => Z ^ a) =O[atTop] (fun Z : ℝ => Z ^ b) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hZ h

/-- **A high clause below the threshold turns the low clause into the signal bound.** -/
theorem lowClause_iff_signal_of_high {J sig : ℝ → ℂ} {e eR : ℝ}
    (hhigh : (fun Z => J Z - sig Z) =O[atTop] (fun Z : ℝ => Z ^ eR)) (he : eR ≤ e) :
    J =O[atTop] (fun Z : ℝ => Z ^ e) ↔ sig =O[atTop] (fun Z : ℝ => Z ^ e) := by
  have hR := hhigh.trans (rpow_isBigO_of_le he)
  constructor
  · intro hJ
    exact (hJ.sub hR).congr_left (fun Z => by ring)
  · intro hs
    exact (hs.add hR).congr_left (fun Z => by ring)

/-- `σ₁` at the chosen geometry. -/
theorem photonSaving_quarter :
    photonSaving (1 / 4) (3 / 4) (101 / 100) (1 / 10) (1 / 10) = 267 / 400 := by
  unfold photonSaving
  rw [min_eq_left (by norm_num)]
  norm_num

theorem photonOffset_quarter : photonOffset (1 / 4) = -1 / 8 := by
  rw [photonOffset_eq]; norm_num

/-- The gain-1 probe at the chosen geometry `l_x = 1/4`, `l_y = 3/4`, `Re z = 101/100`, `Re w = 3`. -/
def photonJ₁ (W0 W1 : SchwartzMap ℝ ℂ) (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (Z : ℝ) : ℂ :=
  photonJ W0 W1 eta S hS (1 / 4) (3 / 4) (101 / 100) 3 Z

/-- **The high clause at the chosen geometry, at any `β < a ≤ 3`**: error `Z^{a − 1/8 − 267/400}`. -/
theorem principal_one_at (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hM1 : mellin W1 1 ≠ 0) (hM0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0)
    (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {a : ℝ} (ha : beta < a) (ha3 : a ≤ 3) :
    (fun Z : ℝ => photonJ₁ W0 W1 eta S hS Z - signal eta (fun _ => 1) (-1 / 8) Z) =O[atTop]
      (fun Z : ℝ => Z ^ (a - 1 / 8 - 267 / 400)) := by
  have h := photon_high_clause W0 W1 ha0 ha1 hW0 hW1 hM1 hM0 eta S hS (lx := 1 / 4) (ly := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (cz := 101 / 100) (cw := 3) (aw := 1 / 10) (az := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha ha3
  rw [photonSaving_quarter, photonOffset_quarter] at h
  simpa only [photonJ₁, sub_eq_add_neg, add_assoc, neg_div] using h

/-- **The low clause of the gain-1 probe is the signal bound**, for every character `η` and every exponent
`e ≥ 7/80`. Unconditional (the remainder uses OpenAI's `β ≤ 41999/48000` only). -/
theorem photon_low_iff_signal (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hM1 : mellin W1 1 ≠ 0) (hM0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0)
    (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {e : ℝ} (he : 7 / 80 ≤ e) :
    photonJ₁ W0 W1 eta S hS =O[atTop] (fun Z : ℝ => Z ^ e) ↔
      signal eta (fun _ => 1) (-1 / 8) =O[atTop] (fun Z : ℝ => Z ^ e) := by
  have hβ : beta < 22 / 25 := lt_of_le_of_lt TailOpenAI.beta_le (by norm_num)
  have h := principal_one_at W0 W1 ha0 ha1 hW0 hW1 hM1 hM0 eta S hS hβ (by norm_num)
  exact lowClause_iff_signal_of_high h (by linarith)

/-- **PhotonSignal's open input** at offset `c`: the hypothesis of `PhotonSignal.riemannHypothesis_of_eta0_signal`. -/
def PhotonSignalInput (c : ℝ) : Prop :=
  ∀ ω : ℝ, 0 < ω → signal Bridge.Hurwitz.η₀ (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω))

/-- `PhotonSignalInput c` is, verbatim, the hypothesis `h` of `PhotonSignal.riemannHypothesis_of_eta0_signal c`. -/
example (c : ℝ) : PhotonSignalInput c =
    ∀ ω : ℝ, 0 < ω → signal Bridge.Hurwitz.η₀ (fun _ => (1 : ℂ)) c =O[atTop]
      (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω)) := rfl

/-- The offset is a power of `x`: `signal χ H c x = x^{c − c'} · signal χ H c' x`. -/
theorem signal_offset (χ : Character) (H : ℂ → ℂ) (c c' : ℝ) {x : ℝ} (hx : 0 < x) :
    signal χ H c x = ((x ^ (c - c') : ℝ) : ℂ) * signal χ H c' x := by
  unfold signal
  rw [← mul_assoc, Complex.ofReal_cpow hx.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
  congr 2
  push_cast
  ring

/-- **PhotonSignal's input does not depend on the offset.** -/
theorem photonSignalInput_iff (c c' : ℝ) : PhotonSignalInput c ↔ PhotonSignalInput c' := by
  suffices key : ∀ c c' : ℝ, PhotonSignalInput c' → PhotonSignalInput c from ⟨key c' c, key c c'⟩
  intro c c' h ω hω
  have hpow : (fun x : ℝ => ((x ^ (c - c') : ℝ) : ℂ)) =O[atTop] (fun x : ℝ => x ^ (c - c')) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Complex.norm_real, one_mul]
  have hm := hpow.mul (h ω hω)
  refine (hm.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [signal_offset _ _ c c' hx]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    congr 1
    ring

/-- **The gain-1 probe's low clause at `½` is PhotonSignal's open input.** For `η₀` (the photon target's
character), `(∀ ω > 0, J₁ = O(Z^{½ − 1/8 + ω}))` iff `PhotonSignalInput (−1/8)`, which is the hypothesis of
`PhotonSignal.riemannHypothesis_of_eta0_signal` (and by `photonSignalInput_iff` the same at every offset). -/
theorem photon_low_iff_photonSignal (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hM1 : mellin W1 1 ≠ 0) (hM0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) :
    (∀ ω : ℝ, 0 < ω → photonJ₁ W0 W1 Bridge.Hurwitz.η₀ S hS =O[atTop]
        (fun Z : ℝ => Z ^ ((1 / 2 : ℝ) + (-1 / 8) + ω))) ↔ PhotonSignalInput (-1 / 8) := by
  unfold PhotonSignalInput
  refine forall_congr' fun ω => imp_congr_right fun hω => ?_
  exact photon_low_iff_signal W0 W1 ha0 ha1 hW0 hW1 hM1 hM0 _ S hS (by linarith)

/-! ### `PhotonSplitAt`'s four clauses at gain 1 -/

/-- **Euler clause at gain 1: `H = 1`**, at every boundary. -/
theorem euler_one (θ : ℝ) :
    AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) {s : ℂ | θ < s.re} ∧
      ∀ s : ℂ, θ < s.re → ‖(fun _ : ℂ => (1 : ℂ)) s - 1‖ ≤ 1 / 2 :=
  ⟨analyticOnNhd_const, fun s _ => by simp⟩

/-- **Free-row clause at gain 1: there are no free rows** (untwisted rows are all principal). -/
theorem free_one (f : ℝ → ℝ) : (fun _ : ℝ => (0 : ℂ)) =O[atTop] f := isBigO_zero _ _

/-- **The photon principal clause at gain 1**, in the contract's form `O(x^{β + c − σ})`, `σ = σ₁/2 = 267/800`. -/
theorem principal_one (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hM1 : mellin W1 1 ≠ 0) (hM0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0)
    (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P) :
    (fun Z : ℝ => photonJ₁ W0 W1 eta S hS Z - signal eta (fun _ => 1) (-1 / 8) Z) =O[atTop]
      (fun Z : ℝ => Z ^ (beta + (-1 / 8) - 267 / 800)) := by
  have h := principal_one_at W0 W1 ha0 ha1 hW0 hW1 hM1 hM0 eta S hS (a := beta + 267 / 800)
    (by linarith) (by linarith [beta_le_one])
  convert h using 3
  ring

/-- **The gain-1 clauses in OpenAI's contract** (socket S1, `ForceHalf.PrimitiveContractAt`): mask `χ = η`
(`HalfFill.idealCoeff_mask_self`), `H = 1`, `J = J₁`; the low clause is the only hypothesis. -/
theorem primitiveContractAt_of_photonOne (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0)
    (ha1 : 0 < a1) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hM1 : mellin W1 1 ≠ 0) (hM0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {θ ω : ℝ}
    (hlow : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
      photonJ₁ W0 W1 η S hS =O[atTop] (fun Z : ℝ => Z ^ (θ + (-1 / 8) + ω))) :
    ForceHalf.PrimitiveContractAt θ (-1 / 8) ω (267 / 800) := by
  intro η hp
  refine ⟨η, fun _ => 1, photonJ₁ W0 W1 η S hS, HalfFill.idealCoeff_mask_self η, analyticOnNhd_const,
    fun s _ => by simp, hlow η hp, ?_⟩
  exact principal_one W0 W1 ha0 ha1 hW0 hW1 hM1 hM0 η S hS

/-- **At `½` the low hypothesis is HalfFill's `J := signal` input**: for every primitive `η`,
`J₁ = O(Z^{½ − 1/8 + ω})` iff `signal(η, 1, −1/8) = O(Z^{½ − 1/8 + ω})` (the hypothesis of
`HalfFill.probePair_of_signal_small`), for every `ω ≥ 0`. -/
theorem photonOne_low_iff_signal_all (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0)
    (ha1 : 0 < a1) (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hM1 : mellin W1 1 ≠ 0) (hM0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {ω : ℝ} (hω : 0 ≤ ω) :
    (∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
        photonJ₁ W0 W1 η S hS =O[atTop] (fun Z : ℝ => Z ^ ((1 / 2 : ℝ) + (-1 / 8) + ω))) ↔
      (∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
        signal η (fun _ => (1 : ℂ)) (-1 / 8) =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + (-1 / 8) + ω))) := by
  refine forall_congr' fun η => imp_congr_right fun _ => ?_
  exact photon_low_iff_signal W0 W1 ha0 ha1 hW0 hW1 hM1 hM0 η S hS (by linarith)

end Bridge.PhotonProbeLow

end

end OAI

#print axioms OAI.Bridge.PhotonProbeLow.untwisted_split_attained
#print axioms OAI.Bridge.PhotonProbeLow.lowClause_iff_signal_of_high
#print axioms OAI.Bridge.PhotonProbeLow.photonSignalInput_iff
#print axioms OAI.Bridge.PhotonProbeLow.photon_low_iff_signal
#print axioms OAI.Bridge.PhotonProbeLow.photon_low_iff_photonSignal
#print axioms OAI.Bridge.PhotonProbeLow.primitiveContractAt_of_photonOne
#print axioms OAI.Bridge.PhotonProbeLow.photonOne_low_iff_signal_all
