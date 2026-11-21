import Skeleton

/-!
# AlpoSkeleton.Core — the outside tree's `core_gm` on our objects

Third pass on the skeleton. Below the bound on windows (`WindowBound`), the outside tree has `core_gm`
(`Development/AutomorphicArithmetic/PrimitiveCosets/CoreGm.lean:12`): the per-unit inequality "inert-prime count `≤` main
term `+` error" at a host, with the error in the size-window bracket, and the square-root bound for the host's characters
outside the level (`EAtH`), give `Gm x ≤ x^{1/2 + C ε}`. Here, on our objects:

* `ask Λ ξ a w` (their `ASK`, `FirstPrimeNeSecondPrime.lean:84`): the count of prime powers with the weight
  `max (a/n − w) 0`, weighted by `kap Λ ξ n = (1 − ξ(n)) (1 + Σ_{φ ∈ Λ.Nt} wt φ · Re φ(n))` for a real host character
  `ξ` (`kap_eq_inert`): weight `2 ×` the level's class weight at the primes inert for `ξ` (`ξ(p) = −1`), `1 ×` at the
  primes dividing `ξ`'s conductor, `0` at the split ones. `main Λ ξ a w` (their `MAIN`, `:90`).
* `ask_sub_main` (their `colour_balance`/`ch_balance` with `gmA_eq`): `ask − main = w · (Gm(a/w) − Tw(a/w))`, `Tw` the
  host's characters outside the level (`ξ` and the twists `ξ φ`). `Tw_le` (their `sigA_le`).
* `core_gm` (proved, no node): `HostAt` and `UnitBoundAt` at `x` give `Gm x ≤ x^{1/2+(C+4)ε}`.
* Nodes (`sorry`): `host_on_windows` (their `EAtH`'s `bdG`, supplied by `PairEx`) and `unit_bound_on_windows` (their
  `each_unit_bound_statement` with `ChainTied`'s existence). From them: `WindowBound`, the Stepanov count, RH.
* The coins `χ₋₄`, `χ₋₃`: `ask` at the trivial level with the coin as host is the coin's tails count; a quarter and a third
  of the two are the Brandt level count (`brandt_ask_eq`).
-/

set_option autoImplicit false

namespace RH.AlpoSkeleton.Core

open RH.AlpoSkeleton

noncomputable section

/-! ## §1 The host's characters and the inert-prime count -/

/-- The Riesz sum with its main term and no trivial-character branch: `Σ_{n≤y} Λ(n) χ(n)(y/n − 1)⁺ + y L′/L(1, χ)`.
On the proof path it is the term each character contributes to `ask − main`. -/
def gT {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ := sumLamChi χ y + (y : ℂ) * logDerivativeAtOne χ

theorem gT_eq_gChiL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (y : ℝ) : gT χ y = gChiL χ y := by
  classical
  simp [gT, gChiL, if_neg hχ]

/-- The twist `φ · ξ` of two primitive characters, at the modulus `φ.N · ξ.N`. On the proof path it is a character of
the host outside the level, whose square-root bound the host supplies. -/
def tw (ξ φ : PChar) : DirichletCharacter ℂ (φ.N * ξ.N) :=
  DirichletCharacter.changeLevel (dvd_mul_right φ.N ξ.N) φ.χ * DirichletCharacter.changeLevel (dvd_mul_left ξ.N φ.N) ξ.χ

theorem changeLevel_natCast {N M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ N) (h : N ∣ M) (n : ℕ)
    (hn : IsUnit (n : ZMod M)) : DirichletCharacter.changeLevel h χ (n : ZMod M) = χ (n : ZMod N) := by
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd χ h hn.unit
  rw [IsUnit.unit_spec] at this
  rw [this, ZMod.cast_natCast h]

theorem tw_apply (ξ φ : PChar) (n : ℕ) : tw ξ φ (n : ZMod (φ.N * ξ.N)) = φ.val n * ξ.val n := by
  unfold tw PChar.val
  rw [MulChar.mul_apply]
  by_cases hu : IsUnit (n : ZMod (φ.N * ξ.N))
  · rw [changeLevel_natCast _ _ _ hu, changeLevel_natCast _ _ _ hu]
  · rw [MulChar.map_nonunit _ hu, zero_mul]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right] at hu
    by_cases h1 : n.Coprime φ.N
    · have h2 : ¬ n.Coprime ξ.N := fun h2 => hu ⟨h1, h2⟩
      rw [← ZMod.isUnit_iff_coprime] at h2
      rw [MulChar.map_nonunit _ h2, mul_zero]
    · rw [← ZMod.isUnit_iff_coprime] at h1
      rw [MulChar.map_nonunit _ h1, zero_mul]

variable (Λ : Level)

/-- The class weight of `n` for the level `Λ` and the host character `ξ`, expanded:
`1 + Σ_φ wt φ Re φ(n) − Re ξ(n) − Σ_φ wt φ Re (φ ξ)(n)`. For real `ξ` it is `(1 − ξ(n))(1 + Σ_φ wt φ Re φ(n))`
(`kap_eq_inert`). On the proof path it is the weight of the inert-prime count `ask`. -/
def kap (ξ : PChar) (n : ℕ) : ℝ :=
  1 + ∑ φ ∈ Λ.Nt, Λ.wt φ * (φ.val n).re - (ξ.val n).re - ∑ φ ∈ Λ.Nt, Λ.wt φ * (tw ξ φ (n : ZMod (φ.N * ξ.N))).re

/-- For a real host character the class weight factors as `(1 − ξ(n))` times the level's class weight. -/
theorem kap_eq_inert (ξ : PChar) (hξ : ξ.IsReal) (n : ℕ) :
    kap Λ ξ n = (1 - (ξ.val n).re) * (1 + ∑ φ ∈ Λ.Nt, Λ.wt φ * (φ.val n).re) := by
  have him : (ξ.val n).im = 0 := hξ _
  have h : ∀ φ ∈ Λ.Nt, Λ.wt φ * (tw ξ φ (n : ZMod (φ.N * ξ.N))).re = (ξ.val n).re * (Λ.wt φ * (φ.val n).re) := by
    intro φ _
    rw [tw_apply, Complex.mul_re, him, mul_zero, sub_zero]
    ring
  unfold kap
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  ring

/-- **The inert-prime count** (their `ASK`): `Σ_{n ≤ a/w} Λ(n) kap(n) max (a/n − w) 0`. On the proof path it is the
prime sum the per-unit inequality bounds from above. -/
def ask (ξ : PChar) (a w : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊a / w⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * kap Λ ξ n * max (a / n - w) 0

/-- **The main term** (their `MAIN`): `a ((log (a/w) − 1 − γ) + Re L′/L(1, ξ) − Σ_φ wt φ Re L′/L(1, φ)
+ Σ_φ wt φ Re L′/L(1, φ ξ))`. On the proof path it is what the inert-prime count is compared with. -/
def main (ξ : PChar) (a w : ℝ) : ℝ :=
  a * ((Real.log (a / w) - 1 - Real.eulerMascheroniConstant) + (logDerivativeAtOne ξ.χ).re
    - ∑ φ ∈ Λ.Nt, Λ.wt φ * (logDerivativeAtOne φ.χ).re + ∑ φ ∈ Λ.Nt, Λ.wt φ * (logDerivativeAtOne (tw ξ φ)).re)

/-- The host's characters outside the level at `y`: `Re gT(ξ, y) + Σ_φ wt φ Re gT(φ ξ, y)` (their `SigA`'s terms). -/
def Tw (ξ : PChar) (y : ℝ) : ℝ := (gT ξ.χ y).re + ∑ φ ∈ Λ.Nt, Λ.wt φ * (gT (tw ξ φ) y).re

/-! ## §2 The balance `ask − main = w (Gm − Tw)` (their `colour_balance`, `ch_balance`, `gmA_eq`) -/

theorem swap_sum (s : Finset ℕ) (t : Finset PChar) (L M : ℕ → ℝ) (c : PChar → ℝ) (f : PChar → ℕ → ℝ) :
    ∑ n ∈ s, L n * (∑ φ ∈ t, c φ * f φ n) * M n = ∑ φ ∈ t, c φ * ∑ n ∈ s, L n * f φ n * M n := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_wt_split (t : Finset PChar) (c A B : PChar → ℝ) (y : ℝ) :
    ∑ φ ∈ t, c φ * (A φ + y * B φ) = ∑ φ ∈ t, c φ * A φ + y * ∑ φ ∈ t, c φ * B φ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sub_one_nonneg_of_mem {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊y⌋₊) : 0 ≤ y / n - 1 := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hny : (n : ℝ) ≤ y := (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans (Nat.floor_le hy)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  exact sub_nonneg.2 ((one_le_div hn0).2 hny)

/-- `Re gT(χ, y) = Σ_{n≤y} Λ(n) Re χ(n)(y/n − 1) + y Re L′/L(1, χ)` for `y ≥ 0`. -/
theorem re_gT {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {y : ℝ} (hy : 0 ≤ y) :
    (gT χ y).re = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (χ (n : ZMod N)).re * (y / n - 1)
      + y * (logDerivativeAtOne χ).re := by
  unfold gT sumLamChi
  rw [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [max_eq_left (sub_one_nonneg_of_mem hy hn)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]

/-- `Sz y = Σ_{n≤y} Λ(n)(y/n − 1)` read with a constant coefficient. -/
theorem Gz_eq (y : ℝ) : RH.GzDoor.Gz y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (y / n - 1)
    - y * Real.log y + (1 + Real.eulerMascheroniConstant) * y := rfl

/-- The level's `Gm` with each nontrivial character's `gChiL` as `gT`. -/
theorem Gm_eq_gT (y : ℝ) : Λ.Gm y = RH.GzDoor.Gz y + ∑ φ ∈ Λ.Nt, Λ.wt φ * (gT φ.χ y).re := by
  classical
  unfold Level.Gm
  congr 1
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [gT_eq_gChiL _ (PChar.chi_ne_one (Finset.ne_of_mem_erase hφ))]

/-- **The balance** (their `ch_balance`, `ChBalance.lean:200`, with `gmA_eq`, `GmAEq.lean:61`). For `w > 0`, `y ≥ 0`:
`ask(w y, w) − main(w y, w) = w (Gm(y) − Tw(y))`. On the proof path it turns the per-unit inequality on the inert-prime
count into an upper bound on the level's `Gm` less the host's characters outside the level. -/
theorem ask_sub_main (ξ : PChar) {w y : ℝ} (hw : 0 < w) (hy : 0 ≤ y) :
    ask Λ ξ (w * y) w - main Λ ξ (w * y) w = w * (Λ.Gm y - Tw Λ ξ y) := by
  have hd : w * y / w = y := by field_simp
  have hask : ask Λ ξ (w * y) w = w * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℝ) * kap Λ ξ n * (y / n - 1) := by
    unfold ask
    rw [hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have e : w * y / n - w = w * (y / n - 1) := by ring
    rw [e, max_eq_left (mul_nonneg hw.le (sub_one_nonneg_of_mem hy hn))]
    ring
  have hkap : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * kap Λ ξ n * (y / n - 1)
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (y / n - 1)
        + ∑ φ ∈ Λ.Nt, Λ.wt φ * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℝ) * (φ.χ (n : ZMod φ.N)).re * (y / n - 1)
        - ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (ξ.χ (n : ZMod ξ.N)).re * (y / n - 1)
        - ∑ φ ∈ Λ.Nt, Λ.wt φ * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℝ) * (tw ξ φ (n : ZMod (φ.N * ξ.N))).re * (y / n - 1) := by
    rw [← swap_sum, ← swap_sum]
    unfold kap PChar.val
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hask, hkap, Gm_eq_gT, Gz_eq]
  unfold main Tw
  rw [hd, re_gT _ hy]
  simp_rw [re_gT _ hy]
  rw [sum_wt_split, sum_wt_split]
  ring

/-- **The host's characters outside the level are small** (their `sigA_le`, `SigALe.lean:38`): if `ξ` and every twist
`φ ξ` have `‖gT‖ ≤ x^{1/2+ε}` at `x ≥ 0`, then `Tw(x) ≤ (1 + Σ_φ |wt φ|) x^{1/2+ε}`. -/
theorem Tw_le (ξ : PChar) {ε x : ℝ} (hx : 0 ≤ x) (h0 : ‖gT ξ.χ x‖ ≤ x ^ ((1 : ℝ) / 2 + ε))
    (h1 : ∀ φ ∈ Λ.Nt, ‖gT (tw ξ φ) x‖ ≤ x ^ ((1 : ℝ) / 2 + ε)) :
    Tw Λ ξ x ≤ (1 + ∑ φ ∈ Λ.Nt, |Λ.wt φ|) * x ^ ((1 : ℝ) / 2 + ε) := by
  have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
  have a0 : (gT ξ.χ x).re ≤ x ^ ((1 : ℝ) / 2 + ε) := (Complex.re_le_norm _).trans h0
  have a1 : ∑ φ ∈ Λ.Nt, Λ.wt φ * (gT (tw ξ φ) x).re ≤ ∑ φ ∈ Λ.Nt, |Λ.wt φ| * x ^ ((1 : ℝ) / 2 + ε) := by
    refine Finset.sum_le_sum fun φ hφ => ?_
    calc Λ.wt φ * (gT (tw ξ φ) x).re ≤ |Λ.wt φ * (gT (tw ξ φ) x).re| := le_abs_self _
      _ = |Λ.wt φ| * |(gT (tw ξ φ) x).re| := abs_mul _ _
      _ ≤ |Λ.wt φ| * x ^ ((1 : ℝ) / 2 + ε) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h1 φ hφ)) (abs_nonneg _)
  rw [← Finset.sum_mul] at a1
  unfold Tw
  linarith

/-! ## §3 `core_gm` on our objects (their `CoreGm.lean:12`, through `ch_top`, `ch_core`, `proposition_size_bound`) -/

/-- Their error bracket with its power, `x^{Cε} · errorBracketSizeWindows`
(`Formalism/SizeWindowBrackets/ErrorFormsWeakWindowsFalse.lean:133`). -/
def errB (C ε x : ℝ) (n nT nT2 m : ℕ) (b k aE : ℝ) : ℝ :=
  x ^ (C * ε) * ((nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
    + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε)))))

/-- **The host at `x`** (their `EAtH`'s `bdG`, `ExplicitFormulaErrorOfHostConditions.lean:144`, `Analytic.lean:154`): the
host character `ξ` and its twists `φ ξ` by the level's nontrivial characters have `‖gT‖ ≤ x^{1/2+ε}`. On the proof path it
removes the host's characters outside the level from the balance (`Tw_le`). -/
def HostAt (ξ : PChar) (ε x : ℝ) : Prop :=
  ‖gT ξ.χ x‖ ≤ x ^ ((1 : ℝ) / 2 + ε) ∧ ∀ φ ∈ Λ.Nt, ‖gT (tw ξ φ) x‖ ≤ x ^ ((1 : ℝ) / 2 + ε)

/-- **The per-unit inequality at `x`** (their `ch_top`'s conclusion, `ChTop.lean:37`, from `each_unit_bound_statement`,
`LevelOfCongruence.lean:175`): sizes in the size windows with the error `errB`, `nT · m` units with weights `w ≥ b`
at the scales `a = w x`, and the inert-prime counts summed over the units at most their main terms plus `errB`.
On the proof path it is the arithmetic input of `core_gm`. -/
def UnitBoundAt (ξ : PChar) (C ε x : ℝ) : Prop :=
  ∃ (n nT nT2 m : ℕ) (b k aE : ℝ) (w : Fin nT → Fin m → ℝ),
    RH.StepanovWindows.SizeWindows C ε x n nT nT2 m b k aE (errB C ε x n nT nT2 m b k aE) ∧ (∀ t j, b ≤ w t j) ∧
    ∑ t, ∑ j, (ask Λ ξ (w t j * x) (w t j) - main Λ ξ (w t j * x) (w t j)) ≤ errB C ε x n nT nT2 m b k aE

/-- **The deduction of `ch_core` from the weighted sum** (with `proposition_size_bound`, our `size_bound`): if the units'
weights `w ≥ b` times `D` add up to at most `errB` under the size windows, then `D ≤ x^{1/2+(C+3)ε}`. -/
theorem le_of_weighted {C ε x D : ℝ} {n nT nT2 m : ℕ} {b k aE : ℝ} (w : Fin nT → Fin m → ℝ)
    (hW : RH.StepanovWindows.SizeWindows C ε x n nT nT2 m b k aE (errB C ε x n nT nT2 m b k aE))
    (hb : ∀ t j, b ≤ w t j) (hs : ∑ t, ∑ j, w t j * D ≤ errB C ε x n nT nT2 m b k aE) :
    D ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by
  have hx3 : 3 ≤ x := hW.1
  have hx0 : 0 < x := by linarith
  have hZ : 0 ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := Real.rpow_nonneg hx0.le _
  rcases le_or_gt D 0 with hD | hD
  · linarith
  have hb0 : 0 < b := hW.2.2.2.2.1
  have hn0 : 0 < n := hW.2.2.2.1
  have hnT2 : nT2 ≤ n := hW.2.2.2.2.2.2.2.2.2.1
  have hP : ∑ t : Fin nT, ∑ j : Fin m, b * D ≤ ∑ t, ∑ j, w t j * D :=
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb t j) hD.le
  have hc : ∑ t : Fin nT, ∑ j : Fin m, b * D = (nT : ℝ) * m * b * D := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hc] at hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hδ0 : 0 ≤ ((nT2 : ℝ) / n) / 2 := by positivity
  have hδ1 : ((nT2 : ℝ) / n) / 2 ≤ 1 := by
    have : (nT2 : ℝ) / n ≤ 1 := (div_le_one hnR).2 (by exact_mod_cast hnT2)
    linarith
  have hPD : 0 ≤ (nT : ℝ) * m * b * D := by positivity
  have h1 : (nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) * ((D + 4 * x ^ ((1 : ℝ) / 2 + ε)) - 4 * x ^ ((1 : ℝ) / 2 + ε))
      ≤ errB C ε x n nT nT2 m b k aE + 2 * (nT : ℝ) * m * b / x := by
    have e : (nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) * ((D + 4 * x ^ ((1 : ℝ) / 2 + ε)) - 4 * x ^ ((1 : ℝ) / 2 + ε))
        = (((nT2 : ℝ) / n) / 2) * ((nT : ℝ) * m * b * D) := by ring
    have h2 : 0 ≤ 2 * (nT : ℝ) * m * b / x := by positivity
    rw [e]
    nlinarith
  have := RH.StepanovWindows.size_bound C ε x n nT nT2 m b k aE _ _ hW h1
  have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx0.le _
  linarith

/-- **`core_gm` on our objects** (their `UpperTheory.Comparison₂.core_gm`, `PrimitiveCosets/CoreGm.lean:12`). For every
level, `C` and `ε > 0` there is `x₁` such that at every `x ≥ x₁` and every host character `ξ`, the host bound (`HostAt`)
and the per-unit inequality (`UnitBoundAt`) give `Gm x ≤ x^{1/2+(C+4)ε}`. On the proof path it is the step from the
inert-prime count to the bound on the level's `Gm`. -/
theorem core_gm (C ε : ℝ) (hε : 0 < ε) : ∃ x1 : ℝ, ∀ x ≥ x1, ∀ ξ : PChar,
    HostAt Λ ξ ε x → UnitBoundAt Λ ξ C ε x → Λ.Gm x ≤ x ^ ((1 : ℝ) / 2 + (C + 4) * ε) := by
  set K : ℝ := 1 + ∑ φ ∈ Λ.Nt, |Λ.wt φ| with hK
  have hK1 : 1 ≤ K := by have := Finset.sum_nonneg fun φ (_ : φ ∈ Λ.Nt) => abs_nonneg (Λ.wt φ); linarith
  obtain ⟨x2, hx2⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hε).eventually_ge_atTop (1 + K))
  refine ⟨x2, fun x hx ξ hH hU => ?_⟩
  obtain ⟨n, nT, nT2, m, b, k, aE, w, hW, hb, hs⟩ := hU
  have hx3 : 3 ≤ x := hW.1
  have hC : 0 ≤ C := hW.2.2.1
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hb0 : 0 < b := hW.2.2.2.2.1
  have e : ∀ t j, ask Λ ξ (w t j * x) (w t j) - main Λ ξ (w t j * x) (w t j) = w t j * (Λ.Gm x - Tw Λ ξ x) :=
    fun t j => ask_sub_main Λ ξ (hb0.trans_le (hb t j)) hx0.le
  simp_rw [e] at hs
  have hD := le_of_weighted w hW hb hs
  have hT := Tw_le Λ ξ hx0.le hH.1 hH.2
  rw [← hK] at hT
  have hX : x ^ ((1 : ℝ) / 2 + ε) ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  have hZ : 0 ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := Real.rpow_nonneg hx0.le _
  have e2 : x ^ ((1 : ℝ) / 2 + (C + 4) * ε) = x ^ ε * x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h3 := mul_le_mul_of_nonneg_right (hx2 x hx) hZ
  have h4 := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ K)
  rw [e2]
  nlinarith

/-- **The per-unit inequality from the bound** (the converse, by explicit witnesses as `stepanovAt_of_le_mult`): for
`m` in the multiplicity window, `n = nT = nT2 = ⌈x m⌉`, `b = 1`, `k = x m`, `aE = 0`, unit weights `w = 1`, the per-unit
inequality at `x` follows from `Gm x − Tw x ≤ 2 x^{1/2+Cε}`. On the proof path it shows what the per-unit inequality at one
host adds to the bound: nothing beyond `Gm − Tw`, i.e. the content is in how it is proved (their divisibility), not in its
statement. -/
theorem unitBoundAt_of_le (ξ : PChar) {C ε x : ℝ} (m : ℕ) (hm : MultWindow ε x m) (hC : 0 ≤ C) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hx : 3 ≤ x) (hbig : 26 ≤ x ^ (3 * ε / 8))
    (hG : Λ.Gm x - Tw Λ ξ x ≤ 2 * x ^ ((1 : ℝ) / 2 + C * ε)) : UnitBoundAt Λ ξ C ε x := by
  obtain ⟨hm1, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hu1 : 1 ≤ x ^ ((1 : ℝ) / 2 - ε) := Real.one_le_rpow hx1 (by linarith)
  have hmR : (1 : ℝ) ≤ m := hu1.trans hm1
  set n : ℕ := ⌈x * m⌉₊ with hn
  have hn1 : x * m ≤ n := Nat.le_ceil _
  have hnR : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hW : RH.StepanovWindows.SizeWindows C ε x n n n m 1 (x * m) 0 (errB C ε x n n n m 1 (x * m) 0) := by
    refine ⟨hx, hε, hC, hn0, one_pos, le_rfl, by positivity, ?_, ?_, le_rfl, hm1, hm2, le_rfl, ?_, le_rfl, hbig⟩
    · have : x ^ (-(ε / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      nlinarith
    · rw [div_self (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    · nlinarith
  refine ⟨n, n, n, m, 1, x * m, 0, fun _ _ => 1, hW, fun _ _ => le_rfl, ?_⟩
  have e : ask Λ ξ (1 * x) 1 - main Λ ξ (1 * x) 1 = 1 * (Λ.Gm x - Tw Λ ξ x) := ask_sub_main Λ ξ one_pos hx0.le
  show ∑ _t : Fin n, ∑ _j : Fin m, (ask Λ ξ (1 * x) 1 - main Λ ξ (1 * x) 1) ≤ _
  rw [e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
  unfold errB
  have hP : 1 ≤ x ^ (C * ε) := Real.one_le_rpow hx1 (by positivity)
  have hE : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le
  have hk : 0 ≤ (n : ℝ) * (x * m) * 1 * x ^ ε / (n * (n * x ^ (-ε))) := by positivity
  have hs : x ^ ((1 : ℝ) / 2 + C * ε) ≤ m * x ^ (C * ε) * x ^ ε := by
    have e1 : x ^ ((1 : ℝ) / 2 + C * ε) = x ^ ((1 : ℝ) / 2 - ε) * x ^ (C * ε) * x ^ ε := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
    rw [e1]
    have := mul_le_mul_of_nonneg_right hm1 (by positivity : (0 : ℝ) ≤ x ^ (C * ε) * x ^ ε)
    nlinarith
  have hnm : (0 : ℝ) ≤ n * m := by positivity
  have key : (n : ℝ) * m * (Λ.Gm x - Tw Λ ξ x) ≤ (n : ℝ) * m * (2 * (m * x ^ (C * ε) * x ^ ε)) :=
    mul_le_mul_of_nonneg_left (hG.trans (by linarith)) hnm
  have hA : (n : ℝ) * 0 * (1 + (m : ℝ) ^ 2 / (x * m)) = 0 := by ring
  rw [hA, zero_add]
  have hB : x ^ (C * ε) * (m * (2 * n * m * 1 * x ^ ε + n * (x * m) * 1 * x ^ ε / (n * (n * x ^ (-ε)))))
      = (n : ℝ) * m * (2 * (m * x ^ (C * ε) * x ^ ε)) + x ^ (C * ε) * m * (n * (x * m) * 1 * x ^ ε / (n * (n * x ^ (-ε)))) := by
    ring
  rw [hB]
  have : 0 ≤ x ^ (C * ε) * m * (n * (x * m) * 1 * x ^ ε / (n * (n * x ^ (-ε)))) := by positivity
  linarith

/-! ## §4 The nodes and the chain to `WindowBound` -/

/-- The host's statement on windows at `ψ`: for every small `ε`, every large `Y` has a real host character good on
`[Y, Y^{3/2}]`. -/
def HostOnWindows (ψ : PChar) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 52 → ∃ Y1 : ℝ, ∀ Y ≥ Y1, ∃ ξ : PChar, ξ.IsReal ∧
    ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) → HostAt (Level.cyc ψ) ξ ε x

/-- **Node: hosts on windows** (their `EAtH`'s `bdG`, `ExplicitFormulaErrorOfHostConditions.lean:144`, supplied on the
main path by `supplyChi` (`CharacterBoxes/SupplyChi.lean:8`) → `supplyOfAdmOf` → `boundedTw`
(`CharacterBoxes/BoundedTw.lean:45`) from `PairGood.bounds` (`CharacterBoxes/PairGood.lean:18`), i.e. from `pairEx`).
For every primitive `ψ` and small `ε`, every large `Y` has a real primitive `ξ` whose `gT` and whose twists by the
nontrivial characters of `ψ`'s cyclic level are at most `x^{1/2+ε}` on `[Y, Y^{3/2}]`. On the proof path it removes the
host's characters from the balance; the host depends on `Y` (their `log q ≈ Y^{ε/5}`). -/
theorem host_on_windows (ψ : PChar) : HostOnWindows ψ := sorry

/-- What `pairEx` would have to give for `host_on_windows`: `PairEx` (Skeleton's N4b) implies the hosts on windows.
On the proof path it is the link between the two square-root statements; it needs the Legendre symbol `(·|q)` as a
`PChar` and the comparison of `gT` of the imprimitive twist `φ · (·|q)` at modulus `φ.N q` with `gChiL` of the primitive
character inducing it. Stated, not proved, not used by any door here. -/
def PairToHost : Prop := PairEx → ∀ ψ : PChar, HostOnWindows ψ

/-- The per-unit inequality on windows at `ψ`. -/
def UnitBoundOnWindows (ψ : PChar) : Prop :=
  ∃ C ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ ∀ ξ : PChar, ξ.IsReal →
    (∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) → HostAt (Level.cyc ψ) ξ ε x) →
      ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) → UnitBoundAt (Level.cyc ψ) ξ C ε x

/-- **Node: the per-unit inequality on windows** (their `each_unit_bound_statement`,
`Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`, composed with `ChainTied`'s existence,
`Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97`, through `ch_top`, `ChTop.lean:37`). For every primitive
`ψ` there are `C` and `ε₁ > 0` such that for every `ε < ε₁` there are windows `[Y, Y^{3/2}]` beyond every point on which,
at every real host good on the window, the inert-prime counts of `ψ`'s cyclic level summed over `nT · m` units with
weights `w ≥ b` at the scales `w x` are at most their main terms plus `x^{Cε}` times the size-window bracket. On the proof
path it is the arithmetic input of `core_gm`: an upper bound on a nonnegative count of prime powers in the inert classes. -/
theorem unit_bound_on_windows (ψ : PChar) : UnitBoundOnWindows ψ := sorry

/-- **Door: the bound on windows from the hosts and the per-unit inequality**, through `core_gm`. -/
theorem windowBound_of_nodes (hH : ∀ ψ, HostOnWindows ψ) (hU : ∀ ψ, UnitBoundOnWindows ψ) : WindowBound := by
  intro ψ θ hθ
  obtain ⟨C, ε₁, hε₁, hU'⟩ := hU ψ
  have hp : 0 < |C| + 4 := by positivity
  set ε : ℝ := min (min (ε₁ / 2) (1 / 104)) ((θ - 1 / 2) / (|C| + 4)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by norm_num)) (div_pos (by linarith) hp)
  have hεa : ε ≤ min (ε₁ / 2) (1 / 104) := min_le_left _ _
  have hεε₁ : ε < ε₁ := lt_of_le_of_lt (hεa.trans (min_le_left _ _)) (by linarith)
  have hε52 : ε < 1 / 52 := lt_of_le_of_lt (hεa.trans (min_le_right _ _)) (by norm_num)
  have hCε : (C + 4) * ε ≤ θ - 1 / 2 := by
    have a2 : ε ≤ (θ - 1 / 2) / (|C| + 4) := min_le_right _ _
    rw [le_div_iff₀ hp] at a2
    nlinarith [le_abs_self C]
  obtain ⟨x1, hx1⟩ := core_gm (Level.cyc ψ) C ε hε
  obtain ⟨Y1, hY1⟩ := hH ψ ε hε hε52
  intro y
  obtain ⟨Y, hyY, hY⟩ := hU' ε hε hεε₁ (max y (max x1 (max Y1 1)))
  have hYY1 : Y1 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hyY)
  have hYx1 : x1 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hyY
  have hY1' : 1 ≤ Y := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hyY
  obtain ⟨ξ, hξr, hξ⟩ := hY1 Y hYY1
  refine ⟨Y, (le_max_left _ _).trans hyY, fun x h1 h2 => ?_⟩
  have hx1' : 1 ≤ x := hY1'.trans h1
  exact (hx1 x (hYx1.trans h1) ξ (hξ x h1 h2) (hY ξ hξr hξ x h1 h2)).trans
    (Real.rpow_le_rpow_of_exponent_le hx1' (by linarith))

/-- **The Stepanov count (Skeleton's N4s) from the two nodes.** -/
theorem stepanovOnWindows_of_nodes (hH : ∀ ψ, HostOnWindows ψ) (hU : ∀ ψ, UnitBoundOnWindows ψ) (ψ : PChar) :
    StepanovOnWindows ψ :=
  stepanov_on_windows_of_windowBound (windowBound_of_nodes hH hU) ψ

/-- **Door: RH from the windowed Landau step, the hosts and the per-unit inequality.** -/
theorem riemannHypothesis_of_nodes (hB : ∀ ψ : PChar, (Level.cyc ψ).FormBStrip (3 / 2))
    (hH : ∀ ψ, HostOnWindows ψ) (hU : ∀ ψ, UnitBoundOnWindows ψ) : RiemannHypothesis :=
  RH.AlpoClose.riemannHypothesis_of_everyCharacter (imprimitive (zeroFreeAll_of_windows hB (windowBound_of_nodes hH hU)))

/-- **N4 through the core.** -/
theorem windowBound_core : WindowBound := windowBound_of_nodes host_on_windows unit_bound_on_windows

/-- **N0 through the core**: `formB_strip_cyc` (Skeleton's N3), `host_on_windows`, `unit_bound_on_windows`. -/
theorem riemannHypothesis_core : RiemannHypothesis :=
  riemannHypothesis_of_nodes formB_strip_cyc host_on_windows unit_bound_on_windows

/-! ## §5 The real coins `χ₋₄`, `χ₋₃`: the inert count through the Brandt level count -/

/-- The trivial level `{1}`. On the proof path: with a coin as host, its `ask` is the coin's tails count. -/
def Level.triv : Level where
  KEPT := {PChar.one}
  one_mem := Finset.mem_singleton_self _
  inv_mem := by
    intro ψ h
    rw [Finset.mem_singleton] at h ⊢
    subst h
    exact PChar.mk_eq_one _ _ rfl
  psK := none
  psK_spec := fun _ h => by cases h
  o := 1

theorem Level.triv_Nt : Level.triv.Nt = ∅ := by
  classical
  simp [Level.Nt, Level.triv]

theorem Level.triv_Gm (y : ℝ) : Level.triv.Gm y = RH.GzDoor.Gz y := by
  unfold Level.Gm
  rw [Level.triv_Nt, Finset.sum_empty, add_zero]

theorem kap_triv (ξ : PChar) (n : ℕ) : kap Level.triv ξ n = 1 - (ξ.val n).re := by
  unfold kap
  rw [Level.triv_Nt, Finset.sum_empty, Finset.sum_empty]
  ring

/-- **The coin's balance**: at the trivial level with the coin `ψ` as host, `ask − main = w · tails(ψ, y)`. On the proof
path the per-unit inequality there is an upper bound on the coin's tails, their sign. -/
theorem coin_ask_sub_main (ψ : PChar) (h1 : ψ ≠ PChar.one) {w y : ℝ} (hw : 0 < w) (hy : 0 ≤ y) :
    ask Level.triv ψ (w * y) w - main Level.triv ψ (w * y) w = w * tailsF ψ y := by
  rw [ask_sub_main Level.triv ψ hw hy, Level.triv_Gm]
  unfold Tw tailsF
  rw [Level.triv_Nt, Finset.sum_empty, add_zero, gT_eq_gChiL _ (PChar.chi_ne_one h1)]

/-- `ask` at scale `w y` is `w` times the Riesz sum of the class weight. -/
theorem ask_eq_mul (ξ : PChar) {w y : ℝ} (hw : 0 < w) (hy : 0 ≤ y) : ask Λ ξ (w * y) w
    = w * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * kap Λ ξ n * (y / n - 1) := by
  have hd : w * y / w = y := by field_simp
  unfold ask
  rw [hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have e : w * y / n - w = w * (y / n - 1) := by ring
  rw [e, max_eq_left (mul_nonneg hw.le (sub_one_nonneg_of_mem hy hn))]
  ring

open RH.LevelJoin.Family RH.LevelJoin.HeckeTwo in
/-- At the trivial level a host with real values `c` has `ask = w · tailsRiesz c`. -/
theorem ask_triv_eq_tails (ψ : PChar) (c : ℕ → ℝ) (hc : ∀ n : ℕ, ψ.val n = (c n : ℂ)) {w y : ℝ} (hw : 0 < w)
    (hy : 0 ≤ y) : ask Level.triv ψ (w * y) w = w * tailsRiesz c y := by
  rw [ask_eq_mul Level.triv ψ hw hy]
  unfold tailsRiesz
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [kap_triv, hc, Complex.ofReal_re]

open RH.LevelJoin.Family RH.LevelJoin.HeckeTwo in
/-- **The two coins' inert counts are the Brandt level count.** A quarter of the `χ₋₄`-inert count plus a third of the
`χ₋₃`-inert count, at scale `w y`, is `w` times the Riesz-weighted sum over the prime levels `p ≤ y` of the Brandt module's
dimension minus mass, plus the proper prime powers. On the proof path it writes the coins' per-unit inequality on the
Brandt levels. -/
theorem brandt_ask_eq {w y : ℝ} (hw : 0 < w) (hy : 0 ≤ y) :
    (1 / 4) * ask Level.triv coin4 (w * y) w + (1 / 3) * ask Level.triv coin3 (w * y) w
      = w * (levelSum y (rieszW y) dimSubMass + powersTails y) := by
  rw [ask_triv_eq_tails coin4 chi4R χ4D_apply hw hy, ask_triv_eq_tails coin3 chi3R χ3D_apply hw hy,
    ← levelTails_eq]
  unfold levelTails
  ring

open RH.LevelJoin.Family in
/-- **The two coins' balances are the Brandt fluctuation**: `¼ (ask₄ − main₄) + ⅓ (ask₃ − main₃) = w · levelFluct(y)`. -/
theorem brandt_balance {w y : ℝ} (hw : 0 < w) (hy : 0 ≤ y) :
    (1 / 4) * (ask Level.triv coin4 (w * y) w - main Level.triv coin4 (w * y) w)
      + (1 / 3) * (ask Level.triv coin3 (w * y) w - main Level.triv coin3 (w * y) w) = w * levelFluct y := by
  rw [coin_ask_sub_main coin4 coin4_ne_one hw hy, coin_ask_sub_main coin3 coin3_ne_one hw hy, levelFluct_eq_tails hy]
  ring

open RH.LevelJoin.Family in
/-- `tails(χ₋₄) = 4 levelFluct − (4/3) tails(χ₋₃)` and `tails(χ₋₃) = 3 levelFluct − (3/4) tails(χ₋₄)`. -/
theorem tails_coin_brandt {x : ℝ} (hx : 0 ≤ x) :
    tailsF coin4 x = 4 * levelFluct x - (4 / 3) * tailsF coin3 x ∧
    tailsF coin3 x = 3 * levelFluct x - (3 / 4) * tailsF coin4 x := by
  have := levelFluct_eq_tails hx
  constructor <;> linarith

open RH.LevelJoin.Family in
/-- **The coins' cyclic levels on the Brandt count**: `Gm(χ₋₄) = (8/7) Gz − (4/7) levelFluct + (4/21) tails(χ₋₃)` and
`Gm(χ₋₃) = (8/7) Gz − (3/7) levelFluct + (3/28) tails(χ₋₄)`. On the proof path: the per-unit inequality at a coin's cyclic
level is an upper bound on `Gz`, a lower bound on the Brandt count and an upper bound on the other coin's tails. -/
theorem Gm_coin_brandt {x : ℝ} (hx : 0 ≤ x) :
    (Level.cyc coin4).Gm x = (8 / 7) * RH.GzDoor.Gz x - (4 / 7) * levelFluct x + (4 / 21) * tailsF coin3 x ∧
    (Level.cyc coin3).Gm x = (8 / 7) * RH.GzDoor.Gz x - (3 / 7) * levelFluct x + (3 / 28) * tailsF coin4 x := by
  obtain ⟨h4, -⟩ := Level.Gm_cyc_coin coin4 coin4_sq coin4_ne_one x
  obtain ⟨h3, -⟩ := Level.Gm_cyc_coin coin3 coin3_sq coin3_ne_one x
  obtain ⟨t4, t3⟩ := tails_coin_brandt hx
  constructor
  · rw [h4, t4]; ring
  · rw [h3, t3]; ring

open RH.LevelJoin.Family in
/-- **The balance at `χ₋₄`'s cyclic level on the Brandt count**, at any host `ξ`. -/
theorem coin4_balance_brandt (ξ : PChar) {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) :
    ask (Level.cyc coin4) ξ (w * x) w - main (Level.cyc coin4) ξ (w * x) w
      = w * ((8 / 7) * RH.GzDoor.Gz x - (4 / 7) * levelFluct x + (4 / 21) * tailsF coin3 x - Tw (Level.cyc coin4) ξ x) := by
  rw [ask_sub_main _ ξ hw hx, (Gm_coin_brandt hx).1]

/-- **The per-unit inequality at a coin as host** gives the coin's tails from above: `tails(ψ, x) ≤ x^{1/2+(C+3)ε}`. -/
theorem tailsF_le_of_unit (ψ : PChar) (h1 : ψ ≠ PChar.one) {C ε x : ℝ} (hU : UnitBoundAt Level.triv ψ C ε x) :
    tailsF ψ x ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by
  obtain ⟨n, nT, nT2, m, b, k, aE, w, hW, hb, hs⟩ := hU
  have hx0 : 0 ≤ x := by linarith [hW.1]
  have hb0 : 0 < b := hW.2.2.2.2.1
  have e : ∀ t j, ask Level.triv ψ (w t j * x) (w t j) - main Level.triv ψ (w t j * x) (w t j)
      = w t j * tailsF ψ x := fun t j => coin_ask_sub_main ψ h1 (hb0.trans_le (hb t j)) hx0
  simp_rw [e] at hs
  exact le_of_weighted w hW hb hs

/-- The per-unit inequality at a coin as host, at all large `x`, for every small `ε`. -/
def CoinUnitBound (ψ : PChar) : Prop :=
  ∃ C ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ᶠ x : ℝ in Filter.atTop, UnitBoundAt Level.triv ψ C ε x

/-- **The coin's per-unit inequality is `CoinTailsUpper`'s input.** -/
theorem coinTailsUpper_of_unit (ψ : PChar) (h1 : ψ ≠ PChar.one) (h : CoinUnitBound ψ) : CoinTailsUpper ψ := by
  intro ε' hε'
  obtain ⟨C, ε₁, hε₁, hU⟩ := h
  have hp : 0 < |C| + 3 := by positivity
  set ε : ℝ := min (ε₁ / 2) (ε' / (|C| + 3)) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (div_pos hε' hp)
  have hεε₁ : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hCε : (C + 3) * ε ≤ ε' := by
    have a2 : ε ≤ ε' / (|C| + 3) := min_le_right _ _
    rw [le_div_iff₀ hp] at a2
    nlinarith [le_abs_self C]
  filter_upwards [hU ε hε hεε₁, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  exact (tailsF_le_of_unit ψ h1 hx).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))

/-- **N4s at `χ₋₃` from `Gz` on windows, the Brandt count from below and the per-unit inequality with `χ₋₄` as host.** -/
theorem stepanovOnWindows_coin3_of_unit (hG : GzOnWindows) (hB : BrandtCountLower) (hU : CoinUnitBound coin4) :
    StepanovOnWindows coin3 :=
  stepanovOnWindows_coin3_of_nodes hG hB (coinTailsUpper_of_unit coin4 coin4_ne_one hU)

/-- **N4s at `χ₋₄` from `Gz` on windows, the Brandt count from below and the per-unit inequality with `χ₋₃` as host.** -/
theorem stepanovOnWindows_coin4_of_unit (hG : GzOnWindows) (hB : BrandtCountLower) (hU : CoinUnitBound coin3) :
    StepanovOnWindows coin4 :=
  stepanovOnWindows_coin4_of_nodes hG hB (coinTailsUpper_of_unit coin3 coin3_ne_one hU)

end

end RH.AlpoSkeleton.Core

#print axioms RH.AlpoSkeleton.Core.riemannHypothesis_core
#print axioms RH.AlpoSkeleton.Core.windowBound_core
#print axioms RH.AlpoSkeleton.Core.host_on_windows
#print axioms RH.AlpoSkeleton.Core.unit_bound_on_windows
#print axioms RH.AlpoSkeleton.Core.gT_eq_gChiL
#print axioms RH.AlpoSkeleton.Core.changeLevel_natCast
#print axioms RH.AlpoSkeleton.Core.tw_apply
#print axioms RH.AlpoSkeleton.Core.kap_eq_inert
#print axioms RH.AlpoSkeleton.Core.swap_sum
#print axioms RH.AlpoSkeleton.Core.sum_wt_split
#print axioms RH.AlpoSkeleton.Core.sub_one_nonneg_of_mem
#print axioms RH.AlpoSkeleton.Core.re_gT
#print axioms RH.AlpoSkeleton.Core.Gz_eq
#print axioms RH.AlpoSkeleton.Core.Gm_eq_gT
#print axioms RH.AlpoSkeleton.Core.ask_sub_main
#print axioms RH.AlpoSkeleton.Core.Tw_le
#print axioms RH.AlpoSkeleton.Core.le_of_weighted
#print axioms RH.AlpoSkeleton.Core.core_gm
#print axioms RH.AlpoSkeleton.Core.unitBoundAt_of_le
#print axioms RH.AlpoSkeleton.Core.windowBound_of_nodes
#print axioms RH.AlpoSkeleton.Core.stepanovOnWindows_of_nodes
#print axioms RH.AlpoSkeleton.Core.riemannHypothesis_of_nodes
#print axioms RH.AlpoSkeleton.Core.Level.triv_Nt
#print axioms RH.AlpoSkeleton.Core.Level.triv_Gm
#print axioms RH.AlpoSkeleton.Core.kap_triv
#print axioms RH.AlpoSkeleton.Core.coin_ask_sub_main
#print axioms RH.AlpoSkeleton.Core.ask_eq_mul
#print axioms RH.AlpoSkeleton.Core.ask_triv_eq_tails
#print axioms RH.AlpoSkeleton.Core.brandt_ask_eq
#print axioms RH.AlpoSkeleton.Core.brandt_balance
#print axioms RH.AlpoSkeleton.Core.tails_coin_brandt
#print axioms RH.AlpoSkeleton.Core.Gm_coin_brandt
#print axioms RH.AlpoSkeleton.Core.coin4_balance_brandt
#print axioms RH.AlpoSkeleton.Core.tailsF_le_of_unit
#print axioms RH.AlpoSkeleton.Core.coinTailsUpper_of_unit
#print axioms RH.AlpoSkeleton.Core.stepanovOnWindows_coin3_of_unit
#print axioms RH.AlpoSkeleton.Core.stepanovOnWindows_coin4_of_unit
