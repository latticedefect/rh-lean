-- VENDORED from intake/raw/plans_2026-11-03/widen_prime/WidenPrime.lean@d4515480 (whole file, sealed as it is; source sha256 da1dde3e0b73036236e0280dff2ffaefbae89e4d468462b88a69a19620103607): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_stability
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq

/-!
# The widening core as one prime's companion step (2026-11-03, GAP_QUEUE item 6)
Intake (not built). See `NOTES.md` next to this file.

Part 0 (the first namespace block, up to `end Part0`) is a VERBATIM copy of the pieces of `companion/Companion.lean`
that `comb_term_trace` needs (intake files are not modules; same convention as `FillM3M7.lean`, `FillM8.lean`):
`Hn`, `Hn_comm`, `Pair`, `Fp`, `Tdiag`, `Fp_sq`, `Tdiag_comm_Fp`, `trC` and `trC_Fp_pow`, `ip`, `ip_Hn`,
`ip_trC_Fp_pow`, `comb_aux`, `comb_term_trace`. When `companion/` is promoted, replace Part 0 by `import`.
Parts 1-3 are new.
-/

open MeasureTheory

namespace RH.Plans.WidenPrime

open RH.Thesis RH.NaturalHodge

section Part0

/-- `heckeW n` (`g ↦ √n (g(· + log n) + g(· − log n))`) as a linear map. For `n = p` prime this is `T_p`;
for `n = p^k` it is `α^k + ᾱ^k` (see `trC_Fp_pow`). -/
noncomputable def Hn (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := heckeW n
  map_add' f g := by
    funext w
    simp only [heckeW, Pi.add_apply]
    ring
  map_smul' c f := by
    funext w
    simp only [heckeW, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem Hn_apply (n : ℕ) (g : ℝ → ℝ) : Hn n g = heckeW n g := rfl

/-- Distinct indices' Hecke operators commute (the sealed `HeckeTower.commute`, for windows). -/
theorem Hn_comm (m n : ℕ) : Hn m * Hn n = Hn n * Hn m := by
  ext g w
  simp only [Module.End.mul_apply, Hn_apply, heckeW]
  have e1 : w + Real.log n + Real.log m = w + Real.log m + Real.log n := by ring
  have e2 : w + Real.log n - Real.log m = w - Real.log m + Real.log n := by ring
  have e3 : w - Real.log n + Real.log m = w + Real.log m - Real.log n := by ring
  have e4 : w - Real.log n - Real.log m = w - Real.log m - Real.log n := by ring
  rw [e1, e2, e3, e4]
  ring

abbrev Pair := (ℝ → ℝ) × (ℝ → ℝ)

/-- **The Frobenius companion at `p` on doubled windows**: `F_p (u, v) = (T_p u − p v, u)`, the window analogue of the
sealed `frobenius` `[[T_p, −p],[1, 0]]`. `T_p = heckeW p` (unnormalised: photon eigenvalue `p + 1`, so the photon
companion is `[[p+1, −p],[1, 0]]` of charpoly `(X − 1)(X − p)`, as in `photon_frobenius_charpoly`). -/
noncomputable def Fp (p : ℕ) : Module.End ℝ Pair :=
  LinearMap.prod (Hn p ∘ₗ LinearMap.fst ℝ _ _ - (p : ℝ) • LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _)

/-- `T_p` acting on both factors (the scalar block `T_p · 1`). -/
noncomputable def Tdiag (p : ℕ) : Module.End ℝ Pair := LinearMap.prodMap (Hn p) (Hn p)

@[simp] theorem Fp_apply (p : ℕ) (u v : ℝ → ℝ) : Fp p (u, v) = (Hn p u - (p : ℝ) • v, u) := rfl

@[simp] theorem Tdiag_apply (p : ℕ) (u v : ℝ → ℝ) : Tdiag p (u, v) = (Hn p u, Hn p v) := rfl

theorem Tdiag_fst (p : ℕ) (x : Pair) : (Tdiag p x).1 = Hn p x.1 := rfl

theorem Tdiag_snd (p : ℕ) (x : Pair) : (Tdiag p x).2 = Hn p x.2 := rfl

/-- **The companion relation** `F_p² = T_p F_p − p` (the window analogue of `frobenius_sq`; Cayley–Hamilton). -/
theorem Fp_sq (p : ℕ) : Fp p * Fp p = Tdiag p * Fp p - (p : ℝ) • (1 : Module.End ℝ Pair) := by
  refine LinearMap.ext fun uv => ?_
  obtain ⟨u, v⟩ := uv
  refine Prod.ext ?_ ?_ <;> simp [Module.End.mul_apply, map_sub, map_smul]

theorem Fp_pow_two (p : ℕ) : Fp p ^ 2 = Tdiag p * Fp p - (p : ℝ) • (1 : Module.End ℝ Pair) := by
  rw [pow_two]; exact Fp_sq p

/-- `T_p` (on both factors) commutes with every `F_q`: the Hecke operators commute. -/
theorem Tdiag_comm_Fp (p q : ℕ) : Tdiag p * Fp q = Fp q * Tdiag p := by
  have h := Hn_comm p q
  refine LinearMap.ext fun uv => ?_
  obtain ⟨u, v⟩ := uv
  refine Prod.ext ?_ ?_
  · simp only [Module.End.mul_apply, Fp_apply, Tdiag_apply, map_sub, map_smul]
    have := congrArg (fun f : Module.End ℝ (ℝ → ℝ) => f u) h
    simp only [Module.End.mul_apply] at this
    rw [this]
  · simp [Module.End.mul_apply]


/-! ## 2. The trace of `F_p^k` is `heckeW (p^k)` -/

/-- The block trace of an endomorphism of the doubled space: `Tr Φ = π₁ Φ ι₁ + π₂ Φ ι₂`, valued in the operators on windows. -/
noncomputable def trC (Φ : Module.End ℝ Pair) : Module.End ℝ (ℝ → ℝ) :=
  LinearMap.fst ℝ _ _ ∘ₗ Φ ∘ₗ LinearMap.inl ℝ _ _ + LinearMap.snd ℝ _ _ ∘ₗ Φ ∘ₗ LinearMap.inr ℝ _ _

theorem trC_apply (Φ : Module.End ℝ Pair) (g : ℝ → ℝ) : trC Φ g = (Φ (g, 0)).1 + (Φ (0, g)).2 := rfl

theorem trC_one : trC 1 = (2 : ℝ) • (1 : Module.End ℝ (ℝ → ℝ)) := by
  ext g w
  simp [trC_apply]
  ring

theorem trC_sub (A B : Module.End ℝ Pair) : trC (A - B) = trC A - trC B := by
  ext g w
  simp [trC_apply]
  ring

theorem trC_smul (c : ℝ) (A : Module.End ℝ Pair) : trC (c • A) = c • trC A := by
  ext g w
  simp [trC_apply]
  ring

theorem trC_Tdiag_mul (p : ℕ) (A : Module.End ℝ Pair) : trC (Tdiag p * A) = Hn p * trC A := by
  ext g
  simp only [trC_apply, Module.End.mul_apply, Tdiag_fst, Tdiag_snd, map_add]

theorem trC_Fp (p : ℕ) : trC (Fp p) = Hn p := by
  ext g w
  simp [trC_apply]

theorem Fp_pow_add_two (p k : ℕ) :
    Fp p ^ (k + 2) = Tdiag p * Fp p ^ (k + 1) - (p : ℝ) • Fp p ^ k := by
  have hc : Commute (Tdiag p) (Fp p) := Tdiag_comm_Fp p p
  calc Fp p ^ (k + 2) = Fp p ^ k * (Fp p * Fp p) := by rw [pow_add, pow_two]
    _ = Fp p ^ k * (Tdiag p * Fp p - (p : ℝ) • 1) := by rw [Fp_sq]
    _ = (Fp p ^ k * Tdiag p) * Fp p - (p : ℝ) • Fp p ^ k := by
        rw [mul_sub, ← mul_assoc, mul_smul_comm, mul_one]
    _ = Tdiag p * Fp p ^ (k + 1) - (p : ℝ) • Fp p ^ k := by
        rw [(hc.symm.pow_left k).eq, mul_assoc, ← pow_succ]

theorem sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

/-- The Hecke recursion for the translation sums: `T_p · H_{p^{k+1}} = H_{p^{k+2}} + p H_{p^k}`. -/
theorem Hn_mul_Hn_pow (p k : ℕ) :
    Hn p * Hn (p ^ (k + 1)) = Hn (p ^ (k + 2)) + (p : ℝ) • Hn (p ^ k) := by
  ext g w
  have sp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Hn_apply, heckeW, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Real.log_pow]
  rw [sqrt_pow_eq _ (Nat.cast_nonneg p), sqrt_pow_eq _ (Nat.cast_nonneg p), sqrt_pow_eq _ (Nat.cast_nonneg p)]
  push_cast
  have sp2 : Real.sqrt p ^ 2 = p := by rw [sq]; exact sp
  ring_nf
  simp only [sp2]
  ring

/-- **The trace of the `k`-th power of the window companion is the translation sum at index `p^k`**:
`Tr F_p^k = √(p^k)(τ_{k log p} + τ_{−k log p}) = α^k + ᾱ^k` (window version of `trace_frobenius_pow`). -/
theorem trC_Fp_pow (p k : ℕ) : trC (Fp p ^ k) = Hn (p ^ k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero, trC_one]
    ext g w
    simp [heckeW]
    ring
  | one => simpa using trC_Fp p
  | more k ih0 ih1 =>
    rw [Fp_pow_add_two, trC_sub, trC_Tdiag_mul, trC_smul, ih0, ih1]
    rw [eq_sub_iff_add_eq.mpr (Hn_mul_Hn_pow p k).symm]


/-! ## 3. The pairing, and the trace identity -/

/-- The window pairing `⟨u, v⟩ = ∫ u(w) v(w) dw`. -/
noncomputable def ip (u v : ℝ → ℝ) : ℝ := ∫ w, u w * v w

theorem isWindow_continuous {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Continuous g := hg.smooth.continuous

theorem isWindow_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rw [lt_abs]
  rcases hw with h | h
  · right; linarith
  · left; exact h

theorem integrable_mul_shift {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) (t : ℝ) :
    Integrable (fun w => g w * g (w + t)) := by
  refine (hc.mul (hc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport ?_
  exact hs.mul_right

theorem integral_mul_shift_neg {g : ℝ → ℝ} (t : ℝ) :
    ∫ w, g w * g (w - t) = autocorr g t := by
  unfold autocorr
  have := integral_sub_right_eq_self (μ := volume) (fun w => g (w + t) * g w) t
  simp only [sub_add_cancel] at this
  rw [this]
  congr 1
  funext w
  ring

/-- **The pairing of a window with its Hecke translate is the autocorrelation**:
`⟨g, heckeW n g⟩ = 2 √n A_g(log n)`. -/
theorem ip_Hn {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    ip g (Hn n g) = 2 * Real.sqrt n * autocorr g (Real.log n) := by
  have hc := isWindow_continuous hg
  have hs := isWindow_hasCompactSupport hg
  have hA := integrable_mul_shift hc hs (Real.log n)
  have hB : Integrable (fun w => g w * g (w - Real.log n)) := by
    simpa [sub_eq_add_neg] using integrable_mul_shift hc hs (-Real.log n)
  unfold ip
  have key : ∀ w, g w * Hn n g w =
      Real.sqrt n * (g w * g (w + Real.log n) + g w * g (w - Real.log n)) := fun w => by
    simp only [Hn_apply, heckeW]; ring
  simp_rw [key]
  rw [integral_const_mul, integral_add hA hB, integral_mul_shift_neg]
  unfold autocorr
  ring

/-- **Window version of `trace_frobenius_pow` + the prime-comb pairing**: the pairing of `g` with the block trace of
`F_p^k` is `2 √(p^k) A_g(k log p)`. -/
theorem ip_trC_Fp_pow {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p k : ℕ) :
    ip g (trC (Fp p ^ k) g) = 2 * Real.sqrt ((p : ℝ) ^ k) * autocorr g (k * Real.log p) := by
  rw [trC_Fp_pow, ip_Hn hg]
  push_cast
  rw [Real.log_pow]

theorem comb_aux (c A : ℝ) {n : ℝ} (hn : 0 < n) :
    c / Real.sqrt n * A = c / (2 * n) * (2 * Real.sqrt n * A) := by
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  field_simp
  linear_combination (-(c * A)) * h2

/-- **The exact trace identity, one term of the prime comb.** For `n = p^k` (`p` prime, `k ≥ 1`):
`Λ(n) n^{−1/2} A_g(log n) = (log p / (2 p^k)) ⟨g, Tr F_p^k g⟩`. -/
theorem comb_term_trace {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ k) / Real.sqrt ((p : ℝ) ^ k) * autocorr g (k * Real.log p)
      = Real.log p / (2 * (p : ℝ) ^ k) * ip g (trC (Fp p ^ k) g) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp, ip_trC_Fp_pow hg]
  exact comb_aux _ _ (pow_pos (Nat.cast_pos.mpr hp.pos) k)

end Part0

/-! ## Part 1. The exact decomposition of one widening step -/

section Part1

/-- Adding the index `m + 1` to the comb adds exactly the term `Λ(m+1) (m+1)^{-1/2} A_g(log (m+1))`. -/
theorem primeComb_succ (m : ℕ) (g : ℝ → ℝ) :
    primeComb ((m + 1 : ℕ) : ℝ) g = primeComb (m : ℝ) g
      + ArithmeticFunction.vonMangoldt (m + 1) / Real.sqrt ((m + 1 : ℕ) : ℝ) * autocorr g (Real.log ((m + 1 : ℕ) : ℝ)) := by
  unfold primeComb
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega)]

/-- The comb term that the step `n - 1 → n` activates: `2 Λ(n) n^{-1/2} A_g(log n)`. -/
noncomputable def combTerm (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)))

/-- **(1) The exact decomposition.** For every integer `n ≥ 1` and every `g` (no window, level or photon hypothesis is
needed: it is the bookkeeping of the finite sum): `W_n(g) = W_{n-1}(g) - 2 Λ(n) n^{-1/2} A_g(log n)`. -/
theorem weilForm_step {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    weilForm (n : ℝ) g = weilForm ((n - 1 : ℕ) : ℝ) g - combTerm n g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold weilForm combTerm
  rw [primeComb_succ]
  ring

/-- For `n` not a prime power the comb term is `0` (`Λ n = 0`): the step adds nothing to the form. -/
theorem combTerm_eq_zero {n : ℕ} (hn : ¬ IsPrimePow n) (g : ℝ → ℝ) : combTerm n g = 0 := by
  unfold combTerm
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  simp

theorem weilForm_step_not_primePow {n : ℕ} (hn1 : 1 ≤ n) (hn : ¬ IsPrimePow n) (g : ℝ → ℝ) :
    weilForm (n : ℝ) g = weilForm ((n - 1 : ℕ) : ℝ) g := by
  rw [weilForm_step hn1, combTerm_eq_zero hn, sub_zero]

/-- **(1) For `n = p^k`, the comb term is a companion trace**:
`2 Λ(n) n^{-1/2} A_g(log n) = (log p / p^k) ⟨g, Tr F_p^k g⟩` (`comb_term_trace`, times `2`). -/
theorem combTerm_prime_pow {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    combTerm (p ^ k) g = Real.log p / (p : ℝ) ^ k * ip g (trC (Fp p ^ k) g) := by
  have h := comb_term_trace hg hp hk
  unfold combTerm
  have e1 : (((p ^ k : ℕ)) : ℝ) = (p : ℝ) ^ k := by push_cast; rfl
  have e2 : Real.log ((p : ℝ) ^ k) = k * Real.log p := by rw [Real.log_pow]
  rw [e1, e2, h]
  field_simp

/-- **(1) The prime-power step, in companion form** (`g` any window): `W_{p^k}(g) = W_{p^k - 1}(g) - (log p / p^k) ⟨g, Tr F_p^k g⟩`. -/
theorem weilForm_step_trace {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    weilForm ((p ^ k : ℕ) : ℝ) g
      = weilForm ((p ^ k - 1 : ℕ) : ℝ) g - Real.log p / (p : ℝ) ^ k * ip g (trC (Fp p ^ k) g) := by
  rw [weilForm_step (Nat.one_le_pow _ _ hp.pos), combTerm_prime_pow hg hp hk]

end Part1

/-! ## Part 2. The widening core at `n = p^k` is one prime's companion step -/

section Part2

/-- The integer widening core at `n`, in the shape of the hypothesis of `riemannHypothesis_of_widen_core`
(without its `PFLevel n` hypothesis): `W_n ≥ 0` on pole-free windows of level `n + 1`. -/
def WidenCore (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g

/-- The uniform form of the step at `n`: on pole-free windows of level `n + 1`, the activated comb term is at most
the previous level's form: `2 Λ(n) n^{-1/2} A_g(log n) ≤ W_{n-1}(g)`. -/
def WidenStep (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → combTerm n g ≤ weilForm ((n - 1 : ℕ) : ℝ) g

/-- **`PrimeStep p k`: the widening core at `n = p^k` as a single-prime companion statement.** On pole-free windows of
level `p^k + 1`: `(log p / p^k) ⟨g, Tr F_p^k g⟩ ≤ W_{p^k - 1}(g)`. -/
def PrimeStep (p k : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow (((p ^ k : ℕ) : ℝ) + 1) g → poleMoment g = 0 →
    Real.log p / (p : ℝ) ^ k * ip g (trC (Fp p ^ k) g) ≤ weilForm ((p ^ k - 1 : ℕ) : ℝ) g

/-- The step at `n` where the comb does not move (`n` not a prime power): `0 ≤ W_{n-1}` on pole-free windows of
level `n + 1`. This is pure window-widening with the form fixed; it is not a prime statement. -/
def FreeStep (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm ((n - 1 : ℕ) : ℝ) g

theorem widenCore_iff_widenStep {n : ℕ} (hn : 1 ≤ n) : WidenCore n ↔ WidenStep n := by
  unfold WidenCore WidenStep
  refine forall_congr' fun g => forall_congr' fun hg => forall_congr' fun hM => ?_
  rw [weilForm_step hn g]
  constructor <;> intro h <;> linarith

/-- **(2) `widen_core` at `n = p^k` ⟺ `PrimeStep p k`.** No hypothesis is needed (the identity is exact). -/
theorem widenCore_iff_primeStep {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    WidenCore (p ^ k) ↔ PrimeStep p k := by
  rw [widenCore_iff_widenStep (Nat.one_le_pow _ _ hp.pos)]
  unfold WidenStep PrimeStep
  refine forall_congr' fun g => forall_congr' fun hg => forall_congr' fun hM => ?_
  rw [combTerm_prime_pow hg hp hk]

/-- The same, in the shape the stitched route consumes: under `PFLevel n` at `n = p^k`, the hypothesis
`hcore n` of `riemannHypothesis_of_widen_core` is exactly `PrimeStep p k`. -/
theorem hcore_iff_primeStep {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    (RH.Thesis.Transfer.PFLevel (((p ^ k : ℕ)) : ℝ) → ∀ g : ℝ → ℝ, IsWindow (((p ^ k : ℕ) : ℝ) + 1) g →
        poleMoment g = 0 → 0 ≤ weilForm (((p ^ k : ℕ)) : ℝ) g) ↔ (RH.Thesis.Transfer.PFLevel (((p ^ k : ℕ)) : ℝ) → PrimeStep p k) :=
  imp_congr_right fun _ => widenCore_iff_primeStep hp hk

/-- `widen_core` at a non-prime-power `n` is the free step. -/
theorem widenCore_iff_freeStep {n : ℕ} (hn1 : 1 ≤ n) (hn : ¬ IsPrimePow n) : WidenCore n ↔ FreeStep n := by
  unfold WidenCore FreeStep
  refine forall_congr' fun g => forall_congr' fun hg => forall_congr' fun hM => ?_
  rw [weilForm_step_not_primePow hn1 hn]

/-- The sealed `widen_core_iff`: `WidenCore n` is photon-free positivity at level `n + 1`. -/
theorem widenCore_iff_pfLevel {n : ℕ} (hn : 2 ≤ n) :
    WidenCore n ↔ RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) :=
  RH.Stitch.TransferStep.widen_core_iff hn

/-- So `PrimeStep p k` is exactly photon-free positivity at level `p^k + 1`. -/
theorem primeStep_iff_pfLevel {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    PrimeStep p k ↔ RH.Thesis.Transfer.PFLevel (((p ^ k : ℕ) : ℝ) + 1) := by
  rw [← widenCore_iff_primeStep hp hk]
  exact widenCore_iff_pfLevel (n := p ^ k) (by
    have h1 : 2 ≤ p := hp.two_le
    calc 2 ≤ p := h1
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hk))

/-- **RH from the steps.** Every prime-power step (`PrimeStep`) and every free step at a non-prime-power gives
Mathlib's `RiemannHypothesis`, through the stitched `riemannHypothesis_of_widen_core`. -/
theorem rh_of_steps (hP : ∀ p k : ℕ, p.Prime → k ≠ 0 → PrimeStep p k)
    (hF : ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → FreeStep n) : _root_.RiemannHypothesis := by
  refine RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ => ?_
  show WidenCore n
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    exact (widenCore_iff_primeStep hp hk.ne').mpr (hP p k hp hk.ne')
  · exact (widenCore_iff_freeStep (by omega) h).mpr (hF n hn h)

/-- **RH gives every step.** Mathlib's `RiemannHypothesis` ⇒ photon-free positivity (sealed hub) ⇒ `WidenCore n` for every `n ≥ 2`. -/
theorem widenCore_of_rh (hRH : _root_.RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) : WidenCore n := by
  have hPF : RH.Thesis.PhotonFree.PhotonFreePositivity :=
    RH.Hub.leaf_iff_photonFree.mp (RH.Hub.leaf_iff_mathlibRH.mpr hRH)
  refine (widenCore_iff_pfLevel hn).mpr fun g hg hM => hPF _ ?_ g hg hM
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- **RH ⟺ every step.** The prime-power steps are the single-prime companion statements `PrimeStep p k`;
the remaining steps (`n` not a prime power) are `FreeStep n`, window-widening with the comb fixed. -/
theorem rh_iff_steps : _root_.RiemannHypothesis ↔
    ((∀ p k : ℕ, p.Prime → k ≠ 0 → PrimeStep p k) ∧ (∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → FreeStep n)) := by
  constructor
  · intro hRH
    refine ⟨fun p k hp hk => ?_, fun n hn hnp => ?_⟩
    · refine (widenCore_iff_primeStep hp hk).mp (widenCore_of_rh hRH ?_)
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hk)
    · exact (widenCore_iff_freeStep (by omega) hnp).mp (widenCore_of_rh hRH hn)
  · exact fun h => rh_of_steps h.1 h.2

end Part2

/-! ## Part 3. The Weil-form analogue of the finite-level certificate, for one prime -/

section Part3

/-- `W` without its pole term `2 M₀²`: the Gram part `A₀` of the sealed `weilForm_combo_all`
(`W_x(Σ vᵢφᵢ) = vᵀA₀v + 2(c·v)²`). -/
noncomputable def restForm (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g - 2 * poleMoment g ^ 2

/-- **The step certificate** (the analogue of `N = s·M(8 − B²) + m mᵀ ≽ 0`): the step form `W_{p^k-1} - (log p/p^k)⟨·, Tr F_p^k ·⟩`
(which is `W_{p^k}`), with its pole term removed, plus the rank-one patch `c · M₀²`, is positive semidefinite on all windows of
level `p^k + 1`, with no photon-free hypothesis. For `c = 2` this is `W_{p^k} ≥ 0` on every window of the level. -/
def PrimeCert (p k : ℕ) (c : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow (((p ^ k : ℕ) : ℝ) + 1) g →
    0 ≤ (weilForm ((p ^ k - 1 : ℕ) : ℝ) g - Real.log p / (p : ℝ) ^ k * ip g (trC (Fp p ^ k) g)
          - 2 * poleMoment g ^ 2) + c * poleMoment g ^ 2

/-- **The certificate implies the step.** On a pole-free window the patch `c · M₀²` vanishes (for any `c`), and what is left is
`W_{p^k-1} - (log p/p^k)⟨g, Tr F_p^k g⟩ ≥ 0`. (Same one-line restriction as `ramanujan_sq` in `FillM8`.) -/
theorem primeStep_of_cert {p k : ℕ} {c : ℝ} (h : PrimeCert p k c) : PrimeStep p k := by
  intro g hg hM
  have := h g hg
  rw [hM] at this
  simp at this
  linarith

/-- The patch is monotone: a certificate with a smaller patch is a stronger one. -/
theorem primeCert_mono {p k : ℕ} {c c' : ℝ} (hc : c ≤ c') (h : PrimeCert p k c) : PrimeCert p k c' := by
  intro g hg
  have := h g hg
  nlinarith [sq_nonneg (poleMoment g)]

/-- `RH ⇒ PrimeCert p k 2` (the unpatched step form `W_{p^k}` is nonnegative on every window of the level: the sealed
stability form of the hub, `W_{n+1} = W_n` on level-`(n+1)` windows). -/
theorem primeCert_two_of_rh (hRH : _root_.RiemannHypothesis) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    PrimeCert p k 2 := by
  have hS : RH.Thesis.StabilityHypothesis := RH.Hub.leaf_iff_stability.mp (RH.Hub.leaf_iff_mathlibRH.mpr hRH)
  intro g hg
  have h2 : 2 ≤ p ^ k :=
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hk)
  have h1 : (1 : ℝ) < ((p ^ k : ℕ) : ℝ) + 1 := by
    have : (2 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hW := hS _ h1 g hg
  rw [RH.Stitch.TransferStep.weilForm_succ_eq h2 hg, weilForm_step_trace hg hp hk] at hW
  linarith

/-- **The one-prime Ramanujan certificate in the Weil form** (the direct analogue of `s·M(8 − B²) + m mᵀ ≽ 0` at `ℓ = 2`, with the
Hecke operator `T_p = heckeW p` for `B`, `4p` for `8 = 4ℓ`, and the Weil form for the mass form `M`): the defect form
`4p · W⁰(v) − W⁰(T_p v)` (`W⁰ = restForm`, the pole term removed) is positive semidefinite on windows `v` with `T_p v` of level `y`. -/
def RamanujanCert (p : ℕ) (y : ℝ) : Prop :=
  ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (heckeW p v) → 0 ≤ 4 * p * restForm y v - restForm y (heckeW p v)

/-- The certificate form in terms of `W`: `4p W(v) − W(T_p v) + 2(p − 1)² M₀(v)²` (the photon eigenvalue of `T_p` is `p + 1`, and
`4p − (p+1)² = −(p−1)²`: the patch `2(p−1)² M₀²` is the Weil-form copy of "one zero pivot on the photon"). -/
theorem ramanujanCert_expand {p : ℕ} (hp : 0 < p) {y : ℝ} {v : ℝ → ℝ} (hv : IsWindow y v) (x : ℝ) :
    4 * p * restForm x v - restForm x (heckeW p v)
      = 4 * p * weilForm x v - weilForm x (heckeW p v) + 2 * ((p : ℝ) - 1) ^ 2 * poleMoment v ^ 2 := by
  unfold restForm
  rw [poleMoment_heckeW p hp hv]
  ring

/-- **The certificate gives the Ramanujan bound on photon-free windows**, `W(T_p v) ≤ 4p W(v)`. -/
theorem ramanujan_of_cert {p : ℕ} (hp : 0 < p) {y : ℝ} (h : RamanujanCert p y) {v : ℝ → ℝ} (hv : IsWindow y v)
    (hTv : IsWindow y (heckeW p v)) (hM : poleMoment v = 0) :
    weilForm y (heckeW p v) ≤ 4 * p * weilForm y v := by
  have h1 := h v hv hTv
  rw [ramanujanCert_expand hp hv, hM] at h1
  linarith

end Part3

end RH.Plans.WidenPrime
