-- VENDORED from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime): the module laid out at Gate A as Plans.Nov03.Companion, minus the
-- declarations frozen in ['Def_RH_Triangle_Companion'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_PhotonFree
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_NaturalHodge_isWindow_heckeW
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Definitions.Def_RH_Triangle_Companion

/-!
# The global companion Frobenius on doubled windows (2026-11-03)
Candidate C of `FRAMING.md` (Tom: "we have charpoly and we need to figure out f", "we also are changing the dimension").
Intake (not built). See `NOTES.md` next to this file for the paper derivation, the findings and the blockers.
-/

open MeasureTheory

namespace RH.Companion

open RH.Thesis RH.NaturalHodge

/-! ## 1. Translations, the Hecke operator `T_p = heckeW p`, and the companion `F_p` -/




@[simp] theorem tau_apply_vendored (t : ℝ) (g : ℝ → ℝ) (w : ℝ) : tau t g w = g (w + t) := rfl

theorem tau_mul_vendored (s t : ℝ) : tau s * tau t = tau (s + t) := by
  ext g w
  simp only [Module.End.mul_apply, tau_apply_vendored]
  ring_nf

theorem tau_zero_vendored : tau 0 = 1 := by
  ext g w
  simp




@[simp] theorem Hn_apply_vendored (n : ℕ) (g : ℝ → ℝ) : Hn n g = heckeW n g := rfl







theorem Hn_eq_Vop_add_Wop_vendored (n : ℕ) : Hn n = Vop n + Wop n := by
  ext g w
  simp only [Hn_apply_vendored, heckeW, Vop, Wop, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    tau_apply_vendored, smul_eq_mul]
  rw [← sub_eq_add_neg, mul_add]

theorem Vop_mul_Wop_vendored (n : ℕ) : Vop n * Wop n = (n : ℝ) • 1 := by
  ext g w
  simp only [Vop, Wop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply_vendored, smul_eq_mul, Module.End.one_apply,
    LinearMap.map_smul, Pi.smul_apply]
  have h : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have : w + Real.log n + -Real.log n = w := by ring
  rw [this, ← mul_assoc, h]

/-- The `V`'s of all indices commute (translations commute). -/
theorem Vop_comm_vendored (m n : ℕ) : Vop m * Vop n = Vop n * Vop m := by
  ext g w
  simp only [Vop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply_vendored, smul_eq_mul, LinearMap.map_smul,
    Pi.smul_apply]
  have : w + Real.log n + Real.log m = w + Real.log m + Real.log n := by ring
  rw [this]
  ring

/-- `V` is completely multiplicative: `V_{mn} = V_m V_n` (for `m, n > 0`): the global dilation flow
`t ↦ e^{t/2} τ_t` sampled at `t = log n`. -/
theorem Vop_mul_vendored {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Vop (m * n) = Vop m * Vop n := by
  ext g w
  simp only [Vop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply_vendored, smul_eq_mul, LinearMap.map_smul,
    Pi.smul_apply, Nat.cast_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.log_mul (by positivity) (by positivity)]
  have : w + (Real.log m + Real.log n) = w + Real.log m + Real.log n := by ring
  rw [this]
  ring

/-- Distinct indices' Hecke operators commute (the sealed `HeckeTower.commute`, for windows). -/
theorem Hn_comm_vendored (m n : ℕ) : Hn m * Hn n = Hn n * Hn m := by
  ext g w
  simp only [Module.End.mul_apply, Hn_apply_vendored, heckeW]
  have e1 : w + Real.log n + Real.log m = w + Real.log m + Real.log n := by ring
  have e2 : w + Real.log n - Real.log m = w - Real.log m + Real.log n := by ring
  have e3 : w - Real.log n + Real.log m = w + Real.log m - Real.log n := by ring
  have e4 : w - Real.log n - Real.log m = w - Real.log m - Real.log n := by ring
  rw [e1, e2, e3, e4]
  ring










@[simp] theorem Fp_apply_vendored (p : ℕ) (u v : ℝ → ℝ) : Fp p (u, v) = (Hn p u - (p : ℝ) • v, u) := rfl

@[simp] theorem Tdiag_apply_vendored (p : ℕ) (u v : ℝ → ℝ) : Tdiag p (u, v) = (Hn p u, Hn p v) := rfl

theorem Tdiag_fst_vendored (p : ℕ) (x : Pair) : (Tdiag p x).1 = Hn p x.1 := rfl

theorem Tdiag_snd_vendored (p : ℕ) (x : Pair) : (Tdiag p x).2 = Hn p x.2 := rfl

/-- **The companion relation** `F_p² = T_p F_p − p` (the window analogue of `frobenius_sq`; Cayley–Hamilton). -/
theorem Fp_sq_vendored (p : ℕ) : Fp p * Fp p = Tdiag p * Fp p - (p : ℝ) • (1 : Module.End ℝ Pair) := by
  refine LinearMap.ext fun uv => ?_
  obtain ⟨u, v⟩ := uv
  refine Prod.ext ?_ ?_ <;> simp [Module.End.mul_apply, map_sub, map_smul]

theorem Fp_pow_two_vendored (p : ℕ) : Fp p ^ 2 = Tdiag p * Fp p - (p : ℝ) • (1 : Module.End ℝ Pair) := by
  rw [pow_two]; exact Fp_sq_vendored p

/-- `T_p` (on both factors) commutes with every `F_q`: the Hecke operators commute. -/
theorem Tdiag_comm_Fp_vendored (p q : ℕ) : Tdiag p * Fp q = Fp q * Tdiag p := by
  have h := Hn_comm_vendored p q
  refine LinearMap.ext fun uv => ?_
  obtain ⟨u, v⟩ := uv
  refine Prod.ext ?_ ?_
  · simp only [Module.End.mul_apply, Fp_apply_vendored, Tdiag_apply_vendored, map_sub, map_smul]
    have := congrArg (fun f : Module.End ℝ (ℝ → ℝ) => f u) h
    simp only [Module.End.mul_apply] at this
    rw [this]
  · simp [Module.End.mul_apply]


/-- **The brief's "distinct primes' blocks commute" is false for the companions**: `F_p F_q ≠ F_q F_p` for `p ≠ q`
(the second components `T_q u − q v` and `T_p u − p v` differ). What commutes is `T_p` (with every `F_q`, and the `T`'s
among themselves) and the pair `(V_p, W_p)`; the companion is the non-commuting `2×2` packaging of that commuting pair
(see `Fp_intertwine`). -/
theorem Fp_noncomm_vendored {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) : Fp p * Fp q ≠ Fp q * Fp p := by
  intro h
  have h1 := congrArg (fun f : Module.End ℝ Pair => (f ((0 : ℝ → ℝ), fun _ => (1 : ℝ))).1 0) h
  simp only [Module.End.mul_apply, Fp_apply_vendored, map_zero, zero_sub, map_neg, map_smul, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  have e : ∀ n : ℕ, Hn n (fun _ => (1 : ℝ)) 0 = 2 * Real.sqrt n := by
    intro n; simp [heckeW]; ring
  rw [e p, e q] at h1
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have sp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp'.le
  have sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq'.le
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq'
  have key : Real.sqrt p * Real.sqrt q * (Real.sqrt p - Real.sqrt q) = 0 := by
    have : (p : ℝ) * (2 * Real.sqrt q) - (q : ℝ) * (2 * Real.sqrt p) = 0 := by linarith
    nlinarith [sp, sq]
  have h2 : Real.sqrt p - Real.sqrt q = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (mul_pos hsp hsq).ne'
    · exact h
  have h3 : (p : ℝ) = q := by
    have : Real.sqrt p = Real.sqrt q := by linarith
    rw [← sp, ← sq, this]
  exact hpq (by exact_mod_cast h3)




theorem Wop_mul_Vop_vendored (n : ℕ) : Wop n * Vop n = (n : ℝ) • 1 := by
  ext g w
  simp only [Vop, Wop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply_vendored, smul_eq_mul, Module.End.one_apply,
    LinearMap.map_smul, Pi.smul_apply]
  have h : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have : w + -Real.log n + Real.log n = w := by ring
  rw [this, ← mul_assoc, h]

@[simp] theorem Pint_apply_vendored (p : ℕ) (a b : ℝ → ℝ) : Pint p (a, b) = (Vop p a + Wop p b, a + b) := rfl

theorem Fp_intertwine_vendored (p : ℕ) : Fp p * Pint p = Pint p * LinearMap.prodMap (Vop p) (Wop p) := by
  have hVW : ∀ x, Vop p (Wop p x) = (p : ℝ) • x := fun x => by
    simpa using congrArg (fun f : Module.End ℝ (ℝ → ℝ) => f x) (Vop_mul_Wop_vendored p)
  have hWV : ∀ x, Wop p (Vop p x) = (p : ℝ) • x := fun x => by
    simpa using congrArg (fun f : Module.End ℝ (ℝ → ℝ) => f x) (Wop_mul_Vop_vendored p)
  refine LinearMap.ext fun uv => ?_
  obtain ⟨a, b⟩ := uv
  refine Prod.ext ?_ ?_
  · simp only [Module.End.mul_apply, Pint_apply_vendored, Fp_apply_vendored, LinearMap.prodMap_apply, Hn_eq_Vop_add_Wop_vendored,
      LinearMap.add_apply, map_add, smul_add]
    simp only [hVW, hWV]
    abel
  · simp [Module.End.mul_apply]

/-! ## 2. The trace of `F_p^k` is `heckeW (p^k)` -/




theorem trC_apply_vendored (Φ : Module.End ℝ Pair) (g : ℝ → ℝ) : trC Φ g = (Φ (g, 0)).1 + (Φ (0, g)).2 := rfl

theorem trC_one_vendored : trC 1 = (2 : ℝ) • (1 : Module.End ℝ (ℝ → ℝ)) := by
  ext g w
  simp [trC_apply_vendored]
  ring

theorem trC_sub_vendored (A B : Module.End ℝ Pair) : trC (A - B) = trC A - trC B := by
  ext g w
  simp [trC_apply_vendored]
  ring

theorem trC_smul_vendored (c : ℝ) (A : Module.End ℝ Pair) : trC (c • A) = c • trC A := by
  ext g w
  simp [trC_apply_vendored]
  ring

theorem trC_Tdiag_mul_vendored (p : ℕ) (A : Module.End ℝ Pair) : trC (Tdiag p * A) = Hn p * trC A := by
  ext g
  simp only [trC_apply_vendored, Module.End.mul_apply, Tdiag_fst_vendored, Tdiag_snd_vendored, map_add]

theorem trC_Fp_vendored (p : ℕ) : trC (Fp p) = Hn p := by
  ext g w
  simp [trC_apply_vendored]

theorem Fp_pow_add_two_vendored (p k : ℕ) :
    Fp p ^ (k + 2) = Tdiag p * Fp p ^ (k + 1) - (p : ℝ) • Fp p ^ k := by
  have hc : Commute (Tdiag p) (Fp p) := Tdiag_comm_Fp_vendored p p
  calc Fp p ^ (k + 2) = Fp p ^ k * (Fp p * Fp p) := by rw [pow_add, pow_two]
    _ = Fp p ^ k * (Tdiag p * Fp p - (p : ℝ) • 1) := by rw [Fp_sq_vendored]
    _ = (Fp p ^ k * Tdiag p) * Fp p - (p : ℝ) • Fp p ^ k := by
        rw [mul_sub, ← mul_assoc, mul_smul_comm, mul_one]
    _ = Tdiag p * Fp p ^ (k + 1) - (p : ℝ) • Fp p ^ k := by
        rw [(hc.symm.pow_left k).eq, mul_assoc, ← pow_succ]

theorem sqrt_pow_eq_vendored (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

/-- The Hecke recursion for the translation sums: `T_p · H_{p^{k+1}} = H_{p^{k+2}} + p H_{p^k}`. -/
theorem Hn_mul_Hn_pow_vendored (p k : ℕ) :
    Hn p * Hn (p ^ (k + 1)) = Hn (p ^ (k + 2)) + (p : ℝ) • Hn (p ^ k) := by
  ext g w
  have sp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Hn_apply_vendored, heckeW, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Real.log_pow]
  rw [sqrt_pow_eq_vendored _ (Nat.cast_nonneg p), sqrt_pow_eq_vendored _ (Nat.cast_nonneg p), sqrt_pow_eq_vendored _ (Nat.cast_nonneg p)]
  push_cast
  have sp2 : Real.sqrt p ^ 2 = p := by rw [sq]; exact sp
  ring_nf
  simp only [sp2]
  ring

/-- **The trace of the `k`-th power of the window companion is the translation sum at index `p^k`**:
`Tr F_p^k = √(p^k)(τ_{k log p} + τ_{−k log p}) = α^k + ᾱ^k` (window version of `trace_frobenius_pow`). -/
theorem trC_Fp_pow_vendored (p k : ℕ) : trC (Fp p ^ k) = Hn (p ^ k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero, trC_one_vendored]
    ext g w
    simp [heckeW]
    ring
  | one => simpa using trC_Fp_vendored p
  | more k ih0 ih1 =>
    rw [Fp_pow_add_two_vendored, trC_sub_vendored, trC_Tdiag_mul_vendored, trC_smul_vendored, ih0, ih1]
    rw [eq_sub_iff_add_eq.mpr (Hn_mul_Hn_pow_vendored p k).symm]


/-! ## 3. The pairing, and the trace identity -/




theorem isWindow_continuous_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Continuous g := hg.smooth.continuous

theorem isWindow_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rw [lt_abs]
  rcases hw with h | h
  · right; linarith
  · left; exact h

theorem integrable_mul_shift_vendored {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) (t : ℝ) :
    Integrable (fun w => g w * g (w + t)) := by
  refine (hc.mul (hc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport ?_
  exact hs.mul_right

theorem integral_mul_shift_neg_vendored {g : ℝ → ℝ} (t : ℝ) :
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
theorem ip_Hn_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    ip g (Hn n g) = 2 * Real.sqrt n * autocorr g (Real.log n) := by
  have hc := isWindow_continuous_vendored hg
  have hs := isWindow_hasCompactSupport hg
  have hA := integrable_mul_shift_vendored hc hs (Real.log n)
  have hB : Integrable (fun w => g w * g (w - Real.log n)) := by
    simpa [sub_eq_add_neg] using integrable_mul_shift_vendored hc hs (-Real.log n)
  unfold ip
  have key : ∀ w, g w * Hn n g w =
      Real.sqrt n * (g w * g (w + Real.log n) + g w * g (w - Real.log n)) := fun w => by
    simp only [Hn_apply_vendored, heckeW]; ring
  simp_rw [key]
  rw [integral_const_mul, integral_add hA hB, integral_mul_shift_neg_vendored]
  unfold autocorr
  ring

/-- **Window version of `trace_frobenius_pow` + the prime-comb pairing**: the pairing of `g` with the block trace of
`F_p^k` is `2 √(p^k) A_g(k log p)`. -/
theorem ip_trC_Fp_pow_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p k : ℕ) :
    ip g (trC (Fp p ^ k) g) = 2 * Real.sqrt ((p : ℝ) ^ k) * autocorr g (k * Real.log p) := by
  rw [trC_Fp_pow_vendored, ip_Hn_vendored hg]
  push_cast
  rw [Real.log_pow]

theorem comb_aux_vendored (c A : ℝ) {n : ℝ} (hn : 0 < n) :
    c / Real.sqrt n * A = c / (2 * n) * (2 * Real.sqrt n * A) := by
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  field_simp
  linear_combination (-(c * A)) * h2

/-- **The exact trace identity, one term of the prime comb.** For `n = p^k` (`p` prime, `k ≥ 1`):
`Λ(n) n^{−1/2} A_g(log n) = (log p / (2 p^k)) ⟨g, Tr F_p^k g⟩`. -/
theorem comb_term_trace_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ k) / Real.sqrt ((p : ℝ) ^ k) * autocorr g (k * Real.log p)
      = Real.log p / (2 * (p : ℝ) ^ k) * ip g (trC (Fp p ^ k) g) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp, ip_trC_Fp_pow_vendored hg]
  exact comb_aux_vendored _ _ (pow_pos (Nat.cast_pos.mpr hp.pos) k)

/-- **The prime comb is a pairing against Hecke translates**, for every index (`Λ n = 0` unless `n` is a prime power):
`Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n) = Σ_{n ≤ x} (Λ(n) / 2n) ⟨g, heckeW n g⟩`. -/
theorem primeComb_eq_ip_vendored {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeComb x g = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (2 * (n : ℝ)) * ip g (Hn n g) := by
  unfold primeComb
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [ip_Hn_vendored hg n]
  exact comb_aux_vendored _ _ (Nat.cast_pos.mpr hn0)







theorem integrable_g_Hn_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    Integrable (fun w => g w * Hn n g w) := by
  have hc := isWindow_continuous_vendored hg
  have hs := isWindow_hasCompactSupport hg
  have hA := integrable_mul_shift_vendored hc hs (Real.log n)
  have hB : Integrable (fun w => g w * g (w - Real.log n)) := by
    simpa [sub_eq_add_neg] using integrable_mul_shift_vendored hc hs (-Real.log n)
  have := (hA.add hB).const_mul (Real.sqrt n)
  refine this.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Hn_apply_vendored, heckeW, Pi.add_apply]
  ring

/-- **`W` is its Lefschetz trace**: on a window, `W_x(g) = 2M₀² + (1/π)∫ĝ²k − ⟨g, 𝓟_x g⟩`. -/
theorem weilForm_eq_arch_sub_lefschetz_vendored {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilForm x g = archPart g - ip g (lefschetz x g) := by
  have h1 : ip g (lefschetz x g) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) * ip g (Hn n g) := by
    unfold ip lefschetz
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have : ∀ w, g w * (ArithmeticFunction.vonMangoldt n / (n : ℝ) * Hn n g w) =
          ArithmeticFunction.vonMangoldt n / (n : ℝ) * (g w * Hn n g w) := fun w => by ring
      simp_rw [this]
      rw [integral_const_mul]
    · intro n _
      have := (integrable_g_Hn_vendored hg n).const_mul (ArithmeticFunction.vonMangoldt n / (n : ℝ))
      refine this.congr (Filter.Eventually.of_forall fun w => ?_)
      ring
  have h2 : 2 * primeComb x g = ip g (lefschetz x g) := by
    rw [h1, primeComb_eq_ip_vendored hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    field_simp
  unfold weilForm archPart
  rw [← h2]


/-! ## 4. The modes: the charpoly of `F_p` on `e^{c w}` (real `c`; imaginary `c = iξ` is the unitary line) -/




/-- `T_p e_c = √p (p^c + p^{−c}) e_c = (p^s + p^{1−s}) e_c`. -/
theorem Hn_mode_vendored (n : ℕ) (c : ℝ) :
    Hn n (mode c) = (Real.sqrt n * (Real.exp (c * Real.log n) + Real.exp (-(c * Real.log n)))) • mode c := by
  funext w
  simp only [Hn_apply_vendored, heckeW, mode, Pi.smul_apply, smul_eq_mul]
  have h1 : Real.exp (c * (w + Real.log n)) = Real.exp (c * Real.log n) * Real.exp (c * w) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (c * (w - Real.log n)) = Real.exp (-(c * Real.log n)) * Real.exp (c * w) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2]
  ring

/-- **The photon**: `T_p e_{±1/2} = (p + 1) e_{±1/2}` (the pole-moment law `M₀(T_p g) = (p+1) M₀(g)` is its dual). -/
theorem Hn_mode_photon_vendored {p : ℕ} (hp : 0 < p) :
    Hn p (mode (1 / 2)) = ((p : ℝ) + 1) • mode (1 / 2) := by
  rw [Hn_mode_vendored]
  congr 1
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have e1 : Real.exp (1 / 2 * Real.log p) = Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp']; ring_nf
  have e2 : Real.exp (-(1 / 2 * Real.log p)) = (Real.sqrt p)⁻¹ := by
    rw [Real.exp_neg, e1]
  rw [e1, e2]
  have hs : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp'.le
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  field_simp
  linarith

/-- **Eigenvectors of the companion on a mode**: with `λ = p^{1/2+c} = √p e^{c log p}` the vector `(λ e_c, e_c)` is an
eigenvector of `F_p`, eigenvalue `λ`; the other root is `p / λ = p^{1/2−c}` (charpoly `X² − t X + p`,
`t = λ + p/λ`). At `c = 0` (the critical line, `s = ½`) both have modulus `√p`; at the photon `c = ½` they are `p` and `1`. -/
theorem Fp_eigen_vendored (p : ℕ) (c : ℝ) :
    Fp p ((Real.sqrt p * Real.exp (c * Real.log p)) • mode c, mode c)
      = (Real.sqrt p * Real.exp (c * Real.log p)) • ((Real.sqrt p * Real.exp (c * Real.log p)) • mode c, mode c) := by
  rw [Fp_apply_vendored, map_smul, Hn_mode_vendored]
  have hs : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have he : Real.exp (c * Real.log p) * Real.exp (-(c * Real.log p)) = 1 := by
    rw [← Real.exp_add]; simp
  refine Prod.ext ?_ ?_
  · funext w
    simp only [Prod.smul_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mode]
    linear_combination (Real.exp (c * w) * Real.sqrt p ^ 2) * he + Real.exp (c * w) * hs
  · simp


/-! ## 5. Condition (3): the companion is unitary after scaling on photon-free windows -/

theorem isWindow_zero (y : ℝ) : IsWindow y (0 : ℝ → ℝ) where
  smooth := contDiff_const
  even := fun _ => rfl
  support := fun _ _ => rfl

theorem isWindow_smul_vendored (c : ℝ) {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : IsWindow y (c • g) where
  smooth := hg.smooth.const_smul c
  even := fun w => by simp [hg.even w]
  support := fun w hw => by simp [hg.support w hw]

theorem isWindow_sub_vendored {y : ℝ} {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b) : IsWindow y (a - b) where
  smooth := ha.smooth.sub hb.smooth
  even := fun w => by simp [ha.even w, hb.even w]
  support := fun w hw => by simp [ha.support w hw, hb.support w hw]

theorem poleMoment_smul (c : ℝ) (g : ℝ → ℝ) : poleMoment (c • g) = c * poleMoment g := by
  unfold poleMoment
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem poleMoment_sub_vendored {y : ℝ} {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b) :
    poleMoment (a - b) = poleMoment a - poleMoment b := by
  have hi : ∀ {g : ℝ → ℝ}, IsWindow y g → Integrable (fun w => g w * Real.exp (-w / 2)) := fun {g} hg => by
    refine ((isWindow_continuous_vendored hg).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    exact (isWindow_hasCompactSupport hg).mul_right
  unfold poleMoment
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub (hi ha) (hi hb)

theorem cosTransform_smul_vendored (c : ℝ) (g : ℝ → ℝ) (τ : ℝ) : cosTransform (c • g) τ = c * cosTransform g τ := by
  unfold cosTransform
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem autocorr_smul_vendored (c : ℝ) (g : ℝ → ℝ) (t : ℝ) : autocorr (c • g) t = c ^ 2 * autocorr g t := by
  unfold autocorr
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext w
  ring

theorem primeComb_smul_vendored (x c : ℝ) (g : ℝ → ℝ) : primeComb x (c • g) = c ^ 2 * primeComb x g := by
  unfold primeComb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [autocorr_smul_vendored]
  ring

/-- `W_x` is a quadratic form in the scaling: `W_x(c g) = c² W_x(g)`. -/
theorem weilForm_smul_vendored (x c : ℝ) (g : ℝ → ℝ) : weilForm x (c • g) = c ^ 2 * weilForm x g := by
  unfold weilForm
  rw [poleMoment_smul, primeComb_smul_vendored]
  have : ∀ τ, cosTransform (c • g) τ ^ 2 * archKernel τ = c ^ 2 * (cosTransform g τ ^ 2 * archKernel τ) := fun τ => by
    rw [cosTransform_smul_vendored]; ring
  simp_rw [this]
  rw [integral_const_mul]
  ring

theorem weilForm_zero (x : ℝ) : weilForm x (0 : ℝ → ℝ) = 0 := by
  have := weilForm_smul_vendored x 0 (0 : ℝ → ℝ)
  simpa using this







/-- **(3) ⇒ photon-free positivity.** Take `v = 0`: `Q(u, 0) = W(u)`. -/
theorem companionUnitary_imp_photonFree_vendored (h : CompanionUnitary) : RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hM
  have h0 : heckeW 2 (0 : ℝ → ℝ) = 0 := by funext w; simp [heckeW]
  have := h 2 Nat.prime_two x hx g 0 hg (isWindow_zero x) (by rw [h0]; exact isWindow_zero x) hM (by simp [poleMoment])
  simpa [CompanionQ, weilForm_zero, h0] using this

/-- **(3) ⇒ the Ramanujan bound** `W(T_p v) ≤ 4 p W(v)` on photon-free windows (`‖T_p/√p‖_W ≤ 2`: the Hecke operator
has its spectrum in `[−2√p, 2√p]`, i.e. the companion's eigenvalues have modulus `√p`). Take `u = ½ T_p v`. -/
theorem companionUnitary_imp_ramanujan_vendored (h : CompanionUnitary) {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : 1 < y)
    {v : ℝ → ℝ} (hv : IsWindow y v) (hTv : IsWindow y (heckeW p v)) (hM : poleMoment v = 0) :
    weilForm y (heckeW p v) ≤ 4 * p * weilForm y v := by
  have hTM : poleMoment (heckeW p v) = 0 := by rw [poleMoment_heckeW p hp.pos hv, hM, mul_zero]
  have hu : IsWindow y ((1 / 2 : ℝ) • heckeW p v) := isWindow_smul_vendored _ hTv
  have huM : poleMoment ((1 / 2 : ℝ) • heckeW p v) = 0 := by rw [poleMoment_smul, hTM, mul_zero]
  have := h p hp y hy _ v hu hv hTv huM hM
  have e : (1 / 2 : ℝ) • heckeW p v - heckeW p v = (-1 / 2 : ℝ) • heckeW p v := by
    funext w; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold CompanionQ at this
  rw [e, weilForm_smul_vendored, weilForm_smul_vendored] at this
  nlinarith [this]

/-- **(3) ⇒ the thesis' RH**, via the sealed `photonFree_iff_rh`. -/
theorem companionUnitary_imp_thesisRH_vendored (h : CompanionUnitary) : RH.Thesis.RiemannHypothesis :=
  RH.Thesis.PhotonFree.photonFree_iff_rh.mp (companionUnitary_imp_photonFree_vendored h)

/-- **(3) ⇒ the leaf** `ζ(s) ≠ 0` for `Re s > ½`, via the sealed hub. -/
theorem companionUnitary_imp_leaf_vendored (h : CompanionUnitary) : RH.Hub.Leaf :=
  RH.Hub.leaf_iff_photonFree.mpr (companionUnitary_imp_photonFree_vendored h)

/-- **(3) ⇒ Mathlib's `RiemannHypothesis`**, via the sealed hub. -/
theorem companionUnitary_imp_mathlibRH_vendored (h : CompanionUnitary) : _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (companionUnitary_imp_leaf_vendored h)







/-- **The converse, conditionally**: photon-free positivity, the Ramanujan bound and Minkowski give (3). -/
theorem companionUnitary_of_vendored (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity) (hR : RamanujanBound)
    (hT : WeilTriangle) : CompanionUnitary := by
  intro p hp y hy u v hu hv hTv huM hvM
  have hTM : poleMoment (heckeW p v) = 0 := by rw [poleMoment_heckeW p hp.pos hv, hvM, mul_zero]
  have hb : IsWindow y (u - heckeW p v) := isWindow_sub_vendored hu hTv
  have hbM : poleMoment (u - heckeW p v) = 0 := by rw [poleMoment_sub_vendored hu hTv, huM, hTM, sub_zero]
  have ha0 := hPF y hy u hu huM
  have hb0 := hPF y hy _ hb hbM
  have hc0 := hPF y hy _ hTv hTM
  have hRv := hR p hp y hy v hv hTv hvM
  have htri := hT y hy u _ hu hb huM hbM
  rw [sub_sub_cancel] at htri
  unfold CompanionQ
  set a := weilForm y u
  set b := weilForm y (u - heckeW p v)
  set c := weilForm y (heckeW p v)
  have sa := Real.sq_sqrt ha0
  have sb := Real.sq_sqrt hb0
  have sc := Real.sq_sqrt hc0
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have h1 : Real.sqrt c ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := pow_le_pow_left₀ hsc htri 2
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]




/-- **Invariance of `Q` under the companion, given `W`-self-adjointness of `T_p`**: `Q(F_p (u,v)) = p Q(u,v)` with
`F_p (u, v) = (T_p u − p v, u)`. -/
theorem companionQ_invariant_vendored {y : ℝ} {p : ℕ} {u v : ℝ → ℝ} (h : HeckeSelfAdjointW y p u v) :
    CompanionQ y p (heckeW p u - (p : ℝ) • v) u = p * CompanionQ y p u v := by
  have e : heckeW p u - (p : ℝ) • v - heckeW p u = (-(p : ℝ)) • v := by
    funext w; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold CompanionQ
  rw [e, weilForm_smul_vendored]
  unfold HeckeSelfAdjointW at h
  linarith

end RH.Companion
