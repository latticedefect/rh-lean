import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_PhotonFree
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_NaturalHodge_isWindow_heckeW
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH

/-!
# The global companion Frobenius on doubled windows (2026-11-03)
Candidate C of `FRAMING.md` (Tom: "we have charpoly and we need to figure out f", "we also are changing the dimension").
Intake (not built). See `NOTES.md` next to this file for the paper derivation, the findings and the blockers.
-/

open MeasureTheory

namespace RH.Plans.Companion

open RH.Thesis RH.NaturalHodge

/-! ## 1. Translations, the Hecke operator `T_p = heckeW p`, and the companion `F_p` -/

/-- The translation `τ_t g = g (· + t)`, as a linear map on functions of the centred log coordinate `w`. -/
noncomputable def tau (t : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := LinearMap.funLeft ℝ ℝ (fun w => w + t)

@[simp] theorem tau_apply (t : ℝ) (g : ℝ → ℝ) (w : ℝ) : tau t g w = g (w + t) := rfl

theorem tau_mul (s t : ℝ) : tau s * tau t = tau (s + t) := by
  ext g w
  simp only [Module.End.mul_apply, tau_apply]
  ring_nf

theorem tau_zero : tau 0 = 1 := by
  ext g w
  simp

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

/-- The two halves of the Hecke operator: `V_n = √n τ_{log n}` (eigenvalue `n^s` on the mode `e^{(s−½)w}`) and
`W_n = √n τ_{−log n}` (eigenvalue `n^{1−s}`). -/
noncomputable def Vop (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := Real.sqrt n • tau (Real.log n)

noncomputable def Wop (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := Real.sqrt n • tau (-Real.log n)

theorem Hn_eq_Vop_add_Wop (n : ℕ) : Hn n = Vop n + Wop n := by
  ext g w
  simp only [Hn_apply, heckeW, Vop, Wop, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    tau_apply, smul_eq_mul]
  rw [← sub_eq_add_neg, mul_add]

theorem Vop_mul_Wop (n : ℕ) : Vop n * Wop n = (n : ℝ) • 1 := by
  ext g w
  simp only [Vop, Wop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply, smul_eq_mul, Module.End.one_apply,
    LinearMap.map_smul, Pi.smul_apply]
  have h : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have : w + Real.log n + -Real.log n = w := by ring
  rw [this, ← mul_assoc, h]

/-- The `V`'s of all indices commute (translations commute). -/
theorem Vop_comm (m n : ℕ) : Vop m * Vop n = Vop n * Vop m := by
  ext g w
  simp only [Vop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply, smul_eq_mul, LinearMap.map_smul,
    Pi.smul_apply]
  have : w + Real.log n + Real.log m = w + Real.log m + Real.log n := by ring
  rw [this]
  ring

/-- `V` is completely multiplicative: `V_{mn} = V_m V_n` (for `m, n > 0`): the global dilation flow
`t ↦ e^{t/2} τ_t` sampled at `t = log n`. -/
theorem Vop_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Vop (m * n) = Vop m * Vop n := by
  ext g w
  simp only [Vop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply, smul_eq_mul, LinearMap.map_smul,
    Pi.smul_apply, Nat.cast_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.log_mul (by positivity) (by positivity)]
  have : w + (Real.log m + Real.log n) = w + Real.log m + Real.log n := by ring
  rw [this]
  ring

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


/-- **The brief's "distinct primes' blocks commute" is false for the companions**: `F_p F_q ≠ F_q F_p` for `p ≠ q`
(the second components `T_q u − q v` and `T_p u − p v` differ). What commutes is `T_p` (with every `F_q`, and the `T`'s
among themselves) and the pair `(V_p, W_p)`; the companion is the non-commuting `2×2` packaging of that commuting pair
(see `Fp_intertwine`). -/
theorem Fp_noncomm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) : Fp p * Fp q ≠ Fp q * Fp p := by
  intro h
  have h1 := congrArg (fun f : Module.End ℝ Pair => (f ((0 : ℝ → ℝ), fun _ => (1 : ℝ))).1 0) h
  simp only [Module.End.mul_apply, Fp_apply, map_zero, zero_sub, map_neg, map_smul, Pi.sub_apply, Pi.neg_apply,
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

/-- **The intertwiner**: `F_p P = P diag(V_p, W_p)` with `P (a, b) = (V_p a + W_p b, a + b)`. So the companion is
conjugate (where `P` is invertible, i.e. where `V_p − W_p` is) to the commuting pair `(V_p, W_p) = (√p τ_{log p}, √p τ_{−log p})`:
its "eigenvalues" `p^s` and `p^{1−s}` on the mode `e^{(s−½)w}`. -/
noncomputable def Pint (p : ℕ) : Module.End ℝ Pair :=
  LinearMap.prod (Vop p ∘ₗ LinearMap.fst ℝ _ _ + Wop p ∘ₗ LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _)

theorem Wop_mul_Vop (n : ℕ) : Wop n * Vop n = (n : ℝ) • 1 := by
  ext g w
  simp only [Vop, Wop, Module.End.mul_apply, LinearMap.smul_apply, tau_apply, smul_eq_mul, Module.End.one_apply,
    LinearMap.map_smul, Pi.smul_apply]
  have h : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have : w + -Real.log n + Real.log n = w := by ring
  rw [this, ← mul_assoc, h]

@[simp] theorem Pint_apply (p : ℕ) (a b : ℝ → ℝ) : Pint p (a, b) = (Vop p a + Wop p b, a + b) := rfl

theorem Fp_intertwine (p : ℕ) : Fp p * Pint p = Pint p * LinearMap.prodMap (Vop p) (Wop p) := by
  have hVW : ∀ x, Vop p (Wop p x) = (p : ℝ) • x := fun x => by
    simpa using congrArg (fun f : Module.End ℝ (ℝ → ℝ) => f x) (Vop_mul_Wop p)
  have hWV : ∀ x, Wop p (Vop p x) = (p : ℝ) • x := fun x => by
    simpa using congrArg (fun f : Module.End ℝ (ℝ → ℝ) => f x) (Wop_mul_Vop p)
  refine LinearMap.ext fun uv => ?_
  obtain ⟨a, b⟩ := uv
  refine Prod.ext ?_ ?_
  · simp only [Module.End.mul_apply, Pint_apply, Fp_apply, LinearMap.prodMap_apply, Hn_eq_Vop_add_Wop,
      LinearMap.add_apply, map_add, smul_add]
    simp only [hVW, hWV]
    abel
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

/-- **The prime comb is a pairing against Hecke translates**, for every index (`Λ n = 0` unless `n` is a prime power):
`Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n) = Σ_{n ≤ x} (Λ(n) / 2n) ⟨g, heckeW n g⟩`. -/
theorem primeComb_eq_ip {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeComb x g = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (2 * (n : ℝ)) * ip g (Hn n g) := by
  unfold primeComb
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [ip_Hn hg n]
  exact comb_aux _ _ (Nat.cast_pos.mpr hn0)

/-- **The Lefschetz operator of the prime comb**: `𝓟_x = Σ_{n ≤ x} (Λ(n)/n) · heckeW n`. For `n = p^k` the summand is
`(log p / p^k) · Tr F_p^k` (`trC_Fp_pow`): the sealed `frobSeries` evaluated on the critical line. -/
noncomputable def lefschetz (x : ℝ) : Module.End ℝ (ℝ → ℝ) :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n / (n : ℝ)) • Hn n

/-- The non-prime part of the Weil form: `2 M₀² + (1/π) ∫₀^∞ ĝ² k`. -/
noncomputable def archPart (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

theorem integrable_g_Hn {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    Integrable (fun w => g w * Hn n g w) := by
  have hc := isWindow_continuous hg
  have hs := isWindow_hasCompactSupport hg
  have hA := integrable_mul_shift hc hs (Real.log n)
  have hB : Integrable (fun w => g w * g (w - Real.log n)) := by
    simpa [sub_eq_add_neg] using integrable_mul_shift hc hs (-Real.log n)
  have := (hA.add hB).const_mul (Real.sqrt n)
  refine this.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Hn_apply, heckeW, Pi.add_apply]
  ring

/-- **`W` is its Lefschetz trace**: on a window, `W_x(g) = 2M₀² + (1/π)∫ĝ²k − ⟨g, 𝓟_x g⟩`. -/
theorem weilForm_eq_arch_sub_lefschetz {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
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
      have := (integrable_g_Hn hg n).const_mul (ArithmeticFunction.vonMangoldt n / (n : ℝ))
      refine this.congr (Filter.Eventually.of_forall fun w => ?_)
      ring
  have h2 : 2 * primeComb x g = ip g (lefschetz x g) := by
    rw [h1, primeComb_eq_ip hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    field_simp
  unfold weilForm archPart
  rw [← h2]


/-! ## 4. The modes: the charpoly of `F_p` on `e^{c w}` (real `c`; imaginary `c = iξ` is the unitary line) -/

/-- The mode `e_c (w) = e^{c w}` (`c = s − ½`; the photon is `c = ±½`, `s = 1` or `0`). -/
noncomputable def mode (c : ℝ) : ℝ → ℝ := fun w => Real.exp (c * w)

/-- `T_p e_c = √p (p^c + p^{−c}) e_c = (p^s + p^{1−s}) e_c`. -/
theorem Hn_mode (n : ℕ) (c : ℝ) :
    Hn n (mode c) = (Real.sqrt n * (Real.exp (c * Real.log n) + Real.exp (-(c * Real.log n)))) • mode c := by
  funext w
  simp only [Hn_apply, heckeW, mode, Pi.smul_apply, smul_eq_mul]
  have h1 : Real.exp (c * (w + Real.log n)) = Real.exp (c * Real.log n) * Real.exp (c * w) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (c * (w - Real.log n)) = Real.exp (-(c * Real.log n)) * Real.exp (c * w) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2]
  ring

/-- **The photon**: `T_p e_{±1/2} = (p + 1) e_{±1/2}` (the pole-moment law `M₀(T_p g) = (p+1) M₀(g)` is its dual). -/
theorem Hn_mode_photon {p : ℕ} (hp : 0 < p) :
    Hn p (mode (1 / 2)) = ((p : ℝ) + 1) • mode (1 / 2) := by
  rw [Hn_mode]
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
theorem Fp_eigen (p : ℕ) (c : ℝ) :
    Fp p ((Real.sqrt p * Real.exp (c * Real.log p)) • mode c, mode c)
      = (Real.sqrt p * Real.exp (c * Real.log p)) • ((Real.sqrt p * Real.exp (c * Real.log p)) • mode c, mode c) := by
  rw [Fp_apply, map_smul, Hn_mode]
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

theorem isWindow_smul (c : ℝ) {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : IsWindow y (c • g) where
  smooth := hg.smooth.const_smul c
  even := fun w => by simp [hg.even w]
  support := fun w hw => by simp [hg.support w hw]

theorem isWindow_sub {y : ℝ} {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b) : IsWindow y (a - b) where
  smooth := ha.smooth.sub hb.smooth
  even := fun w => by simp [ha.even w, hb.even w]
  support := fun w hw => by simp [ha.support w hw, hb.support w hw]

theorem poleMoment_smul (c : ℝ) (g : ℝ → ℝ) : poleMoment (c • g) = c * poleMoment g := by
  unfold poleMoment
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem poleMoment_sub {y : ℝ} {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b) :
    poleMoment (a - b) = poleMoment a - poleMoment b := by
  have hi : ∀ {g : ℝ → ℝ}, IsWindow y g → Integrable (fun w => g w * Real.exp (-w / 2)) := fun {g} hg => by
    refine ((isWindow_continuous hg).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    exact (isWindow_hasCompactSupport hg).mul_right
  unfold poleMoment
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub (hi ha) (hi hb)

theorem cosTransform_smul (c : ℝ) (g : ℝ → ℝ) (τ : ℝ) : cosTransform (c • g) τ = c * cosTransform g τ := by
  unfold cosTransform
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem autocorr_smul (c : ℝ) (g : ℝ → ℝ) (t : ℝ) : autocorr (c • g) t = c ^ 2 * autocorr g t := by
  unfold autocorr
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext w
  ring

theorem primeComb_smul (x c : ℝ) (g : ℝ → ℝ) : primeComb x (c • g) = c ^ 2 * primeComb x g := by
  unfold primeComb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [autocorr_smul]
  ring

/-- `W_x` is a quadratic form in the scaling: `W_x(c g) = c² W_x(g)`. -/
theorem weilForm_smul (x c : ℝ) (g : ℝ → ℝ) : weilForm x (c • g) = c ^ 2 * weilForm x g := by
  unfold weilForm
  rw [poleMoment_smul, primeComb_smul]
  have : ∀ τ, cosTransform (c • g) τ ^ 2 * archKernel τ = c ^ 2 * (cosTransform g τ ^ 2 * archKernel τ) := fun τ => by
    rw [cosTransform_smul]; ring
  simp_rw [this]
  rw [integral_const_mul]
  ring

theorem weilForm_zero (x : ℝ) : weilForm x (0 : ℝ → ℝ) = 0 := by
  have := weilForm_smul x 0 (0 : ℝ → ℝ)
  simpa using this

/-- The `F_p`-invariant quadratic form on doubled windows, written with the single quadratic form `W_y` (no
polarisation): `Q(u, v) = ½(W(u) + W(u − T_p v) − W(T_p v)) + p W(v)`, which is `W(u) − 𝔚(u, T_p v) + p W(v)` when `W`
has a polar form `𝔚`. At `v = 0` it is `W(u)`. -/
noncomputable def CompanionQ (y : ℝ) (p : ℕ) (u v : ℝ → ℝ) : ℝ :=
  (weilForm y u + weilForm y (u - heckeW p v) - weilForm y (heckeW p v)) / 2 + (p : ℝ) * weilForm y v

/-- **Condition (3) of FRAMING C** (an open statement; no proof): on photon-free windows the doubled form `Q_p` is
positive semidefinite for every prime `p`, i.e. `F_p / √p` is an isometry of a positive semidefinite form (unitary after
scaling), the form restricting to `W` on the first factor. (Invariance `Q(F_p (u,v)) = p Q(u,v)` is
`companionQ_invariant` below, given `T_p` is `W`-self-adjoint.) -/
def CompanionUnitary : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ u v : ℝ → ℝ, IsWindow y u → IsWindow y v → IsWindow y (heckeW p v) →
    poleMoment u = 0 → poleMoment v = 0 → 0 ≤ CompanionQ y p u v

/-- **(3) ⇒ photon-free positivity.** Take `v = 0`: `Q(u, 0) = W(u)`. -/
theorem companionUnitary_imp_photonFree (h : CompanionUnitary) : RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hM
  have h0 : heckeW 2 (0 : ℝ → ℝ) = 0 := by funext w; simp [heckeW]
  have := h 2 Nat.prime_two x hx g 0 hg (isWindow_zero x) (by rw [h0]; exact isWindow_zero x) hM (by simp [poleMoment])
  simpa [CompanionQ, weilForm_zero, h0] using this

/-- **(3) ⇒ the Ramanujan bound** `W(T_p v) ≤ 4 p W(v)` on photon-free windows (`‖T_p/√p‖_W ≤ 2`: the Hecke operator
has its spectrum in `[−2√p, 2√p]`, i.e. the companion's eigenvalues have modulus `√p`). Take `u = ½ T_p v`. -/
theorem companionUnitary_imp_ramanujan (h : CompanionUnitary) {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : 1 < y)
    {v : ℝ → ℝ} (hv : IsWindow y v) (hTv : IsWindow y (heckeW p v)) (hM : poleMoment v = 0) :
    weilForm y (heckeW p v) ≤ 4 * p * weilForm y v := by
  have hTM : poleMoment (heckeW p v) = 0 := by rw [poleMoment_heckeW p hp.pos hv, hM, mul_zero]
  have hu : IsWindow y ((1 / 2 : ℝ) • heckeW p v) := isWindow_smul _ hTv
  have huM : poleMoment ((1 / 2 : ℝ) • heckeW p v) = 0 := by rw [poleMoment_smul, hTM, mul_zero]
  have := h p hp y hy _ v hu hv hTv huM hM
  have e : (1 / 2 : ℝ) • heckeW p v - heckeW p v = (-1 / 2 : ℝ) • heckeW p v := by
    funext w; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold CompanionQ at this
  rw [e, weilForm_smul, weilForm_smul] at this
  nlinarith [this]

/-- **(3) ⇒ the thesis' RH**, via the sealed `photonFree_iff_rh`. -/
theorem companionUnitary_imp_thesisRH (h : CompanionUnitary) : RH.Thesis.RiemannHypothesis :=
  RH.Thesis.PhotonFree.photonFree_iff_rh.mp (companionUnitary_imp_photonFree h)

/-- **(3) ⇒ the leaf** `ζ(s) ≠ 0` for `Re s > ½`, via the sealed hub. -/
theorem companionUnitary_imp_leaf (h : CompanionUnitary) : RH.Hub.Leaf :=
  RH.Hub.leaf_iff_photonFree.mpr (companionUnitary_imp_photonFree h)

/-- **(3) ⇒ Mathlib's `RiemannHypothesis`**, via the sealed hub. -/
theorem companionUnitary_imp_mathlibRH (h : CompanionUnitary) : _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (companionUnitary_imp_leaf h)

/-- The Ramanujan bound for the Weil metric (consequence of (3), `companionUnitary_imp_ramanujan`). -/
def RamanujanBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (heckeW p v) →
    poleMoment v = 0 → weilForm y (heckeW p v) ≤ 4 * p * weilForm y v

/-- Minkowski for `√W` on photon-free windows (true if `W` is a positive semidefinite quadratic form there, which needs
the polar form of `W`, i.e. the archimedean integrability; not formalised, cf. `ArchIntegrable`). -/
def WeilTriangle : Prop :=
  ∀ y : ℝ, 1 < y → ∀ a b : ℝ → ℝ, IsWindow y a → IsWindow y b → poleMoment a = 0 → poleMoment b = 0 →
    Real.sqrt (weilForm y (a - b)) ≤ Real.sqrt (weilForm y a) + Real.sqrt (weilForm y b)

/-- **The converse, conditionally**: photon-free positivity, the Ramanujan bound and Minkowski give (3). -/
theorem companionUnitary_of (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity) (hR : RamanujanBound)
    (hT : WeilTriangle) : CompanionUnitary := by
  intro p hp y hy u v hu hv hTv huM hvM
  have hTM : poleMoment (heckeW p v) = 0 := by rw [poleMoment_heckeW p hp.pos hv, hvM, mul_zero]
  have hb : IsWindow y (u - heckeW p v) := isWindow_sub hu hTv
  have hbM : poleMoment (u - heckeW p v) = 0 := by rw [poleMoment_sub hu hTv, huM, hTM, sub_zero]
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

/-- `T_p` is `W`-self-adjoint on the pair `(u, v)`, in the single-quadratic-form shape the invariance computation needs
(`𝔚(T_p u, v) = 𝔚(u, T_p v)` for the polar form `𝔚`). Not proved: it needs the polar form of `W`. -/
def HeckeSelfAdjointW (y : ℝ) (p : ℕ) (u v : ℝ → ℝ) : Prop :=
  weilForm y (heckeW p u - (p : ℝ) • v) - weilForm y (heckeW p u) + p * weilForm y u
    = p * weilForm y (u - heckeW p v) - p * weilForm y (heckeW p v) + (p : ℝ) ^ 2 * weilForm y v

/-- **Invariance of `Q` under the companion, given `W`-self-adjointness of `T_p`**: `Q(F_p (u,v)) = p Q(u,v)` with
`F_p (u, v) = (T_p u − p v, u)`. -/
theorem companionQ_invariant {y : ℝ} {p : ℕ} {u v : ℝ → ℝ} (h : HeckeSelfAdjointW y p u v) :
    CompanionQ y p (heckeW p u - (p : ℝ) • v) u = p * CompanionQ y p u v := by
  have e : heckeW p u - (p : ℝ) • v - heckeW p u = (-(p : ℝ)) • v := by
    funext w; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold CompanionQ
  rw [e, weilForm_smul]
  unfold HeckeSelfAdjointW at h
  linarith

end RH.Plans.Companion
