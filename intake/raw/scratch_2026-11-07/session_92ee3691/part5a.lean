
/-! # Part 5. The level `167·3` and the degeneracy map `167 → 167·3` (2026-11-06)

Tom: "Levels 167·N", "Yes, 167·3". Between distinct prime levels a Hecke-compatible transition map exists only by
coincidence (Part 4; `23 → 67`, and nothing from 67, 107 or 167 among the 58 levels). The standard Hecke-compatible tower
is by level divisibility: forms of level 167 are old forms at level `167·N`, through the degeneracy maps, which commute
with `T_ℓ` for `ℓ ∤ N` and with the Atkin–Lehner involution at 167. Here `N = 3`.

Data (`gen_501.sage`, Sage 10.9, `l501.json`): the Brandt module of the level-3 Eichler order in the quaternion algebra
ramified at 167, in the supersingular model of `gen_m8.sage` (same field, same `j` order, so the level-167 side is `c167`):
56 classes `(E, C₃)`, masses `12/|Aut(E, C)|` (sum 332 = 4·83), `T₂` by 2-isogenies carrying `C`, Fricke = Frobenius,
`deg501` = the degeneracy map `(E, C) ↦ E`. Provenance check (not kernel-checked): `charpoly(T₂)` equals that of Sage's
quaternionic `BrandtModule(167, 3).hecke_matrix(2)`. Kernel-checked here: `good501` (Brandt facts), `fib501` (fibre
masses `= 4·m₁₆₇`), `hecke501` (the degeneracy map is `T₂`-compatible), `fr501` (and Fricke-compatible).

The form. Along a fibre map of index `ψ` the `J` part of `c·J − Lap` scales by `ψ²` and the `Lap` part by `ψ`
(`formC_pull`), so `J − Lap` (FillM8's form at 167) pulls back isometrically from `¼·J − Lap` at `167·3` along
`½ · pull`. `HodgeHyp` holds for every `c > 0` (`toCascadeLevelC`). `map167_501`: the map is an isometry, photon to photon,
Fricke- and `T₂`-equivariant. -/

namespace RH.Plans.FillM8.Deg501

open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.Plans.FillM8

section General

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `(Lap v)_i = μ vᵢ/mᵢ − Σⱼ Bᵢⱼ vⱼ/mⱼ`. -/
theorem lap_mulVec_apply (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (lap m μ B *ᵥ v) i = μ * (v i / m i) - ∑ j, B i j * (v j / m j) := by
  simp only [mulVec, dotProduct, lap_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- The `c`-scaled Hodge form `c (Σ x)(Σ y) − x · Lap y`. -/
noncomputable def formC (c μ : ℝ) (m : ι → ℝ) (B : Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (c • Jm - lap m μ B)

theorem formC_apply (c μ : ℝ) (m : ι → ℝ) (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    formC c μ m B x y = c * ((∑ i, x i) * (∑ j, y j)) - x ⬝ᵥ (lap m μ B *ᵥ y) := by
  have hJ : (c • (Jm : Matrix ι ι ℝ)) *ᵥ y = fun _ => c * ∑ j, y j := by
    ext i; simp [Jm, mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum]
  rw [formC, Matrix.toBilin'_apply', Matrix.sub_mulVec, dotProduct_sub, hJ]
  congr 1
  simp only [dotProduct]; rw [← Finset.sum_mul]; ring

theorem hodgeLap_eq_formC (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) : hodgeLap m μ B = formC 1 μ m B := by
  rw [hodgeLap, formC, one_smul]

/-- **The pullback along a fibre map** on mass-weighted vectors: `(pull x)_c = m3_c · x_{a c} / m1_{a c}`. -/
noncomputable def pull (a : κ → ι) (m1 : ι → ℝ) (m3 : κ → ℝ) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun x c := m3 c / m1 (a c) * x (a c)
  map_add' x y := by funext c; simp [mul_add]
  map_smul' r x := by funext c; simp; ring

theorem pull_apply (a : κ → ι) (m1 : ι → ℝ) (m3 : κ → ℝ) (x : ι → ℝ) (c : κ) :
    pull a m1 m3 x c = m3 c / m1 (a c) * x (a c) := rfl

theorem sum_pull {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} (ψ : ℝ)
    (hfib : ∀ j, ∑ c ∈ Finset.univ.filter (fun c => a c = j), m3 c = ψ * m1 j) (G : ι → ℝ) :
    ∑ c, m3 c * G (a c) = ψ * ∑ j, m1 j * G j := by
  rw [← Finset.sum_fiberwise Finset.univ a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun c => m3 c * G j) (fun c hc => by rw [(Finset.mem_filter.mp hc).2]),
    ← Finset.sum_mul, hfib j]
  ring

theorem pull_photon {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} (hm1 : ∀ j, m1 j ≠ 0) : pull a m1 m3 m1 = m3 := by
  funext c; rw [pull_apply, div_mul_cancel₀ _ (hm1 (a c))]

theorem lap_pull {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} {B1 : Matrix ι ι ℝ} {B3 : Matrix κ κ ℝ}
    (hm3 : ∀ c, m3 c ≠ 0)
    (hH : ∀ c j, ∑ c' ∈ Finset.univ.filter (fun c' => a c' = j), B3 c c' = B1 (a c) j) (μ : ℝ) (x : ι → ℝ) :
    lap m3 μ B3 *ᵥ pull a m1 m3 x = fun c => (lap m1 μ B1 *ᵥ x) (a c) := by
  funext c
  rw [lap_mulVec_apply, lap_mulVec_apply]
  have h1 : ∀ c', pull a m1 m3 x c' / m3 c' = x (a c') / m1 (a c') := fun c' => by
    rw [pull_apply]; field_simp [hm3 c']
  simp only [h1]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun c' => B3 c c' * (x j / m1 j)) (fun c' hc => by
    rw [(Finset.mem_filter.mp hc).2]), ← Finset.sum_mul, hH c j]

/-- **The form pulls back with the two scalings `ψ²` (on `J`) and `ψ` (on `Lap`).** -/
theorem formC_pull {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} {B1 : Matrix ι ι ℝ} {B3 : Matrix κ κ ℝ} (ψ : ℝ)
    (hm1 : ∀ j, m1 j ≠ 0) (hm3 : ∀ c, m3 c ≠ 0)
    (hfib : ∀ j, ∑ c ∈ Finset.univ.filter (fun c => a c = j), m3 c = ψ * m1 j)
    (hH : ∀ c j, ∑ c' ∈ Finset.univ.filter (fun c' => a c' = j), B3 c c' = B1 (a c) j) (c μ : ℝ) (x y : ι → ℝ) :
    formC c μ m3 B3 (pull a m1 m3 x) (pull a m1 m3 y) = ψ * formC (c * ψ) μ m1 B1 x y := by
  rw [formC_apply, formC_apply, lap_pull hm3 hH]
  have hs : ∀ z : ι → ℝ, ∑ k, pull a m1 m3 z k = ψ * ∑ j, z j := fun z => by
    have h := sum_pull ψ hfib (fun j => z j / m1 j)
    have l : ∀ k, pull a m1 m3 z k = m3 k * (z (a k) / m1 (a k)) := fun k => by rw [pull_apply]; ring
    have r : ∀ j, m1 j * (z j / m1 j) = z j := fun j => by field_simp [hm1 j]
    simp only [l, r] at h ⊢; exact h
  have hd : pull a m1 m3 x ⬝ᵥ (fun k => (lap m1 μ B1 *ᵥ y) (a k)) = ψ * (x ⬝ᵥ (lap m1 μ B1 *ᵥ y)) := by
    have h := sum_pull ψ hfib (fun j => x j / m1 j * (lap m1 μ B1 *ᵥ y) j)
    have l : ∀ k, pull a m1 m3 x k * (lap m1 μ B1 *ᵥ y) (a k)
        = m3 k * (x (a k) / m1 (a k) * (lap m1 μ B1 *ᵥ y) (a k)) := fun k => by rw [pull_apply]; ring
    have r : ∀ j, m1 j * (x j / m1 j * (lap m1 μ B1 *ᵥ y) j) = x j * (lap m1 μ B1 *ᵥ y) j := fun j => by
      field_simp [hm1 j]
    simp only [dotProduct, l, r] at h ⊢; exact h
  rw [hs, hs, hd]; ring

/-- **`T` commutes with the pullback** (`T = Bᵀ` on mass-weighted vectors). -/
theorem pull_hecke {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} {B1 : Matrix ι ι ℝ} {B3 : Matrix κ κ ℝ}
    (hm1 : ∀ j, m1 j ≠ 0) (hm3 : ∀ c, m3 c ≠ 0)
    (hH : ∀ c j, ∑ c' ∈ Finset.univ.filter (fun c' => a c' = j), B3 c c' = B1 (a c) j)
    (hsa1 : ∀ i j, m1 i * B1 i j = m1 j * B1 j i) (hsa3 : ∀ c d, m3 c * B3 c d = m3 d * B3 d c) (x : ι → ℝ) :
    pull a m1 m3 (B1ᵀ *ᵥ x) = B3ᵀ *ᵥ pull a m1 m3 x := by
  funext c
  simp only [pull_apply, mulVec, dotProduct, Matrix.transpose_apply]
  have e3 : ∀ d, B3 d c * (m3 d / m1 (a d) * x (a d)) = m3 c * (B3 c d * (x (a d) / m1 (a d))) := fun d => by
    have := hsa3 c d
    field_simp [hm1 (a d), hm3 d]
    linear_combination (x (a d)) * this.symm
  have e1 : ∀ j, B1 j (a c) * x j = m1 (a c) * (B1 (a c) j * (x j / m1 j)) := fun j => by
    have := hsa1 (a c) j
    field_simp [hm1 j]
    linear_combination (x j) * this.symm
  simp only [e3, e1, ← Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ a (fun d => B3 c d * (x (a d) / m1 (a d)))]
  have : ∀ j, ∑ d ∈ Finset.univ.filter (fun d => a d = j), B3 c d * (x (a d) / m1 (a d)) =
      B1 (a c) j * (x j / m1 j) := fun j => by
    rw [Finset.sum_congr rfl (g := fun d => B3 c d * (x j / m1 j)) (fun d hd => by
      rw [(Finset.mem_filter.mp hd).2]), ← Finset.sum_mul, hH c j]
  simp only [this]
  field_simp [hm1 (a c)]

end General

/-- **Fricke commutes with the pullback** when `a` intertwines the involutions and the masses are invariant. -/
theorem pull_fricke {ι κ : Type} {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} {f1 : ι → ι} {f3 : κ → κ}
    (hfr : ∀ c, a (f3 c) = f1 (a c)) (hm3 : ∀ c, m3 (f3 c) = m3 c) (hm1 : ∀ j, m1 (f1 j) = m1 j) (x : ι → ℝ) :
    pull a m1 m3 (fun j => x (f1 j)) = fun c => pull a m1 m3 x (f3 c) := by
  funext c; simp only [pull_apply, hfr, hm3, hm1]

/-! ## A cascade level with the `c`-scaled form -/

end RH.Plans.FillM8.Deg501

namespace RH.EsTower.LevelData

open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

/-- The `c`-scaled kernel `c J − Lap`. -/
noncomputable def KC (c : ℝ) : Matrix ι ι ℝ := c • Jm - lap L.m L.μ (L.B L.ℓ₀)

theorem KC_eq (c : ℝ) (i j : ι) : L.KC c i j = L.K i j + (c - 1) := by
  simp only [KC, K, Matrix.sub_apply, Matrix.smul_apply, Jm, Matrix.of_apply, smul_eq_mul, mul_one]; ring

theorem KC_symm (c : ℝ) (i j : ι) : L.KC c i j = L.KC c j i := by rw [KC_eq, KC_eq, L.K_symm]

theorem KC_fr (c : ℝ) (i j : ι) : L.KC c (L.fr i) (L.fr j) = L.KC c i j := by rw [KC_eq, KC_eq, L.K_fr]

theorem BKC (c : ℝ) (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) : L.B ℓ * L.KC c = L.KC c * (L.B ℓ)ᵀ := by
  have hJ : L.B ℓ * Jm = Jm * (L.B ℓ)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Jm, Matrix.of_apply, mul_one, one_mul, Matrix.transpose_apply]
    rw [L.facts.rowSum ℓ hℓ i, L.facts.rowSum ℓ hℓ j]
  have hK := L.BK ℓ hℓ
  have hE : L.KC c = L.K + (c - 1) • Jm := by
    ext i j; rw [KC_eq]; simp [Jm, Matrix.add_apply, Matrix.smul_apply]
  rw [hE, Matrix.mul_add, Matrix.add_mul, hK, Matrix.mul_smul, Matrix.smul_mul, hJ]

theorem KC_form (c : ℝ) (x y : ι → ℝ) :
    Matrix.toBilin' (L.KC c) x y = RH.Plans.FillM8.Deg501.formC c L.μ L.m (L.B L.ℓ₀) x y := rfl

/-- **The cascade level with the `c`-scaled Hodge form** `c J − Lap` (`c > 0`): same space, photon, Fricke and Hecke as
`toCascadeLevel` (which is `c = 1`); `HodgeHyp` by the same Perron–Frobenius argument. -/
noncomputable def toCascadeLevelC [Nonempty ι] (c : ℝ) (hc : 0 < c) : CascadeLevel where
  V := ι → ℝ
  B := Matrix.toBilin' (L.KC c)
  H := L.m
  F := LinearMap.funLeft ℝ ℝ L.fr
  T := fun ℓ => Matrix.toLin' (L.B ℓ)ᵀ
  level := L.q
  level_prime := L.facts.q_prime
  primes := L.primes
  primes_prime := L.facts.primes_prime
  symm := fun a b => by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']; exact bil_swap (L.KC c) (L.KC_symm c) a b
  pos := by
    rw [KC_form, RH.Plans.FillM8.Deg501.formC_apply, lap_mulVec_m L.m L.facts.m_pos _ L.μ L.rowSum0,
      dotProduct_zero, sub_zero]
    exact mul_pos hc (mul_pos L.sum_m_pos L.sum_m_pos)
  hodge := fun D hD => by
    rw [KC_form, RH.Plans.FillM8.Deg501.formC_apply, lap_mulVec_m L.m L.facts.m_pos _ L.μ L.rowSum0,
      dotProduct_zero, sub_zero] at hD
    have hs : ∑ i, D i = 0 := by
      rcases mul_eq_zero.mp hD with h | h
      · exact absurd h hc.ne'
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h L.sum_m_pos.ne'
    rw [KC_form, RH.Plans.FillM8.Deg501.formC_apply, hs]
    have := lap_psd L.m L.facts.m_pos (L.B L.ℓ₀) L.μ (L.facts.nonneg L.ℓ₀ L.ℓ₀_mem) L.rowSum0
      (L.facts.selfAdj L.ℓ₀ L.ℓ₀_mem) D
    simp only [zero_mul, mul_zero, zero_sub]
    linarith
  F_invol := fun v => by ext i; simp [LinearMap.funLeft_apply, L.fr_invol i]
  F_isom := fun a b => by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    exact bil_perm L.fr L.fr_invol (L.KC c) (L.KC_fr c) a b
  F_H := by ext i; simp [LinearMap.funLeft_apply, L.m_fr i]
  T_selfAdj := fun ℓ hℓ a b => by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    simp only [Matrix.toLin'_apply]
    have e1 : ((L.B ℓ)ᵀ *ᵥ a) ⬝ᵥ (L.KC c *ᵥ b) = a ⬝ᵥ ((L.B ℓ * L.KC c) *ᵥ b) := by
      rw [Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
    have e2 : a ⬝ᵥ (L.KC c *ᵥ ((L.B ℓ)ᵀ *ᵥ b)) = a ⬝ᵥ ((L.KC c * (L.B ℓ)ᵀ) *ᵥ b) := by
      rw [Matrix.mulVec_mulVec]
    rw [e1, e2, L.BKC c ℓ hℓ]
  T_F := L.toCascadeLevel.T_F
  T_H := L.toCascadeLevel.T_H

end RH.EsTower.LevelData

namespace RH.Plans.FillM8.Deg501

open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.Plans.FillM8
