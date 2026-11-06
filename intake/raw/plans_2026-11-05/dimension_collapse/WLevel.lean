import Definitions.Def_RH_CascadeBridge
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_CascadeBridge_window_rank_bound
import Theorems.Thm_RH_E8Hodge_lattice_hodgeHyp

/-!
# The weight-`k` cascade level, and the `E₈` rung (2026-11-05)

Tom: "Generalise the level". The frozen `CascadeLevel` is the weight-2 Brandt shape: a prime level and photon Hecke
eigenvalue `p + 1 = σ₁(p)`. The `E₈` rung is level 1 (unimodular) and weight 4 (theta series `E₄`, `r_{E₈} = 240 σ₃`),
so it does not fit. `WLevel` keeps every Hodge/Fricke/Hecke field and frees two: the level is any `N ≥ 1` (Hecke primes
are those not dividing it) and the photon eigenvalue is `σ_{k−1}(p) = 1 + p^{k−1}` at weight `k`.

* `CascadeLevel.toW`: every frozen level is a weight-2 `WLevel` (so `level167` is one: `level167W`).
* `e8Rung`: the `E₈` rung as a weight-4, level-1 `WLevel`. `V = ℝ^{U ⊕ E₈}`, `B = U ⊕ E₈(−1)` (the sealed rank-10 model
  `latB`), photon `H = e + f` with `B(H, H) = 2`; the Hodge hypothesis is the sealed `lattice_hodgeHyp` (signature
  `(1, 9)`), not assumed. Fricke is the identity (level 1). Hecke: `T p = σ₃(p) · id` for every prime `p`.
* `WCascade`: `DimCascade` over `WLevel`s, with the `E₈` model at rung 0 (`d = 8`) and the level-167 model at rung 3
  (`d = 32`). `rh_of_wCascade` (it gives Mathlib RH through the hub), `wRung_rank_bound`.

Straight: `T p = σ₃(p) · id` is the whole Hecke datum of the `E₈` rung. The `E₈` genus is a single class, so its Hecke
module is one line on which `T_p` is `σ₃(p)`; the scalar on all of `V` is a choice and puts no constraint on `B`. In
`WCascade` the window side keeps the weight-2 `heckeW` (as in `CascadeBridge`), so at the `E₈` rung `U_T` asks
`U(heckeW p g) = σ₃(p) U g`; whether a weight-2 Weil window can be intertwined with a weight-4 eigenvalue is not settled
here. The open construction is unchanged: the rungs `k = 1, 2` (D16⁺, Leech) and the linear window maps `U`.
Intake (not built). Pure trio.
-/

set_option linter.dupNamespace false

namespace RH.WLevel

open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- **A weight-`k` level of the cascade**: a finite natural Hodge model (photon `H` with `B(H, H) > 0`, Hodge
hypothesis), Fricke `F` (a `B`-isometric involution fixing `H`), and Hecke operators `T p` for `p ∈ primes` (primes not
dividing the level), `B`-self-adjoint, commuting with `F`, with photon eigenvalue `σ_{k−1}(p) = 1 + p^{k−1}`. -/
structure WLevel where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℝ V]
  B : LinearMap.BilinForm ℝ V
  H : V
  F : V →ₗ[ℝ] V
  T : ℕ → V →ₗ[ℝ] V
  weight : ℕ
  level : ℕ
  level_pos : 0 < level
  primes : Set ℕ
  primes_prime : ∀ p ∈ primes, p.Prime ∧ ¬ p ∣ level
  symm : ∀ a b, B a b = B b a
  pos : 0 < B H H
  hodge : HodgeHyp B H
  F_invol : ∀ v, F (F v) = v
  F_isom : ∀ a b, B (F a) (F b) = B a b
  F_H : F H = H
  T_selfAdj : ∀ p ∈ primes, ∀ a b, B (T p a) b = B a (T p b)
  T_F : ∀ p ∈ primes, ∀ a, T p (F a) = F (T p a)
  T_H : ∀ p ∈ primes, T p H = (1 + (p : ℝ) ^ (weight - 1)) • H

attribute [instance] WLevel.acg WLevel.mod

/-- **Every frozen cascade level is a weight-2 level**: `σ₁(p) = 1 + p`, and a prime `p ≠ q` does not divide the
prime level `q`. -/
def _root_.RH.CascadeBridge.CascadeLevel.toW (L : CascadeLevel) : WLevel where
  V := L.V
  B := L.B
  H := L.H
  F := L.F
  T := L.T
  weight := 2
  level := L.level
  level_pos := L.level_prime.pos
  primes := L.primes
  primes_prime := fun p hp => ⟨(L.primes_prime p hp).1, fun hd =>
    (L.primes_prime p hp).2 ((Nat.prime_dvd_prime_iff_eq (L.primes_prime p hp).1 L.level_prime).mp hd)⟩
  symm := L.symm
  pos := L.pos
  hodge := L.hodge
  F_invol := L.F_invol
  F_isom := L.F_isom
  F_H := L.F_H
  T_selfAdj := L.T_selfAdj
  T_F := L.T_F
  T_H := fun p hp => by rw [L.T_H p hp]; norm_num [add_comm]

/-- The level-167 Brandt model as a weight-2 level. -/
noncomputable def level167W : WLevel := level167.toW

open RH.E8Hodge in
/-- **The `E₈` rung**: weight 4, level 1. `V = ℝ^{U ⊕ E₈}`, `B = U ⊕ E₈(−1)`, photon `H = e + f` (`B(H, H) = 2`), Hodge
hypothesis = the sealed `lattice_hodgeHyp`; Fricke = `id`; `T p = σ₃(p) · id = (1 + p³) · id` for every prime `p`. -/
noncomputable def e8Rung : WLevel where
  V := Idx → ℝ
  B := latB
  H := Hcls
  F := LinearMap.id
  T := fun p => ((1 : ℝ) + (p : ℝ) ^ 3) • LinearMap.id
  weight := 4
  level := 1
  level_pos := one_pos
  primes := {p | p.Prime}
  primes_prime := fun p hp => ⟨hp, fun hd => (hp : p.Prime).one_lt.ne' (Nat.dvd_one.mp hd)⟩
  symm := latB_symm
  pos := by rw [latB_H_H]; norm_num
  hodge := lattice_hodgeHyp
  F_invol := fun _ => rfl
  F_isom := fun _ _ => rfl
  F_H := rfl
  T_selfAdj := fun _ _ a b => by simp
  T_F := fun _ _ _ => rfl
  T_H := fun _ _ => rfl

/-- **The cascade over weight-`k` levels.** As `DimCascade` (rungs `k : ℕ` at `d = 8(k + 1)`, transition maps,
exhausting visible windows, linear `U` with `weilForm = −B(U g, U g)` and `U g ⟂ H`), with the `E₈` model at rung 0
(`d = 8`) and the level-167 model at rung 3 (`d = 32`). -/
structure WCascade where
  L : ℕ → WLevel
  e : ∀ {k j : ℕ}, k ≤ j → (L k).V →ₗ[ℝ] (L j).V
  e_id : ∀ {k : ℕ} (h : k ≤ k) (v : (L k).V), e h v = v
  e_comp : ∀ {k j l : ℕ} (h₁ : k ≤ j) (h₂ : j ≤ l) (v : (L k).V), e h₂ (e h₁ v) = e (h₁.trans h₂) v
  e_B : ∀ {k j : ℕ} (h : k ≤ j) (a b : (L k).V), (L j).B (e h a) (e h b) = (L k).B a b
  e_H : ∀ {k j : ℕ} (h : k ≤ j), e h (L k).H = (L j).H
  e_F : ∀ {k j : ℕ} (h : k ≤ j) (v : (L k).V), e h ((L k).F v) = (L j).F (e h v)
  e_T : ∀ {k j : ℕ} (h : k ≤ j) (p : ℕ), p ∈ (L k).primes → p ∈ (L j).primes →
    ∀ v : (L k).V, e h ((L k).T p v) = (L j).T p (e h v)
  eqE8 : ∃ φ : (L 0).V ≃ₗ[ℝ] e8Rung.V, (∀ a b, (L 0).B a b = e8Rung.B (φ a) (φ b)) ∧ φ (L 0).H = e8Rung.H
  eq167 : ∃ φ : (L 3).V ≃ₗ[ℝ] (Fin 15 → ℝ),
    (∀ a b, (L 3).B a b = L167.BH (φ a) (φ b)) ∧ φ (L 3).H = L167.massR
  vis : ℕ → ℝ → Submodule ℝ (ℝ → ℝ)
  vis_window : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g ∈ vis k x, IsWindow x g ∧ poleMoment g = 0
  vis_mono : ∀ {k j : ℕ}, k ≤ j → ∀ x, vis k x ≤ vis j x
  vis_exhaust : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ∃ k, g ∈ vis k x
  U : ∀ (k : ℕ) (x : ℝ), vis k x →ₗ[ℝ] (L k).V
  U_orth : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, (L k).B (U k x g) (L k).H = 0
  U_weil : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, weilForm x g = -((L k).B (U k x g) (U k x g))
  U_F : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, (L k).F (U k x g) = U k x g
  U_T : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ p ∈ (L k).primes, ∀ g h : vis k x,
    (h : ℝ → ℝ) = heckeW p g → U k x h = (L k).T p (U k x g)
  U_compat : ∀ {k j : ℕ} (h : k ≤ j) (x : ℝ) (g : vis k x),
    e h (U k x g) = U j x (Submodule.inclusion (vis_mono h x) g)

/-- **The weight-`k` cascade proves Mathlib's Riemann Hypothesis** (the Hodge hypothesis at the rung where the window
is visible gives `weilForm ≥ 0`, the photon-free positivity, equivalent through the hub to RH). -/
theorem rh_of_wCascade (C : WCascade) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  obtain ⟨k, hk⟩ := C.vis_exhaust x hx g hg hM
  have h := C.U_weil k x hx ⟨g, hk⟩
  have h2 := (C.L k).hodge (C.U k x ⟨g, hk⟩) (C.U_orth k x hx ⟨g, hk⟩)
  have h3 : weilForm x g = -((C.L k).B (C.U k x ⟨g, hk⟩) (C.U k x ⟨g, hk⟩)) := h
  linarith

/-- **A finite rung of dimension `n` sees at most `n − 1` independent Weil-positive photon-free windows.** At the
`E₈` rung (`dim = 10`): at most 9. -/
theorem wRung_rank_bound (C : WCascade) (k : ℕ) [FiniteDimensional ℝ (C.L k).V] {x : ℝ} (hx : 1 < x) {m : ℕ}
    (g : Fin m → ℝ → ℝ) (hg : ∀ i, g i ∈ C.vis k x)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ i, v i • g i)) :
    m + 1 ≤ Module.finrank ℝ (C.L k).V :=
  window_rank_bound (C.L k).B (C.L k).H (C.L k).pos (C.vis k x) (C.U k x) (C.U_weil k x hx) g hg hpd

end RH.WLevel
