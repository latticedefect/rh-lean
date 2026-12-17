import Plans.Nov17.LatticeClasses
import Plans.Nov21.HconvCore

/-!
# TowerDoors: the tower doors on a tower of half-step families (the icosian Iwasawa tower)

Tom, 2026-11-21: "we want to move away from finite towers and more to Iwasawa ones", "Yes, wire it" (the tower doors rewritten
on the icosian levels; `iwasawa_node/NOTES.md`: "Not done: … the Brandt latch doors rewritten on Hida's tower of icosian
levels 𝔭ⁿ").

The record's tower doors (`RH.BrandtLatch.riemannHypothesis_of_pencil_limit`, `RH.FLTRamanujan.Levels.rh_of_flt_deficit_limit`)
run along rational Brandt levels. What they use of a level is only this: a finite set of classes with positive masses, the
`q + 1` half-steps of each class at one prime `q`, symmetric for the masses, and the bound of Ramanujan for that walk
(`YangMills.HalfStepFamily`, `HalfStepFamily.Ramanujan`). The icosian Eichler orders of level `𝔭ⁿ` over `ℤ[φ]`, with the
half-steps the ideals of norm `q` above a split prime, are such families; for them the bound of Ramanujan is the
Ramanujan–Petersson bound for Hilbert modular forms of parallel weight 2 over `ℚ(√5)` (Blasius), not in Lean: an input here.

* `familyPencil`, `familyPencil_nonneg`: the pencil `4q Σ m u² − Σ m (Σ count·u)²` of a family, nonnegative on the vectors
  with `Σ m u = 0` under the bound of Ramanujan.
* `Tower q`: a tower of families at one prime `q`, page `n` on its own classes, each with the bound of Ramanujan.
* `riemannHypothesis_of_tower`: maps from pole-free windows to mass-zero vectors on the pages whose pencils converge to `ζ`'s
  deficit at `q` give RH (onto the record's `riemannHypothesis_of_deficit_limit`).
* `deficitLimit_of_tower`, `tower_input_iff_rh`: the tower door's input is a `DeficitLimit q`, so by
  `RH.HconvCore.hconv_iff_rh` it is exactly as strong as RH; the tower changes which pages carry the limit, not what the
  limit must be.
* `IcosianIwasawa q`: a tower whose page `n` is the icosian level `𝔭ⁿ⁺¹` (the norm `N𝔭`, the degeneracy maps
  `page (n + 1) → page n` sending each class to the class of its order, the masses over a class adding up to `N𝔭` times its
  mass); `IcosianIwasawa.totalMass_eq`: the pages' total mass is `N𝔭ⁿ` times that of page 0; and
  `riemannHypothesis_of_icosian_tower`.

On the proof path: the tower doors on the icosian Iwasawa tower; open input the convergence `hconv` along it.
-/

set_option autoImplicit false
noncomputable section

namespace RH.TowerDoors

open YangMills Filter Topology RH.Thesis RH.BrandtLatch

/-! ## The pencil of a half-step family -/

/-- The pencil of a family at its prime `q`: `4q Σ m_i u_i² − Σ m_i (Σ_j count i j · u_j)²`. On the proof path it is the
level's side of the deficit door, the finite counterpart of `ζ`'s deficit `4q·W(v) − W(T_q v)`. -/
def familyPencil {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (u : ι → ℝ) : ℝ :=
  4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2 - ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2

/-- Under the bound of Ramanujan the pencil is nonnegative on the vectors of mass zero. -/
theorem familyPencil_nonneg {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (hram : F.Ramanujan) (u : ι → ℝ)
    (hu : ∑ i, F.mass i * u i = 0) : 0 ≤ familyPencil F u := by
  unfold familyPencil
  linarith [hram u hu]

/-! ## A tower of families -/

/-- A tower of half-step families at one prime `q`: page `n` is a family on its own finite set of classes, with the bound
of Ramanujan. On the proof path: the levels of a tower door, rational Brandt levels or the icosian levels `𝔭ⁿ`. -/
structure Tower (q : ℕ) where
  ι : ℕ → Type
  fin : ∀ n, Fintype (ι n)
  page : ∀ n, @HalfStepFamily (ι n) (fin n)
  page_q : ∀ n, (page n).q = q
  ramanujan : ∀ n, (page n).Ramanujan

attribute [instance] Tower.fin

/-- **Door: the tower door on any tower of families.** Maps `Φ n y` from windows to the pages, sending pole-free windows to
vectors of mass zero, whose pencils at `q` converge to `ζ`'s deficit at `q` on every pole-free window `v` with `T_q v` a
window: RH. On the proof path: the record's `riemannHypothesis_of_deficit_limit` with its forms the pages' pencils. -/
theorem riemannHypothesis_of_tower {q : ℕ} (hq : q.Prime) (T : Tower q) (Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ)
    (hcusp : ∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v))) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_deficit_limit hq (fun n y v => familyPencil (T.page n) (Φ n y v))
    (fun n y v hy hv _ hm => familyPencil_nonneg _ (T.ramanujan n) _ (hcusp n y v hy hv hm)) hconv

/-- The tower door's input is a `DeficitLimit q` (`RH.HconvCore`). -/
theorem deficitLimit_of_tower {q : ℕ} (T : Tower q) (Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ)
    (hcusp : ∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v))) :
    RH.HconvCore.DeficitLimit q :=
  ⟨fun n y v => familyPencil (T.page n) (Φ n y v),
    fun n y v hy hv _ hm => familyPencil_nonneg _ (T.ramanujan n) _ (hcusp n y v hy hv hm), hconv⟩

/-- **The tower's input is as strong as RH and no stronger.** If some tower at the prime `q` carries maps meeting the door's
conditions, RH holds; and RH is equivalent to the existence of nonnegative forms converging to `ζ`'s deficit
(`RH.HconvCore.hconv_iff_rh`). So the tower changes which pages carry the limit, not what the limit must be. -/
theorem tower_input_iff_rh {q : ℕ} (hq : q.Prime) :
    (∃ (T : Tower q) (Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ),
      (∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0) ∧
      (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
        Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v)))) →
      RH.HconvCore.DeficitLimit q ∧ _root_.RiemannHypothesis := by
  rintro ⟨T, Φ, hcusp, hconv⟩
  exact ⟨deficitLimit_of_tower T Φ hcusp hconv, riemannHypothesis_of_tower hq T Φ hcusp hconv⟩

/-! ## The icosian Iwasawa tower -/

open Classical in
/-- **The icosian Iwasawa tower at the prime `q`.** Page `n` is the icosian level `𝔭ⁿ⁺¹`: a tower of families at `q` (the
classes of the icosian Eichler orders of level `𝔭ⁿ⁺¹` in the quaternion algebra over `ℚ(√5)` ramified at the two infinite
places, the half-steps the ideals of norm `q` above a split prime, the masses `1/|units|`), with the norm `N𝔭`, and the
degeneracy maps `down n : page (n + 1) → page n` sending each class to the class of its order of level `𝔭ⁿ⁺¹`. Between
levels `𝔭ᵏ` and `𝔭ᵏ⁺¹` with `k ≥ 1` an Eichler order has `N𝔭` suborders, so the masses over a class add up to `N𝔭` times its
mass (from the maximal order to level `𝔭` it would be `N𝔭 + 1`, which is why page 0 is level `𝔭`). On the proof path: the
levels of the tower door along one prime of `ℤ[φ]`, in place of the rational levels. -/
structure IcosianIwasawa (q : ℕ) extends Tower q where
  normP : ℕ
  normP_gt : 1 < normP
  down : ∀ n, ι (n + 1) → ι n
  /-- The masses of the classes over one class of page `n` add up to its mass times `N𝔭`. -/
  mass_down : ∀ n (i : ι n), ∑ j ∈ Finset.univ.filter (fun j => down n j = i), (page (n + 1)).mass j =
    (normP : ℝ) * (page n).mass i

/-- The total mass of page `n`. -/
def IcosianIwasawa.totalMass {q : ℕ} (T : IcosianIwasawa q) (n : ℕ) : ℝ := ∑ i, (T.page n).mass i

open Classical in
/-- **The pages' mass grows as a power of `N𝔭`.** From the degeneracy maps: the total mass of page `n` is `N𝔭ⁿ` times that
of page 0. On the proof path: the Iwasawa growth of the tower's size, the part of the tower that is one structure. -/
theorem IcosianIwasawa.totalMass_eq {q : ℕ} (T : IcosianIwasawa q) (n : ℕ) :
    T.totalMass n = (T.normP : ℝ) ^ n * T.totalMass 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : T.totalMass (k + 1) = (T.normP : ℝ) * T.totalMass k := by
      unfold IcosianIwasawa.totalMass
      rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := T.down k) (fun j _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun i _ => T.mass_down k i
    rw [h, ih]
    ring

/-- **Door: the tower door on the icosian Iwasawa tower.** As `riemannHypothesis_of_tower`, along the icosian levels `𝔭ⁿ⁺¹`. -/
theorem riemannHypothesis_of_icosian_tower {q : ℕ} (hq : q.Prime) (T : IcosianIwasawa q)
    (Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ)
    (hcusp : ∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v))) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_tower hq T.toTower Φ hcusp hconv

end RH.TowerDoors
