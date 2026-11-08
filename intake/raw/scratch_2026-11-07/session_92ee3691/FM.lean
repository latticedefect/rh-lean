import Mathlib

/-!
# The fibre-mass formula for the forgetful map of double-coset spaces (2026-11-06)

Tom: "Fibre masses". For a group `G`, a subgroup `Γ` (FLT: the global units, acting on the left) and subgroups `U' ≤ U`
(FLT: the stabilisers of an Eichler order and of a maximal order), the forgetful map
`Γ \ G / U' → Γ \ G / U` has, over the class of `x`, the fibre `Hx \ (U / U')` with `Hx = Γ ∩ x U x⁻¹` acting through
`h ↦ x⁻¹ h x` (`toFibre`, constant on orbits `toFibre_orbit`, separating them `toFibre_inj`, onto the fibre
`toFibre_surj`), the stabiliser of `[u]` having the size of `Γ ∩ (x u) U' (x u)⁻¹` (`card_stab`). With the mass formula
of a finite action (`sum_inv_card_stabilizer`) this gives **`fibre_mass`**:
`Σ_{classes above [x]} 1/|Γ ∩ g U' g⁻¹| = [U : U'] / |Γ ∩ x U x⁻¹|`. Pure group theory; no data. FLT's `ClassSet U` is
`DoubleCoset.Quotient Γ U` for `Γ` the diagonal units, so this applies to it directly. Open: identifying
`|Γ ∩ x U x⁻¹| / 2` with FLT's `classWeight` (the units of the conjugated order), which needs the local box theory.
Intake (not built). Pure trio.
-/

namespace RH.FLTLaws

/-- **The mass formula for a finite group action**: `Σ_{orbits} 1/|Stab| = |X| / |H|`. -/
theorem sum_inv_card_stabilizer (H X : Type*) [Group H] [MulAction H X] [Fintype H] [Fintype X]
    [Fintype (Quotient (MulAction.orbitRel H X))] [∀ x : X, Fintype (MulAction.stabilizer H x)] :
    ∑ ω : Quotient (MulAction.orbitRel H X), (1 : ℚ) / Fintype.card (MulAction.stabilizer H ω.out)
      = Fintype.card X / Fintype.card H := by
  have hH : (0 : ℚ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  rw [MulAction.card_eq_sum_card_group_div_card_stabilizer H X, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hd : Fintype.card (MulAction.stabilizer H ω.out) ∣ Fintype.card H := by
    have := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer H ω.out)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  have hs : (0 : ℚ) < Fintype.card (MulAction.stabilizer H ω.out) := by exact_mod_cast Fintype.card_pos
  rw [Nat.cast_div hd hs.ne']
  field_simp

variable {G : Type*} [Group G] (Γ U' U : Subgroup G) (x : G)

/-- The stabiliser of the class of `x` at level `U`: `Γ ∩ x U x⁻¹`. -/
def Hx : Subgroup G := Γ ⊓ U.map (MulAut.conj x).toMonoidHom

theorem conj_mem {x h : G} (hh : h ∈ U.map (MulAut.conj x).toMonoidHom) : x⁻¹ * h * x ∈ U := by
  obtain ⟨u, hu, rfl⟩ := hh
  simpa [MulAut.conj_apply, mul_assoc] using hu

/-- `h ↦ x⁻¹ h x`, from `Hx` into `U`. -/
def φx : Hx Γ U x →* U where
  toFun h := ⟨x⁻¹ * h * x, conj_mem U h.2.2⟩
  map_one' := by ext; simp
  map_mul' h k := by ext; simp [mul_assoc]

instance : MulAction (Hx Γ U x) (U ⧸ U'.subgroupOf U) := MulAction.compHom _ (φx Γ U x)

theorem smul_def (g : Hx Γ U x) (c : U ⧸ U'.subgroupOf U) : g • c = φx Γ U x g • c := rfl

/-- `[u] ↦ Γ x u U'`, from `U / U'` to the level-`U'` classes. -/
def toFibre : U ⧸ U'.subgroupOf U → DoubleCoset.Quotient (Γ : Set G) (U' : Set G) :=
  Quotient.lift (fun u : U => DoubleCoset.mk Γ U' (x * u)) (fun u v h => by
    have h' : u⁻¹ * v ∈ U'.subgroupOf U := QuotientGroup.leftRel_apply.mp h
    rw [DoubleCoset.eq]
    refine ⟨1, one_mem _, (u : G)⁻¹ * v, h', ?_⟩
    simp [mul_assoc])

theorem toFibre_mk (u : U) : toFibre Γ U' U x (u : U ⧸ U'.subgroupOf U) = DoubleCoset.mk Γ U' (x * u) := rfl

/-- `toFibre` is constant on `Hx`-orbits. -/
theorem toFibre_orbit (h : Hx Γ U x) (c : U ⧸ U'.subgroupOf U) :
    toFibre Γ U' U x (h • c) = toFibre Γ U' U x c := by
  induction c using QuotientGroup.induction_on with
  | H u =>
    show DoubleCoset.mk Γ U' (x * ((φx Γ U x h * u : U) : G)) = DoubleCoset.mk Γ U' (x * u)
    rw [DoubleCoset.eq]
    refine ⟨(h : G)⁻¹, inv_mem h.2.1, 1, one_mem _, ?_⟩
    simp [φx, mul_assoc]

/-- `toFibre` separates `Hx`-orbits. -/
theorem toFibre_inj (hUU : U' ≤ U) (u1 u2 : U) (h : toFibre Γ U' U x u1 = toFibre Γ U' U x u2) :
    ∃ g : Hx Γ U x, g • (u1 : U ⧸ U'.subgroupOf U) = u2 := by
  rw [toFibre_mk, toFibre_mk, DoubleCoset.eq] at h
  obtain ⟨γ, hγ, k, hk, he⟩ := h
  have hkU : k ∈ U := hUU hk
  have hγ' : γ = x * ((u2 : G) * k⁻¹ * (u1 : G)⁻¹) * x⁻¹ := by
    calc γ = (γ * (x * u1) * k) * k⁻¹ * (u1 : G)⁻¹ * x⁻¹ := by group
      _ = x * ((u2 : G) * k⁻¹ * (u1 : G)⁻¹) * x⁻¹ := by rw [← he]; group
  have hmemU : (u2 : G) * k⁻¹ * (u1 : G)⁻¹ ∈ U :=
    mul_mem (mul_mem u2.2 (inv_mem hkU)) (inv_mem u1.2)
  refine ⟨⟨γ, hγ, ⟨_, hmemU, by simp [MulAut.conj_apply, hγ']⟩⟩, ?_⟩
  show ((φx Γ U x _ * u1 : U) : U ⧸ U'.subgroupOf U) = u2
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have : ((φx Γ U x ⟨γ, hγ, ⟨_, hmemU, by simp [MulAut.conj_apply, hγ']⟩⟩ * u1 : U) : G) = u2 * k⁻¹ := by
    simp [φx, hγ', mul_assoc]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this ⊢
  rw [this]; simpa [mul_assoc] using hk

/-- `toFibre` reaches every level-`U'` class lying over the class of `x`. -/
theorem toFibre_surj (g : G) (hg : DoubleCoset.mk Γ U g = DoubleCoset.mk Γ U x) :
    ∃ u : U, toFibre Γ U' U x u = DoubleCoset.mk Γ U' g := by
  obtain ⟨γ, hγ, u, hu, he⟩ := (DoubleCoset.eq _ _ _ _).mp hg.symm
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [toFibre_mk, DoubleCoset.eq]
  exact ⟨γ, hγ, 1, one_mem _, by rw [he]; simp [mul_assoc]⟩

/-- **The stabiliser of `[u]` is `Γ ∩ (x u) U' (x u)⁻¹`.** -/
theorem mem_stab_iff (u : U) (g : Hx Γ U x) :
    g • (u : U ⧸ U'.subgroupOf U) = u ↔ (g : G) ∈ U'.map (MulAut.conj (x * u)).toMonoidHom := by
  rw [smul_def]
  show ((φx Γ U x g * u : U) : U ⧸ U'.subgroupOf U) = u ↔ _
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, φx, MonoidHom.coe_mk, OneHom.coe_mk]
  constructor
  · intro h
    refine ⟨((u : G)⁻¹ * (x⁻¹ * g * x * u))⁻¹⁻¹, ?_, ?_⟩
    · simpa [mul_assoc] using inv_mem h
    · simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨k, hk, hkg⟩
    have : (g : G) = x * u * k * (u : G)⁻¹ * x⁻¹ := by rw [← hkg]; simp [MulAut.conj_apply, mul_assoc]
    rw [this]
    simpa [mul_assoc] using inv_mem hk

theorem card_stab (hUU : U' ≤ U) (u : U) :
    Nat.card (MulAction.stabilizer (Hx Γ U x) (u : U ⧸ U'.subgroupOf U)) =
      Nat.card (Γ ⊓ U'.map (MulAut.conj (x * u)).toMonoidHom : Subgroup G) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1.1, g.1.2.1, (mem_stab_iff Γ U' U x u g.1).mp g.2⟩
      invFun := fun g => ⟨⟨g.1, g.2.1, ?_⟩, ?_⟩
      left_inv := fun g => rfl
      right_inv := fun g => rfl }
  · obtain ⟨k, hk, hkg⟩ := g.2.2
    refine ⟨u * k * (u : G)⁻¹, mul_mem (mul_mem u.2 (hUU hk)) (inv_mem u.2), ?_⟩
    rw [← hkg]; simp [MulAut.conj_apply, mul_assoc]
  · exact (mem_stab_iff Γ U' U x u _).mpr g.2.2

/-- **The fibre-mass formula.** Over the class of `x`, the level-`U'` classes are the `Hx`-orbits on `U / U'`
(`toFibre_orbit`, `toFibre_inj`, `toFibre_surj`), and the reciprocal stabiliser sizes `|Γ ∩ g U' g⁻¹|` (at the
representative `g = x u` of each orbit) sum to `[U : U'] / |Γ ∩ x U x⁻¹|`. -/
theorem fibre_mass (hUU : U' ≤ U) [Fintype (Hx Γ U x)] [Fintype (U ⧸ U'.subgroupOf U)]
    [Fintype (Quotient (MulAction.orbitRel (Hx Γ U x) (U ⧸ U'.subgroupOf U)))]
    [∀ c : U ⧸ U'.subgroupOf U, Fintype (MulAction.stabilizer (Hx Γ U x) c)] :
    ∑ ω : Quotient (MulAction.orbitRel (Hx Γ U x) (U ⧸ U'.subgroupOf U)),
        (1 : ℚ) / Nat.card (Γ ⊓ U'.map (MulAut.conj (x * (ω.out.out : U))).toMonoidHom : Subgroup G)
      = Nat.card (U ⧸ U'.subgroupOf U) / Nat.card (Hx Γ U x) := by
  have key := sum_inv_card_stabilizer (Hx Γ U x) (U ⧸ U'.subgroupOf U)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← key]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hq : ((ω.out.out : U) : U ⧸ U'.subgroupOf U) = ω.out := QuotientGroup.out_eq' _
  rw [← card_stab Γ U' U x hUU, hq, Nat.card_eq_fintype_card]

end RH.FLTLaws

#print axioms RH.FLTLaws.fibre_mass
#print axioms RH.FLTLaws.toFibre_inj
#print axioms RH.FLTLaws.toFibre_surj
#print axioms RH.FLTLaws.toFibre_orbit
#print axioms RH.FLTLaws.card_stab
#print axioms RH.FLTLaws.sum_inv_card_stabilizer
