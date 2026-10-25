import OAI.Bridge.LowPhotonTime

/-!
# What the photon share (ii) forces: OpenAI's low rows contain whole spans (2026-10-23)

`LowPhotonTime.photon_time_split` (ii) asks `Σ_c |⟪u_c, B⟫|² ≤ P^{−1/6} ‖B‖²` for every low row `B` (`IsLowRow`).
`IsLowRow` leaves the character `η`, the slots, the windows `W`, the scales `P` and `T, t` free. With one selected slot
(`K = 1`, `J = ∅`; `SelectedSlot J = univ \ J`) the row is `Σ_{b∈S₀} conj η(b) W(N b) e(−t log N b) R_b`, where
`R_b = lowMarkedInverseRow η S hS (b) T t` is OpenAI's marked inverse row. The window is free, so on a slot set with
distinct norms the coefficients are free:

* `isLowRow_oneSlot`, **`isLowRow_span`**: every `Σ_{b∈S₀} c_b R_b` is a low row (`N` injective on `S₀`,
  `η(b) ≠ 0` on `S₀`).
* `share_on_lowRowSpan`: so (ii) holds on the whole span `L_σ = span {R_b : b ∈ S₀}` in `ℓ²(rowSet)`.
* `photonSpan_inf_eq_bot`: a photon share `ε < 1` on a subspace `L` means the photon space meets `L` only in `0`
  (the photon space is a point of the Grassmannian transverse to `L`); `photon_card_add_finrank_le`:
  `r + dim L ≤ dim`.
* **`photon_split_forces`**: under (ii) at `P > 1`, `r + dim L_σ ≤ |rowSet|` for every `η, S₀, T, t, σ`.
  **`photon_split_trivial`**: if one `L_σ` is all of `ℓ²(rowSet)`, then `r = 0`, and (i) is OpenAI's Gram bound for
  every `Ã_σ` without `P^{1/6}`, i.e. the photon removes nothing.

Not here: `dim L_σ` itself. `R_b(m)` carries the row through `rowTwist _ gen 1 m`, the sextic symbol `(m/I)₆`.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical

namespace Bridge.LowPhotonRowSpan
open SevenEighths SevenEighths.ProbePhysical Bridge.LowPhotonTime Bridge.GramPhotonSplit Bridge.LowPhotonCauchy
open RayFourExpansion
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- OpenAI's marked inverse row at the principal ideal `(b)`. -/
abbrev markedRow (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (T t : ℝ) (b : O) :
    RayRing → O → ℂ :=
  lowMarkedInverseRow η S hS (Ideal.span {b}) T t

instance : Unique (SelectedSlot (∅ : Finset (Fin 1))) where
  default := ⟨0, by simp⟩
  uniq := fun _ => Subsingleton.elim _ _

/-! ## The low rows contain spans -/

/-- One selected slot (`K = 1`, `J = ∅`, scale `1`): `Σ_{b∈S₀} conj η(b) W(N b) e(−t log N b) R_b` is a low row. -/
theorem isLowRow_oneSlot (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (η : HeckeFamily.Character)
    (S0 : Finset O) (W : ℝ → ℂ) (T t : ℝ) :
    IsLowRow S hS (fun σ m => ∑ b ∈ S0, star (HeckeFamily.elementCoeff η b) *
      (W (elementNorm b) * FourierBridge.logPhase (-t) (Real.log (elementNorm b))) *
        markedRow η S hS T t b σ m) := by
  refine ⟨1, η, fun _ => S0, ∅, fun _ => W, fun _ => 1, T, t, ?_⟩
  funext σ m
  simp only [lowSelectedInverseRow, lowSelectedWeight, lowSelectedIdeal, Fintype.prod_unique, div_one,
    markedRow]
  rw [← Finset.sum_coe_sort S0]
  exact Fintype.sum_equiv (Equiv.funUnique (SelectedSlot (∅ : Finset (Fin 1))) ↥S0).symm _ _ (fun _ => rfl)

/-- **The low rows contain the span of the marked inverse rows**: for a slot set with distinct norms and `η ≠ 0` on
it, every `Σ_{b∈S₀} c_b R_b` is a low row (the window takes the value `c_b / (conj η(b) e(−t log N b))` at `N b`). -/
theorem isLowRow_span (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (η : HeckeFamily.Character)
    (S0 : Finset O) (hinj : Set.InjOn elementNorm (S0 : Set O))
    (hη : ∀ b ∈ S0, HeckeFamily.elementCoeff η b ≠ 0) (T t : ℝ) (c : O → ℂ) :
    IsLowRow S hS (fun σ m => ∑ b ∈ S0, c b * markedRow η S hS T t b σ m) := by
  set g := Function.invFunOn elementNorm (S0 : Set O)
  set W : ℝ → ℂ := fun r =>
    c (g r) / (star (HeckeFamily.elementCoeff η (g r)) * FourierBridge.logPhase (-t) (Real.log r))
  have h := isLowRow_oneSlot S hS η S0 W T t
  convert h using 1
  funext σ m
  refine Finset.sum_congr rfl fun b hb => ?_
  have hg : g (elementNorm b) = b := hinj.leftInvOn_invFunOn hb
  have hph : FourierBridge.logPhase (-t) (Real.log (elementNorm b)) ≠ 0 := Complex.exp_ne_zero _
  have hs : star (HeckeFamily.elementCoeff η b) ≠ 0 := star_ne_zero.mpr (hη b hb)
  simp only [W, hg]
  field_simp

/-! ## (ii) on the span -/

/-- OpenAI's low-row span in `ℓ²(R)` for one ray class: `span {R_b : b ∈ S₀}`. -/
def lowRowSpan (R : Finset O) (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (η : HeckeFamily.Character) (T t : ℝ)
    (S0 : Finset O) (σ : RayRing) : Submodule ℂ (EuclideanSpace ℂ R) :=
  Submodule.span ℂ (Set.range fun b : S0 => rowVec R (markedRow η S hS T t b) σ)

lemma rowVec_sum (R S0 : Finset O) (c : O → ℂ) (B : O → RayRing → O → ℂ) (σ : RayRing) :
    rowVec R (fun σ m => ∑ b ∈ S0, c b * B b σ m) σ = ∑ b ∈ S0, c b • rowVec R (B b) σ := by
  ext m
  simp [rowVec]

/-- **(ii) holds on the whole low-row span.** -/
theorem share_on_lowRowSpan (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (R : Finset O) {r : ℕ}
    (u : Fin r → EuclideanSpace ℂ R) (σ : RayRing) (ε : ℝ)
    (hii : ∀ B, IsLowRow S hS B → ∑ c, ‖⟪u c, rowVec R B σ⟫_ℂ‖ ^ 2 ≤ ε * ‖rowVec R B σ‖ ^ 2)
    (η : HeckeFamily.Character) (S0 : Finset O) (hinj : Set.InjOn elementNorm (S0 : Set O))
    (hη : ∀ b ∈ S0, HeckeFamily.elementCoeff η b ≠ 0) (T t : ℝ) :
    ∀ v ∈ lowRowSpan R S hS η T t S0 σ, ∑ c, ‖⟪u c, v⟫_ℂ‖ ^ 2 ≤ ε * ‖v‖ ^ 2 := by
  intro v hv
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  set c : O → ℂ := fun b => if h : b ∈ S0 then a ⟨b, h⟩ else 0
  have hsum : ∑ i : S0, a i • rowVec R (markedRow η S hS T t i) σ =
      rowVec R (fun σ m => ∑ b ∈ S0, c b * markedRow η S hS T t b σ m) σ := by
    rw [rowVec_sum, ← Finset.sum_coe_sort S0]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c, i.2]
  rw [hsum]
  exact hii _ (isLowRow_span S hS η S0 hinj hη T t c)

/-! ## What a share `ε < 1` on a subspace forces (Grassmannian transversality) -/

section Transverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma photon_eq_self_of_mem_span {r : ℕ} {u : Fin r → E} (hu : Orthonormal ℂ u) {v : E}
    (hv : v ∈ Submodule.span ℂ (Set.range u)) : photon u v = v := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  simp only [photon, hu.inner_right_fintype]

/-- A photon share `ε < 1` on `L` means the photon space meets `L` only in `0`. -/
theorem photonSpan_inf_eq_bot {r : ℕ} {u : Fin r → E} (hu : Orthonormal ℂ u) (L : Submodule ℂ E) {ε : ℝ}
    (hε : ε < 1) (hL : ∀ v ∈ L, ∑ c, ‖⟪u c, v⟫_ℂ‖ ^ 2 ≤ ε * ‖v‖ ^ 2) :
    Submodule.span ℂ (Set.range u) ⊓ L = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨hvu, hvL⟩ := Submodule.mem_inf.mp hv
  rw [Submodule.mem_bot]
  have hc := norm_sq_cusp hu v
  rw [photon_eq_self_of_mem_span hu hvu, sub_self, norm_zero] at hc
  have h := hL v hvL
  have hn : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn)

/-- **`r + dim L ≤ dim E`** for an orthonormal photon family with share `ε < 1` on `L`. -/
theorem photon_card_add_finrank_le [FiniteDimensional ℂ E] {r : ℕ} {u : Fin r → E} (hu : Orthonormal ℂ u)
    (L : Submodule ℂ E) {ε : ℝ} (hε : ε < 1) (hL : ∀ v ∈ L, ∑ c, ‖⟪u c, v⟫_ℂ‖ ^ 2 ≤ ε * ‖v‖ ^ 2) :
    r + Module.finrank ℂ L ≤ Module.finrank ℂ E := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (Set.range u)) L
  rw [photonSpan_inf_eq_bot hu L hε hL, finrank_bot, add_zero, finrank_span_eq_card hu.linearIndependent,
    Fintype.card_fin] at h
  rw [← h]
  exact Submodule.finrank_le _

lemma photon_fin_zero (u : Fin 0 → E) (A : E) : photon u A = 0 := by
  simp [photon]

end Transverse

/-! ## What (ii) forces on `photon_time_split`'s family -/

/-- **(ii) at `P > 1` forces `r + dim L_σ ≤ |rowSet|`** for every low-row span `L_σ`. -/
theorem photon_split_forces (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (R : Finset O) {r : ℕ}
    (u : RayRing → Fin r → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ)) {P : ℝ} (hP : 1 < P)
    (hii : ∀ B, IsLowRow S hS B → ∀ σ,
      ∑ c, ‖⟪u σ c, rowVec R B σ⟫_ℂ‖ ^ 2 ≤ P ^ (-(1 / 6 : ℝ)) * ‖rowVec R B σ‖ ^ 2)
    (η : HeckeFamily.Character) (S0 : Finset O) (hinj : Set.InjOn elementNorm (S0 : Set O))
    (hη : ∀ b ∈ S0, HeckeFamily.elementCoeff η b ≠ 0) (T t : ℝ) (σ : RayRing) :
    r + Module.finrank ℂ (lowRowSpan R S hS η T t S0 σ) ≤ R.card := by
  have hε : P ^ (-(1 / 6 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hP (by norm_num)
  have h := photon_card_add_finrank_le (hu σ) _ hε
    (share_on_lowRowSpan S hS R (u σ) σ _ (fun B hB => hii B hB σ) η S0 hinj hη T t)
  rwa [finrank_euclideanSpace, Fintype.card_coe] at h

/-- **If one low-row span is everything, the photon family is empty**, and (i) is OpenAI's Gram bound for every
`Ã_σ` with nothing removed. -/
theorem photon_split_trivial (S : Finset Id) (hS : ∀ p ∈ S, p.IsMaximal) (R : Finset O) {r : ℕ}
    (u : RayRing → Fin r → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ)) {P : ℝ} (hP : 1 < P)
    (hii : ∀ B, IsLowRow S hS B → ∀ σ,
      ∑ c, ‖⟪u σ c, rowVec R B σ⟫_ℂ‖ ^ 2 ≤ P ^ (-(1 / 6 : ℝ)) * ‖rowVec R B σ‖ ^ 2)
    (η : HeckeFamily.Character) (S0 : Finset O) (hinj : Set.InjOn elementNorm (S0 : Set O))
    (hη : ∀ b ∈ S0, HeckeFamily.elementCoeff η b ≠ 0) (T t : ℝ) (σ₀ : RayRing)
    (htop : lowRowSpan R S hS η T t S0 σ₀ = ⊤)
    (A : RayRing → EuclideanSpace ℂ R) (D : ℝ) (hi : ∀ σ, ‖A σ - photon (u σ) (A σ)‖ ^ 2 ≤ D) :
    r = 0 ∧ ∀ σ, ‖A σ‖ ^ 2 ≤ D := by
  have h := photon_split_forces S hS R u hu hP hii η S0 hinj hη T t σ₀
  rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_coe] at h
  have hr : r = 0 := by omega
  subst hr
  exact ⟨rfl, fun σ => by simpa [photon_fin_zero] using hi σ⟩

end Bridge.LowPhotonRowSpan

end

end OAI

#print axioms OAI.Bridge.LowPhotonRowSpan.isLowRow_span
#print axioms OAI.Bridge.LowPhotonRowSpan.photon_split_forces
#print axioms OAI.Bridge.LowPhotonRowSpan.photon_split_trivial
