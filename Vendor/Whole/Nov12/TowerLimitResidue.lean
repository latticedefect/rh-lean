-- VENDORED from intake/raw/plans_2026-11-12/tower_limit/TowerLimitResidue.lean@44ab38ed (whole file, sealed as it is; source sha256 a6e3f87c4a480089ca815f22a334bfadc5a940af36f4902f8037f2db4054428a): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_U63_TowerLimitRealisation
import Vendor.Nov12.TowerLimitRealisation
import Theorems.Thm_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation
import Theorems.Thm_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation_wire
import Theorems.Thm_RH_TowerLimitRealisation_nonempty_hodgeRealisation_of_limitWindowRealisation
import Vendor.Nov10.WireRungs
import Theorems.Thm_RH_TowerLimit_Wire_rh_of_brandtSystem_windowMap
import Theorems.Thm_RH_PencilGaps_Wire_riemannHypothesis_of_eichlerGram_sectors_no_harch
import Definitions.Def_U63_TowerLimit
import Vendor.Nov07.TowerLimit
import Theorems.Thm_RH_TowerLimit_gram_quad
import Theorems.Thm_RH_TowerLimit_pair_comb
import Theorems.Thm_RH_TowerLimit_card_negEigen_le_one_of_hodgeHyp
import Theorems.Thm_RH_TowerLimit_BrandtSystem_limForm_of
import Theorems.Thm_RH_TowerLimit_BrandtSystem_limForm_of_level
import Theorems.Thm_RH_TowerLimit_BrandtSystem_limForm_symm
import Theorems.Thm_RH_TowerLimit_BrandtSystem_of_unitPhoton
import Theorems.Thm_RH_TowerLimit_BrandtSystem_photonLim_pos
import Theorems.Thm_RH_TowerLimit_BrandtSystem_limit_hodgeHyp
import Theorems.Thm_RH_TowerLimit_BrandtSystem_limit_card_negEigen_le_one
import Vendor.Whole.Nov08.WindowTowerRefuted
import Vendor.Whole.Nov07.RealisationNoGo

/-!
# The two refutations of the frozen realisation, read on the limit

* **Fricke.** `RH.RealisationNoGo` refutes `WindowRealisationTower` from two of its fields: Hecke equivariance at the
  level prime `p` (`v (heckeW p g) = T p v g`) and Atkin–Lehner fixedness (`T p v g = v g`) give `v (heckeW p g) = v g`,
  so the Weil form vanishes on the Fricke defect `heckeW p g - g`, which `frickeVisible` makes nonzero.
  `no_window_map_fixing_level_hecke` runs the argument for any window map into any space with any bilinear form: no
  window map, into a finite level or a limit, has the two properties together. `LimitWindowRealisation` has neither field, and
  `LimitWindowRealisation.not_level_hecke_and_fixed` shows that no operator on `S.Lim` could supply both.
* **Rank.** `RH.Connections.WindowTower` refutes it from `weil_eq` on a finite level: the Weil form is positive on
  nonzero photon-free windows of level `2` (`weilForm_pos_le_two`), so the window map is injective on them, and they
  span more dimensions than a finite level has. On the limit the same injectivity gives `kfam`, an uncountable linearly
  independent family of photon-free windows of level `2`, mapped injectively into `S.Lim`. So the image lies in no
  subspace of countable dimension: not in one level (`not_factor_through_level`), not in any countable set of levels
  (`not_countable_levels`); `S.Lim` is not finite-dimensional and the index type `I` is not countable.
-/

set_option autoImplicit false

namespace RH.TowerLimitRealisation

open RH.Thesis RH.NaturalHodge RH.TowerLimit RH.RealisationNoGo

/-! ### Fricke -/

/-- For a prime `p`, spaces `N x` with bilinear forms `B x` and linear maps `U x` from functions `ℝ → ℝ` to `N x`
with `weilForm x g = -B x (U x g) (U x g)` on every window `g` of level `x > 1` with `poleMoment g = 0`, it is not the
case that `U x (heckeW p g) = U x g` for every such `g` whose `heckeW p g` is again a window of level `x`.
Proof path: the tower-limit route; the Fricke refutation of the frozen realisation holds in every target, so the
corrected statement leaves out Hecke equivariance at the level prime. -/
theorem no_window_map_fixing_level_hecke {p : ℕ} (hp : p.Prime) {N : ℝ → Type*}
    [∀ x, AddCommGroup (N x)] [∀ x, Module ℝ (N x)]
    (B : ∀ x, LinearMap.BilinForm ℝ (N x)) (U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] N x)
    (hweil : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      weilForm x g = -(B x (U x g) (U x g))) :
    ¬ ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → IsWindow x (heckeW p g) →
      U x (heckeW p g) = U x g := by
  intro hfix
  obtain ⟨x, g, hx, hg, hgM, hg', hne⟩ := frickeVisible p hp
  have hw : IsWindow x (heckeW p g - g) := RH.Companion.isWindow_sub hg' hg
  have hm : poleMoment (heckeW p g - g) = 0 := by
    rw [RH.Companion.poleMoment_sub hg' hg, poleMoment_heckeW p hp.pos hg, hgM]; ring
  apply hne
  rw [hweil x hx _ hw hm, map_sub, hfix x hx g hg hgM hg', sub_self]
  simp

/-- For a `LimitWindowRealisation` `R` and a linear map `T` on `R.S.Lim`, it is not the case that both
`R.U x (heckeW R.p g) = T (R.U x g)` (whenever `heckeW R.p g` is a window of level `x`) and `T (R.U x g) = R.U x g`,
for every window `g` of level `x > 1` with `poleMoment g = 0`.
Proof path: the tower-limit route; the two frozen fields refuted by the Fricke argument fail on the limit for every
operator, so the corrected statement does not ask for them. -/
theorem LimitWindowRealisation.not_level_hecke_and_fixed (R : LimitWindowRealisation)
    (T : R.S.Lim →ₗ[ℝ] R.S.Lim) :
    ¬ ((∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → IsWindow x (heckeW R.p g) →
          R.U x (heckeW R.p g) = T (R.U x g)) ∧
        (∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → T (R.U x g) = R.U x g)) := by
  rintro ⟨hT, hF⟩
  exact no_window_map_fixing_level_hecke (N := fun _ => R.S.Lim) (R.S.B (Classical.arbitrary R.I)).level_prime
    (fun _ => R.S.limForm) R.U R.weil_eq
    (fun x hx g hg hgM hg' => (hT x hx g hg hgM hg').trans (hF x hx g hg hgM))

/-! ### Rank -/

/-- The smooth bump centred at `0` with inner radius `t/2` and outer radius `t`. -/
noncomputable def bumpAt (t : ℝ) (ht : 0 < t) : ContDiffBump (0 : ℝ) :=
  ⟨t / 2, t, by positivity, by linarith⟩

/-- The radii `1/10 < t < 3/10`, an uncountable index set. -/
abbrev Rad : Type := Set.Ioo (1 / 10 : ℝ) (3 / 10)

lemma rad_pos (t : Rad) : 0 < (t : ℝ) := by linarith [t.2.1]

/-- The bump of outer radius `1/20`. -/
noncomputable def base : ContDiffBump (0 : ℝ) := bumpAt (1 / 20) (by norm_num)

lemma base_pole_pos : 0 < poleMoment (symBump base) := symBump_pole_pos base

/-- For `1/10 < t < 3/10`, the symmetrised bump of radius `t` minus the multiple of the symmetrised bump of radius
`1/20` with the same pole moment.
Proof path: the tower-limit route; the family of photon-free windows of level `2` on which the rank argument runs. -/
noncomputable def kfam (t : Rad) : ℝ → ℝ :=
  symBump (bumpAt t (rad_pos t)) -
    (poleMoment (symBump (bumpAt t (rad_pos t))) / poleMoment (symBump base)) • symBump base

lemma symBump_window_two {t : ℝ} (ht : 0 < t) (ht3 : t ≤ 3 / 10) : IsWindow 2 (symBump (bumpAt t ht)) where
  smooth := symBump_smooth _
  even := fun w => symBump_even _ w
  support := fun w hw => symBump_zero_of _ (by
    show t ≤ |w|
    have : (3 : ℝ) / 10 < Real.log 2 / 2 := by have := Real.log_two_gt_d9; linarith
    linarith)

lemma base_window : IsWindow 2 (symBump base) :=
  symBump_window_two (t := 1 / 20) (by norm_num) (by norm_num)

lemma kfam_window (t : Rad) : IsWindow 2 (kfam t) :=
  RH.Companion.isWindow_sub (symBump_window_two (rad_pos t) t.2.2.le) (isWindow_smul base_window _)

lemma kfam_pole (t : Rad) : poleMoment (kfam t) = 0 := by
  unfold kfam
  rw [RH.Companion.poleMoment_sub (symBump_window_two (rad_pos t) t.2.2.le) (isWindow_smul base_window _),
    poleMoment_smul, div_mul_cancel₀ _ base_pole_pos.ne', sub_self]

lemma kfam_zero_of (t : Rad) {w : ℝ} (htw : (t : ℝ) ≤ w) (hw : 1 / 20 ≤ w) : kfam t w = 0 := by
  have hw0 : 0 ≤ w := by linarith
  unfold kfam
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    symBump_zero_of (bumpAt t (rad_pos t)) (by show (t : ℝ) ≤ |w|; rw [abs_of_nonneg hw0]; exact htw),
    symBump_zero_of base (by show (1 / 20 : ℝ) ≤ |w|; rw [abs_of_nonneg hw0]; exact hw)]
  ring

lemma kfam_pos (t : Rad) {w : ℝ} (hwt : w < t) (hw : 1 / 20 ≤ w) : 0 < kfam t w := by
  have hw0 : 0 ≤ w := by linarith
  unfold kfam
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    symBump_zero_of base (by show (1 / 20 : ℝ) ≤ |w|; rw [abs_of_nonneg hw0]; exact hw), mul_zero, sub_zero]
  exact symBump_pos _ (by show |w| < (t : ℝ); rw [abs_of_nonneg hw0]; exact hwt)

/-- The family `kfam` is linearly independent: on `max (1/20) s < w < t` only the member of radius `t` is nonzero.
Proof path: the tower-limit route; the photon-free windows of level `2` have uncountable dimension. -/
theorem kfam_linearIndependent : LinearIndependent ℝ kfam := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro c _ i hi; simp at hi
  | insert a s hlt ih =>
    intro c hc i hi
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    obtain ⟨m, hm0, hma, hms⟩ : ∃ m : ℝ, 1 / 20 ≤ m ∧ m < (a : ℝ) ∧ ∀ y ∈ s, (y : ℝ) ≤ m := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨1 / 20, le_rfl, by linarith [a.2.1], by simp⟩
      · refine ⟨max (1 / 20) (s.max' hs : ℝ), le_max_left _ _, max_lt (by linarith [a.2.1]) ?_, fun y hy => ?_⟩
        · exact Subtype.coe_lt_coe.mpr (hlt _ (s.max'_mem hs))
        · exact le_max_of_le_right (Subtype.coe_le_coe.mpr (s.le_max' y hy))
    set w : ℝ := (m + a) / 2 with hwdef
    have hca : c a = 0 := by
      have h := congrFun hc w
      rw [Finset.sum_insert ha, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_eq_zero (fun y hy => by
          rw [Pi.smul_apply, smul_eq_mul, kfam_zero_of y (by linarith [hms y hy]) (by linarith), mul_zero]),
        add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (kfam_pos a (by linarith) (by linarith)).ne'
    have hc' : ∑ y ∈ s, c y • kfam y = 0 := by
      rw [Finset.sum_insert ha, hca, zero_smul, zero_add] at hc
      exact hc
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hca
    · exact ih c hc' i his

/-- The photon-free windows of level `2`, a subspace of the functions `ℝ → ℝ`. -/
def pf2 : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsWindow 2 g ∧ poleMoment g = 0}
  add_mem' := by
    rintro a b ⟨ha, haM⟩ ⟨hb, hbM⟩
    have hab : a + b = a - (-1 : ℝ) • b := by funext w; simp
    refine ⟨?_, ?_⟩
    · rw [hab]; exact RH.Companion.isWindow_sub ha (isWindow_smul hb _)
    · rw [hab, RH.Companion.poleMoment_sub ha (isWindow_smul hb _), poleMoment_smul, haM, hbM]; ring
  zero_mem' := ⟨⟨contDiff_const, fun _ => rfl, fun _ _ => rfl⟩, by simp [poleMoment]⟩
  smul_mem' := by
    rintro c g ⟨hg, hgM⟩
    exact ⟨isWindow_smul hg c, by rw [poleMoment_smul, hgM, mul_zero]⟩

lemma kfam_mem (t : Rad) : kfam t ∈ pf2 := ⟨kfam_window t, kfam_pole t⟩

/-- For a `LimitWindowRealisation` `R`, a photon-free window `g` of level `2` with `R.U 2 g = 0` is zero.
Proof path: the tower-limit route; the Weil form is positive on nonzero photon-free windows of level `2`, so the
window map at level `2` is injective on them. -/
theorem LimitWindowRealisation.eq_zero_of_U_two (R : LimitWindowRealisation) {g : ℝ → ℝ} (hg : g ∈ pf2)
    (h0 : R.U 2 g = 0) : g = 0 := by
  by_contra hne
  have hex : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hpos := RH.Connections.WindowTower.weilForm_pos_le_two (by norm_num : (1 : ℝ) < 2) le_rfl hg.1 hg.2 hex
  have heq := R.weil_eq 2 (by norm_num) g hg.1 hg.2
  rw [h0] at heq
  simp at heq
  linarith

/-- For a `LimitWindowRealisation` `R` and a subspace `E` of `R.S.Lim` of rank at most `ℵ₀`, some photon-free window
`g` of level `2` has `R.U 2 g ∉ E`.
Proof path: the tower-limit route; the rank refutation of the frozen realisation, read on the limit: the window map at
level `2` needs a target of uncountable dimension. -/
theorem LimitWindowRealisation.not_mem_of_rank_le_aleph0 (R : LimitWindowRealisation) (E : Submodule ℝ R.S.Lim)
    (hE : Module.rank ℝ E ≤ Cardinal.aleph0) :
    ¬ ∀ g : ℝ → ℝ, IsWindow 2 g → poleMoment g = 0 → R.U 2 g ∈ E := by
  intro hmem
  have hli : LinearIndependent ℝ (R.U 2 ∘ kfam) := by
    refine kfam_linearIndependent.map ?_
    rw [Submodule.disjoint_def]
    intro g hg hk
    have hg' : g ∈ pf2 := (Submodule.span_le.mpr (Set.range_subset_iff.mpr kfam_mem)) hg
    exact R.eq_zero_of_U_two hg' (LinearMap.mem_ker.mp hk)
  let v : Rad → E := fun t => ⟨R.U 2 (kfam t), hmem _ (kfam_window t) (kfam_pole t)⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp E.subtype hli
  have hc : Cardinal.mk Rad ≤ Module.rank ℝ E := hv.cardinal_le_rank
  have hR : Cardinal.mk Rad = Cardinal.continuum := Cardinal.mk_Ioo_real (by norm_num)
  rw [hR] at hc
  exact absurd (hc.trans hE) (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- For a `LimitWindowRealisation` `R` and a countable set `C` of indices, the sum of the images of the levels in `C`
in `R.S.Lim` has rank at most `ℵ₀`.
Proof path: the tower-limit route; a countable set of Brandt levels spans a subspace of countable dimension. -/
theorem LimitWindowRealisation.rank_iSup_range_le (R : LimitWindowRealisation) (C : Set R.I) (hC : C.Countable) :
    Module.rank ℝ ↥(⨆ i ∈ C, LinearMap.range (Module.DirectLimit.of ℝ R.I R.S.G R.S.f i)) ≤
      Cardinal.aleph0 := by
  classical
  set s : Set R.S.Lim := ⋃ i ∈ C, Set.range (fun k =>
    Module.DirectLimit.of ℝ R.I R.S.G R.S.f i (Module.finBasis ℝ (R.S.G i) k)) with hsdef
  have hs : s.Countable := hC.biUnion fun i _ => Set.countable_range _
  have hle : (⨆ i ∈ C, LinearMap.range (Module.DirectLimit.of ℝ R.I R.S.G R.S.f i)) ≤ Submodule.span ℝ s := by
    refine iSup₂_le fun i hi => ?_
    rintro _ ⟨x, rfl⟩
    rw [← (Module.finBasis ℝ (R.S.G i)).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_biUnion hi ⟨k, rfl⟩))
  calc _ ≤ Module.rank ℝ (Submodule.span ℝ s) := Submodule.rank_mono hle
    _ ≤ Cardinal.mk s := rank_span_le s
    _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype

/-- For a `LimitWindowRealisation` `R` and a countable set `C` of indices, some photon-free window `g` of level `2`
has `R.U 2 g` in the image of no level `i ∈ C`.
Proof path: the tower-limit route; no countable set of Brandt levels carries the window map at level `2`. -/
theorem LimitWindowRealisation.not_countable_levels (R : LimitWindowRealisation) (C : Set R.I) (hC : C.Countable) :
    ¬ ∀ g : ℝ → ℝ, IsWindow 2 g → poleMoment g = 0 →
      ∃ i ∈ C, R.U 2 g ∈ LinearMap.range (Module.DirectLimit.of ℝ R.I R.S.G R.S.f i) := by
  intro h
  refine R.not_mem_of_rank_le_aleph0 _ (R.rank_iSup_range_le C hC) fun g hg hM => ?_
  obtain ⟨i, hi, hmem⟩ := h g hg hM
  exact (le_biSup (fun i => LinearMap.range (Module.DirectLimit.of ℝ R.I R.S.G R.S.f i)) hi) hmem

/-- For a `LimitWindowRealisation` `R` and an index `i`, some photon-free window `g` of level `2` has `R.U 2 g`
outside the image of the level `i` in `R.S.Lim`.
Proof path: the tower-limit route; the window map at level `2` factors through no single Brandt level. -/
theorem LimitWindowRealisation.not_factor_through_level (R : LimitWindowRealisation) (i : R.I) :
    ¬ ∀ g : ℝ → ℝ, IsWindow 2 g → poleMoment g = 0 →
      R.U 2 g ∈ LinearMap.range (Module.DirectLimit.of ℝ R.I R.S.G R.S.f i) := by
  intro h
  exact R.not_countable_levels {i} (Set.countable_singleton i) fun g hg hM => ⟨i, rfl, h g hg hM⟩

/-- For a `LimitWindowRealisation` `R`, the limit `R.S.Lim` is not finite-dimensional.
Proof path: the tower-limit route; the directed system of Brandt levels cannot stabilise. -/
theorem LimitWindowRealisation.not_finiteDimensional (R : LimitWindowRealisation) :
    ¬ FiniteDimensional ℝ R.S.Lim := by
  intro hfin
  refine R.not_mem_of_rank_le_aleph0 ⊤ ?_ fun _ _ _ => Submodule.mem_top
  rw [rank_top]
  exact (Module.rank_lt_aleph0 (R := ℝ) (M := R.S.Lim)).le

/-- For a `LimitWindowRealisation` `R`, the index type `R.I` is not countable.
Proof path: the tower-limit route; no countable directed system of Brandt levels realises the Weil form. -/
theorem LimitWindowRealisation.not_countable_index (R : LimitWindowRealisation) : ¬ Countable R.I := by
  intro hI
  refine R.not_countable_levels Set.univ Set.countable_univ fun g _ _ => ?_
  obtain ⟨i, x, hx⟩ := Module.DirectLimit.exists_of (R.U 2 g)
  exact ⟨i, Set.mem_univ i, x, hx⟩

end RH.TowerLimitRealisation

#print axioms RH.TowerLimitRealisation.no_window_map_fixing_level_hecke
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_level_hecke_and_fixed
#print axioms RH.TowerLimitRealisation.kfam_linearIndependent
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.eq_zero_of_U_two
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_mem_of_rank_le_aleph0
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.rank_iSup_range_le
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_countable_levels
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_factor_through_level
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_finiteDimensional
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_countable_index
