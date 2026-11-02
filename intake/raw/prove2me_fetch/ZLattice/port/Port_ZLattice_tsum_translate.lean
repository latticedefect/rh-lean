import Mathlib
set_option maxHeartbeats 4000000
-- PORT of Prove2me closure of ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral (inlined; platform Definitions/Theorems imports replaced by inline sections)

-- port helper (same pattern as the platform's p2m_exact_reverting): revert the context, then elaborate the term against the goal
open Lean Elab Tactic Meta in
elab "port_exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "port_exact_reverting: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []

-- ===== Definitions.Def_P2M_Util =====
section Def_1

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open Lean Elab Tactic Meta in
elab "p2m_exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "p2m_exact_reverting: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []

open Lean Elab Command Meta in
elab "#p2m_type_eq " a:ident b:ident : command => liftTermElabM do
  let some ia := (← getEnv).find? a.getId | throwError m!"#p2m_type_eq: unknown constant {a.getId}"
  let some ib := (← getEnv).find? b.getId | throwError m!"#p2m_type_eq: unknown constant {b.getId}"
  let la ← ia.levelParams.mapM fun _ => mkFreshLevelMVar
  let lb ← ib.levelParams.mapM fun _ => mkFreshLevelMVar
  let ta := ia.type.instantiateLevelParams ia.levelParams la
  let tb := ib.type.instantiateLevelParams ib.levelParams lb
  if ← isDefEq ta tb then

    let mut pinned : Array String := #[]
    let mut seen : Array Level := #[]
    for l in la, nm in ia.levelParams do
      let l' ← instantiateLevelMVars l
      match l' with
      | .mvar _ => if seen.contains l' then pinned := pinned.push s!"{nm} (identified with another)" else seen := seen.push l'
      | _ => pinned := pinned.push s!"{nm} := {l'}"
    if pinned.isEmpty then
      logInfo m!"P2M_TYPE_EQ {a.getId} {b.getId}"
    else
      throwError m!"P2M_UNDERGENERAL: the statement's universes {pinned} had to be specialised to match the proof — the proof is less general than the card"
  else
    throwError m!"P2M_TYPE_MISMATCH\n  {a.getId} : {ta}\n  {b.getId} : {tb}"

open Lean Elab Command in
elab "p2m_ns " s:str : command => modifyEnv fun env => env.registerNamespace s.getString.toName
open Lean Elab Command in
def p2mOpenCore (s : String) : CommandElabM Unit := do
  for w in s.splitOn " " do
    if w.isEmpty then continue

    let parts := w.splitOn "~"
    let ns := parts.head!.toName
    let hidden := (parts.drop 1).filter (· ≠ "") |>.map (fun h => h.toName)
    modifyScope fun sc => { sc with openDecls := OpenDecl.simple ns hidden :: sc.openDecls }
    activateScoped ns
open Lean Elab Command in
elab "p2m_open " s:str : command => p2mOpenCore s.getString

open Lean Elab Command in
elab "p2m_export_all " n:str s:str : command => do
  let env ← getEnv
  let short := s.getString.toName
  let base := n.getString.toName ++ short
  let cur ← getCurrNamespace
  let mut al : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₂.toList do
    let u := (privateToUserName? c).getD c
    if base.isPrefixOf u && u != base && !u.isInternalDetail then
      al := al.push (cur ++ short ++ u.replacePrefix base Name.anonymous, c)
  modifyEnv fun env => al.foldl (fun env p => addAlias env p.1 p.2) env

open Lean Elab Command Meta in
elab "#p2m_type_eq_warn " a:ident b:ident : command => liftTermElabM do
  let some ia := (← getEnv).find? a.getId | throwError m!"#p2m_type_eq_warn: unknown constant {a.getId}"
  let some ib := (← getEnv).find? b.getId | throwError m!"#p2m_type_eq_warn: unknown constant {b.getId}"
  let la ← ia.levelParams.mapM fun _ => mkFreshLevelMVar
  let lb ← ib.levelParams.mapM fun _ => mkFreshLevelMVar
  let ta := ia.type.instantiateLevelParams ia.levelParams la
  let tb := ib.type.instantiateLevelParams ib.levelParams lb
  if ← isDefEq ta tb then logInfo m!"P2M_TYPE_EQ {a.getId} {b.getId}"
  else logWarning m!"P2M_DUP_TYPE_MISMATCH (non-fatal)\n  {a.getId} : {ta}\n  {b.getId} : {tb}"

open Lean Elab Command in
elab "p2m_alias " a:str n:str : command => do
  let env ← getEnv
  let full := n.getString.toName
  let tgt := if env.contains full then some full else (let p := mkPrivateName env full; if env.contains p then some p else none)
  match tgt with
  | some t => modifyEnv fun env => addAlias env a.getString.toName t
  | none => pure ()

open Lean Elab Command in
elab "p2m_open_scoped " s:str : command => do
  for w in s.getString.splitOn " " do
    if w.isEmpty then continue
    activateScoped ((w.splitOn "~").head!).toName
syntax (name := p2mOpenIn) "p2m_open " str " in" ppLine command : command
open Lean in
macro_rules | `(p2m_open $s:str in $c:command) => return mkNullNode #[← `(section), ← `(p2m_open $s:str), c, ← `(end)]
open Lean Elab Command in
elab "p2m_export " n:str m:str : command => do
  let env ← getEnv
  let ns := n.getString.toName
  let cur ← getCurrNamespace
  let mut al : Array (Name × Name) := #[]
  for w in m.getString.splitOn " " do
    if w.isEmpty then continue
    let full := ns ++ w.toName
    if env.contains full then al := al.push (cur ++ w.toName, full)
    else
      let prv := mkPrivateName env full
      if env.contains prv then al := al.push (cur ++ w.toName, prv)
  modifyEnv fun env => al.foldl (fun env p => addAlias env p.1 p.2) env

open Lean Elab Command in
elab "p2m_reactivate " s:str : command => do
  for w in s.getString.splitOn " " do
    if w.isEmpty then continue
    let ns := w.toName
    for ext in (← scopedEnvExtensionsRef.get) do
      modifyEnv fun env =>
        let st := ext.ext.getState env
        match st.stateStack with
        | top :: stack =>
          let top := { top with activeScopes := top.activeScopes.erase ns }
          ext.activateScoped (ext.ext.setState env { st with stateStack := top :: stack }) ns
        | _ => env

macro "p2m_open_scoped " s:str " in " c:command : command => `(section p2m_open_scoped $s $c end)

open Lean Elab Command in
/-- Tolerant attribute erasure: `p2m_attr_erase "simp" "a b c"` erases the attribute from each listed
constant that exists in the environment and skips the others. In the original monolithic build every
target existed; on the platform a target may be absent from the smaller import closure, where
absence and erasure coincide. -/
elab "p2m_attr_erase " attr:str names:str : command => do
  let attrName := attr.getString.toName
  for w in names.getString.splitOn " " do
    if w.isEmpty then continue
    let n := w.toName
    if (← getEnv).contains n then
      liftCoreM <| Lean.Attribute.erase n attrName

end Def_1

-- ===== Solution of SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace =====
section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_SchwartzMap_tsum_eq_tsum_fourier_euclideanSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

open MeasureTheory Real Complex Set TopologicalSpace Topology Submodule WithLp
open scoped FourierTransform InnerProductSpace

noncomputable section

namespace PiPoissonSummation

variable {d : Type*} [Fintype d]

def intVec (n : d → ℤ) : d → ℝ := fun i => (n i : ℝ)

def periodize (f : (d → ℝ) → ℂ) (x : d → ℝ) : ℂ :=
  ∑' n : d → ℤ, f (x + intVec n)

theorem periodize_add_intVec (f : (d → ℝ) → ℂ) (x : d → ℝ) (m : d → ℤ) :
    periodize f (x + intVec m) = periodize f x := by
  unfold periodize
  have hstep : ∀ n : d → ℤ,
      f (x + intVec m + intVec n) = f (x + intVec ((Equiv.addLeft m) n)) := fun n => by
    congr 1
    unfold intVec
    ext i; simp only [Equiv.coe_addLeft, Pi.add_apply]; push_cast; ring
  rw [tsum_congr hstep, (Equiv.addLeft m).tsum_eq (fun n : d → ℤ => f (x + intVec n))]

def toUnitAddTorus : (d → ℝ) → UnitAddTorus d := fun x i => (x i : UnitAddCircle)

def piFourierIntegral (f : (d → ℝ) → ℂ) (ξ : d → ℝ) : ℂ :=
  ∫ v, f v * (𝐞 (-∑ i, v i * ξ i) : ℂ) ∂(volume : Measure (d → ℝ))

theorem toUnitAddTorus_add_intVec (x : d → ℝ) (n : d → ℤ) :
    toUnitAddTorus (x + intVec n) = toUnitAddTorus x := by
  funext i
  simp only [toUnitAddTorus, intVec, Pi.add_apply]
  have : ((n i : ℝ) : UnitAddCircle) = 0 := by
    exact_mod_cast (AddCircle.coe_eq_zero_iff 1 (x := (n i : ℝ))).mpr ⟨n i, by simp⟩
  rw [AddCircle.coe_add, this, add_zero]

theorem mFourier_toUnitAddTorus (m : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier m (toUnitAddTorus x) = (𝐞 (∑ i, (m i : ℝ) * x i) : ℂ) := by
  simp only [toUnitAddTorus, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Real.fourierChar_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

section FourierCoeff

def negCharCM (m : d → ℤ) : C((d → ℝ), ℂ) :=
  (UnitAddTorus.mFourier (-m)).comp
    ⟨toUnitAddTorus, continuous_pi fun i =>
      (AddCircle.continuous_mk' 1).comp (continuous_apply i)⟩

theorem norm_negCharCM (m : d → ℤ) (x : d → ℝ) : ‖negCharCM m x‖ = 1 := by
  simp only [negCharCM, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    UnitAddTorus.mFourier, norm_prod]
  simp only [fourier_apply, Circle.norm_coe, Finset.prod_const_one]

theorem negCharCM_add_intVec (m : d → ℤ) (x : d → ℝ) (n : d → ℤ) :
    negCharCM m (x + intVec n) = negCharCM m x := by
  simp only [negCharCM, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    toUnitAddTorus_add_intVec]

theorem negCharCM_eq_fourierChar (m : d → ℤ) (x : d → ℝ) :
    negCharCM m x = (𝐞 (-∑ i, x i * (m i : ℝ)) : ℂ) := by
  simp only [negCharCM, ContinuousMap.comp_apply, ContinuousMap.coe_mk, toUnitAddTorus,
    UnitAddTorus.mFourier, Pi.neg_apply, fourier_coe_apply, Real.fourierChar_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem pi_Ioc_ae_eq_pi_Ico :
    {x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}
      =ᵐ[(volume : Measure (d → ℝ))]
    Set.pi Set.univ (fun _ : d => Set.Ico (0 : ℝ) 1) := by
  have h1 : {x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}
      = Set.pi Set.univ (fun _ : d => Set.Ioc (0 : ℝ) 1) := by
    ext x; simp
  rw [h1]
  exact (Measure.univ_pi_Ioc_ae_eq_Icc).trans (Measure.univ_pi_Ico_ae_eq_Icc).symm

theorem coe_basisFun_equivFun_symm (n : d → ℤ) :
    ((((Pi.basisFun ℝ d).restrictScalars ℤ).equivFun.symm n :
        span ℤ (Set.range (Pi.basisFun ℝ d))) : d → ℝ) = intVec n := by
  classical
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.restrictScalars_apply,
    Pi.basisFun_apply]
  ext j
  simp only [intVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [zsmul_eq_mul]

theorem mFourierCoeff_eq_piFourierIntegral (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖)
    (hf_int : Integrable (⇑f) (volume : Measure (d → ℝ)))
    (F : C(UnitAddTorus d, ℂ))
    (hF : ∀ x : d → ℝ, F (toUnitAddTorus x) = periodize f x)
    (m : d → ℤ) :
    UnitAddTorus.mFourierCoeff F m = piFourierIntegral f (intVec m) := by
  classical

  set e : C((d → ℝ), ℂ) := negCharCM m with he_def
  let cubeIoc : Set (d → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}
  let cubeIcc : Set (d → ℝ) := Set.Icc (0 : d → ℝ) 1
  have hcubeIoc_meas : MeasurableSet cubeIoc :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hcubeIcc_compact : IsCompact cubeIcc := isCompact_Icc
  have hcubeIoc_sub : cubeIoc ⊆ cubeIcc := fun x hx =>
    ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  have hcubeIoc_vol : (volume : Measure (d → ℝ)) cubeIoc = 1 := by
    have : cubeIoc = Set.pi Set.univ (fun _ : d => Set.Ioc (0 : ℝ) 1) := by
      ext x; simp [cubeIoc]
    rw [this]
    simp [volume_pi, Measure.pi_pi, Real.volume_Ioc]
  have hcubeIoc_vol' : (volume : Measure (d → ℝ)).real cubeIoc = 1 := by
    simp [Measure.real, hcubeIoc_vol]

  let G : (d → ℤ) → C((d → ℝ), ℂ) := fun n => e * f.comp (ContinuousMap.addRight (intVec n))
  have hG_eq : ∀ n x, G n x = e x * f (x + intVec n) := fun n x => rfl

  have hG_intOn : ∀ n, IntegrableOn (G n) cubeIoc volume := fun n =>
    ((G n).continuous.continuousOn.integrableOn_compact hcubeIcc_compact).mono_set hcubeIoc_sub

  let hK : Compacts (d → ℝ) := ⟨cubeIcc, hcubeIcc_compact⟩
  have neK : ∀ n x, ‖G n x‖ = ‖f (x + intVec n)‖ := fun n x => by
    rw [hG_eq, norm_mul, norm_negCharCM, one_mul]
  have hG_sum_int : Summable fun n => ∫ x in cubeIoc, ‖G n x‖ := by
    refine (hf hK).of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_)
    calc ∫ x in cubeIoc, ‖G n x‖
        ≤ ∫ _ in cubeIoc, ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict hK‖ := by
          refine setIntegral_mono_on (hG_intOn n).norm
            (integrableOn_const (by rw [hcubeIoc_vol]; exact ENNReal.one_ne_top))
            hcubeIoc_meas (fun x hx => ?_)
          rw [neK]
          have h := ((f.comp (ContinuousMap.addRight (intVec n))).restrict hK
            ).norm_coe_le_norm ⟨x, hcubeIoc_sub hx⟩
          simpa only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
            ContinuousMap.coe_addRight] using h
      _ = ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict hK‖ := by
          rw [setIntegral_const, hcubeIoc_vol', one_smul]

  have hef_int : Integrable (fun v => e v * f v) volume :=
    hf_int.bdd_mul (c := 1) e.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (norm_negCharCM m x).le)

  haveI : VAddInvariantMeasure ↥(span ℤ (Set.range ⇑(Pi.basisFun ℝ d))) (d → ℝ) volume :=
    inferInstanceAs (VAddInvariantMeasure
      (span ℤ (Set.range ⇑(Pi.basisFun ℝ d))).toAddSubgroup (d → ℝ) volume)
  have hFD := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ d) (volume : Measure (d → ℝ))
  rw [ZSpan.fundamentalDomain_pi_basisFun] at hFD
  let φ : (d → ℤ) ≃ ↥(span ℤ (Set.range ⇑(Pi.basisFun ℝ d))) :=
    (((Pi.basisFun ℝ d).restrictScalars ℤ).equivFun).symm.toEquiv
  have hφ : ∀ n : d → ℤ, (↑(φ n) : d → ℝ) = intVec n := fun n =>
    coe_basisFun_equivFun_symm n

  calc UnitAddTorus.mFourierCoeff F m
      = ∫ x in cubeIoc, UnitAddTorus.mFourier (-m) (fun i => (x i : UnitAddCircle))
          • F (fun i => x i) := by
        rw [UnitAddTorus.mFourierCoeff_eq_integral F m 0]
        congr 1
        · ext x; simp [cubeIoc]
    _ = ∫ x in cubeIoc, e x * periodize (⇑f) x := by
        refine setIntegral_congr_fun hcubeIoc_meas fun x _ => ?_
        rw [smul_eq_mul, ← hF x]
        rfl
    _ = ∫ x in cubeIoc, ∑' n : d → ℤ, G n x := by
        refine setIntegral_congr_fun hcubeIoc_meas fun x _ => ?_
        simp only [hG_eq, periodize, ← tsum_mul_left]
    _ = ∑' n : d → ℤ, ∫ x in cubeIoc, G n x := by
        rw [← integral_tsum_of_summable_integral_norm hG_intOn hG_sum_int]
    _ = ∑' n : d → ℤ, ∫ x in cubeIoc, (fun v => e v * f v) (x + intVec n) := by
        refine tsum_congr fun n => setIntegral_congr_fun hcubeIoc_meas fun x _ => ?_
        rw [hG_eq, ← negCharCM_add_intVec m x n]
    _ = ∑' n : d → ℤ, ∫ x in Set.pi Set.univ (fun _ => Set.Ico (0:ℝ) 1),
          (fun v => e v * f v) (x + intVec n) := by
        exact tsum_congr fun n => setIntegral_congr_set pi_Ioc_ae_eq_pi_Ico
    _ = ∑' g : ↥(span ℤ (Set.range ⇑(Pi.basisFun ℝ d))),
          ∫ x in Set.pi Set.univ (fun _ => Set.Ico (0:ℝ) 1),
          (fun v => e v * f v) (g +ᵥ x) := by
        rw [← φ.tsum_eq]
        refine tsum_congr fun n => setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun x _ => ?_
        congr 1
        show x + intVec n = (↑(φ n) : d → ℝ) + x
        rw [hφ, add_comm]
    _ = ∫ v, e v * f v := by
        exact (hFD.integral_eq_tsum'' (fun v => e v * f v) hef_int).symm
    _ = piFourierIntegral (⇑f) (intVec m) := by
        unfold piFourierIntegral intVec
        congr 1
        ext v
        rw [mul_comm, negCharCM_eq_fourierChar]

end FourierCoeff

theorem isOpenQuotientMap_toUnitAddTorus :
    IsOpenQuotientMap (toUnitAddTorus (d := d)) := by
  have h : toUnitAddTorus (d := d) = Pi.map (fun _ : d => ((↑·) : ℝ → UnitAddCircle)) := by
    ext x i; rfl
  rw [h]
  exact IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem toUnitAddTorus_surjective : Function.Surjective (toUnitAddTorus (d := d)) :=
  (isOpenQuotientMap_toUnitAddTorus (d := d)).surjective

theorem toUnitAddTorus_eq_iff (x y : d → ℝ) :
    toUnitAddTorus x = toUnitAddTorus y ↔ ∃ n : d → ℤ, y = x + intVec n := by
  constructor
  · intro hxy
    have hcoord : ∀ i, ∃ k : ℤ, y i - x i = k := fun i => by
      have hi0 : (y i : AddCircle (1:ℝ)) - (x i : AddCircle (1:ℝ)) = 0 :=
        sub_eq_zero.mpr (congrFun hxy i).symm
      have hi : ((y i - x i : ℝ) : AddCircle (1:ℝ)) = 0 := by
        rwa [AddCircle.coe_sub]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp hi
      exact ⟨k, by rw [← hk]; simp⟩
    refine ⟨fun i => (hcoord i).choose, ?_⟩
    ext i
    have := (hcoord i).choose_spec
    simp only [intVec, Pi.add_apply]
    linarith [this]
  · rintro ⟨n, rfl⟩
    exact (toUnitAddTorus_add_intVec x n).symm

theorem periodize_eq_of_toUnitAddTorus_eq (f : (d → ℝ) → ℂ) {x y : d → ℝ}
    (hxy : toUnitAddTorus x = toUnitAddTorus y) :
    periodize f x = periodize f y := by
  obtain ⟨n, rfl⟩ := (toUnitAddTorus_eq_iff x y).mp hxy
  exact (periodize_add_intVec f x n).symm

section PeriodizeLift

set_option maxHeartbeats 16000000

def periodizeCM (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖) :
    C((d → ℝ), ℂ) :=
  ∑' n : d → ℤ, f.comp (ContinuousMap.addRight (intVec n))

theorem periodizeCM_apply (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖)
    (x : d → ℝ) :
    periodizeCM f hf x = periodize (⇑f) x := by
  have hsum : Summable (fun n : d → ℤ => f.comp (ContinuousMap.addRight (intVec n))) :=
    ContinuousMap.summable_of_locally_summable_norm hf
  unfold periodizeCM periodize
  rw [← ContinuousMap.tsum_apply hsum x]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_addRight]

def periodizeLiftFun (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖) :
    UnitAddTorus d → ℂ :=
  fun z => periodizeCM f hf (Function.surjInv toUnitAddTorus_surjective z)

theorem periodizeLiftFun_toUnitAddTorus (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖)
    (x : d → ℝ) :
    periodizeLiftFun f hf (toUnitAddTorus x) = periodize (⇑f) x := by
  have hfib : toUnitAddTorus (Function.surjInv toUnitAddTorus_surjective
      (toUnitAddTorus (d := d) x)) = toUnitAddTorus x :=
    Function.surjInv_eq toUnitAddTorus_surjective (toUnitAddTorus x)
  calc periodizeLiftFun f hf (toUnitAddTorus x)
      = periodizeCM f hf (Function.surjInv toUnitAddTorus_surjective (toUnitAddTorus x)) := rfl
    _ = periodize (⇑f) (Function.surjInv toUnitAddTorus_surjective (toUnitAddTorus x)) :=
        periodizeCM_apply f hf _
    _ = periodize (⇑f) x := periodize_eq_of_toUnitAddTorus_eq (⇑f) hfib

def periodizeLift (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖) :
    C(UnitAddTorus d, ℂ) where
  toFun := periodizeLiftFun f hf
  continuous_toFun := by
    rw [(isOpenQuotientMap_toUnitAddTorus (d := d)).isQuotientMap.continuous_iff]
    have hcomp : periodizeLiftFun f hf ∘ toUnitAddTorus = ⇑(periodizeCM f hf) := by
      ext x
      rw [Function.comp_apply, periodizeLiftFun_toUnitAddTorus f hf x, periodizeCM_apply f hf]
    rw [hcomp]
    exact (periodizeCM f hf).continuous

theorem periodizeLift_toUnitAddTorus (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖)
    (x : d → ℝ) :
    periodizeLift f hf (toUnitAddTorus x) = periodize (⇑f) x :=
  periodizeLiftFun_toUnitAddTorus f hf x

end PeriodizeLift

theorem periodize_eq_tsum_piFourierIntegral (f : C((d → ℝ), ℂ))
    (hf : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (intVec n))).restrict K‖)
    (hf_int : Integrable (⇑f) (volume : Measure (d → ℝ)))
    (hFf : Summable fun m : d → ℤ => piFourierIntegral f (intVec m))
    (x : d → ℝ) :
    periodize f x
      = ∑' m : d → ℤ, piFourierIntegral f (intVec m)
          * UnitAddTorus.mFourier m (toUnitAddTorus x) := by
  set F := periodizeLift f hf
  rw [← periodizeLift_toUnitAddTorus f hf x]
  have hcoeff : ∀ m, UnitAddTorus.mFourierCoeff F m = piFourierIntegral f (intVec m) :=
    mFourierCoeff_eq_piFourierIntegral f hf hf_int F (periodizeLift_toUnitAddTorus f hf)
  have hsum : Summable (UnitAddTorus.mFourierCoeff F) := by
    refine hFf.congr fun m => ?_
    exact (hcoeff m).symm
  have := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
    (toUnitAddTorus x)).tsum_eq
  rw [← this]
  refine tsum_congr fun m => ?_
  rw [hcoeff m, smul_eq_mul]

section Schwartz

theorem finrank_span_basisFun :
    Module.finrank ℤ (span ℤ (Set.range (Pi.basisFun ℝ d)) : Submodule ℤ (d → ℝ))
      = Fintype.card d :=
  Module.finrank_eq_card_basis ((Pi.basisFun ℝ d).restrictScalars ℤ)

theorem summable_norm_intVec_inv_pow {N : ℕ} (hN : Fintype.card d < N) :
    Summable fun n : d → ℤ => ‖intVec (d := d) n‖⁻¹ ^ N := by
  have hfin : Module.finrank ℤ
      (span ℤ (Set.range (Pi.basisFun ℝ d)) : Submodule ℤ (d → ℝ)) < N := by
    rw [finrank_span_basisFun]; exact hN
  have hL : Summable fun z : span ℤ (Set.range (Pi.basisFun ℝ d)) => ‖(z : d → ℝ)‖⁻¹ ^ N :=
    ZLattice.summable_norm_pow_inv (span ℤ (Set.range (Pi.basisFun ℝ d))) N hfin
  have := ((((Pi.basisFun ℝ d).restrictScalars ℤ).equivFun.toEquiv.symm.summable_iff
    (f := fun z : span ℤ (Set.range (Pi.basisFun ℝ d)) => ‖(z : d → ℝ)‖⁻¹ ^ N))).mpr hL
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv_symm]
  congr 2
  exact congrArg norm (coe_basisFun_equivFun_symm n)

theorem summable_norm_schwartz_intVec (g : SchwartzMap (d → ℝ) ℂ) :
    Summable fun n : d → ℤ => ‖(g : (d → ℝ) → ℂ) (intVec n)‖ := by
  set N := Fintype.card d + 1
  have hsum := summable_norm_intVec_inv_pow (d := d) (N := N) (Nat.lt_succ_self _)
  refine Summable.of_norm_bounded_eventually
    (g := fun n : d → ℤ => SchwartzMap.seminorm ℝ N 0 g * ‖intVec (d := d) n‖⁻¹ ^ N)
    (hsum.mul_left _) ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (s := {(0 : d → ℤ)}) (Set.finite_singleton _) ?_
  intro n hn
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne
  apply hn
  have hne0 : intVec (d := d) n ≠ 0 := by
    intro h; apply hne; ext i
    have := congrFun h i
    simpa [intVec] using this
  have hpos : (0 : ℝ) < ‖intVec (d := d) n‖ ^ N := pow_pos (norm_pos_iff.mpr hne0) _
  have hdecay := SchwartzMap.norm_pow_mul_le_seminorm ℝ g N (intVec n)
  rw [norm_norm, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hdecay

theorem one_add_norm_intVec_le {R : ℝ} (hR : 0 ≤ R) {x : d → ℝ}
    (hx : x ∈ Metric.closedBall (0 : d → ℝ) R) (n : d → ℤ) :
    1 + ‖intVec (d := d) n‖ ≤ (1 + R) * (1 + ‖x + intVec n‖) := by
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have h1 : ‖intVec (d := d) n‖ ≤ ‖x‖ + ‖x + intVec n‖ := by
    calc ‖intVec (d := d) n‖ = ‖x + intVec n - x‖ := by ring_nf
      _ ≤ ‖x + intVec n‖ + ‖x‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖x + intVec n‖ := add_comm _ _
  calc 1 + ‖intVec (d := d) n‖
      ≤ 1 + (R + ‖x + intVec n‖) := by linarith [h1, hxR]
    _ ≤ (1 + R) * (1 + ‖x + intVec n‖) := by
        have h2 : 0 ≤ ‖x + intVec (d := d) n‖ := norm_nonneg _
        nlinarith

theorem summable_one_add_norm_intVec_inv_pow {N : ℕ} (hN : Fintype.card d < N) :
    Summable fun n : d → ℤ => (1 + ‖intVec (d := d) n‖)⁻¹ ^ N := by
  have hsum := summable_norm_intVec_inv_pow (d := d) hN
  refine Summable.of_norm_bounded_eventually (g := fun n => ‖intVec (d := d) n‖⁻¹ ^ N) hsum ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (s := {(0 : d → ℤ)}) (Set.finite_singleton _) ?_
  intro n hn
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne
  apply hn
  have hne0 : intVec (d := d) n ≠ 0 := by
    intro h; apply hne; ext i
    have := congrFun h i
    simpa [intVec] using this
  have h1 : (1 + ‖intVec (d := d) n‖)⁻¹ ^ N ≤ ‖intVec (d := d) n‖⁻¹ ^ N := by
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ (norm_pos_iff.mpr hne0) (by linarith [norm_nonneg (intVec (d := d) n)])
  rw [Real.norm_of_nonneg (by positivity)]
  exact h1

theorem summable_norm_restrict_schwartz_comp_addRight
    (h : SchwartzMap (d → ℝ) ℂ) (K : Compacts (d → ℝ)) :
    Summable fun n : d → ℤ =>
      ‖(h.toContinuousMap.comp (ContinuousMap.addRight (intVec n))).restrict K‖ := by
  classical
  set N := Fintype.card d + 1

  set C := (2:ℝ)^N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) h
    with hC_def
  have hC_nonneg : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ _)

  have hKbdd : Bornology.IsBounded (K : Set (d → ℝ)) := K.2.isBounded
  obtain ⟨R, hR_nonneg, hKR⟩ : ∃ R ≥ 0, (K : Set (d → ℝ)) ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hKR⟩ := hKbdd.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _,
      hKR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have hsum := summable_one_add_norm_intVec_inv_pow (d := d) (N := N) (Nat.lt_succ_self _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (hsum.mul_left (C * (1 + R)^N))
  have hbound : ∀ x ∈ (K : Set (d → ℝ)),
      ‖h (x + intVec n)‖ ≤ C * (1 + R)^N * (1 + ‖intVec (d := d) n‖)⁻¹ ^ N := by
    intro x hxK
    have hxR := hKR hxK
    have hdecay := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0))
      (k := N) (n := 0) le_rfl le_rfl h (x + intVec n)
    rw [norm_iteratedFDeriv_zero] at hdecay
    have huni := one_add_norm_intVec_le hR_nonneg hxR n
    have hpos : (0:ℝ) < (1 + ‖x + intVec (d := d) n‖)^N := pow_pos (by positivity) _
    have hpos' : (0:ℝ) < (1 + ‖intVec (d := d) n‖)^N := pow_pos (by positivity) _
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos']
    calc ‖h (x + intVec n)‖ * (1 + ‖intVec (d := d) n‖) ^ N
        ≤ ‖h (x + intVec n)‖ * ((1 + R) * (1 + ‖x + intVec n‖)) ^ N := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact pow_le_pow_left₀ (by positivity) huni N
      _ = (1 + R)^N * (‖h (x + intVec n)‖ * (1 + ‖x + intVec n‖) ^ N) := by
          rw [mul_pow]; ring
      _ ≤ (1 + R)^N * C := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_comm]
          exact hdecay
      _ = C * (1 + R)^N := mul_comm _ _
  refine (ContinuousMap.norm_le _ ?_).mpr ?_
  · exact mul_nonneg (mul_nonneg hC_nonneg (by positivity)) (by positivity)
  · rintro ⟨x, hxK⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_addRight]
    exact hbound x hxK

abbrev euclideanToPi : EuclideanSpace ℝ d ≃L[ℝ] (d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : d => ℝ)

theorem piFourierIntegral_eq_fourier_euclidean (h : SchwartzMap (d → ℝ) ℂ) (ξ : d → ℝ) :
    piFourierIntegral (⇑h) ξ
      = (𝓕 (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := d)) h)
            : EuclideanSpace ℝ d → ℂ)) (toLp 2 ξ) := by
  unfold piFourierIntegral
  rw [Real.fourier_eq]
  rw [← MeasurePreserving.integral_comp (PiLp.volume_preserving_ofLp d)
    (MeasurableEquiv.toLp 2 (d → ℝ)).symm.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    Circle.smul_def, smul_eq_mul]
  have hinner : ∑ i, (ofLp v) i * ξ i = ⟪v, toLp 2 ξ⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [← hinner, mul_comm]
  rfl

theorem summable_piFourierIntegral_schwartz_intVec (h : SchwartzMap (d → ℝ) ℂ) :
    Summable fun m : d → ℤ => piFourierIntegral (⇑h) (intVec m) := by
  let h' : SchwartzMap (EuclideanSpace ℝ d) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := d)) h
  let g' : SchwartzMap (EuclideanSpace ℝ d) ℂ := 𝓕 h'
  let g : SchwartzMap (d → ℝ) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := d)).symm g'
  have hg : ∀ ξ : d → ℝ, piFourierIntegral (⇑h) ξ = g ξ := fun ξ => by
    rw [piFourierIntegral_eq_fourier_euclidean h ξ]
    simp only [g, g', h', SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  simp_rw [hg]
  exact (summable_norm_schwartz_intVec g).of_norm

theorem SchwartzMap.tsum_add_intVec_eq_tsum_piFourierIntegral
    (h : SchwartzMap (d → ℝ) ℂ) (x : d → ℝ) :
    ∑' n : d → ℤ, h (x + intVec n)
      = ∑' m : d → ℤ, piFourierIntegral h (intVec m) * (𝐞 (∑ i, (m i : ℝ) * x i) : ℂ) := by
  have := PiPoissonSummation.periodize_eq_tsum_piFourierIntegral h.toContinuousMap
    (summable_norm_restrict_schwartz_comp_addRight h) h.integrable
    (summable_piFourierIntegral_schwartz_intVec h) x
  simp only [periodize, mFourier_toUnitAddTorus] at this ⊢
  exact this

theorem SchwartzMap.tsum_intVec_eq_tsum_piFourierIntegral (h : SchwartzMap (d → ℝ) ℂ) :
    ∑' n : d → ℤ, h (intVec n) = ∑' m : d → ℤ, piFourierIntegral h (intVec m) := by
  have := PiPoissonSummation.SchwartzMap.tsum_add_intVec_eq_tsum_piFourierIntegral h 0
  simpa using this

end Schwartz

end PiPoissonSummation

end

section Euclidean
open PiPoissonSummation

theorem solution
    {ι : Type*} [Fintype ι] (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (fun i ↦ (n i : ℝ))) =
      ∑' n : ι → ℤ, 𝓕 f (WithLp.toLp 2 (fun i ↦ (n i : ℝ))) *
        (𝐞 ⟪(WithLp.toLp 2 (fun i ↦ (n i : ℝ)) : EuclideanSpace ℝ ι), x⟫_ℝ : ℂ) := by

  set h : SchwartzMap (ι → ℝ) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := ι)).symm f with hh
  have hh_apply : ∀ v : ι → ℝ, h v = f (toLp 2 v) := fun v => by
    simp only [hh, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  have hback : SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := ι)) h = f := by
    ext v
    simp only [hh, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  have key := PiPoissonSummation.SchwartzMap.tsum_add_intVec_eq_tsum_piFourierIntegral h (ofLp x)

  have hL : ∀ n : ι → ℤ, h (ofLp x + intVec n) = f (x + WithLp.toLp 2 (fun i ↦ (n i : ℝ))) := by
    intro n
    rw [hh_apply, WithLp.toLp_add, WithLp.toLp_ofLp]
    rfl

  have hR : ∀ m : ι → ℤ, piFourierIntegral (⇑h) (intVec m)
      = 𝓕 f (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) := by
    intro m
    rw [piFourierIntegral_eq_fourier_euclidean h (intVec m), hback]
    rfl
  have hχ : ∀ m : ι → ℤ, (𝐞 (∑ i, (m i : ℝ) * (ofLp x) i) : ℂ)
      = (𝐞 ⟪(WithLp.toLp 2 (fun i ↦ (m i : ℝ)) : EuclideanSpace ℝ ι), x⟫_ℝ : ℂ) := by
    intro m
    congr 2
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp only [hL, hR, hχ] at key
  exact key

end Euclidean

end S_SchwartzMap_tsum_eq_tsum_fourier_euclideanSpace
end P2MW

end

-- ----- statement stub SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace -----
section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open scoped FourierTransform InnerProductSpace SchwartzMap
theorem SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace
    {ι : Type*} [Fintype ι] (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (fun i ↦ (n i : ℝ))) =
      ∑' n : ι → ℤ, 𝓕 f (WithLp.toLp 2 (fun i ↦ (n i : ℝ))) *
        (𝐞 ⟪(WithLp.toLp 2 (fun i ↦ (n i : ℝ)) : EuclideanSpace ℝ ι), x⟫_ℝ : ℂ) := by port_exact_reverting @P2MW.S_SchwartzMap_tsum_eq_tsum_fourier_euclideanSpace.solution
end

-- ===== Solution of ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral =====
section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

open MeasureTheory Real Complex Set TopologicalSpace Topology Submodule WithLp
open scoped FourierTransform InnerProductSpace

noncomputable section

namespace PiPoissonSummation

variable {d : Type*} [Fintype d]

def intVec (n : d → ℤ) : d → ℝ := fun i => (n i : ℝ)

def piFourierIntegral (f : (d → ℝ) → ℂ) (ξ : d → ℝ) : ℂ :=
  ∫ v, f v * (𝐞 (-∑ i, v i * ξ i) : ℂ) ∂(volume : Measure (d → ℝ))

abbrev euclideanToPi : EuclideanSpace ℝ d ≃L[ℝ] (d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : d => ℝ)

theorem piFourierIntegral_eq_fourier_euclidean (h : SchwartzMap (d → ℝ) ℂ) (ξ : d → ℝ) :
    piFourierIntegral (⇑h) ξ
      = (𝓕 (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := d)) h)
            : EuclideanSpace ℝ d → ℂ)) (toLp 2 ξ) := by
  unfold piFourierIntegral
  rw [Real.fourier_eq]
  rw [← MeasurePreserving.integral_comp (PiLp.volume_preserving_ofLp d)
    (MeasurableEquiv.toLp 2 (d → ℝ)).symm.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    Circle.smul_def, smul_eq_mul]
  have hinner : ∑ i, (ofLp v) i * ξ i = ⟪v, toLp 2 ξ⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [← hinner, mul_comm]
  rfl

theorem SchwartzMap.tsum_intVec_eq_tsum_piFourierIntegral (h : SchwartzMap (d → ℝ) ℂ) :
    ∑' n : d → ℤ, h (intVec n) = ∑' m : d → ℤ, piFourierIntegral h (intVec m) := by
  set f : SchwartzMap (EuclideanSpace ℝ d) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := d)) h with hf
  have key := _root_.SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace f 0
  simp only [zero_add, inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, mul_one] at key
  have hL : ∀ n : d → ℤ, f (WithLp.toLp 2 (fun i ↦ (n i : ℝ))) = h (intVec n) := fun n => by
    simp only [hf, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  have hR : ∀ m : d → ℤ, 𝓕 f (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) = piFourierIntegral h (intVec m) :=
    fun m => by rw [piFourierIntegral_eq_fourier_euclidean h (intVec m)]; rfl
  simp only [hL, hR] at key
  exact key

theorem SchwartzMap.tsum_add_intVec_eq_tsum_piFourierIntegral (h : SchwartzMap (d → ℝ) ℂ)
    (x : d → ℝ) :
    ∑' n : d → ℤ, h (x + intVec n)
      = ∑' m : d → ℤ, piFourierIntegral h (intVec m) * (𝐞 (∑ i, (m i : ℝ) * x i) : ℂ) := by
  set f : SchwartzMap (EuclideanSpace ℝ d) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (euclideanToPi (d := d)) h with hf
  have key := _root_.SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace f (toLp 2 x)
  have hL : ∀ n : d → ℤ, f (toLp 2 x + WithLp.toLp 2 (fun i ↦ (n i : ℝ))) = h (x + intVec n) :=
    fun n => by
    simp only [hf, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ← WithLp.toLp_add]
    rfl
  have hR : ∀ m : d → ℤ, 𝓕 f (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) = piFourierIntegral h (intVec m) :=
    fun m => by rw [piFourierIntegral_eq_fourier_euclidean h (intVec m)]; rfl
  have hχ : ∀ m : d → ℤ,
      (𝐞 ⟪(WithLp.toLp 2 (fun i ↦ (m i : ℝ)) : EuclideanSpace ℝ d), toLp 2 x⟫_ℝ : ℂ)
        = (𝐞 (∑ i, (m i : ℝ) * x i) : ℂ) := by
    intro m
    congr 2
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp only [hL, hR, hχ] at key
  exact key

end PiPoissonSummation

section LatticeTranslate

open PiPoissonSummation LinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

theorem solution
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (f : SchwartzMap V ℂ) (t : V) :
    ∑' x : L, f (t + x) =
      (ZLattice.covolume L μ : ℂ)⁻¹ *
        ∑' y : LinearMap.BilinForm.dualSubmodule B.flip L,
          VectorFourier.fourierIntegral 𝐞 μ B f y * (𝐞 (B t y) : ℂ) := by
  classical

  haveI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  haveI : Module.Free ℤ L := ZLattice.module_free ℝ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let bZ : Module.Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  let b : Module.Basis ι ℝ V := bZ.ofZLatticeBasis ℝ L
  have hb : ∀ i, b i = (bZ i : V) := fun i => bZ.ofZLatticeBasis_apply ℝ L i

  let A : (ι → ℝ) ≃L[ℝ] V := b.equivFun.symm.toContinuousLinearEquiv
  have hA : ∀ v : ι → ℝ, A v = ∑ i, v i • b i := fun v => by
    simp only [A, LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equivFun_symm_apply]
  have hA_intVec : ∀ n : ι → ℤ, A (intVec n) = ((bZ.equivFun.symm n : L) : V) := fun n => by
    rw [hA, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, hb]
    exact Int.cast_smul_eq_zsmul ℝ (n i) _

  set s : ι → ℝ := A.symm t with hs
  have ht : t = A s := (A.apply_symm_apply t).symm

  let h : SchwartzMap (ι → ℝ) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A f
  have hh : ∀ v, h v = f (A v) := fun v => by
    simp only [h, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]

  have hLHS : ∑' x : L, f (t + x) = ∑' n : ι → ℤ, h (s + intVec n) := by
    rw [← bZ.equivFun.symm.toEquiv.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [hh, A.map_add, ← ht, hA_intVec]
    rfl

  have hP : ∑' n : ι → ℤ, h (s + intVec n)
      = ∑' m : ι → ℤ, piFourierIntegral h (intVec m) * (𝐞 (∑ i, (m i : ℝ) * s i) : ℂ) :=
    PiPoissonSummation.SchwartzMap.tsum_add_intVec_eq_tsum_piFourierIntegral h s

  set ν : MeasureTheory.Measure V := Measure.map A volume with hν_def
  haveI : ν.IsAddHaarMeasure := A.isAddHaarMeasure_map volume
  set c : NNReal := Measure.addHaarScalarFactor μ ν with hc_def
  have hμν : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν

  have hνF : ν (ZSpan.fundamentalDomain b) = 1 := by
    rw [hν_def, Measure.map_apply A.continuous.measurable (ZSpan.fundamentalDomain_measurableSet b),
      ← A.image_symm_eq_preimage]
    have : (A.symm : V → ι → ℝ) '' ZSpan.fundamentalDomain b
        = ZSpan.fundamentalDomain (Pi.basisFun ℝ ι) := by
      rw [show ((A.symm : V → ι → ℝ)) = ⇑(b.equivFun : V ≃ₗ[ℝ] ι → ℝ) from rfl,
        ZSpan.map_fundamentalDomain]
      congr 1
      ext i j
      simp [Module.Basis.map_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [this, ZSpan.fundamentalDomain_pi_basisFun]
    simp [volume_pi, Measure.pi_pi, Real.volume_Ico]
  have hμF : μ (ZSpan.fundamentalDomain b) = c := by
    rw [hμν, Measure.smul_apply, hνF, ENNReal.smul_def, smul_eq_mul, mul_one]
  have hcov : ZLattice.covolume L μ = μ.real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain bZ μ)
  have hc : (c : ℝ) = ZLattice.covolume L μ := by
    rw [hcov, Measure.real, hμF, ENNReal.coe_toReal]
  have hc_ne : (c : ℝ) ≠ 0 := by rw [hc]; exact ZLattice.covolume_ne_zero L μ

  let bd : Module.Basis ι ℝ V := B.flip.dualBasis hB.flip b
  have hbd : ∀ i j, B (b j) (bd i) = if j = i then 1 else 0 := fun i j => by
    have := LinearMap.BilinForm.apply_dualBasis_left hB.flip b i j
    simpa only [bd, LinearMap.BilinForm.flip_apply] using this
  have hLd : LinearMap.BilinForm.dualSubmodule B.flip L = span ℤ (Set.range bd) := by
    rw [← bZ.ofZLatticeBasis_span ℝ L]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis B.flip hB.flip b
  let ψ : (ι → ℤ) ≃ LinearMap.BilinForm.dualSubmodule B.flip L :=
    ((bd.restrictScalars ℤ).equivFun.symm.toEquiv).trans (LinearEquiv.ofEq _ _ hLd.symm).toEquiv
  have hψ : ∀ k : ι → ℤ, ((ψ k : _) : V) = ∑ i, (k i : ℝ) • bd i := fun k => by
    simp only [ψ, Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.coe_ofEq_apply]
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, Module.Basis.restrictScalars_apply]
    exact (Int.cast_smul_eq_zsmul ℝ (k i) _).symm

  have hpair : ∀ (v : ι → ℝ) (k : ι → ℤ),
      B (A v) (∑ i, (k i : ℝ) • bd i) = ∑ i, v i * (k i : ℝ) := fun v k => by
    rw [hA]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hbd, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

  have hterm : ∀ k : ι → ℤ, piFourierIntegral h (intVec k)
      = ((ZLattice.covolume L μ : ℝ) : ℂ)⁻¹ * VectorFourier.fourierIntegral 𝐞 μ B f (ψ k) := by
    intro k
    have h1 : piFourierIntegral h (intVec k)
        = ∫ v : ι → ℝ, (fun w : V => f w * (𝐞 (-(B w (ψ k))) : ℂ)) (A v) := by
      unfold piFourierIntegral
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [hh, hψ, hpair, intVec]
    have h2 : ∫ v : ι → ℝ, (fun w : V => f w * (𝐞 (-(B w (ψ k))) : ℂ)) (A v)
        = ∫ w, f w * (𝐞 (-(B w (ψ k))) : ℂ) ∂ν := by
      have := MeasurableEmbedding.integral_map A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun w : V => f w * (𝐞 (-(B w (ψ k))) : ℂ)) (μ := volume)
      simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at this
      rw [hν_def, this]
    have h3 : VectorFourier.fourierIntegral 𝐞 μ B f (ψ k)
        = (c : ℝ) • ∫ w, f w * (𝐞 (-(B w (ψ k))) : ℂ) ∂ν := by
      rw [VectorFourier.fourierIntegral, hμν, integral_smul_nnreal_measure, NNReal.smul_def]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [Circle.smul_def, smul_eq_mul, mul_comm]
    rw [h1, h2, h3, ← hc, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc_ne, Complex.ofReal_one, one_mul]

  have hphase : ∀ k : ι → ℤ,
      (𝐞 (∑ i, (k i : ℝ) * s i) : ℂ) = (𝐞 (B t (ψ k)) : ℂ) := fun k => by
    rw [ht, hψ, hpair]
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

  rw [hLHS, hP, ← ψ.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hterm, hphase, mul_assoc]

end LatticeTranslate

end

end S_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
end P2MW

end

-- ----- statement stub ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral -----
section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open scoped FourierTransform SchwartzMap
theorem ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (f : 𝓢(V, ℂ)) (t : V) :
    ∑' x : L, f (t + x) =
      (ZLattice.covolume L μ : ℂ)⁻¹ *
        ∑' y : LinearMap.BilinForm.dualSubmodule B.flip L,
          VectorFourier.fourierIntegral 𝐞 μ B f y * (𝐞 (B t y) : ℂ) := by port_exact_reverting @P2MW.S_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral.solution
end
