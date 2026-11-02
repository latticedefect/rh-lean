import Mathlib
set_option maxHeartbeats 4000000
-- PORT of Prove2me closure of Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp (inlined; platform Definitions/Theorems imports replaced by inline sections)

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

-- ===== Solution of Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp =====
namespace Sol_2
section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory TopologicalSpace Set Filter Topology Complex

noncomputable section

namespace PoissonPiSol

variable {d : Type*} [Fintype d]

def ιZ (n : d → ℤ) : d → ℝ := fun i => (n i : ℝ)

@[scoped simp] lemma ιZ_apply (n : d → ℤ) (i : d) : ιZ n i = (n i : ℝ) := rfl

lemma ιZ_add (m n : d → ℤ) : ιZ (m + n) = ιZ m + ιZ n := by
  funext i; simp [ιZ]

def proj (y : d → ℝ) : UnitAddTorus d := fun i => ((y i : ℝ) : UnitAddCircle)

lemma proj_eq_piMap : (proj : (d → ℝ) → UnitAddTorus d) =
    Pi.map (fun _ : d => (QuotientAddGroup.mk : ℝ → UnitAddCircle)) := rfl

lemma isQuotientMap_proj : IsQuotientMap (proj : (d → ℝ) → UnitAddTorus d) := by
  rw [proj_eq_piMap]
  exact (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

lemma proj_add_ιZ (y : d → ℝ) (n : d → ℤ) : proj (y + ιZ n) = proj y := by
  funext i
  show (((y i + (n i : ℝ)) : ℝ) : UnitAddCircle) = ((y i : ℝ) : UnitAddCircle)
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨n i, by simp⟩

def ech (m : d → ℤ) (y : d → ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * y i : ℝ) : ℂ))

def echN (m : d → ℤ) (y : d → ℝ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * y i : ℝ) : ℂ)))

lemma norm_echN (m : d → ℤ) (y : d → ℝ) : ‖echN m y‖ = 1 := by
  unfold echN
  have : -(2 * Real.pi * Complex.I * (((∑ i, (m i : ℝ) * y i : ℝ)) : ℂ)) =
      ((-(2 * Real.pi * (∑ i, (m i : ℝ) * y i)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma continuous_echN (m : d → ℤ) : Continuous (echN m : (d → ℝ) → ℂ) := by
  unfold echN; fun_prop

lemma echN_add_ιZ (m n : d → ℤ) (y : d → ℝ) : echN m (y + ιZ n) = echN m y := by
  unfold echN
  have hsum : (∑ i, (m i : ℝ) * (y + ιZ n) i) = (∑ i, (m i : ℝ) * y i) + ((∑ i, m i * n i : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ιZ, mul_add]
  rw [hsum]
  have h2 : -(2 * (Real.pi : ℂ) * Complex.I * (((∑ i, (m i : ℝ) * y i) + ((∑ i, m i * n i : ℤ) : ℝ) : ℝ) : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (((∑ i, (m i : ℝ) * y i : ℝ)) : ℂ)) +
        ((-(∑ i, m i * n i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma mFourier_proj (m : d → ℤ) (y : d → ℝ) : UnitAddTorus.mFourier m (proj y) = ech m y := by
  simp only [UnitAddTorus.mFourier, proj, ContinuousMap.coe_mk, fourier_coe_apply, ech]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma mFourier_neg_proj (m : d → ℤ) (y : d → ℝ) : UnitAddTorus.mFourier (-m) (proj y) = echN m y := by
  rw [mFourier_proj]
  unfold ech echN
  congr 1
  push_cast
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

def cubeI (n : d → ℤ) : Set (d → ℝ) := {y | ∀ i, y i ∈ Ioc (n i : ℝ) (n i + 1)}

lemma cubeI_eq_pi (n : d → ℤ) : cubeI n = Set.pi Set.univ (fun i => Ioc (n i : ℝ) (n i + 1)) := by
  ext y; simp [cubeI]

lemma mem_cubeI_iff (n : d → ℤ) (y : d → ℝ) : y ∈ cubeI n ↔ ∀ i, ⌈y i⌉ = n i + 1 := by
  simp only [cubeI, mem_setOf_eq, mem_Ioc, Int.ceil_eq_iff]
  refine forall_congr' fun i => ?_
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma measurableSet_cubeI (n : d → ℤ) : MeasurableSet (cubeI n) := by
  rw [cubeI_eq_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma pairwise_disjoint_cubeI : Pairwise (Function.onFun Disjoint (cubeI (d := d))) := by
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro w hw hw'
  apply hkk'
  funext i
  have h1 := (mem_cubeI_iff k w).1 hw i
  have h2 := (mem_cubeI_iff k' w).1 hw' i
  omega

lemma iUnion_cubeI : (⋃ n : d → ℤ, cubeI n) = Set.univ := by
  refine Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨fun i => ⌈w i⌉ - 1, ?_⟩
  rw [mem_cubeI_iff]; intro i; ring

lemma volume_cubeI (n : d → ℤ) : volume (cubeI n) = 1 := by
  rw [cubeI_eq_pi, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioc]

lemma cubeI_zero : cubeI (0 : d → ℤ) = {y : d → ℝ | ∀ i, y i ∈ Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} := by
  ext y; simp [cubeI]

lemma preimage_cubeI (n : d → ℤ) : (fun y : d → ℝ => y + ιZ n) ⁻¹' cubeI n = cubeI 0 := by
  ext y
  simp only [mem_preimage, cubeI, mem_setOf_eq, Pi.add_apply, ιZ_apply, mem_Ioc, Pi.zero_apply, Int.cast_zero,
    zero_add]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem main (f : C(d → ℝ, ℂ))
    (h_norm : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (fun i => (n i : ℝ)))).restrict K‖)
    (h_sum : Summable fun n : d → ℤ => ∫ y : d → ℝ, echN n y * f y)
    (x : d → ℝ) :
    ∑' n : d → ℤ, f (x + fun i => (n i : ℝ)) = ∑' n : d → ℤ, (∫ y : d → ℝ, echN n y * f y) * ech n x := by
  classical

  set T : (d → ℤ) → C(d → ℝ, ℂ) := fun n => f.comp (ContinuousMap.addRight (ιZ n)) with hT
  have hTs : Summable T := ContinuousMap.summable_of_locally_summable_norm h_norm
  set F₀ : C(d → ℝ, ℂ) := ∑' n, T n with hF₀
  have hF₀_apply : ∀ y, F₀ y = ∑' n, f (y + ιZ n) := fun y => by
    rw [hF₀, ← ContinuousMap.tsum_apply hTs]; rfl
  have hF₀_per : ∀ (y : d → ℝ) (n : d → ℤ), F₀ (y + ιZ n) = F₀ y := by
    intro y n
    rw [hF₀_apply, hF₀_apply]
    conv_rhs => rw [← Equiv.tsum_eq (Equiv.addRight n)]
    refine tsum_congr fun c => ?_
    simp only [Equiv.coe_addRight, ιZ_add]
    rw [add_assoc, add_comm (ιZ n)]

  set sec : UnitAddTorus d → (d → ℝ) := fun t i => ((AddCircle.equivIoc 1 0 (t i)) : ℝ) with hsecdef
  have hsec : ∀ t, proj (sec t) = t := fun t => funext fun i => AddCircle.coe_equivIoc
  have hsecπ : ∀ y : d → ℝ, ∃ n : d → ℤ, sec (proj y) = y + ιZ n := by
    intro y
    have hex : ∀ i, ∃ k : ℤ, sec (proj y) i = y i + k := fun i => by
      have hi := congr_fun (hsec (proj y)) i
      simp only [proj] at hi
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hi
      obtain ⟨k, hk⟩ := hi
      refine ⟨k, ?_⟩
      have : (k : ℝ) = sec (proj y) i - y i := by simpa using hk
      linarith
    choose n hn using hex
    exact ⟨n, funext fun i => by simp [hn]⟩
  set G : UnitAddTorus d → ℂ := fun t => F₀ (sec t) with hGdef
  have hGπ : ∀ y, G (proj y) = F₀ y := fun y => by
    obtain ⟨n, hn⟩ := hsecπ y
    show F₀ (sec (proj y)) = F₀ y
    rw [hn, hF₀_per]
  have hGcont : Continuous G := by
    refine isQuotientMap_proj.continuous_iff.2 ?_
    have : G ∘ proj = (F₀ : (d → ℝ) → ℂ) := funext hGπ
    rw [this]; exact F₀.continuous
  set Gc : C(UnitAddTorus d, ℂ) := ⟨G, hGcont⟩ with hGc

  set K : Compacts (d → ℝ) := ⟨Set.pi Set.univ (fun _ : d => Icc (0 : ℝ) 1), isCompact_univ_pi fun _ => isCompact_Icc⟩
    with hK
  have hC0K : cubeI (0 : d → ℤ) ⊆ (K : Set (d → ℝ)) := by
    intro y hy
    simp only [hK, Compacts.coe_mk, mem_univ_pi, mem_Icc]
    intro i
    have := hy i
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc] at this
    exact ⟨this.1.le, this.2⟩
  have hT_apply : ∀ (n : d → ℤ) (z : d → ℝ), T n z = f (z + ιZ n) := fun n z => rfl

  have hbound0 : ∀ (m n : d → ℤ) (y : d → ℝ), y ∈ cubeI 0 → ‖echN m y * f (y + ιZ n)‖ ≤ ‖(T n).restrict K‖ := by
    intro m n y hy
    rw [norm_mul, norm_echN, one_mul]
    have : f (y + ιZ n) = (T n).restrict K ⟨y, hC0K hy⟩ := rfl
    rw [this]; exact ContinuousMap.norm_coe_le_norm _ _
  have hboundn : ∀ (m n : d → ℤ) (y : d → ℝ), y ∈ cubeI n → ‖echN m y * f y‖ ≤ ‖(T n).restrict K‖ := by
    intro m n y hy
    have hy0 : y - ιZ n ∈ cubeI 0 := by
      rw [← preimage_cubeI n, mem_preimage, sub_add_cancel]; exact hy
    have := hbound0 m n (y - ιZ n) hy0
    rwa [sub_add_cancel, norm_mul, norm_echN, one_mul, ← one_mul ‖f y‖, ← norm_echN m y, ← norm_mul] at this
  have hvol : ∀ n : d → ℤ, volume (cubeI n) < ⊤ := fun n => by rw [volume_cubeI]; exact ENNReal.one_lt_top
  have hcont0 : ∀ m n : d → ℤ, Continuous (fun y : d → ℝ => echN m y * f (y + ιZ n)) := fun m n =>
    (continuous_echN m).mul (f.continuous.comp (continuous_id.add continuous_const))
  have hcontn : ∀ m : d → ℤ, Continuous (fun y : d → ℝ => echN m y * f y) := fun m =>
    (continuous_echN m).mul f.continuous
  have hint0 : ∀ m n : d → ℤ, IntegrableOn (fun y => echN m y * f (y + ιZ n)) (cubeI 0) := fun m n =>
    Measure.integrableOn_of_bounded (hvol 0).ne (hcont0 m n).aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_cubeI 0)).2 (Filter.Eventually.of_forall (hbound0 m n)))
  have hintn : ∀ m n : d → ℤ, IntegrableOn (fun y => echN m y * f y) (cubeI n) := fun m n =>
    Measure.integrableOn_of_bounded (hvol n).ne (hcontn m).aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_cubeI n)).2 (Filter.Eventually.of_forall (hboundn m n)))
  have hnorm0 : ∀ m n : d → ℤ, ∫ y in cubeI 0, ‖echN m y * f (y + ιZ n)‖ ≤ ‖(T n).restrict K‖ := by
    intro m n
    calc ∫ y in cubeI 0, ‖echN m y * f (y + ιZ n)‖ ≤ ∫ y in cubeI (0 : d → ℤ), ‖(T n).restrict K‖ :=
          setIntegral_mono_on (hint0 m n).norm (integrableOn_const (hvol 0).ne) (measurableSet_cubeI 0)
            (hbound0 m n)
      _ = ‖(T n).restrict K‖ := by rw [setIntegral_const]; simp [measureReal_def, volume_cubeI]
  have hnormn : ∀ m n : d → ℤ, ∫ y in cubeI n, ‖echN m y * f y‖ ≤ ‖(T n).restrict K‖ := by
    intro m n
    calc ∫ y in cubeI n, ‖echN m y * f y‖ ≤ ∫ y in cubeI n, ‖(T n).restrict K‖ :=
          setIntegral_mono_on (hintn m n).norm (integrableOn_const (hvol n).ne) (measurableSet_cubeI n)
            (hboundn m n)
      _ = ‖(T n).restrict K‖ := by rw [setIntegral_const]; simp [measureReal_def, volume_cubeI]
  have hKsum : Summable fun n : d → ℤ => ‖(T n).restrict K‖ := h_norm K
  have hsum0 : ∀ m : d → ℤ, Summable fun n : d → ℤ => ∫ y in cubeI 0, ‖echN m y * f (y + ιZ n)‖ := fun m =>
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (hnorm0 m) hKsum
  have hsumn : ∀ m : d → ℤ, Summable fun n : d → ℤ => ∫ y in cubeI n, ‖echN m y * f y‖ := fun m =>
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (hnormn m) hKsum

  have hshift : ∀ m n : d → ℤ, ∫ y in cubeI 0, echN m y * f (y + ιZ n) = ∫ y in cubeI n, echN m y * f y := by
    intro m n
    have h := (measurePreserving_add_right (volume : Measure (d → ℝ)) (ιZ n)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (ιZ n)) (fun y => echN m y * f y) (cubeI n)
    rw [preimage_cubeI] at h
    rw [← h]
    refine setIntegral_congr_fun (measurableSet_cubeI 0) fun y _ => ?_
    rw [echN_add_ιZ]

  have hcoef_int : ∀ m : d → ℤ, Integrable (fun y : d → ℝ => echN m y * f y) := by
    intro m
    have h := integrableOn_iUnion_of_summable_integral_norm (hintn m) (hsumn m)
    rw [iUnion_cubeI] at h
    exact integrableOn_univ.1 h
  have hdecomp : ∀ m : d → ℤ, HasSum (fun n : d → ℤ => ∫ y in cubeI n, echN m y * f y) (∫ y, echN m y * f y) := by
    intro m
    have hIU : IntegrableOn (fun y : d → ℝ => echN m y * f y) (⋃ n : d → ℤ, cubeI n) := by
      rw [iUnion_cubeI]; exact (hcoef_int m).integrableOn
    have := hasSum_integral_iUnion measurableSet_cubeI pairwise_disjoint_cubeI hIU
    rwa [iUnion_cubeI, setIntegral_univ] at this

  have hset : {y : d → ℝ | ∀ i, y i ∈ Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} = cubeI 0 := by
    ext y; simp [cubeI]
  have hcoef : ∀ m : d → ℤ, UnitAddTorus.mFourierCoeff Gc m = ∫ y : d → ℝ, echN m y * f y := by
    intro m
    calc UnitAddTorus.mFourierCoeff Gc m
        = ∫ y in cubeI 0, UnitAddTorus.mFourier (-m) (proj y) • Gc (proj y) := by
          rw [UnitAddTorus.mFourierCoeff_eq_integral _ m 0, hset]
          rfl
      _ = ∫ y in cubeI 0, ∑' n : d → ℤ, echN m y * f (y + ιZ n) := by
          refine setIntegral_congr_fun (measurableSet_cubeI 0) fun y _ => ?_
          rw [mFourier_neg_proj, smul_eq_mul]
          show echN m y * G (proj y) = _
          rw [hGπ, hF₀_apply, ← tsum_mul_left]
      _ = ∑' n : d → ℤ, ∫ y in cubeI 0, echN m y * f (y + ιZ n) :=
          (integral_tsum_of_summable_integral_norm (hint0 m) (hsum0 m)).symm
      _ = ∑' n : d → ℤ, ∫ y in cubeI n, echN m y * f y := tsum_congr (hshift m)
      _ = ∫ y, echN m y * f y := (hdecomp m).tsum_eq

  have hsumm : Summable (UnitAddTorus.mFourierCoeff Gc) := by
    rw [show UnitAddTorus.mFourierCoeff Gc = fun n => ∫ y : d → ℝ, echN n y * f y from funext hcoef]
    exact h_sum
  have hS := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumm (proj x)
  have hGx : Gc (proj x) = ∑' n : d → ℤ, f (x + ιZ n) := by
    show G (proj x) = _
    rw [hGπ, hF₀_apply]
  rw [hGx] at hS
  simp only [hcoef, mFourier_proj, smul_eq_mul] at hS
  exact hS.tsum_eq.symm

end PoissonPiSol
p2m_reactivate "P2MW.S_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp.PoissonPiSol"

end
p2m_reactivate "P2MW.S_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp.PoissonPiSol"

open PoissonPiSol in
theorem solution
    {d : Type*} [Fintype d] (f : C(d → ℝ, ℂ))
    (h_norm : ∀ K : TopologicalSpace.Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (fun i => (n i : ℝ)))).restrict K‖)
    (h_sum : Summable fun n : d → ℤ =>
      ∫ y : d → ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * y i : ℝ) : ℂ))) * f y)
    (x : d → ℝ) :
    ∑' n : d → ℤ, f (x + fun i => (n i : ℝ)) =
      ∑' n : d → ℤ, (∫ y : d → ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * y i : ℝ) : ℂ))) * f y) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * x i : ℝ) : ℂ)) :=
  PoissonPiSol.main f h_norm h_sum x

end S_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp
end P2MW
export P2MW.S_Real_tsum_comp_add_intCast_eq_tsum_integral_mul_cexp (solution)

end
end Sol_2

-- ----- statement stub Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp -----
section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open MeasureTheory TopologicalSpace
theorem Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp
    {d : Type*} [Fintype d] (f : C(d → ℝ, ℂ))
    (h_norm : ∀ K : Compacts (d → ℝ),
      Summable fun n : d → ℤ => ‖(f.comp (ContinuousMap.addRight (fun i => (n i : ℝ)))).restrict K‖)
    (h_sum : Summable fun n : d → ℤ =>
      ∫ y : d → ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * y i : ℝ) : ℂ))) * f y)
    (x : d → ℝ) :
    ∑' n : d → ℤ, f (x + fun i => (n i : ℝ)) =
      ∑' n : d → ℤ, (∫ y : d → ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * y i : ℝ) : ℂ))) * f y) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * x i : ℝ) : ℂ)) := by port_exact_reverting @Sol_2.solution
end
