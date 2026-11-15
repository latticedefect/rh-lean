import V316Equivalence

noncomputable section
open Finset
open scoped BigOperators
namespace DesertTargetAudit.V316

/-! ### V316Sawtooth -/

example : ℕ → ℕ → ℝ := sawtooth

example : ∀ {q : ℕ} (_hq : 1 ≤ q) (n : ℕ),
    sawtooth q n = (((q - 1 : ℕ) : ℝ) - 2 * ((n % q : ℕ) : ℝ)) / (2 * (q : ℝ)) :=
  @sawtooth_eq_mod

example : ∀ {q : ℕ} (_hq : 1 ≤ q) (n : ℕ),
    |sawtooth q n| ≤ ((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) := @sawtooth_abs_le

example : ∀ {q : ℕ} (_hq : 1 ≤ q),
    2 * (((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ))) = 1 - 1 / (q : ℝ) := @two_mul_sawtooth_bound

example : ∀ {q : ℕ} (_hq : 1 ≤ q) (n : ℕ),
    sawtooth q (n + 1) - sawtooth q n =
      (if q ∣ n + 1 then (1 : ℝ) else 0) - 1 / (q : ℝ) := @sawtooth_succ_sub

example : ∀ {q : ℕ} (_hq : 1 ≤ q) {n : ℕ} (_hn : 1 ≤ n),
    sawtooth q n - sawtooth q (n - 1) =
      (if q ∣ n then (1 : ℝ) else 0) - 1 / (q : ℝ) := @sawtooth_sub_pred

example : ∀ (s a : ℕ → ℝ) {L R : ℕ} (_hLR : L ≤ R),
    ∑ n ∈ Finset.Icc L R, (s n - s (n - 1)) * a n =
      s R * a R - s (L - 1) * a L + ∑ n ∈ Finset.Ico L R, s n * (a n - a (n + 1)) :=
  @abel_Icc

/-! ### V316Shadow: guards -/

example : ∀ {w : ℝ} (_hw : w = 2 ∨ w = 4), 2 ≤ w ∧ w ≤ 4 := @two_width_bounds

example : ∀ {x : ℝ} (_hx : 256 ≤ x), 256 ≤ ⌈x⌉₊ := @ceil_ge_256

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    ⌈x⌉₊ + 2 < ⌈w * x⌉₊ := @ceil_add_two_lt

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    ⌈x⌉₊ + 2 ≤ ⌈w * x⌉₊ - 1 := @ceil_add_two_le_top

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    3 ≤ (V282.blk x w).card := @three_le_card

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    ⌈x⌉₊ ∈ V282.blk x w := @left_mem

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    ⌈w * x⌉₊ - 1 ∈ V282.blk x w := @right_mem

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) < w * x := @top_lt

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    (((⌈w * x⌉₊ - 1) / 2 : ℕ) : ℝ) < 2 * x := @senderTop_lt

/-! ### V316Shadow: minimizing node, valley, variation -/

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    ∃ k ∈ V282.blk x w, ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n :=
  @exists_min_node

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {k : ℕ}
    (_hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n),
    V298.ktilde x w k < 0 := @min_node_neg

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {k : ℕ}
    (_hk : k ∈ V282.blk x w)
    (_hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {n : ℕ} (_hLn : ⌈x⌉₊ ≤ n) (_hnk : n < k),
    V298.ktilde x w (n + 1) ≤ V298.ktilde x w n := @valley_left

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {k : ℕ}
    (_hk : k ∈ V282.blk x w)
    (_hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {n : ℕ} (_hkn : k ≤ n) (_hnR : n + 1 ≤ ⌈w * x⌉₊ - 1),
    V298.ktilde x w n ≤ V298.ktilde x w (n + 1) := @valley_right

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {k : ℕ}
    (_hk : k ∈ V282.blk x w)
    (_hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n),
    ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1),
        |V298.ktilde x w (n + 1) - V298.ktilde x w n| =
      V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) -
        2 * V298.ktilde x w k := @kernel_variation_eq

/-! ### V316Shadow: multiples sums, diagonal, zero cases -/

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hne : (V282.blk x w).Nonempty) {q : ℕ} (_hq : 1 ≤ q),
    ∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n), V298.ktilde x w n =
      sawtooth q (⌈w * x⌉₊ - 1) * V298.ktilde x w (⌈w * x⌉₊ - 1) -
        sawtooth q (⌈x⌉₊ - 1) * V298.ktilde x w ⌈x⌉₊ +
        ∑ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 1),
          sawtooth q n * (V298.ktilde x w n - V298.ktilde x w (n + 1)) :=
  @multiples_sum_eq_abel

example : ∀ (x w : ℝ) (_hL : 1 ≤ ⌈x⌉₊) {q : ℕ} (_hq : 1 ≤ q),
    V313.harmonicG x w q =
      (∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n), V298.ktilde x w n) -
        (if q ∈ V282.blk x w then V298.ktilde x w q else 0) :=
  @harmonicG_eq_multiples_sub_diag

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x), V313.harmonicG x w 0 = 0 := @harmonicG_zero

example : ∀ {x : ℝ} (w : ℝ) (_hx : 1 < x), V313.harmonicG x w 1 = 0 := @harmonicG_one

/-! ### V316Shadow: (T1), (T2) -/

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {k : ℕ}
    (_hk : k ∈ V282.blk x w)
    (_hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {q : ℕ} (_hq : 1 ≤ q),
    |∑ n ∈ (V282.blk x w).filter (fun n => q ∣ n), V298.ktilde x w n| ≤
      (1 - 1 / (q : ℝ)) *
        (V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) - V298.ktilde x w k) :=
  @multiples_abs_le

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {k : ℕ}
    (_hk : k ∈ V282.blk x w)
    (_hmin : ∀ n ∈ V282.blk x w, V298.ktilde x w k ≤ V298.ktilde x w n)
    {q : ℕ} (_hq : 1 ≤ q),
    |V313.harmonicG x w q| ≤
      (1 - 1 / (q : ℝ)) *
          (V298.ktilde x w ⌈x⌉₊ + V298.ktilde x w (⌈w * x⌉₊ - 1) +
            |V298.ktilde x w k|) +
        (if q ∈ V282.blk x w then |V298.ktilde x w q| else 0) :=
  @harmonicG_abs_le_valley

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) (q : ℕ),
    |V313.harmonicG x w q| ≤ 4 * V298.M0 / Real.sqrt x := @harmonicG_abs_le_uniform

/-! ### V316Split: (T3) -/

example : ∀ (_x _w : ℝ) (_Y : ℕ), ℝ := @smallShadow

example : ∀ (_x _w : ℝ) (_Y : ℕ), ℝ := @largeShadow

example : ∀ (_η _x _w : ℝ), ℕ := @cutoff

example : ∀ (x w : ℝ) (Y : ℕ), smallShadow x w Y =
    - ∑ q ∈ Finset.Icc 2 Y,
        (ArithmeticFunction.vonMangoldt q : ℝ) * V313.harmonicG x w q := fun _ _ _ => rfl

example : ∀ (x w : ℝ) (Y : ℕ), largeShadow x w Y =
    - ∑ q ∈ (Finset.Icc 2 ((⌈w * x⌉₊ - 1) / 2)).filter (fun q => Y < q),
        (ArithmeticFunction.vonMangoldt q : ℝ) * V313.harmonicG x w q := fun _ _ _ => rfl

example : ∀ (η x w : ℝ), cutoff η x w =
    min ((⌈w * x⌉₊ - 1) / 2) ⌊x ^ (1 / 2 + η)⌋₊ := fun _ _ _ => rfl

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x) {Y : ℕ} (_hY : Y ≤ (⌈w * x⌉₊ - 1) / 2),
    V298.Dtilde x w V282.f = smallShadow x w Y + largeShadow x w Y :=
  @Dtilde_eq_small_add_large

example : ∀ (x w : ℝ) {Y : ℕ} (_hY : 1 ≤ Y),
    largeShadow x w Y =
      - ∑ q ∈ Finset.Icc (Y + 1) ((⌈w * x⌉₊ - 1) / 2),
          (ArithmeticFunction.vonMangoldt q : ℝ) * V313.harmonicG x w q :=
  @largeShadow_eq_Icc

example : ∀ (η x w : ℝ), cutoff η x w ≤ (⌈w * x⌉₊ - 1) / 2 := @cutoff_le_top

example : ∀ {x : ℝ} (_hx : 0 ≤ x) (η w : ℝ),
    (cutoff η x w : ℝ) ≤ x ^ (1 / 2 + η) := @cutoff_cast_le

example : ∀ (Y : ℕ), ((Finset.Icc 2 Y).card : ℝ) ≤ (Y : ℝ) := @card_Icc_two_le

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {q : ℕ}
    (_hq2 : 2 ≤ q) (_hqN : q ≤ (⌈w * x⌉₊ - 1) / 2),
    Real.log (q : ℝ) ≤ Real.log (2 * x) := @log_sender_le

example : ∀ {x : ℝ} (_hx : 0 < x) (η : ℝ),
    x ^ (1 / 2 + η) / Real.sqrt x = x ^ η := @rpow_half_add_div_sqrt

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) {Y : ℕ}
    (_hY : Y ≤ (⌈w * x⌉₊ - 1) / 2),
    |smallShadow x w Y| ≤ 4 * V298.M0 / Real.sqrt x * (Y : ℝ) * Real.log (2 * x) :=
  @smallShadow_abs_le

example : ∀ {x w : ℝ} (η : ℝ) (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    |smallShadow x w (cutoff η x w)| ≤
        4 * V298.M0 / Real.sqrt x * (cutoff η x w : ℝ) * Real.log (2 * x) ∧
      4 * V298.M0 / Real.sqrt x * (cutoff η x w : ℝ) * Real.log (2 * x) ≤
        4 * V298.M0 * x ^ η * Real.log (2 * x) := @smallShadow_cutoff_abs_le

example : ∀ {x w : ℝ} (η : ℝ) (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    |smallShadow x w (cutoff η x w)| ≤ 4 * V298.M0 * x ^ η * Real.log (2 * x) :=
  @smallShadow_cutoff_abs_le_rpow_log

/-! ### V316Equivalence: (T4) -/

example : ∀ (ε : ℝ), etaOf ε = min (ε / 2) (1 / 4) := fun _ => rfl

example : ∀ (ε : ℝ), absorbConst ε = 4 * V298.M0 * (Real.log 2 + 1 / (ε - etaOf ε)) :=
  fun _ => rfl

example : ∀ (σ : ℝ), LargeSenderBound σ ↔
    ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
      ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
        σ * largeShadow x w (cutoff (etaOf ε) x w) ≤ C * x ^ ε := fun _ => Iff.rfl

example : ∀ (σ : ℝ), V305.OneSidedProjectedTwoWidthBound σ ↔
    ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
      ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
        σ * V298.Dtilde x w V282.f ≤ C * x ^ ε := fun _ => Iff.rfl

example : ∀ {ε : ℝ} (_hε : 0 < ε), 0 < etaOf ε := @etaOf_pos

example : ∀ (ε : ℝ), etaOf ε ≤ 1 / 4 := @etaOf_le_quarter

example : ∀ {ε : ℝ} (_hε : 0 < ε), etaOf ε < ε := @etaOf_lt

example : ∀ {ε : ℝ} (_hε : 0 < ε), 0 < ε - etaOf ε := @delta_pos

example : ∀ {ε : ℝ} (_hε : 0 < ε), 0 ≤ absorbConst ε := @absorbConst_nonneg

example : ∀ {x δ : ℝ} (_hx : 1 ≤ x) (_hδ : 0 < δ),
    Real.log (2 * x) ≤ (Real.log 2 + 1 / δ) * x ^ δ := @log_two_mul_le

example : ∀ {x w ε : ℝ} (_hε : 0 < ε) (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    |smallShadow x w (cutoff (etaOf ε) x w)| ≤ absorbConst ε * x ^ ε :=
  @smallShadow_cutoff_abs_le_rpow

example : ∀ (σ : ℝ),
    V305.OneSidedProjectedTwoWidthBound σ ↔ LargeSenderBound σ := @oneSided_iff_largeSender

example : LargeSenderBound 0 := largeSenderBound_zero

end DesertTargetAudit.V316

#print DesertTargetAudit.V316.sawtooth
#check DesertTargetAudit.V316.sawtooth_eq_mod
#check DesertTargetAudit.V316.sawtooth_abs_le
#check DesertTargetAudit.V316.two_mul_sawtooth_bound
#check DesertTargetAudit.V316.sawtooth_succ_sub
#check DesertTargetAudit.V316.sawtooth_sub_pred
#check DesertTargetAudit.V316.abel_Icc
#check DesertTargetAudit.V316.two_width_bounds
#check DesertTargetAudit.V316.ceil_ge_256
#check DesertTargetAudit.V316.ceil_add_two_lt
#check DesertTargetAudit.V316.ceil_add_two_le_top
#check DesertTargetAudit.V316.three_le_card
#check DesertTargetAudit.V316.left_mem
#check DesertTargetAudit.V316.right_mem
#check DesertTargetAudit.V316.top_lt
#check DesertTargetAudit.V316.senderTop_lt
#check DesertTargetAudit.V316.exists_min_node
#check DesertTargetAudit.V316.min_node_neg
#check DesertTargetAudit.V316.valley_left
#check DesertTargetAudit.V316.valley_right
#check DesertTargetAudit.V316.kernel_variation_eq
#check DesertTargetAudit.V316.multiples_sum_eq_abel
#check DesertTargetAudit.V316.harmonicG_eq_multiples_sub_diag
#check DesertTargetAudit.V316.harmonicG_zero
#check DesertTargetAudit.V316.harmonicG_one
#check DesertTargetAudit.V316.multiples_abs_le
#check DesertTargetAudit.V316.harmonicG_abs_le_valley
#check DesertTargetAudit.V316.harmonicG_abs_le_uniform
#print DesertTargetAudit.V316.smallShadow
#print DesertTargetAudit.V316.largeShadow
#print DesertTargetAudit.V316.cutoff
#check DesertTargetAudit.V316.Dtilde_eq_small_add_large
#check DesertTargetAudit.V316.largeShadow_eq_Icc
#check DesertTargetAudit.V316.cutoff_le_top
#check DesertTargetAudit.V316.cutoff_cast_le
#check DesertTargetAudit.V316.card_Icc_two_le
#check DesertTargetAudit.V316.log_sender_le
#check DesertTargetAudit.V316.rpow_half_add_div_sqrt
#check DesertTargetAudit.V316.smallShadow_abs_le
#check DesertTargetAudit.V316.smallShadow_cutoff_abs_le
#check DesertTargetAudit.V316.smallShadow_cutoff_abs_le_rpow_log
#print DesertTargetAudit.V316.etaOf
#print DesertTargetAudit.V316.absorbConst
#print DesertTargetAudit.V316.LargeSenderBound
#check DesertTargetAudit.V316.etaOf_pos
#check DesertTargetAudit.V316.etaOf_le_quarter
#check DesertTargetAudit.V316.etaOf_lt
#check DesertTargetAudit.V316.delta_pos
#check DesertTargetAudit.V316.absorbConst_nonneg
#check DesertTargetAudit.V316.log_two_mul_le
#check DesertTargetAudit.V316.smallShadow_cutoff_abs_le_rpow
#check DesertTargetAudit.V316.oneSided_iff_largeSender
#check DesertTargetAudit.V316.largeSenderBound_zero
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.f
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V298.B0
#print DesertTargetAudit.V298.M0
#print DesertTargetAudit.V313.harmonicG
#print DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound
#check DesertTargetAudit.V313.Dtilde_f_eq_neg_sum_harmonicG_Icc
#check DesertTargetAudit.V313.harmonicG_eq_sum_window
#check DesertTargetAudit.V313.harmonicG_eq_zero_of_gt_half
#check DesertTargetAudit.V313.sum_Ico_filter_dvd_two_mul_le
#check DesertTargetAudit.V312.ktilde_le_max
#check DesertTargetAudit.V312.ktilde_endpoints_pos
#check DesertTargetAudit.V298.ktilde_abs_le
#check DesertTargetAudit.V298.ktilde_sum_zero
#check DesertTargetAudit.V298.variance_lower

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`V316Sawtooth, `V316Shadow, `V316Split, `V316Equivalence]
  let isOwned := fun (n : Lean.Name) => ownedModules.contains (modOf n)
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if isOwned name then
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if !isOwned u then
          used := used.insert u
  for modName in ownedModules do
    let count := (names.filter fun n => modOf n == modName).size
    Lean.logInfo m!"V316_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V316_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V316_DIRECT declaration={u} module={modOf u}"

    let axioms ← Lean.collectAxioms u
    Lean.logInfo m!"V316_SUPPLIER_AXIOMS declaration={u} axioms={axioms.qsort Lean.Name.lt |>.toList}"
