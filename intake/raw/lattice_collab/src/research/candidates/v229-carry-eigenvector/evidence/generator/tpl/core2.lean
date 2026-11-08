
theorem toVec_mulV (x y : V8) : (mulV x y).toVec = latticeProduct x.toVec y.toVec := by
  funext k
  fin_cases k <;>
    simp only [latticeProduct, Fin.sum_univ_eight, Generations.octC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      toVec0, toVec1, toVec2, toVec3, toVec4, toVec5, toVec6, toVec7, mulV] <;> ring

theorem nV_eq (v : V8) : nV v = latticeN v.toVec := by
  simp only [nV, latticeN, toVec0, toVec1, toVec2, toVec3, toVec4, toVec5, toVec6, toVec7]
  ring

theorem ofVec_latticeProduct (c d : VecZ) :
    V8.ofVec (latticeProduct c d) = mulV (V8.ofVec c) (V8.ofVec d) := by
  apply toVec_inj
  rw [toVec_ofVec, toVec_mulV, toVec_ofVec, toVec_ofVec]

/-! ### The units (V228) in the mirror -/

def unitsV : List V8 := V228.unitList.map V8.ofVec

theorem unitsV_map : unitsV.map V8.toVec = V228.unitList := by
  simp [unitsV, List.map_map, Function.comp_def, toVec_ofVec]

theorem mem_unitsV {v : V8} : v ∈ unitsV ↔ v.toVec ∈ V228.unitList := by
  constructor
  · intro h
    rw [← unitsV_map]
    exact List.mem_map_of_mem h
  · intro h
    rw [← ofVec_toVec v]
    exact List.mem_map_of_mem h

/-! ## (B) Automorphisms of the octavian ring in coefficient coordinates -/

/-- An integer-linear map of coefficient vectors preserving the original product,
the norm, the real coordinate and the identity (a ring automorphism of the octavians). -/
structure IsAut (g : VecZ → VecZ) : Prop where
  map_add : ∀ c d, g (c + d) = g c + g d
  map_smul : ∀ (k : ℤ) (c : VecZ), g (k • c) = k • g c
  map_mul : ∀ c d, g (latticeProduct c d) = latticeProduct (g c) (g d)
  map_norm : ∀ c, latticeN (g c) = latticeN c
  map_re : ∀ c, g c 0 = c 0
  map_one : g V228.oneC = V228.oneC

/-- An automorphism with an automorphism left inverse. -/
def AutPair (g : VecZ → VecZ) : Prop := IsAut g ∧ ∃ h : VecZ → VecZ, IsAut h ∧ ∀ c, h (g c) = c

theorem IsAut.of_inverse {g h : VecZ → VecZ} (hg : IsAut g) (hl : ∀ c, h (g c) = c)
    (hr : ∀ c, g (h c) = c) : IsAut h where
  map_add c d := by
    have e := hg.map_add (h c) (h d)
    rw [hr, hr] at e
    calc h (c + d) = h (g (h c + h d)) := by rw [e]
      _ = h c + h d := hl _
  map_smul k c := by
    have e := hg.map_smul k (h c)
    rw [hr] at e
    calc h (k • c) = h (g (k • h c)) := by rw [e]
      _ = k • h c := hl _
  map_mul c d := by
    have e := hg.map_mul (h c) (h d)
    rw [hr, hr] at e
    calc h (latticeProduct c d) = h (g (latticeProduct (h c) (h d))) := by rw [e]
      _ = latticeProduct (h c) (h d) := hl _
  map_norm c := by rw [← hg.map_norm (h c), hr]
  map_re c := by rw [← hg.map_re (h c), hr]
  map_one := by
    conv_lhs => rw [← hg.map_one]
    exact hl _

theorem isAut_of_V8 (g : V8 → V8)
    (hadd : ∀ x y, g (addV x y) = addV (g x) (g y))
    (hsmul : ∀ (k : ℤ) x, g (smulV k x) = smulV k (g x))
    (hmul : ∀ x y, g (mulV x y) = mulV (g x) (g y))
    (hn : ∀ x, nV (g x) = nV x) (hre : ∀ x, (g x).a0 = x.a0) (hone : g oneV = oneV) :
    IsAut (fun c => (g (V8.ofVec c)).toVec) where
  map_add c d := by
    show (g (addV (V8.ofVec c) (V8.ofVec d))).toVec = _
    rw [hadd, toVec_addV]
  map_smul k c := by
    show (g (smulV k (V8.ofVec c))).toVec = _
    rw [hsmul, toVec_smulV]
  map_mul c d := by
    show (g (V8.ofVec (latticeProduct c d))).toVec = _
    rw [ofVec_latticeProduct, hmul, toVec_mulV]
  map_norm c := by
    show latticeN (g (V8.ofVec c)).toVec = _
    rw [← nV_eq, hn, nV_eq, toVec_ofVec]
  map_re c := hre (V8.ofVec c)
  map_one := by
    show (g (V8.ofVec V228.oneC)).toVec = _
    rw [show V8.ofVec V228.oneC = oneV from rfl, hone, toVec_oneV]

theorem IsAut.unit_mem {g : VecZ → VecZ} (hg : IsAut g) {u : VecZ} (hu : u ∈ V228.unitList) :
    g u ∈ V228.unitList := by
  rw [V228.mem_unitList_iff, hg.map_norm]
  exact (V228.mem_unitList_iff u).1 hu

/-- An automorphism permutes the 240 units. -/
theorem IsAut.unit_perm {g h : VecZ → VecZ} (hg : IsAut g) (hl : ∀ c, h (g c) = c) :
    (V228.unitList.map g).Perm V228.unitList :=
  V228.perm_of_maps_to g (fun _ hd => hg.unit_mem hd) (fun d _ d' _ e => by rw [← hl d, e, hl])

theorem IsAut.even {g : VecZ → VecZ} (hg : IsAut g) {w : VecZ} (hw : Even8 w) : Even8 (g w) := by
  have hw2 : w = (2 : ℤ) • fun i => w i / 2 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hw i)).symm
  intro i
  rw [hw2, hg.map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_right 2 _

/-! ## (C) The intrinsic split, the eigenfunction and the carry operator -/

/-- `c = 2 e + f` with imaginary units `e, f` and `(1 + e)(1 + f) ∈ 2·(octavians)`. -/
def Hsplit (c : VecZ) : Prop :=
  ∃ e ∈ V228.unitList, ∃ f ∈ V228.unitList, e 0 = 0 ∧ f 0 = 0 ∧ c = (2 : ℤ) • e + f ∧
    Even8 (latticeProduct (V228.oneC + e) (V228.oneC + f))

theorem IsAut.hsplit {g : VecZ → VecZ} (hg : IsAut g) {c : VecZ} (h : Hsplit c) : Hsplit (g c) := by
  obtain ⟨e, he, f, hf, he0, hf0, rfl, hev⟩ := h
  refine ⟨g e, hg.unit_mem he, g f, hg.unit_mem hf, by rw [hg.map_re, he0],
    by rw [hg.map_re, hf0], by rw [hg.map_add, hg.map_smul], ?_⟩
  have h2 := hg.even hev
  rwa [hg.map_mul, hg.map_add, hg.map_add, hg.map_one] at h2

/-- The intrinsic form of the eigenfunction. -/
noncomputable def PsiI (c : VecZ) : ℤ := by
  classical
  exact if latticeN c = 5 ∧ c 0 = 0 then (if Hsplit c then -4 else 1) else 0

/-- The carry operator `(K1 f)(c) = Σ_{u ∈ unitList} f (u ⋆ c)`. -/
def K1 (f : VecZ → ℤ) (c : VecZ) : ℤ := (V228.unitList.map fun u => f (latticeProduct u c)).sum

/-- The loop defect `D = K1² - 240 K1`. -/
def Ddefect (f : VecZ → ℤ) (c : VecZ) : ℤ := K1 (K1 f) c - 240 * K1 f c

/-- The pointwise eigen-relation at `c` (for the intrinsic form). -/
def Q (c : VecZ) : Prop := K1 PsiI c = 40 * PsiI c

/-- A property invariant under every automorphism pair. -/
def AutInv (P : VecZ → Prop) : Prop := ∀ g, AutPair g → ∀ c, P (g c) ↔ P c

theorem hsplit_inv : AutInv Hsplit := by
  rintro g ⟨hg, h, hh, hl⟩ c
  exact ⟨fun H => by simpa [hl] using hh.hsplit H, hg.hsplit⟩

theorem isIm5_inv : AutInv IsIm5 := by
  rintro g ⟨hg, -⟩ c
  rw [isIm5_iff, isIm5_iff, hg.map_norm, hg.map_re]

theorem PsiI_map {g : VecZ → VecZ} (hp : AutPair g) (c : VecZ) : PsiI (g c) = PsiI c := by
  have hs := hsplit_inv g hp c
  unfold PsiI
  rw [hp.1.map_norm, hp.1.map_re]
  by_cases H : Hsplit c
  · rw [if_pos (hs.2 H), if_pos H]
  · rw [if_neg (fun h' => H (hs.1 h')), if_neg H]

theorem K1_map {g : VecZ → VecZ} (hp : AutPair g) {f : VecZ → ℤ} (hf : ∀ y, f (g y) = f y)
    (c : VecZ) : K1 f (g c) = K1 f c := by
  obtain ⟨hg, h, -, hl⟩ := hp
  unfold K1
  have hperm := ((hg.unit_perm hl).map (fun u => f (latticeProduct u (g c)))).sum_eq
  rw [← hperm, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply, ← hg.map_mul, hf]

theorem Q_inv : AutInv Q := by
  intro g hp c
  unfold Q
  rw [K1_map hp (PsiI_map hp), PsiI_map hp]

/-! ### The computational form of the eigenfunction -/

def imagUnitsV : List V8 := unitsV.filter fun f => f.a0 == 0

/-- One candidate `f` for `v = 2 e + f`, with `e = (v - f) / 2`. -/
def testV (v f : V8) : Bool :=
  evenV (subV v f) && nV (halfV (subV v f)) == 1 && (halfV (subV v f)).a0 == 0 &&
    evenV (mulV (addV oneV (halfV (subV v f))) (addV oneV f))

def HV (v : V8) : Bool := imagUnitsV.any (testV v)

theorem HV_iff (v : V8) : HV v = true ↔ Hsplit v.toVec := by
  constructor
  · intro h
    obtain ⟨f, hf, ht⟩ := List.any_eq_true.1 h
    rw [imagUnitsV, List.mem_filter, beq_iff_eq] at hf
    simp only [testV, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨hz, hn⟩, h0⟩, hp⟩ := ht
    refine ⟨(halfV (subV v f)).toVec, ?_, f.toVec, mem_unitsV.1 hf.1, h0, hf.2, ?_, ?_⟩
    · rw [V228.mem_unitList_iff, ← nV_eq]
      exact hn
    · have hv : v = addV (smulV 2 (halfV (subV v f))) f := by
        simp only [evenV, Bool.and_eq_true, beq_iff_eq, subV] at hz
        obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz
        ext <;> simp only [addV, smulV, halfV, subV] <;> omega
      conv_lhs => rw [hv]
      rw [toVec_addV, toVec_smulV]
    · rw [evenV_iff, toVec_mulV, toVec_addV, toVec_addV, toVec_oneV] at hp
      exact hp
  · rintro ⟨e, he, f, hf, he0, hf0, hc, hev⟩
    apply List.any_eq_true.2
    refine ⟨V8.ofVec f, ?_, ?_⟩
    · rw [imagUnitsV, List.mem_filter, mem_unitsV, toVec_ofVec, beq_iff_eq]
      exact ⟨hf, hf0⟩
    · have hv : v = addV (smulV 2 (V8.ofVec e)) (V8.ofVec f) :=
        toVec_inj (by rw [hc, toVec_addV, toVec_smulV, toVec_ofVec, toVec_ofVec])
      have hsub : subV v (V8.ofVec f) = smulV 2 (V8.ofVec e) := by
        rw [hv]
        ext <;> simp only [subV, addV, smulV] <;> ring
      have hhalf : halfV (smulV 2 (V8.ofVec e)) = V8.ofVec e := by
        ext <;> simp only [halfV, smulV] <;> omega
      simp only [testV, hsub, hhalf, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨?_, ?_⟩, he0⟩, ?_⟩
      · simp only [evenV, smulV, Bool.and_eq_true, beq_iff_eq, Int.mul_emod_right, and_self]
      · rw [nV_eq, toVec_ofVec, ← V228.mem_unitList_iff]
        exact he
      · rw [evenV_iff, toVec_mulV, toVec_addV, toVec_addV, toVec_oneV, toVec_ofVec, toVec_ofVec]
        exact hev

def PsiV (v : V8) : ℤ := if nV v = 5 ∧ v.a0 = 0 then (if HV v = true then -4 else 1) else 0

theorem PsiV_eq (v : V8) : PsiV v = PsiI v.toVec := by
  have hiff : (nV v = 5 ∧ v.a0 = 0) ↔ (latticeN v.toVec = 5 ∧ v.toVec 0 = 0) := by
    rw [nV_eq]
    exact Iff.rfl
  unfold PsiV PsiI
  by_cases h1 : nV v = 5 ∧ v.a0 = 0
  · rw [if_pos h1, if_pos (hiff.1 h1)]
    by_cases h2 : Hsplit v.toVec
    · rw [if_pos ((HV_iff v).2 h2), if_pos h2]
    · rw [if_neg (fun h => h2 ((HV_iff v).1 h)), if_neg h2]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]

def K1V (v : V8) : ℤ := (unitsV.map fun u => PsiV (mulV u v)).sum

theorem K1V_eq (v : V8) : K1V v = K1 PsiI v.toVec := by
  unfold K1V K1
  rw [← unitsV_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply, PsiV_eq, toVec_mulV]

theorem Q_of_V8 {v : V8} (h : K1V v = 40 * PsiV v) : Q v.toVec := by
  unfold Q
  rw [← K1V_eq, ← PsiV_eq]
  exact h
