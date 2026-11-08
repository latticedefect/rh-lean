
def applyWordW (w : List ℕ) (x : W8) : W8 := w.foldl (fun x l => genW l x) x

theorem decV_applyWordW : ∀ (w : List ℕ) (x : W8), decV (applyWordW w x) = applyWord w (decV x)
  | [], _ => rfl
  | l :: w, x => by
    show decV (applyWordW w (genW l x)) = applyWord w (genV l (decV x))
    rw [decV_applyWordW w, decV_genW]

/-! ## (D) Enumeration of the norm-5 shell (Fincke-Pohst in the triangular coordinates
`144 latticeN c = Σ w_i k_i²` of V228 `latticeN_expand`) -/

def lvl (p d w r B : ℤ) : List ℤ :=
  (V228.rng p d B).filter fun x => decide (w * ((p + d * x) * (p + d * x)) ≤ r)

def lvlEq (p d w r B : ℤ) : List ℤ :=
  (V228.rng p d B).filter fun x => decide (w * ((p + d * x) * (p + d * x)) = r)

theorem mem_lvl {p d w r B x : ℤ} (hd : 0 < d) (hB : |p + d * x| ≤ B)
    (hr : w * ((p + d * x) * (p + d * x)) ≤ r) : x ∈ lvl p d w r B :=
  List.mem_filter.2 ⟨V228.mem_rng hd hB, decide_eq_true hr⟩

theorem mem_lvlEq {p d w r B x : ℤ} (hd : 0 < d) (hB : |p + d * x| ≤ B)
    (hr : w * ((p + d * x) * (p + d * x)) = r) : x ∈ lvlEq p d w r B :=
  List.mem_filter.2 ⟨V228.mem_rng hd hB, decide_eq_true hr⟩

/-- The chunk labels `(c 0, c 1)`. -/
def pairsC : List (ℤ × ℤ) :=
  (lvl 0 6 1 720 26).flatMap fun x0 =>
    (lvl 0 3 2 (720 - 1 * ((0 + 6 * x0) * (0 + 6 * x0))) 18).map fun x1 => (x0, x1)

/-- The norm-5 coefficient vectors with `c 0 = x0`, `c 1 = x1`, in lexicographic order. -/
def enumChunk (x0 x1 : ℤ) : List V8 :=
  let r2 := 720 - 1 * ((6 * x0) * (6 * x0)) - 2 * ((3 * x1) * (3 * x1))
  (lvl 0 2 3 r2 15).flatMap fun x2 =>
  let r3 := r2 - 3 * ((2 * x2) * (2 * x2))
  (lvl (3 * x1 - 8 * x2) 2 6 r3 10).flatMap fun x3 =>
  let r4 := r3 - 6 * ((3 * x1 - 8 * x2 + 2 * x3) * (3 * x1 - 8 * x2 + 2 * x3))
  (lvl (6 * x2) 12 1 r4 26).flatMap fun x4 =>
  let r5 := r4 - (6 * x2 + 12 * x4) * (6 * x2 + 12 * x4)
  (lvl (-3 * x1 + 24 * x3) 6 2 r5 18).flatMap fun x5 =>
  let r6 := r5 - 2 * ((-3 * x1 + 24 * x3 + 6 * x5) * (-3 * x1 + 24 * x3 + 6 * x5))
  (lvl (6 * x0 - 8 * x2 + 32 * x3) 12 3 r6 15).flatMap fun x6 =>
  let r7 := r6 - 3 * ((6 * x0 - 8 * x2 + 32 * x3 + 12 * x6) *
    (6 * x0 - 8 * x2 + 32 * x3 + 12 * x6))
  (lvlEq (3 * x1 - 8 * x2 + 6 * x3 - 6 * x5) 12 6 r7 10).map fun x7 =>
    (⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ : V8)

theorem abs_le_of_sq_lt' {x B : ℤ} (hB : 0 ≤ B) (h : x ^ 2 < (B + 1) ^ 2) : |x| ≤ B :=
  Int.lt_add_one_iff.mp (abs_lt_of_sq_lt_sq h (by omega))

/-- Completeness of the enumeration: every norm-5 coefficient vector is listed. -/
theorem mem_enum {c : VecZ} (h : latticeN c = 5) :
    (c 0, c 1) ∈ pairsC ∧ V8.ofVec c ∈ enumChunk (c 0) (c 1) := by
  have he := V228.latticeN_expand c
  rw [h] at he
  have s0 := sq_nonneg (6 * c 0)
  have s1 := sq_nonneg (3 * c 1)
  have s2 := sq_nonneg (2 * c 2)
  have s3 := sq_nonneg (3 * c 1 - 8 * c 2 + 2 * c 3)
  have s4 := sq_nonneg (6 * c 2 + 12 * c 4)
  have s5 := sq_nonneg (-3 * c 1 + 24 * c 3 + 6 * c 5)
  have s6 := sq_nonneg (6 * c 0 - 8 * c 2 + 32 * c 3 + 12 * c 6)
  have s7 := sq_nonneg (3 * c 1 - 8 * c 2 + 6 * c 3 - 6 * c 5 + 12 * c 7)
  have b0 : |0 + 6 * c 0| ≤ 26 := by
    rw [zero_add]; exact abs_le_of_sq_lt' (by norm_num) (by linarith)
  have b1 : |0 + 3 * c 1| ≤ 18 := by
    rw [zero_add]; exact abs_le_of_sq_lt' (by norm_num) (by linarith)
  have b2 : |0 + 2 * c 2| ≤ 15 := by
    rw [zero_add]; exact abs_le_of_sq_lt' (by norm_num) (by linarith)
  have b3 : |3 * c 1 - 8 * c 2 + 2 * c 3| ≤ 10 := abs_le_of_sq_lt' (by norm_num) (by linarith)
  have b4 : |6 * c 2 + 12 * c 4| ≤ 26 := abs_le_of_sq_lt' (by norm_num) (by linarith)
  have b5 : |-3 * c 1 + 24 * c 3 + 6 * c 5| ≤ 18 := abs_le_of_sq_lt' (by norm_num) (by linarith)
  have b6 : |6 * c 0 - 8 * c 2 + 32 * c 3 + 12 * c 6| ≤ 15 :=
    abs_le_of_sq_lt' (by norm_num) (by linarith)
  have b7 : |3 * c 1 - 8 * c 2 + 6 * c 3 - 6 * c 5 + 12 * c 7| ≤ 10 :=
    abs_le_of_sq_lt' (by norm_num) (by linarith)
  refine ⟨?_, ?_⟩
  · simp only [pairsC, List.mem_flatMap, List.mem_map]
    exact ⟨c 0, mem_lvl (by norm_num) b0 (by linarith),
      c 1, mem_lvl (by norm_num) b1 (by linarith), rfl⟩
  · simp only [enumChunk, List.mem_flatMap, List.mem_map]
    exact ⟨c 2, mem_lvl (by norm_num) b2 (by linarith),
      c 3, mem_lvl (by norm_num) b3 (by linarith),
      c 4, mem_lvl (by norm_num) b4 (by linarith),
      c 5, mem_lvl (by norm_num) b5 (by linarith),
      c 6, mem_lvl (by norm_num) b6 (by linarith),
      c 7, mem_lvlEq (by norm_num) b7 (by linarith), rfl⟩

/-! ## (E) Word certificates -/

/-- Read one word (base-16 digits, terminator `15`). -/
def readWord : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    if n % 16 = 15 then ([], n / 16) else
      let rest := readWord k (n / 16)
      (n % 16 :: rest.1, rest.2)

/-- Read `k` entries `r :: word` (representative index, then the word). -/
def readAll : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | k + 1, n =>
    let ws := readWord 24 (n / 16)
    (n % 16 :: ws.1) :: readAll k ws.2

/-- Every listed vector is carried by its word to the listed orbit representative. -/
def chk : List V8 → List (List ℕ) → Bool
  | [], [] => true
  | v :: vs, (r :: w) :: ws =>
    (decide (r < repsV.length) && decide (applyWordW w (toW v) = toW (repsV.getD r oneV))) &&
      chk vs ws
  | _, _ => false

/-- The listed vectors whose representative index is `r`. -/
def splitRep (r : ℕ) : List V8 → List (List ℕ) → List V8
  | v :: vs, (r' :: _) :: ws => if r' = r then v :: splitRep r vs ws else splitRep r vs ws
  | _, _ => []

theorem chk_word {v : V8} {r : ℕ} {w : List ℕ}
    (h : applyWordW w (toW v) = toW (repsV.getD r oneV)) : applyWord w v = repsV.getD r oneV := by
  have h2 := congrArg decV h
  rwa [decV_applyWordW, decV_toW, decV_toW] at h2

theorem chk_sound : ∀ (vs : List V8) (ws : List (List ℕ)), chk vs ws = true →
    ∀ v ∈ vs, ∃ r < repsV.length, ∃ w, applyWord w v = repsV.getD r oneV ∧ v ∈ splitRep r vs ws
  | [], _, _, v, hv => absurd hv List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [chk] at h
  | _ :: _, [] :: _, h, _, _ => by simp [chk] at h
  | v :: vs, (r :: w) :: ws, h, x, hx => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hr, hw⟩, hrest⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨r, hr, w, chk_word hw, by simp [splitRep]⟩
    · obtain ⟨r', hr', w', hw', hs⟩ := chk_sound vs ws hrest x hx
      refine ⟨r', hr', w', hw', ?_⟩
      simp only [splitRep]
      split_ifs
      · exact List.mem_cons_of_mem _ hs
      · exact hs

theorem split_sound : ∀ (r : ℕ) (vs : List V8) (ws : List (List ℕ)), chk vs ws = true →
    ∀ v ∈ splitRep r vs ws, ∃ w, applyWord w v = repsV.getD r oneV
  | _, [], _, _, v, hv => by simp [splitRep] at hv
  | _, _ :: _, [], _, v, hv => by simp [splitRep] at hv
  | _, _ :: _, [] :: _, _, v, hv => by simp [splitRep] at hv
  | r, v :: vs, (r' :: w) :: ws, h, x, hx => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hw⟩, hrest⟩ := h
    simp only [splitRep] at hx
    split_ifs at hx with hrr
    · rcases List.mem_cons.1 hx with rfl | hx
      · subst hrr
        exact ⟨w, chk_word hw⟩
      · exact split_sound r vs ws hrest x hx
    · exact split_sound r vs ws hrest x hx
