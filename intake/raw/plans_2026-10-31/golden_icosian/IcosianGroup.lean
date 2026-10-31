-- golden_icosian / IcosianGroup.lean  (2026-10-31).  Scratch for the notes; not built by `lake build`.
-- The 120 unit icosians (binary icosahedral group 2I = the 600-cell / H4 roots) as an explicit finite list of
-- `Q8` = quaternions with coordinates in (1/2)Z[phi], a pair (a,b) standing for (a + b*phi)/2, and the exact
-- statements: 120 distinct, reduced norm 1 (exact in Z[phi]), closed under quaternion multiplication and conjugation
-- (inside Mathlib's `Quaternion R`, with phi = Real.goldenRatio).  Kernel checks use `decide +kernel` (no native code,
-- no extra axiom).  Closure of the 14400 products is reduced to 2 generators x 120 products plus 120 word
-- certificates (gen_words.py).
import Mathlib
namespace GoldenIcosian
abbrev Z2 := ℤ × ℤ
def cm (x y : Z2) : Z2 := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
structure Q8 where
  (x0 x1 x2 x3 : Z2)
deriving DecidableEq, Repr
def Q8.mulRaw (p q : Q8) : Q8 where
  x0 := cm p.x0 q.x0 - cm p.x1 q.x1 - cm p.x2 q.x2 - cm p.x3 q.x3
  x1 := cm p.x0 q.x1 + cm p.x1 q.x0 + cm p.x2 q.x3 - cm p.x3 q.x2
  x2 := cm p.x0 q.x2 - cm p.x1 q.x3 + cm p.x2 q.x0 + cm p.x3 q.x1
  x3 := cm p.x0 q.x3 + cm p.x1 q.x2 - cm p.x2 q.x1 + cm p.x3 q.x0
def Q8.nrdRaw (p : Q8) : Z2 := cm p.x0 p.x0 + cm p.x1 p.x1 + cm p.x2 p.x2 + cm p.x3 p.x3
def halfZ (z : Z2) : Z2 := (z.1 / 2, z.2 / 2)
def Q8.half (p : Q8) : Q8 := ⟨halfZ p.x0, halfZ p.x1, halfZ p.x2, halfZ p.x3⟩
def Q8.twice (p : Q8) : Q8 := ⟨p.x0 + p.x0, p.x1 + p.x1, p.x2 + p.x2, p.x3 + p.x3⟩
def zero : Z2 := (0,0)
def one : Z2 := (2,0)
def hf : Z2 := (1,0)
def phiH : Z2 := (0,1)
def phiInvH : Z2 := (-1,1)
def sgn (s : Bool) (z : Z2) : Z2 := if s then z else -z
def bools : List Bool := [true, false]
def type1 : List Q8 :=
  [⟨one,zero,zero,zero⟩, ⟨-one,zero,zero,zero⟩, ⟨zero,one,zero,zero⟩, ⟨zero,-one,zero,zero⟩,
   ⟨zero,zero,one,zero⟩, ⟨zero,zero,-one,zero⟩, ⟨zero,zero,zero,one⟩, ⟨zero,zero,zero,-one⟩]
def type2 : List Q8 :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun d =>
    ⟨sgn a hf, sgn b hf, sgn c hf, sgn d hf⟩
def evenPerms : List (List Nat) :=
  [[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
def mk (l : List Z2) : Q8 := ⟨l.getD 0 zero, l.getD 1 zero, l.getD 2 zero, l.getD 3 zero⟩
def type3 : List Q8 :=
  evenPerms.flatMap fun σ =>
    bools.flatMap fun s1 => bools.flatMap fun s2 => bools.map fun s3 =>
      let vals : List Z2 := [zero, sgn s1 hf, sgn s2 phiInvH, sgn s3 phiH]
      mk (σ.map fun i => vals.getD i zero)
def units : List Q8 := type1 ++ type2 ++ type3
def inv : List Nat → Nat
  | [] => 0
  | a :: l => (l.filter (· < a)).length + inv l
theorem evenPerms_even : evenPerms.all (fun σ => inv σ % 2 == 0) = true := by decide +kernel
theorem units_length : units.length = 120 := by decide +kernel
theorem units_nodup : units.Nodup := by decide +kernel
theorem units_nrd : ∀ u ∈ units, u.nrdRaw = (4, 0) := by decide +kernel

/-! ### the real bridge: `(a, b) ↦ (a + b t)/2` at a root `t` of `X² = X + 1` -/

noncomputable def cv (t : ℝ) (z : Z2) : ℝ := ((z.1 : ℝ) + z.2 * t) / 2
noncomputable def R (t : ℝ) (p : Q8) : Quaternion ℝ := ⟨cv t p.x0, cv t p.x1, cv t p.x2, cv t p.x3⟩
theorem R_re (t : ℝ) (p : Q8) : (R t p).re = cv t p.x0 := rfl
theorem R_imI (t : ℝ) (p : Q8) : (R t p).imI = cv t p.x1 := rfl
theorem R_imJ (t : ℝ) (p : Q8) : (R t p).imJ = cv t p.x2 := rfl
theorem R_imK (t : ℝ) (p : Q8) : (R t p).imK = cv t p.x3 := rfl

theorem cv_cm (t : ℝ) (ht : t ^ 2 = t + 1) (x y : Z2) : cv t (cm x y) = 2 * (cv t x * cv t y) := by
  unfold cv cm
  push_cast
  linear_combination (-(x.2 : ℝ) * y.2 / 2) * ht
theorem cv_add (t : ℝ) (x y : Z2) : cv t (x + y) = cv t x + cv t y := by
  unfold cv; simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
theorem cv_sub (t : ℝ) (x y : Z2) : cv t (x - y) = cv t x - cv t y := by
  unfold cv; simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
theorem cv_neg (t : ℝ) (x : Z2) : cv t (-x) = - cv t x := by
  unfold cv; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

/-- the raw (unhalved) product is twice the product of the real quaternions. -/
theorem R_mulRaw (t : ℝ) (ht : t ^ 2 = t + 1) (p q : Q8) :
    R t (p.mulRaw q) = (2 : ℝ) • (R t p * R t q) := by
  ext
  · rw [Quaternion.re_smul, Quaternion.re_mul, R_re, R_re, R_imI, R_imI, R_imJ, R_imJ, R_imK, R_imK, R_re]
    simp only [Q8.mulRaw, cv_cm t ht, cv_sub, smul_eq_mul]; ring
  · rw [Quaternion.imI_smul, Quaternion.imI_mul, R_re, R_re, R_imI, R_imI, R_imJ, R_imJ, R_imK, R_imK, R_imI]
    simp only [Q8.mulRaw, cv_cm t ht, cv_sub, cv_add, smul_eq_mul]; ring
  · rw [Quaternion.imJ_smul, Quaternion.imJ_mul, R_re, R_re, R_imI, R_imI, R_imJ, R_imJ, R_imK, R_imK, R_imJ]
    simp only [Q8.mulRaw, cv_cm t ht, cv_sub, cv_add, smul_eq_mul]; ring
  · rw [Quaternion.imK_smul, Quaternion.imK_mul, R_re, R_re, R_imI, R_imI, R_imJ, R_imJ, R_imK, R_imK, R_imK]
    simp only [Q8.mulRaw, cv_cm t ht, cv_sub, cv_add, smul_eq_mul]; ring

theorem R_twice (t : ℝ) (p : Q8) : R t p.twice = (2 : ℝ) • R t p := by
  ext
  · rw [Quaternion.re_smul, R_re, R_re]; simp only [Q8.twice, cv_add, smul_eq_mul]; ring
  · rw [Quaternion.imI_smul, R_imI, R_imI]; simp only [Q8.twice, cv_add, smul_eq_mul]; ring
  · rw [Quaternion.imJ_smul, R_imJ, R_imJ]; simp only [Q8.twice, cv_add, smul_eq_mul]; ring
  · rw [Quaternion.imK_smul, R_imK, R_imK]; simp only [Q8.twice, cv_add, smul_eq_mul]; ring

/-- reduced norm: `Nrd(R p) = cv(nrdRaw p)/2`, i.e. `nrdRaw/4` in `Z[phi]` (exact). -/
theorem R_nrd (t : ℝ) (ht : t ^ 2 = t + 1) (p : Q8) :
    Quaternion.normSq (R t p) = cv t p.nrdRaw / 2 := by
  rw [Quaternion.normSq_def', R_re, R_imI, R_imJ, R_imK]
  simp only [Q8.nrdRaw, cv_add, cv_cm t ht]
  ring

def Q8.conj (p : Q8) : Q8 := ⟨p.x0, -p.x1, -p.x2, -p.x3⟩

theorem R_conj (t : ℝ) (p : Q8) : R t p.conj = star (R t p) := by
  ext
  · rw [Quaternion.re_star, R_re, R_re]; rfl
  · rw [Quaternion.imI_star, R_imI, R_imI]; simp only [Q8.conj, cv_neg]
  · rw [Quaternion.imJ_star, R_imJ, R_imJ]; simp only [Q8.conj, cv_neg]
  · rw [Quaternion.imK_star, R_imK, R_imK]; simp only [Q8.conj, cv_neg]

/-- **Reduced norm 1, exactly**: `Nrd(u) = 1` for each of the 120 (value in the real model at `t`). -/
theorem units_normSq_one (t : ℝ) (ht : t ^ 2 = t + 1) : ∀ u ∈ units, Quaternion.normSq (R t u) = 1 := by
  intro u hu
  rw [R_nrd t ht, units_nrd u hu]
  unfold cv; norm_num

theorem units_conj_mem : ∀ u ∈ units, u.conj ∈ units := by decide +kernel

/-! ### closure under multiplication, via 2 generators and 120 word certificates -/

def one0 : Q8 := ⟨one, zero, zero, zero⟩
def genA : Q8 := ⟨(1, 0), (1, 0), (1, 0), (1, 0)⟩
def genB : Q8 := ⟨(-1, 0), (0, 0), (0, 1), (-1, 1)⟩
def gens : List Q8 := [genA, genB, one0]

theorem gens_mem : ∀ g ∈ gens, g ∈ units := by decide +kernel

/-- left multiplication by each generator maps the 120 into themselves, with exact even raw product. -/
theorem gens_step : ∀ g ∈ gens, ∀ v ∈ units, (g.mulRaw v).half ∈ units ∧ g.mulRaw v = (g.mulRaw v).half.twice := by
  decide +kernel

/-- evaluation of a word: `i :: w` means `g_i * (value of w)`, each step required to be exact. -/
def evalWord : List Nat → Option Q8
  | [] => some one0
  | i :: w =>
    match evalWord w with
    | none => none
    | some r =>
      let raw := (gens.getD i one0).mulRaw r
      if raw = raw.half.twice then some raw.half else none

noncomputable def wordR (t : ℝ) : List Nat → Quaternion ℝ
  | [] => 1
  | i :: w => R t (gens.getD i one0) * wordR t w

theorem R_one0 (t : ℝ) : R t one0 = 1 := by
  ext <;> simp [R, cv, one0, one, zero] <;> rfl

theorem evalWord_sound (t : ℝ) (ht : t ^ 2 = t + 1) :
    ∀ (w : List Nat) (r : Q8), evalWord w = some r → R t r = wordR t w := by
  intro w
  induction w with
  | nil => intro r h; simp [evalWord] at h; subst h; simp [wordR, R_one0]
  | cons i w ih =>
    intro r h
    simp only [evalWord] at h
    cases hw : evalWord w with
    | none => rw [hw] at h; simp at h
    | some r' =>
      rw [hw] at h
      simp only at h
      split_ifs at h with hh
      cases h
      have h1 := R_mulRaw t ht (gens.getD i one0) r'
      have h2 : R t ((gens.getD i one0).mulRaw r') = (2 : ℝ) • R t (((gens.getD i one0).mulRaw r').half) := by
        rw [← R_twice, ← hh]
      rw [h2] at h1
      have h3 := smul_right_injective (Quaternion ℝ) (two_ne_zero : (2 : ℝ) ≠ 0) h1
      rw [h3, wordR, ih r' hw]

def words : List (List Nat) := [[], [0, 0, 0], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1, 0], [1, 0, 1, 1, 0], [0, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [0], [1, 1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 1, 0, 0, 0], [1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 0], [1, 1, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0], [1, 0, 1, 1, 0, 0], [0, 0, 1, 0, 1, 1], [1, 0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 1, 1], [0, 0, 0, 0], [1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 1], [1, 1, 0, 0, 1, 1, 0], [0, 0, 1, 0, 1], [1, 1, 0, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1, 0], [0, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1, 1], [1, 1, 0, 1, 0], [1, 0, 1, 0, 1], [0, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 1, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0, 0], [1, 1, 0, 1], [1, 0, 0, 0], [1], [1, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1], [1, 1], [0, 1, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 0, 0, 1, 0], [1, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1], [1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0], [0, 1, 1], [0, 1, 0, 1, 0, 0], [1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 1], [1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0], [1, 1, 0], [1, 0, 1, 0, 0, 0], [0, 0, 1], [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1], [0, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1], [1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 1, 0], [0, 1, 0], [1, 0, 1, 1, 0, 1, 1, 0], [1, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0], [0, 0, 1, 1], [1, 0], [1, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1], [1, 0, 0, 1], [1, 1, 0, 1, 1], [0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0], [0, 1], [1, 1, 0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0]]

theorem words_cert : (units.zip words).all (fun c => evalWord c.2 == some c.1) = true := by decide +kernel
theorem words_len : units.length ≤ words.length := by decide +kernel

theorem units_word (t : ℝ) (ht : t ^ 2 = t + 1) : ∀ u ∈ units, ∃ w : List Nat, R t u = wordR t w := by
  intro u hu
  have hmem : u ∈ (units.zip words).map Prod.fst := by
    rw [List.map_fst_zip words_len]; exact hu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmem
  have := List.all_eq_true.1 words_cert c hc
  have h2 : evalWord c.2 = some c.1 := by simpa using this
  exact ⟨c.2, evalWord_sound t ht c.2 c.1 h2⟩

/-- the real quaternions of the 120 icosians. -/
def Uset (t : ℝ) : Set (Quaternion ℝ) := {x | ∃ u ∈ units, R t u = x}

theorem gens_left (t : ℝ) (ht : t ^ 2 = t + 1) :
    ∀ g ∈ gens, ∀ x ∈ Uset t, R t g * x ∈ Uset t := by
  rintro g hg _ ⟨v, hv, rfl⟩
  obtain ⟨h1, h2⟩ := gens_step g hg v hv
  refine ⟨_, h1, ?_⟩
  have e1 := R_mulRaw t ht g v
  have e2 : R t (g.mulRaw v) = (2 : ℝ) • R t ((g.mulRaw v).half) := by rw [← R_twice, ← h2]
  rw [e2] at e1
  exact smul_right_injective (Quaternion ℝ) (two_ne_zero : (2 : ℝ) ≠ 0) e1

theorem wordR_left (t : ℝ) (ht : t ^ 2 = t + 1) :
    ∀ (w : List Nat), ∀ x ∈ Uset t, wordR t w * x ∈ Uset t := by
  intro w
  induction w with
  | nil => intro x hx; simpa [wordR] using hx
  | cons i w ih =>
    intro x hx
    have hg : gens.getD i one0 ∈ gens := by
      by_cases h : i < gens.length
      · rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
      · rw [List.getD_eq_default _ _ (by omega)]; decide +kernel
    rw [wordR, mul_assoc]
    exact gens_left t ht _ hg _ (ih x hx)

/-- **The 120 unit icosians are closed under multiplication** (as quaternions in `ℍ[ℝ]`, `t² = t + 1`). -/
theorem Uset_mul_closed (t : ℝ) (ht : t ^ 2 = t + 1) : ∀ x ∈ Uset t, ∀ y ∈ Uset t, x * y ∈ Uset t := by
  rintro _ ⟨u, hu, rfl⟩ y hy
  obtain ⟨w, hw⟩ := units_word t ht u hu
  rw [hw]; exact wordR_left t ht w y hy

theorem Uset_star_closed (t : ℝ) : ∀ x ∈ Uset t, star x ∈ Uset t := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u.conj, units_conj_mem u hu, R_conj t u⟩

theorem Uset_one_mem (t : ℝ) : (1 : Quaternion ℝ) ∈ Uset t :=
  ⟨one0, by decide +kernel, R_one0 t⟩

theorem Uset_normSq (t : ℝ) (ht : t ^ 2 = t + 1) : ∀ x ∈ Uset t, Quaternion.normSq x = 1 := by
  rintro _ ⟨u, hu, rfl⟩
  exact units_normSq_one t ht u hu

/-! ### at the golden ratio: 120 distinct points, exact norm, the E8 norm as a twisted trace over the two embeddings -/

open Real in
theorem cv_injective_phi : Function.Injective (cv goldenRatio) := by
  intro z z' h
  have h1 : ((z.1 : ℝ) - z'.1) = ((z'.2 : ℝ) - z.2) * goldenRatio := by
    unfold cv at h; linarith
  have hb : z.2 = z'.2 := by
    by_contra hne
    have hne' : ((z'.2 : ℝ) - z.2) ≠ 0 := by
      intro h0; apply hne; have : (z'.2 : ℝ) = z.2 := by linarith
      exact_mod_cast this.symm
    apply goldenRatio_irrational
    refine ⟨((z.1 - z'.1 : ℤ) : ℚ) / ((z'.2 - z.2 : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff (by exact_mod_cast hne'), h1]
    ring
  have ha : z.1 = z'.1 := by
    have : (z.1 : ℝ) = z'.1 := by
      rw [hb] at h1; linarith
    exact_mod_cast this
  exact Prod.ext ha hb

open Real in
theorem R_injective_phi : Function.Injective (R goldenRatio) := by
  intro p q h
  have h0 := congrArg (fun x : Quaternion ℝ => x.re) h
  have h1 := congrArg (fun x : Quaternion ℝ => x.imI) h
  have h2 := congrArg (fun x : Quaternion ℝ => x.imJ) h
  have h3 := congrArg (fun x : Quaternion ℝ => x.imK) h
  rw [R_re, R_re] at h0; rw [R_imI, R_imI] at h1; rw [R_imJ, R_imJ] at h2; rw [R_imK, R_imK] at h3
  cases p; cases q
  simp only [Q8.mk.injEq]
  exact ⟨cv_injective_phi h0, cv_injective_phi h1, cv_injective_phi h2, cv_injective_phi h3⟩

open Real in
/-- **120 distinct unit icosians**, in Mathlib's `ℍ[ℝ]` at `φ = Real.goldenRatio`. -/
theorem Uset_ncard : (Uset goldenRatio).ncard = 120 := by
  have : Uset goldenRatio = R goldenRatio '' ((units.toFinset : Finset Q8) : Set Q8) := by
    ext x; simp [Uset]
  rw [this, Set.ncard_image_of_injective _ R_injective_phi, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup units_nodup, units_length]

open Real in
/-- the whole set: a finite set of unit quaternions, containing 1, closed under `*` and `star`
(so a finite subgroup of the unit quaternions, of order 120). -/
theorem Uset_phi_group :
    (1 : Quaternion ℝ) ∈ Uset goldenRatio ∧ (∀ x ∈ Uset goldenRatio, ∀ y ∈ Uset goldenRatio, x * y ∈ Uset goldenRatio)
    ∧ (∀ x ∈ Uset goldenRatio, star x ∈ Uset goldenRatio)
    ∧ (∀ x ∈ Uset goldenRatio, Quaternion.normSq x = 1) ∧ (Uset goldenRatio).ncard = 120 :=
  ⟨Uset_one_mem _, Uset_mul_closed _ goldenRatio_sq, Uset_star_closed _,
   Uset_normSq _ goldenRatio_sq, Uset_ncard⟩

/-! ### the E8 norm: the eta-twisted trace of the reduced norm over the two embeddings

With `η = (5+√5)/2` and `η' = (5-√5)/2` (its conjugate, both totally positive; `(η) = (√5)` is the different), for
every `p : Q8` (coordinates `(a_i + b_i φ)/2`):
   `(Σ a_i² + b_i²)/2  =  2 ( Nrd_φ(p)/η + Nrd_ψ(p)/η' )`,
the Euclidean norm of the E8 lattice on the left (E8 = the icosian ring inside `(1/√2) ℤ^8` in the pair-coordinates). -/

/-- Euclidean norm squared of the eight integer coordinates, over 2. -/
def e8norm (p : Q8) : ℤ :=
  (p.x0.1 ^ 2 + p.x0.2 ^ 2 + p.x1.1 ^ 2 + p.x1.2 ^ 2 + p.x2.1 ^ 2 + p.x2.2 ^ 2 + p.x3.1 ^ 2 + p.x3.2 ^ 2)

theorem nrdRaw_fst (p : Q8) : p.nrdRaw.1 = e8norm p := by
  simp [Q8.nrdRaw, cm, e8norm]; ring

open Real in
theorem e8_twisted_trace (p : Q8) :
    (e8norm p : ℝ) / 2 =
      2 * (Quaternion.normSq (R goldenRatio p) / ((5 + √5) / 2) +
           Quaternion.normSq (R goldenConj p) / ((5 - √5) / 2)) := by
  rw [R_nrd _ goldenRatio_sq, R_nrd _ goldenConj_sq]
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have hlt : √5 < 5 := by nlinarith
  have hA : ((p.nrdRaw.1 : ℤ) : ℝ) = (e8norm p : ℝ) := by rw [nrdRaw_fst]
  unfold cv
  rw [← hA]
  have e1 : (5 + √5) / 2 ≠ 0 := by positivity
  have e2 : (5 - √5) / 2 ≠ 0 := by
    have : 0 < 5 - √5 := by linarith
    positivity
  have i2 : 1 / ((5 + √5) / 2) = (5 - √5) / 10 := by
    rw [div_eq_div_iff e1 (by norm_num)]; linear_combination (1 / 2 : ℝ) * h5
  have i3 : 1 / ((5 - √5) / 2) = (5 + √5) / 10 := by
    rw [div_eq_div_iff e2 (by norm_num)]; linear_combination (1 / 2 : ℝ) * h5
  rw [div_eq_mul_one_div _ ((5 + √5) / 2), div_eq_mul_one_div _ ((5 - √5) / 2), i2, i3]
  unfold goldenRatio goldenConj
  linear_combination ((p.nrdRaw.2 : ℝ) / 20) * h5

/-! ### the 240 roots of E8 = units ∪ φ·units  ("two embeddings": N = 1 and N = φ²) -/

/-- multiplication by φ on a pair: `(a + bφ)φ = b + (a+b)φ`. -/
def mulPhiZ (z : Z2) : Z2 := (z.2, z.1 + z.2)
def Q8.mulPhi (p : Q8) : Q8 := ⟨mulPhiZ p.x0, mulPhiZ p.x1, mulPhiZ p.x2, mulPhiZ p.x3⟩

theorem cv_mulPhiZ (t : ℝ) (ht : t ^ 2 = t + 1) (z : Z2) : cv t (mulPhiZ z) = t * cv t z := by
  unfold cv mulPhiZ; push_cast; linear_combination (-(z.2 : ℝ) / 2) * ht

theorem R_mulPhi (t : ℝ) (ht : t ^ 2 = t + 1) (p : Q8) : R t p.mulPhi = t • R t p := by
  ext
  · rw [Quaternion.re_smul, R_re, R_re]; simp only [Q8.mulPhi, cv_mulPhiZ t ht, smul_eq_mul]
  · rw [Quaternion.imI_smul, R_imI, R_imI]; simp only [Q8.mulPhi, cv_mulPhiZ t ht, smul_eq_mul]
  · rw [Quaternion.imJ_smul, R_imJ, R_imJ]; simp only [Q8.mulPhi, cv_mulPhiZ t ht, smul_eq_mul]
  · rw [Quaternion.imK_smul, R_imK, R_imK]; simp only [Q8.mulPhi, cv_mulPhiZ t ht, smul_eq_mul]

/-- the 240 candidate E8 roots: the 120 units (`N = 1`) and `φ·` the 120 units (`N = φ²`). -/
def roots : List Q8 := units ++ units.map Q8.mulPhi

theorem roots_length : roots.length = 240 := by decide +kernel
theorem roots_nodup : roots.Nodup := by decide +kernel
/-- E8 norm squared `= e8norm/2 = 2` for all 240 (the minimal vectors of E8). -/
theorem roots_e8norm : ∀ r ∈ roots, e8norm r = 4 := by decide +kernel

/-- `φ` is the sum of two unit icosians (so `ℤ[φ] ⊂` the ℤ-span of the 120; hence `φ·u` is in the span too). -/
def phiOne : Q8 := ⟨(0, 2), zero, zero, zero⟩
def Q8.add (p q : Q8) : Q8 := ⟨p.x0 + q.x0, p.x1 + q.x1, p.x2 + q.x2, p.x3 + q.x3⟩
theorem phi_sum_of_two_units : ∃ a ∈ units, ∃ b ∈ units, a.add b = phiOne := by decide +kernel

theorem R_add (t : ℝ) (p q : Q8) : R t (p.add q) = R t p + R t q := by
  ext
  · rw [Quaternion.re_add, R_re, R_re, R_re]; simp only [Q8.add, cv_add]
  · rw [Quaternion.imI_add, R_imI, R_imI, R_imI]; simp only [Q8.add, cv_add]
  · rw [Quaternion.imJ_add, R_imJ, R_imJ, R_imJ]; simp only [Q8.add, cv_add]
  · rw [Quaternion.imK_add, R_imK, R_imK, R_imK]; simp only [Q8.add, cv_add]

theorem R_phiOne (t : ℝ) (ht : t ^ 2 = t + 1) : R t phiOne = t • (1 : Quaternion ℝ) := by
  rw [show phiOne = one0.mulPhi from rfl, R_mulPhi t ht, R_one0]

open Real in
/-- `φ · x` is a sum of two unit icosians for every unit icosian `x`. -/
theorem phi_mul_unit_in_span : ∀ x ∈ Uset goldenRatio, ∃ y ∈ Uset goldenRatio, ∃ z ∈ Uset goldenRatio,
    y + z = goldenRatio • x := by
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := phi_sum_of_two_units
  have e : R goldenRatio a + R goldenRatio b = goldenRatio • (1 : Quaternion ℝ) := by
    rw [← R_add, hab, R_phiOne _ goldenRatio_sq]
  refine ⟨R goldenRatio a * x, Uset_mul_closed _ goldenRatio_sq _ ⟨a, ha, rfl⟩ x hx,
    R goldenRatio b * x, Uset_mul_closed _ goldenRatio_sq _ ⟨b, hb, rfl⟩ x hx, ?_⟩
  rw [← add_mul, e, smul_mul_assoc, one_mul]

end GoldenIcosian
