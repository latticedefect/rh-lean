import CarryBound

/-!
# V235 cusp admissibility on the original octavians (structural only)

Unchanged original objects: `DesertOctavian.star`, `normSq`, `octConj`,
`Generations.octB`, `Generations.octC`, `latticeVec`, `physicalVec` (`k/12`), `latticeN`,
`conjCoefficients`, `latticeProduct`; the V228 objects `polar` (`B`, with `B(u,u) = 2 N(u)`),
`polarC`, `oneC`, `unitList`; the V231 objects `assoc`, `mmul`, `A`, `Phi`, `assocC`; the V232
objects `PR`, `tau`, `phys`, `PRC`, `tauC`, `octInv`, `gaussChain`, `node`, the `w114` / `w64`
words and the `w114` chain.

Lattice points are the original octavians `phys c = physicalVec (latticeVec c)`, `c : Fin 8 → ℤ`
the coefficient vector in the `octB` basis (`phys_apply`); these are the lattice coordinates of
V226 `rcore` / V227 `l3core`. A rational point `x = W / q` (`W` integral, `q > 0`) is the V232
`node W q = (1/q) • phys W`.

New definitions.
* `nearest x = {c | ∀ d, N(x - phys c) ≤ N(x - phys d)}`: the TRUE nearest set over the whole
  lattice (not a descent).
* `lexsign`: the V227 `l3core.lexsign` (first nonzero coordinate, in coordinate order 0..7);
  `Rule.lexmin` (sign `1`) and `Rule.lexmax` (sign `-1`).
* `IsRound r x c`: `c ∈ nearest x` and every other `d ∈ nearest x` has `lexsign (d - c) = r.sign`
  (i.e. `c` is the lexicographically smallest / largest element of the nearest set);
  `Q r x` the rounding (a total function: `exists_isRound`, `Q_eq_iff`, `isRound_unique`).
* `cfChain x₀ ds = gaussChain x₀ (ds.map phys)` (`x_k = x_{k-1}⁻¹ - a_k`, `a₁` outermost);
  `Admissible r x₀ ds`: the chain ends at `0` and `Q r x_k = 0` at every node;
  `TieFree x₀ ds`: the chain ends at `0` and every node has nearest set `{0}`.

Results.
* (1) `Q_sub`: `Q r (x - phys a) = Q r x - a`; `Q_translate`: `Q r z = a ↔ Q r (z - phys a) = 0`.
* (2) Shell reduction. `shell_far`: `N(x) < 1/2`, `N(λ) ≥ 2` ⟹ `N(x - λ) > N(x)` (parallelogram
  law `2 (N(x - λ) - N(x)) = N(2x - λ) + N(λ) - 4 N(x)`, which is sharper than Cauchy-Schwarz);
  `shell_cases`: lattice norms are integers, `N = 1 ↔ c ∈ unitList`.
  `nearest_eq_zero_of_strict` (strict form), `nearest_eq_closed` (closed form),
  `nearest_eq_zero_iff`, `zero_mem_nearest_iff`. Boundary `N(x) ≤ 1/2`:
  `mem_nearest_iff_of_le_half` (nearest set = `{0}` ∪ tied units ∪ `{λ : N(λ) = 2, λ = 2x}`).
* (3) `admissible_iff_QDigits`: `Admissible r x₀ ds ↔` the chain ends at `0`, `Q r x₀ = 0` and
  `Q r (x_{k-1}⁻¹) = a_k` for every `k`; `admissible_of_tieFree`; `admissible_neg`
  (lexmin ↦ lexmax under `x ↦ -x`, digits negated).
* (4) `w114_cusp` (tie-free, both rules, `N(α) = 114`, `τ = -1`), `w42_cusp` (lexmin with ties,
  `N(α) = 42`, `τ = -1` new evaluation; not tie-free, not lexmax-admissible), `w42_lexmax_image`,
  `w64_cusp` (lexmin with ties, `N(α) = 64`, `τ = -1`; not tie-free). The last nonzero node of
  `w42` and of `w64` has `N(x₃) = 1/2` exactly: it is covered by the boundary lemma, and its
  nearest set contains the norm-2 point `2 x₃ = W₃` (`nearest_w42_3`, `nearest_w64_3`).

Structural only: moves no RH node and supplies no signed bound. Minimality of 42 / 114 is not
addressed. Agreement with `rcore.round_ring` is claimed only on the decided examples.
-/

namespace DesertOctavian.V235

open DesertOctavian
open DesertOctavian.V228
open DesertOctavian.V231
open DesertOctavian.V232

/-! ## Coordinates -/

/-- The lattice point of the coefficient vector `c`: `phys c i = (1/12) Σ_j c_j octB j i`. -/
theorem phys_apply (c : VecZ) (i : Fin 8) :
    phys c i = (1 / 12 : ℝ) * ((∑ j : Fin 8, c j * Generations.octB j i : ℤ) : ℝ) := rfl

theorem normSq_phys (c : VecZ) : normSq (phys c) = (latticeN c : ℝ) := latticeN_eval c

theorem phys_neg (c : VecZ) : phys (-c) = -phys c := by
  have h := phys_sub 0 c
  rwa [zero_sub, phys_zero, zero_sub] at h

theorem normSq_neg (u : VecR) : normSq (-u) = normSq u := by
  simp only [normSq, Pi.neg_apply]
  ring

theorem octConj_neg (u : VecR) : octConj (-u) = -octConj u := by
  funext i
  fin_cases i <;> simp [octConj]

theorem latticeN_nonneg (c : VecZ) : 0 ≤ latticeN c := by
  have h := normSq_nonneg (phys c)
  rw [normSq_phys] at h
  exact_mod_cast h

theorem latticeN_eq_zero_iff (c : VecZ) : latticeN c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h1 : normSq (phys c) = 0 := by rw [normSq_phys, h]; simp
    exact (phys_eq_zero_iff c).1 ((normSq_eq_zero_iff _).1 h1)
  · rintro rfl
    simp [latticeN]

/-! ## (1) The nearest set, the tie rule and the rounding -/

/-- The nearest set of `x` over the whole lattice (coefficient vectors). -/
def nearest (x : VecR) : Set VecZ :=
  {c | ∀ d : VecZ, normSq (x - phys c) ≤ normSq (x - phys d)}

/-- `l3core.lexsign` on a list: the sign of the first nonzero entry. -/
def lexsignList : List ℤ → ℤ
  | [] => 0
  | t :: ts => if 0 < t then 1 else if t < 0 then -1 else lexsignList ts

/-- `l3core.lexsign` on lattice coordinates (coordinate order `0, …, 7`). -/
def lexsign (v : VecZ) : ℤ := lexsignList [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]

/-- The project tie rules (`l3core` rule 0 = lexmin, rule 1 = lexmax). -/
inductive Rule where
  | lexmin
  | lexmax

/-- `lexmin` keeps the element `c` with every other `d` satisfying `lexsign (d - c) = 1`. -/
def Rule.sign : Rule → ℤ
  | .lexmin => 1
  | .lexmax => -1

/-- `c` is the rounding of `x` under the rule: `c` is nearest, and it is the lexicographically
smallest (lexmin) or largest (lexmax) element of the nearest set. -/
def IsRound (r : Rule) (x : VecR) (c : VecZ) : Prop :=
  c ∈ nearest x ∧ ∀ d ∈ nearest x, d ≠ c → lexsign (d - c) = r.sign

theorem lexsignList_neg (l : List ℤ) : lexsignList (l.map (fun t => -t)) = -lexsignList l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, lexsignList, ih]
    split_ifs <;> omega

theorem lexsignList_trich (l : List ℤ) :
    lexsignList l = 0 ∨ lexsignList l = 1 ∨ lexsignList l = -1 := by
  induction l with
  | nil => left; rfl
  | cons t ts ih =>
    simp only [lexsignList]
    split_ifs
    · right; left; rfl
    · right; right; rfl
    · exact ih

theorem lexsignList_eq_zero_iff (l : List ℤ) : lexsignList l = 0 ↔ ∀ t ∈ l, t = 0 := by
  induction l with
  | nil => simp [lexsignList]
  | cons t ts ih =>
    simp only [lexsignList, List.mem_cons, forall_eq_or_imp]
    rcases lt_trichotomy t 0 with h | h | h
    · rw [if_neg (by omega), if_pos h]
      exact ⟨fun hh => absurd hh (by norm_num), fun hh => absurd hh.1 (by omega)⟩
    · subst h
      rw [if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), ih]
      simp
    · rw [if_pos h]
      exact ⟨fun hh => absurd hh (by norm_num), fun hh => absurd hh.1 (by omega)⟩

theorem lexsignList_add_pos : ∀ (l m : List ℤ), l.length = m.length → lexsignList l = 1 →
    lexsignList m = 1 → lexsignList (List.zipWith (· + ·) l m) = 1
  | [], _, _, h, _ => by simp [lexsignList] at h
  | _ :: _, [], hl, _, _ => by simp at hl
  | t :: ts, s :: ss, hl, h1, h2 => by
    have hl' : ts.length = ss.length := by simpa using hl
    have ih := lexsignList_add_pos ts ss hl'
    simp only [List.zipWith_cons_cons, lexsignList] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | rfl | exact ih h1 h2 | omega

theorem lexsign_neg (v : VecZ) : lexsign (-v) = -lexsign v :=
  lexsignList_neg [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]

theorem lexsign_add {u v : VecZ} (hu : lexsign u = 1) (hv : lexsign v = 1) :
    lexsign (u + v) = 1 :=
  lexsignList_add_pos [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7]
    [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] rfl hu hv

theorem lexsign_eq_zero_iff (v : VecZ) : lexsign v = 0 ↔ v = 0 := by
  rw [lexsign, lexsignList_eq_zero_iff]
  constructor
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · rintro rfl
    simp

theorem lexsign_ne {v : VecZ} (hv : v ≠ 0) : lexsign v = 1 ∨ lexsign v = -1 := by
  rcases lexsignList_trich [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] with h | h | h
  · exact absurd ((lexsign_eq_zero_iff v).1 h) hv
  · exact Or.inl h
  · exact Or.inr h

theorem Rule.sign_cases (r : Rule) : r.sign = 1 ∨ r.sign = -1 := by
  cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem lexsign_total (r : Rule) {v : VecZ} (hv : v ≠ 0) :
    lexsign v = r.sign ∨ lexsign (-v) = r.sign := by
  rw [lexsign_neg]
  rcases lexsign_ne hv with h | h <;> rcases r.sign_cases with hs | hs <;> rw [hs, h] <;> simp

theorem lexsign_add_rule (r : Rule) {u v : VecZ} (hu : lexsign u = r.sign)
    (hv : lexsign v = r.sign) : lexsign (u + v) = r.sign := by
  cases r
  · exact lexsign_add hu hv
  · have h1 : lexsign (-u) = 1 := by rw [lexsign_neg, hu]; rfl
    have h2 : lexsign (-v) = 1 := by rw [lexsign_neg, hv]; rfl
    have h3 := lexsign_add h1 h2
    rw [← neg_add, lexsign_neg] at h3
    show lexsign (u + v) = -1
    omega

/-- The rounding is unique. -/
theorem isRound_unique {r : Rule} {x : VecR} {c c' : VecZ} (h : IsRound r x c)
    (h' : IsRound r x c') : c = c' := by
  by_contra hne
  have e1 := h.2 c' h'.1 (Ne.symm hne)
  have e2 := h'.2 c h.1 hne
  rw [← neg_sub, lexsign_neg, e1] at e2
  rcases r.sign_cases with hs | hs <;> rw [hs] at e2 <;> norm_num at e2

theorem sub_phys_sub (x : VecR) (a e : VecZ) : x - phys a - phys e = x - phys (e + a) := by
  rw [phys_add]
  abel

theorem mem_nearest_sub (x : VecR) (a c : VecZ) :
    c ∈ nearest (x - phys a) ↔ c + a ∈ nearest x := by
  simp only [nearest, Set.mem_setOf_eq, sub_phys_sub]
  constructor
  · intro h d
    have := h (d - a)
    rwa [sub_add_cancel] at this
  · intro h d
    exact h (d + a)

/-- Translation by a lattice point. -/
theorem isRound_sub (r : Rule) (x : VecR) (a c : VecZ) :
    IsRound r (x - phys a) c ↔ IsRound r x (c + a) := by
  unfold IsRound
  rw [mem_nearest_sub]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd hne => ?_⟩
    have hd' : d - a ∈ nearest (x - phys a) := by rw [mem_nearest_sub, sub_add_cancel]; exact hd
    have hne' : d - a ≠ c := fun h => hne (by rw [← h, sub_add_cancel])
    have := h2 (d - a) hd' hne'
    rwa [show d - a - c = d - (c + a) by abel] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd hne => ?_⟩
    have hd' : d + a ∈ nearest x := (mem_nearest_sub x a d).1 hd
    have hne' : d + a ≠ c + a := fun h => hne (add_right_cancel h)
    have := h2 (d + a) hd' hne'
    rwa [show d + a - (c + a) = d - c by abel] at this

/-- (1) Translation-equivariance in relation form: `Q(z) = a ↔ Q(z - a) = 0`. -/
theorem isRound_translate (r : Rule) (z : VecR) (a : VecZ) :
    IsRound r z a ↔ IsRound r (z - phys a) 0 := by
  rw [isRound_sub, zero_add]

/-! ### Existence: the nearest set is finite and nonempty -/

private theorem sq_bound {y M : ℤ} (h : y ^ 2 ≤ M) : -M ≤ y ∧ y ≤ M := by
  have h1 : y ≤ y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  have h2 : -y ≤ y ^ 2 := by nlinarith [sq_nonneg (y + 1)]
  constructor <;> linarith

/-- Lattice balls are finite (from the V228 sum-of-squares form of `latticeN`). -/
theorem latticeN_ball_finite (K : ℤ) : {c : VecZ | latticeN c ≤ K}.Finite := by
  apply (Set.finite_Icc (fun _ : Fin 8 => -(3600 * K)) (fun _ => 3600 * K)).subset
  intro c hc
  simp only [Set.mem_setOf_eq] at hc
  have hK : 0 ≤ K := le_trans (latticeN_nonneg c) hc
  have he := latticeN_expand c
  have q0 := sq_nonneg (6 * c 0)
  have q1 := sq_nonneg (3 * c 1)
  have q2 := sq_nonneg (2 * c 2)
  have q3 := sq_nonneg (3 * c 1 - 8 * c 2 + 2 * c 3)
  have q4 := sq_nonneg (6 * c 2 + 12 * c 4)
  have q5 := sq_nonneg (-3 * c 1 + 24 * c 3 + 6 * c 5)
  have q6 := sq_nonneg (6 * c 0 - 8 * c 2 + 32 * c 3 + 12 * c 6)
  have q7 := sq_nonneg (3 * c 1 - 8 * c 2 + 6 * c 3 - 6 * c 5 + 12 * c 7)
  obtain ⟨a0, b0⟩ := sq_bound (show (6 * c 0) ^ 2 ≤ 144 * K by linarith)
  obtain ⟨a1, b1⟩ := sq_bound (show (3 * c 1) ^ 2 ≤ 144 * K by linarith)
  obtain ⟨a2, b2⟩ := sq_bound (show (2 * c 2) ^ 2 ≤ 144 * K by linarith)
  obtain ⟨a3, b3⟩ := sq_bound (show (3 * c 1 - 8 * c 2 + 2 * c 3) ^ 2 ≤ 144 * K by linarith)
  obtain ⟨a4, b4⟩ := sq_bound (show (6 * c 2 + 12 * c 4) ^ 2 ≤ 144 * K by linarith)
  obtain ⟨a5, b5⟩ := sq_bound (show (-3 * c 1 + 24 * c 3 + 6 * c 5) ^ 2 ≤ 144 * K by linarith)
  obtain ⟨a6, b6⟩ :=
    sq_bound (show (6 * c 0 - 8 * c 2 + 32 * c 3 + 12 * c 6) ^ 2 ≤ 144 * K by linarith)
  obtain ⟨a7, b7⟩ :=
    sq_bound (show (3 * c 1 - 8 * c 2 + 6 * c 3 - 6 * c 5 + 12 * c 7) ^ 2 ≤ 144 * K by linarith)
  have c3l : -(432 * K) ≤ c 3 ∧ c 3 ≤ 432 * K := by constructor <;> linarith
  have c5l : -(1872 * K) ≤ c 5 ∧ c 5 ≤ 1872 * K := by constructor <;> linarith
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> linarith

theorem normSq_sub_le (u v : VecR) : normSq (u - v) ≤ 2 * normSq u + 2 * normSq v := by
  have h : normSq (u - v) + normSq (u + v) = 2 * normSq u + 2 * normSq v := by
    simp only [normSq, Pi.add_apply, Pi.sub_apply]
    ring
  linarith [normSq_nonneg (u + v)]

theorem latticeN_le_of_near (x : VecR) (d : VecZ) (h : normSq (x - phys d) ≤ normSq x) :
    latticeN d ≤ ⌊4 * normSq x⌋ := by
  have h1 := normSq_sub_le x (x - phys d)
  rw [sub_sub_cancel, normSq_phys] at h1
  apply Int.le_floor.2
  linarith

theorem nearest_finite (x : VecR) : (nearest x).Finite :=
  (latticeN_ball_finite ⌊4 * normSq x⌋).subset fun c hc =>
    latticeN_le_of_near x c (by have := hc 0; rwa [phys_zero, sub_zero] at this)

theorem nearest_nonempty (x : VecR) : (nearest x).Nonempty := by
  have hS := latticeN_ball_finite ⌊4 * normSq x⌋
  have h0 : (0 : VecZ) ∈ {c : VecZ | latticeN c ≤ ⌊4 * normSq x⌋} :=
    latticeN_le_of_near x 0 (by rw [phys_zero, sub_zero])
  obtain ⟨c, _, hmin⟩ := Set.exists_min_image _ (fun c => normSq (x - phys c)) hS ⟨0, h0⟩
  refine ⟨c, fun d => ?_⟩
  by_cases hd : d ∈ {c : VecZ | latticeN c ≤ ⌊4 * normSq x⌋}
  · exact hmin d hd
  · have hc0 := hmin 0 h0
    simp only [phys_zero, sub_zero] at hc0
    by_contra hlt
    push_neg at hlt
    exact hd (latticeN_le_of_near x d (by linarith))

/-- Every finite nonempty set of coefficient vectors has a lex-extreme element. -/
theorem exists_lexExtreme (r : Rule) (s : Finset VecZ) :
    s.Nonempty → ∃ c ∈ s, ∀ d ∈ s, d ≠ c → lexsign (d - c) = r.sign := by
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro _
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      refine ⟨a, Finset.mem_insert_self a ∅, fun d hd hne => ?_⟩
      have hd' : d = a := by simpa using hd
      exact absurd hd' hne
    · obtain ⟨c, hc, hcmin⟩ := ih hs
      by_cases hac : lexsign (a - c) = r.sign
      · refine ⟨c, Finset.mem_insert_of_mem hc, fun d hd hne => ?_⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hac
        · exact hcmin d hd hne
      · have hac0 : a - c ≠ 0 := by
          intro h
          rw [sub_eq_zero] at h
          exact ha (h ▸ hc)
        have hca : lexsign (c - a) = r.sign := by
          rcases lexsign_total r hac0 with h | h
          · exact absurd h hac
          · rwa [neg_sub] at h
        refine ⟨a, Finset.mem_insert_self a s, fun d hd hne => ?_⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact absurd rfl hne
        · by_cases hdc : d = c
          · subst hdc
            exact hca
          · rw [show d - a = (d - c) + (c - a) by abel]
            exact lexsign_add_rule r (hcmin d hd hdc) hca

theorem exists_isRound (r : Rule) (x : VecR) : ∃ c, IsRound r x c := by
  have hf := nearest_finite x
  obtain ⟨c, hc, hmin⟩ :=
    exists_lexExtreme r hf.toFinset ((Set.Finite.toFinset_nonempty hf).2 (nearest_nonempty x))
  rw [Set.Finite.mem_toFinset] at hc
  exact ⟨c, hc, fun d hd hne => hmin d (by rwa [Set.Finite.mem_toFinset]) hne⟩

/-- The nearest-point rounding `Q_rule(x)` (lexmin / lexmax element of the nearest set). -/
noncomputable def Q (r : Rule) (x : VecR) : VecZ := (exists_isRound r x).choose

theorem Q_spec (r : Rule) (x : VecR) : IsRound r x (Q r x) := (exists_isRound r x).choose_spec

theorem Q_eq_iff (r : Rule) (x : VecR) (c : VecZ) : Q r x = c ↔ IsRound r x c :=
  ⟨fun h => h ▸ Q_spec r x, fun h => isRound_unique (Q_spec r x) h⟩

/-- (1) Translation-equivariance: `Q(x - a) = Q(x) - a`. -/
theorem Q_sub (r : Rule) (x : VecR) (a : VecZ) : Q r (x - phys a) = Q r x - a := by
  rw [Q_eq_iff, isRound_sub, sub_add_cancel]
  exact Q_spec r x

/-- (1) `Q(z) = a ↔ Q(z - a) = 0`. -/
theorem Q_translate (r : Rule) (z : VecR) (a : VecZ) : Q r z = a ↔ Q r (z - phys a) = 0 := by
  rw [Q_eq_iff, Q_eq_iff, isRound_translate]

/-! ## (2) Shell reduction -/

theorem normSq_sub_phys (x : VecR) (c : VecZ) :
    normSq (x - phys c) = normSq x + latticeN c - polar x (phys c) := by
  rw [normSq_sub', normSq_phys]

/-- The parallelogram law in the form used for the shell reduction. -/
theorem parallelogram (x l : VecR) :
    2 * (normSq (x - l) - normSq x) = normSq ((2 : ℝ) • x - l) + normSq l - 4 * normSq x := by
  simp only [normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- (2b) Lattice norms are integers `≥ 0`; nonzero points have norm `1` (exactly the 240 units,
V228 `mem_unitList_iff`) or norm `≥ 2`. -/
theorem shell_cases {c : VecZ} (hc : c ≠ 0) : c ∈ unitList ∨ 2 ≤ latticeN c := by
  rw [mem_unitList_iff]
  have h1 := latticeN_nonneg c
  have h2 : latticeN c ≠ 0 := fun h => hc ((latticeN_eq_zero_iff c).1 h)
  omega

/-- (2a) `N(x) < 1/2` and `N(λ) ≥ 2` imply `N(x - λ) > N(x)`. -/
theorem shell_far {x : VecR} {c : VecZ} (hx : normSq x < 1 / 2) (hc : 2 ≤ latticeN c) :
    normSq x < normSq (x - phys c) := by
  have hp := parallelogram x (phys c)
  rw [normSq_phys] at hp
  have hn := normSq_nonneg ((2 : ℝ) • x - phys c)
  have : (2 : ℝ) ≤ latticeN c := by exact_mod_cast hc
  linarith

/-- Boundary form: `N(x) ≤ 1/2` and `N(λ) ≥ 3` imply `N(x - λ) > N(x)`. -/
theorem shell_far_le {x : VecR} {c : VecZ} (hx : normSq x ≤ 1 / 2) (hc : 3 ≤ latticeN c) :
    normSq x < normSq (x - phys c) := by
  have hp := parallelogram x (phys c)
  rw [normSq_phys] at hp
  have hn := normSq_nonneg ((2 : ℝ) • x - phys c)
  have : (3 : ℝ) ≤ latticeN c := by exact_mod_cast hc
  linarith

/-- Boundary form on the norm-2 shell: `N(x - λ) ≥ N(x)`, with equality iff `λ = 2x`. -/
theorem shell_two {x : VecR} {c : VecZ} (hx : normSq x ≤ 1 / 2) (hc : latticeN c = 2) :
    normSq x ≤ normSq (x - phys c) ∧
      (normSq (x - phys c) = normSq x ↔ phys c = (2 : ℝ) • x) := by
  have hp := parallelogram x (phys c)
  rw [normSq_phys, hc] at hp
  have hn := normSq_nonneg ((2 : ℝ) • x - phys c)
  refine ⟨by push_cast at hp; linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : normSq ((2 : ℝ) • x - phys c) = 0 := by push_cast at hp; linarith
    exact (sub_eq_zero.1 ((normSq_eq_zero_iff _).1 h0)).symm
  · have h4 : normSq (phys c) = 4 * normSq x := by rw [h, normSq_smul]; ring
    rw [normSq_phys, hc] at h4
    rw [h, sub_self, normSq_zero'] at hp
    rw [h]
    push_cast at hp h4
    linarith

theorem unit_dist (x : VecR) {u : VecZ} (hu : u ∈ unitList) :
    normSq (x - phys u) = normSq x + 1 - polar x (phys u) := by
  rw [normSq_sub_phys, latticeN_of_mem hu]
  push_cast
  ring

theorem no_two_of_lt {x : VecR} (hx : normSq x < 1 / 2) (c : VecZ) :
    ¬(latticeN c = 2 ∧ phys c = (2 : ℝ) • x) := by
  rintro ⟨h2, he⟩
  have h4 : normSq (phys c) = 4 * normSq x := by rw [he, normSq_smul]; ring
  rw [normSq_phys, h2] at h4
  push_cast at h4
  linarith

/-- Distances from `x` (with `N(x) ≤ 1/2` and the 240 closed root inequalities). -/
theorem dist_ge_and_eq_iff {x : VecR} (hx : normSq x ≤ 1 / 2)
    (hroot : ∀ u ∈ unitList, polar x (phys u) ≤ 1) (c : VecZ) :
    normSq x ≤ normSq (x - phys c) ∧
      (normSq (x - phys c) = normSq x ↔
        c = 0 ∨ (c ∈ unitList ∧ polar x (phys c) = 1) ∨
          (latticeN c = 2 ∧ phys c = (2 : ℝ) • x)) := by
  by_cases h0 : c = 0
  · subst h0
    simp [phys_zero]
  · rcases shell_cases h0 with hu | h2
    · have hd := unit_dist x hu
      have hb := hroot c hu
      have hN : latticeN c = 1 := latticeN_of_mem hu
      refine ⟨by linarith, ⟨fun h => Or.inr (Or.inl ⟨hu, by linarith⟩), ?_⟩⟩
      rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd h h0
      · linarith
      · omega
    · rcases h2.lt_or_eq with h3 | h3
      · have hf := shell_far_le hx (show 3 ≤ latticeN c by omega)
        refine ⟨hf.le, ⟨fun h => by linarith, ?_⟩⟩
        rintro (h | ⟨hu, _⟩ | ⟨h, _⟩)
        · exact absurd h h0
        · have := latticeN_of_mem hu
          omega
        · omega
      · obtain ⟨hle, hiff⟩ := shell_two hx h3.symm
        refine ⟨hle, ?_⟩
        rw [hiff]
        constructor
        · intro h
          exact Or.inr (Or.inr ⟨h3.symm, h⟩)
        · rintro (h | ⟨hu, _⟩ | ⟨_, h⟩)
          · exact absurd h h0
          · have := latticeN_of_mem hu
            omega
          · exact h

/-- (2) Boundary shell reduction: for `N(x) ≤ 1/2` with the 240 closed root inequalities, the
nearest set is `{0}` ∪ `{u ∈ unitList : B(x,u) = 1}` ∪ `{λ : N(λ) = 2, λ = 2x}`. -/
theorem mem_nearest_iff_of_le_half {x : VecR} (hx : normSq x ≤ 1 / 2)
    (hroot : ∀ u ∈ unitList, polar x (phys u) ≤ 1) (c : VecZ) :
    c ∈ nearest x ↔ c = 0 ∨ (c ∈ unitList ∧ polar x (phys c) = 1) ∨
      (latticeN c = 2 ∧ phys c = (2 : ℝ) • x) := by
  rw [← (dist_ge_and_eq_iff hx hroot c).2]
  constructor
  · intro h
    have := h 0
    rw [phys_zero, sub_zero] at this
    exact le_antisymm this (dist_ge_and_eq_iff hx hroot c).1
  · intro h d
    rw [h]
    exact (dist_ge_and_eq_iff hx hroot d).1

theorem nearest_eq_boundary {x : VecR} (hx : normSq x ≤ 1 / 2)
    (hroot : ∀ u ∈ unitList, polar x (phys u) ≤ 1) :
    nearest x = {0} ∪ {u | u ∈ unitList ∧ polar x (phys u) = 1} ∪
      {c | latticeN c = 2 ∧ phys c = (2 : ℝ) • x} := by
  ext c
  rw [mem_nearest_iff_of_le_half hx hroot]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, or_assoc]

/-- (2d) CLOSED form: `N(x) < 1/2` and `B(x,u) ≤ 1` for the 240 units give
nearest set `= {0} ∪ {u ∈ unitList : B(x,u) = 1}`. -/
theorem nearest_eq_closed {x : VecR} (hx : normSq x < 1 / 2)
    (hroot : ∀ u ∈ unitList, polar x (phys u) ≤ 1) :
    nearest x = {0} ∪ {u | u ∈ unitList ∧ polar x (phys u) = 1} := by
  ext c
  rw [mem_nearest_iff_of_le_half hx.le hroot]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (no_two_of_lt hx c)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- (2c) STRICT form: `N(x) < 1/2` and `B(x,u) < 1` for the 240 units give nearest set `{0}`. -/
theorem nearest_eq_zero_of_strict {x : VecR} (hx : normSq x < 1 / 2)
    (hroot : ∀ u ∈ unitList, polar x (phys u) < 1) : nearest x = {0} := by
  rw [nearest_eq_closed hx fun u hu => (hroot u hu).le]
  ext c
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨hu, h⟩)
    · exact h
    · exact absurd h (hroot c hu).ne
  · exact Or.inl

/-- Converse (any `x`): nearest set `{0}` forces the 240 strict root inequalities. -/
theorem strict_of_nearest_eq_zero {x : VecR} (h : nearest x = {0}) :
    ∀ u ∈ unitList, polar x (phys u) < 1 := by
  intro u hu
  by_contra hlt
  push_neg at hlt
  have h0 : (0 : VecZ) ∈ nearest x := by rw [h]; rfl
  have hun : u ∈ nearest x := by
    intro d
    have := h0 d
    rw [phys_zero, sub_zero] at this
    rw [unit_dist x hu]
    linarith
  rw [h] at hun
  have h1 := latticeN_of_mem hu
  rw [show u = 0 from hun] at h1
  simp [latticeN] at h1

/-- The 240 strict root inequalities decide `nearest x = {0}` exactly when `N(x) < 1/2`. -/
theorem nearest_eq_zero_iff {x : VecR} (hx : normSq x < 1 / 2) :
    nearest x = {0} ↔ ∀ u ∈ unitList, polar x (phys u) < 1 :=
  ⟨strict_of_nearest_eq_zero, nearest_eq_zero_of_strict hx⟩

/-- The 240 closed root inequalities decide `0 ∈ nearest x` exactly when `N(x) ≤ 1/2`. -/
theorem zero_mem_nearest_iff {x : VecR} (hx : normSq x ≤ 1 / 2) :
    (0 : VecZ) ∈ nearest x ↔ ∀ u ∈ unitList, polar x (phys u) ≤ 1 := by
  constructor
  · intro h u hu
    have := h u
    rw [phys_zero, sub_zero, unit_dist x hu] at this
    linarith
  · intro hroot
    exact (mem_nearest_iff_of_le_half hx hroot 0).2 (Or.inl rfl)

theorem isRound_zero_of_nearest {x : VecR} (h : nearest x = {0}) (r : Rule) :
    IsRound r x 0 :=
  ⟨by rw [h]; rfl, fun d hd hne => absurd (by rw [h] at hd; exact hd) hne⟩

/-- At `N(x) ≤ 1/2` with the closed root inequalities, the rule keeps `0` iff every tied unit and
every tied norm-2 point `2x` has `lexsign = r.sign` (lexmin: lex-positive). -/
theorem isRound_zero_iff_of_le_half (r : Rule) {x : VecR} (hx : normSq x ≤ 1 / 2)
    (hroot : ∀ u ∈ unitList, polar x (phys u) ≤ 1) :
    IsRound r x 0 ↔
      (∀ u ∈ unitList, polar x (phys u) = 1 → lexsign u = r.sign) ∧
        (∀ c, latticeN c = 2 → phys c = (2 : ℝ) • x → lexsign c = r.sign) := by
  have hmem := mem_nearest_iff_of_le_half hx hroot
  constructor
  · rintro ⟨_, h2⟩
    refine ⟨fun u hu hb => ?_, fun c hc he => ?_⟩
    · have hne : u ≠ 0 := by
        rintro rfl
        have := latticeN_of_mem hu
        simp [latticeN] at this
      have := h2 u ((hmem u).2 (Or.inr (Or.inl ⟨hu, hb⟩))) hne
      rwa [sub_zero] at this
    · have hne : c ≠ 0 := by
        rintro rfl
        simp [latticeN] at hc
      have := h2 c ((hmem c).2 (Or.inr (Or.inr ⟨hc, he⟩))) hne
      rwa [sub_zero] at this
  · rintro ⟨ht, h2⟩
    refine ⟨(hmem 0).2 (Or.inl rfl), fun d hd hne => ?_⟩
    rw [sub_zero]
    rcases (hmem d).1 hd with h | ⟨hu, hb⟩ | ⟨hc, he⟩
    · exact absurd h hne
    · exact ht d hu hb
    · exact h2 d hc he

/-! ### Rational nodes `x = W / q` -/

theorem polar_node_eq_one_iff (W u : VecZ) {q : ℤ} (hq : 0 < q) :
    polar (node W q) (phys u) = 1 ↔ polarC W u = q := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [polar_node, div_eq_one_iff_eq hqR]
  exact Int.cast_inj

theorem node_root_le (W : VecZ) {q : ℤ} (hq : 0 < q) (h : ∀ u ∈ unitList, polarC W u ≤ q) :
    ∀ u ∈ unitList, polar (node W q) (phys u) ≤ 1 := by
  intro u hu
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [polar_node, div_le_one hqR]
  exact_mod_cast h u hu

theorem normSq_node_eq {W : VecZ} {q q' : ℤ} (hq : q ≠ 0) (hN : latticeN W = q * q') :
    normSq (node W q) = (q' : ℝ) / q := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [normSq_node, hN]
  push_cast
  field_simp

theorem node_le_half {W : VecZ} {q q' : ℤ} (hq : 0 < q) (hN : latticeN W = q * q')
    (h : 2 * q' ≤ q) : normSq (node W q) ≤ 1 / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (2 : ℝ) * q' ≤ q := by exact_mod_cast h
  rw [normSq_node_eq hq.ne' hN, div_le_iff₀ hqR]
  linarith

theorem node_lt_half {W : VecZ} {q q' : ℤ} (hq : 0 < q) (hN : latticeN W = q * q')
    (h : 2 * q' < q) : normSq (node W q) < 1 / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (2 : ℝ) * q' < q := by exact_mod_cast h
  rw [normSq_node_eq hq.ne' hN, div_lt_iff₀ hqR]
  linarith

theorem two_smul_node_two (W : VecZ) : (2 : ℝ) • node W 2 = phys W := by
  rw [node, smul_smul]
  norm_num

/-- The nearest set of a node `W / q` with `N(W) = q q'`, `2 q' ≤ q` and the 240 closed integer
root inequalities `B(W,u) ≤ q`: `0`, the tied units (`B(W,u) = q`), and `2x` if `N(2x) = 2`. -/
theorem mem_nearest_node {W : VecZ} {q q' : ℤ} (hq : 0 < q) (hN : latticeN W = q * q')
    (hhalf : 2 * q' ≤ q) (hroot : ∀ u ∈ unitList, polarC W u ≤ q) (c : VecZ) :
    c ∈ nearest (node W q) ↔ c = 0 ∨ c ∈ unitList.filter (fun u => decide (polarC W u = q)) ∨
      (latticeN c = 2 ∧ phys c = (2 : ℝ) • node W q) := by
  rw [mem_nearest_iff_of_le_half (node_le_half hq hN hhalf) (node_root_le W hq hroot),
    List.mem_filter, decide_eq_true_iff, polar_node_eq_one_iff W c hq]

/-- Integer criterion: the rule keeps `0` at a node `W / q`. -/
theorem node_isRound (r : Rule) {W : VecZ} {q q' : ℤ} (hq : 0 < q) (hN : latticeN W = q * q')
    (hhalf : 2 * q' ≤ q)
    (hroot : ∀ u ∈ unitList, polarC W u ≤ q ∧ (polarC W u = q → lexsign u = r.sign))
    (htwo : ∀ c, latticeN c = 2 → phys c = (2 : ℝ) • node W q → lexsign c = r.sign) :
    IsRound r (node W q) 0 := by
  rw [isRound_zero_iff_of_le_half r (node_le_half hq hN hhalf)
    (node_root_le W hq fun u hu => (hroot u hu).1)]
  refine ⟨fun u hu hb => (hroot u hu).2 ((polar_node_eq_one_iff W u hq).1 hb), htwo⟩

/-- Integer criterion at an interior node `2 q' < q` (no norm-2 tie). -/
theorem node_isRound_lt (r : Rule) {W : VecZ} {q q' : ℤ} (hq : 0 < q)
    (hN : latticeN W = q * q') (hhalf : 2 * q' < q)
    (hroot : ∀ u ∈ unitList, polarC W u ≤ q ∧ (polarC W u = q → lexsign u = r.sign)) :
    IsRound r (node W q) 0 :=
  node_isRound r hq hN hhalf.le hroot fun c h2 he =>
    absurd ⟨h2, he⟩ (no_two_of_lt (node_lt_half hq hN hhalf) c)

/-- Integer criterion at a boundary node `W / 2` with `N(W) = 2`: the only norm-2 tie is `W`. -/
theorem node_isRound_two (r : Rule) {W : VecZ} (hN : latticeN W = 2 * 1)
    (hroot : ∀ u ∈ unitList, polarC W u ≤ 2 ∧ (polarC W u = 2 → lexsign u = r.sign))
    (hW : lexsign W = r.sign) : IsRound r (node W 2) 0 :=
  node_isRound r (by norm_num) hN (by norm_num) hroot fun c _ he => by
    rw [two_smul_node_two] at he
    rw [phys_injective he]
    exact hW

theorem nearest_zero : nearest (0 : VecR) = {0} :=
  nearest_eq_zero_of_strict (by rw [normSq_zero']; norm_num)
    fun u _ => by rw [polar_zero_left]; norm_num

/-! ## (3) Admissibility -/

/-- The Gauss-map chain `x₀, x₁ = x₀⁻¹ - a₁, …` of lattice-coordinate digits (`a₁` outermost). -/
noncomputable def cfChain (x0 : VecR) (ds : List VecZ) : List VecR := gaussChain x0 (ds.map phys)

/-- Admissible cusp: the chain ends at `x_m = 0` and `Q_rule(x_k) = 0` at every node. -/
def Admissible (r : Rule) (x0 : VecR) (ds : List VecZ) : Prop :=
  (cfChain x0 ds).getLast? = some 0 ∧ ∀ y ∈ cfChain x0 ds, IsRound r y 0

/-- Tie-free cusp: the chain ends at `0` and every node has nearest set `{0}`. -/
def TieFree (x0 : VecR) (ds : List VecZ) : Prop :=
  (cfChain x0 ds).getLast? = some 0 ∧ ∀ y ∈ cfChain x0 ds, nearest y = {0}

/-- The digit condition `Q_rule(x_{k-1}⁻¹) = a_k` for every `k`. -/
def QDigits (r : Rule) : VecR → List VecZ → Prop
  | _, [] => True
  | x, a :: ds => Q r (octInv x) = a ∧ QDigits r (octInv x - phys a) ds

theorem forall_chain_iff (r : Rule) (ds : List VecZ) :
    ∀ x : VecR, (∀ y ∈ gaussChain x (ds.map phys), IsRound r y 0) ↔
      IsRound r x 0 ∧ QDigits r x ds := by
  induction ds with
  | nil =>
    intro x
    show (∀ y ∈ [x], IsRound r y 0) ↔ IsRound r x 0 ∧ True
    simp
  | cons a ds ih =>
    intro x
    show (∀ y ∈ x :: gaussChain (octInv x - phys a) (ds.map phys), IsRound r y 0) ↔
      IsRound r x 0 ∧ (Q r (octInv x) = a ∧ QDigits r (octInv x - phys a) ds)
    rw [List.forall_mem_cons, ih, Q_eq_iff, isRound_translate r (octInv x) a]

/-- (3) `Admissible` is the Gauss-map definition: the chain ends at `0`, `Q(x₀) = 0`
(the cusp is reduced) and `Q(x_{k-1}⁻¹) = a_k` for every digit. -/
theorem admissible_iff_QDigits (r : Rule) (x0 : VecR) (ds : List VecZ) :
    Admissible r x0 ds ↔
      (cfChain x0 ds).getLast? = some 0 ∧ Q r x0 = 0 ∧ QDigits r x0 ds := by
  rw [Admissible, cfChain, forall_chain_iff, Q_eq_iff]

theorem admissible_iff_Q (r : Rule) (x0 : VecR) (ds : List VecZ) :
    Admissible r x0 ds ↔
      (cfChain x0 ds).getLast? = some 0 ∧ ∀ y ∈ cfChain x0 ds, Q r y = 0 := by
  simp only [Admissible, Q_eq_iff]

/-- A tie-free cusp is admissible under every rule. -/
theorem admissible_of_tieFree {x0 : VecR} {ds : List VecZ} (h : TieFree x0 ds) (r : Rule) :
    Admissible r x0 ds :=
  ⟨h.1, fun y hy => isRound_zero_of_nearest (h.2 y hy) r⟩

/-! ### Negation: lexmin ↦ lexmax -/

theorem mem_nearest_neg (x : VecR) (c : VecZ) : c ∈ nearest (-x) ↔ -c ∈ nearest x := by
  have key : ∀ e : VecZ, normSq (-x - phys e) = normSq (x - phys (-e)) := by
    intro e
    rw [phys_neg, show -x - phys e = -(x - -phys e) by abel, normSq_neg]
  simp only [nearest, Set.mem_setOf_eq, key]
  constructor
  · intro h d
    have := h (-d)
    rwa [neg_neg] at this
  · intro h d
    exact h (-d)

theorem isRound_neg {x : VecR} {c : VecZ} (h : IsRound .lexmin x c) :
    IsRound .lexmax (-x) (-c) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨(mem_nearest_neg x (-c)).2 (by rwa [neg_neg]), fun d hd hne => ?_⟩
  have hd' := (mem_nearest_neg x d).1 hd
  have hne' : -d ≠ c := fun h => hne (by rw [← h, neg_neg])
  have := h2 (-d) hd' hne'
  show lexsign (d - -c) = -1
  rw [show d - -c = -(-d - c) by abel, lexsign_neg, this]
  rfl

theorem octInv_neg (x : VecR) : octInv (-x) = -octInv x := by
  rw [octInv, octInv, normSq_neg, octConj_neg, smul_neg]

theorem gaussChain_neg (x : VecR) (ds : List VecR) :
    gaussChain (-x) (ds.map Neg.neg) = (gaussChain x ds).map Neg.neg := by
  induction ds generalizing x with
  | nil => rfl
  | cons a ds ih =>
    show -x :: gaussChain (octInv (-x) - -a) (ds.map Neg.neg) =
      -x :: (gaussChain (octInv x - a) ds).map Neg.neg
    rw [octInv_neg, show -octInv x - -a = -(octInv x - a) by abel, ih]

theorem cfChain_neg (x0 : VecR) (ds : List VecZ) :
    cfChain (-x0) (ds.map Neg.neg) = (cfChain x0 ds).map Neg.neg := by
  unfold cfChain
  rw [List.map_map, show phys ∘ Neg.neg = Neg.neg ∘ phys from funext fun c => phys_neg c,
    ← List.map_map, gaussChain_neg]

/-- (V227 L5) Negating the cusp and the digits maps lexmin-admissible to lexmax-admissible. -/
theorem admissible_neg {x0 : VecR} {ds : List VecZ} (h : Admissible .lexmin x0 ds) :
    Admissible .lexmax (-x0) (ds.map Neg.neg) := by
  rw [Admissible, cfChain_neg]
  refine ⟨?_, ?_⟩
  · rw [List.getLast?_map, h.1]
    simp
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := isRound_neg (h.2 z hz)
    rwa [neg_zero] at this

theorem node_neg (W : VecZ) (q : ℤ) : node (-W) q = -node W q := by
  rw [node, node, phys_neg, smul_neg]

/-- Coordinates as an integer list (kernel-cheap comparison of coefficient vectors). -/
def coords (v : VecZ) : List ℤ := [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]

theorem coords_injective : Function.Injective coords := by
  intro u v h
  simp only [coords, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem list_eq_of_coords {l m : List VecZ} (h : l.map coords = m.map coords) : l = m :=
  (List.map_injective_iff.2 coords_injective) h

/-! ## (4a) `w114`: tie-free (V230 s8 record `tiefree`) -/

theorem cfChain_w114 : cfChain x0_114 w114C = nodes114 ++ [0] := gaussChain_w114

theorem nodes114_half : ∀ x ∈ nodes114, normSq x < 1 / 2 := by
  intro x hx
  simp only [nodes114, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact node_lt_half (by norm_num) cert114_N0 (by norm_num)
  · exact node_lt_half (by norm_num) cert114_N1 (by norm_num)
  · exact node_lt_half (by norm_num) cert114_N2 (by norm_num)
  · exact node_lt_half (by norm_num) cert114_N3 (by norm_num)

/-- Node norms of `w114`: `N(x_k) = 38/114, 13/38, 4/13, 1/4`. -/
theorem nodes114_normSq :
    normSq (node lam114 114) = 38 / 114 ∧ normSq (node W114_1 38) = 13 / 38 ∧
      normSq (node W114_2 13) = 4 / 13 ∧ normSq (node W114_3 4) = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normSq_node_eq (by norm_num) cert114_N0]; norm_num
  · rw [normSq_node_eq (by norm_num) cert114_N1]; norm_num
  · rw [normSq_node_eq (by norm_num) cert114_N2]; norm_num
  · rw [normSq_node_eq (by norm_num) cert114_N3]; norm_num

theorem w114_tieFree : TieFree x0_114 w114C := by
  refine ⟨by rw [cfChain_w114]; simp, ?_⟩
  rw [cfChain_w114]
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact nearest_eq_zero_of_strict (nodes114_half y hy)
      (w114_strict_root_witness.2 y (by rw [nodes114] at hy ⊢; exact hy)).2
  · rw [List.mem_singleton] at hy
    rw [hy]
    exact nearest_zero

/-- (4a) `w114` is an actual tie-free cusp (admissible under lexmin and lexmax) with
`α ≠ 0`, `N(α) = 114` and `τ = -1`. -/
theorem w114_cusp :
    TieFree x0_114 w114C ∧ Admissible .lexmin x0_114 w114C ∧
      Admissible .lexmax x0_114 w114C ∧ x0_114 = node lam114 114 ∧
      x0_114 = star (PR w114 1 0) (octInv (PR w114 0 0)) ∧
      PR w114 0 0 ≠ 0 ∧ normSq (PR w114 0 0) = 114 ∧ tau (PR w114) = -1 :=
  ⟨w114_tieFree, admissible_of_tieFree w114_tieFree _, admissible_of_tieFree w114_tieFree _,
    rfl, x0_w114, al_w114_ne_zero, normSq_al_w114, tau_w114⟩

/-! ## (4b) `w42`: lexmin with ties (V233 Q5 `witness_lexmin_a42`) -/

def d42a : VecZ := ![-1, -1, 1, 5, 1, -19, -12, -11]
def d42b : VecZ := ![-1, -3, -1, -1, 1, 3, 3, 2]
def d42c : VecZ := ![2, -1, 1, 4, -1, -16, -11, -9]
def d42d : VecZ := ![1, -3, 2, 13, -1, -53, -34, -31]

/-- The four digits of `w42` in lattice coordinates (outermost first). -/
def w42C : List VecZ := [d42a, d42b, d42c, d42d]

noncomputable def w42 : List VecR := w42C.map phys

def S42_1 : Matrix (Fin 2) (Fin 2) VecZ := !![d42d, oneC; oneC, 0]
def S42_2 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![2, -4, 0, 6, 0, -24, -17, -14], d42c; d42d, oneC]
def S42_3 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![-4, -6, -1, 8, 0, -36, -19, -21], ![0, -4, 2, 15, 0, -62, -38, -36];
    ![2, -4, 0, 6, 0, -24, -17, -14], d42c]

def al42 : VecZ := ![5, 1, 7, 21, -4, -90, -54, -52]
def be42 : VecZ := ![-3, 3, 5, 11, -2, -45, -25, -26]
def ga42 : VecZ := ![-4, -6, -1, 8, 0, -36, -19, -21]
def de42 : VecZ := ![0, -4, 2, 15, 0, -62, -38, -36]

def S42 : Matrix (Fin 2) (Fin 2) VecZ := !![al42, be42; ga42, de42]

theorem step42_1 : mmulC (AC d42d) idC = S42_1 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step42_2 : mmulC (AC d42c) S42_1 = S42_2 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step42_3 : mmulC (AC d42b) S42_2 = S42_3 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step42_4 : mmulC (AC d42a) S42_3 = S42 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem PRC_w42 : PRC w42C = S42 := by
  show mmulC (AC d42a) (mmulC (AC d42b) (mmulC (AC d42c) (mmulC (AC d42d) idC))) = S42
  rw [step42_1, step42_2, step42_3, step42_4]

theorem PR_w42 : PR w42 = physM S42 := by
  rw [w42, PR_map, PRC_w42]

theorem ab42 : latticeProduct al42 be42 = ![-45, -6, 19, 82, -1, -327, -182, -190] :=
  lp_of_forall (by decide +kernel)

theorem abg42 : latticeProduct ![-45, -6, 19, 82, -1, -327, -182, -190] ga42 =
    ![90, 141, 28, -198, -21, 839, 477, 493] :=
  lp_of_forall (by decide +kernel)

theorem bg42 : latticeProduct be42 ga42 = ![18, 9, -22, -96, 3, 391, 231, 227] :=
  lp_of_forall (by decide +kernel)

theorem a_bg42 : latticeProduct al42 ![18, 9, -22, -96, 3, 391, 231, 227] =
    ![90, 150, 29, -196, -20, 834, 473, 487] :=
  lp_of_forall (by decide +kernel)

theorem tauC_S42 : tauC S42 = -1 := by
  show -polarC (assocC al42 be42 ga42) de42 = -1
  rw [assocC, ab42, abg42, bg42, a_bg42]
  decide +kernel

/-- (4b) New evaluation: `tau (PR w42) = -1`. -/
theorem tau_w42 : tau (PR w42) = -1 := by
  rw [w42, tau_octavian, PRC_w42, tauC_S42]
  norm_num

theorem normSq_al_w42 : normSq (PR w42 0 0) = 42 := by
  rw [PR_w42, physM_apply]
  show normSq (phys al42) = 42
  rw [normSq_phys]
  have h : latticeN al42 = 42 := by decide +kernel
  rw [h]
  norm_num

theorem al_w42_ne_zero : PR w42 0 0 ≠ 0 := by
  intro h
  have h1 := normSq_al_w42
  rw [h, normSq_zero'] at h1
  norm_num at h1

/-- The cusp numerator of `w42` (V233 `e3_independent_check` `lam`), `x₀ = λ / 42`. -/
def lam42 : VecZ := ![-14, -2, -19, -70, -8, 260, 181, 151]
def W42_1 : VecZ := ![0, 16, 5, 0, -6, 6, 1, 3]
def W42_2 : VecZ := ![5, -1, 0, 5, 1, -21, -16, -13]
def W42_3 : VecZ := ![1, 3, -2, -13, 1, 53, 33, 31]

noncomputable def x0_42 : VecR := node lam42 42

noncomputable def nodes42 : List VecR :=
  [node lam42 42, node W42_1 14, node W42_2 5, node W42_3 2]

theorem cert42_N0 : latticeN lam42 = 42 * 14 := by decide +kernel
theorem cert42_N1 : latticeN W42_1 = 14 * 5 := by decide +kernel
theorem cert42_N2 : latticeN W42_2 = 5 * 2 := by decide +kernel
theorem cert42_N3 : latticeN W42_3 = 2 * 1 := by decide +kernel

theorem cert42_W1 : conjCoefficients lam42 - (14 : ℤ) • d42a = W42_1 :=
  funext (by decide +kernel)
theorem cert42_W2 : conjCoefficients W42_1 - (5 : ℤ) • d42b = W42_2 :=
  funext (by decide +kernel)
theorem cert42_W3 : conjCoefficients W42_2 - (2 : ℤ) • d42c = W42_3 :=
  funext (by decide +kernel)
theorem cert42_W4 : conjCoefficients W42_3 - (1 : ℤ) • d42d = 0 :=
  funext (by decide +kernel)

theorem cfChain_w42 : cfChain x0_42 w42C = nodes42 ++ [0] := by
  simp only [cfChain, x0_42, w42C, nodes42, List.map_cons, List.map_nil, gaussChain,
    List.cons_append, List.nil_append]
  rw [chain_step lam42 W42_1 d42a 42 14 (by norm_num) (by norm_num) cert42_N0 cert42_W1,
    chain_step W42_1 W42_2 d42b 14 5 (by norm_num) (by norm_num) cert42_N1 cert42_W2,
    chain_step W42_2 W42_3 d42c 5 2 (by norm_num) (by norm_num) cert42_N2 cert42_W3,
    chain_step W42_3 0 d42d 2 1 (by norm_num) (by norm_num) cert42_N3 cert42_W4, node_zero]

theorem lam42_eq : latticeProduct ga42 (conjCoefficients al42) = lam42 :=
  lp_of_forall (by decide +kernel)

theorem x0_w42 : x0_42 = star (PR w42 1 0) (octInv (PR w42 0 0)) := by
  have hN := normSq_al_w42
  rw [PR_w42, physM_apply] at hN
  rw [PR_w42, physM_apply, physM_apply, octInv, hN]
  show node lam42 42 = star (phys ga42) ((42 : ℝ)⁻¹ • octConj (phys al42))
  have hc : octConj (phys al42) = phys (conjCoefficients al42) := octConj_phys al42
  rw [hc, star_smul_right, phys_mul, lam42_eq, node]
  norm_num

/-- Tie data of `w42` (lexmin): the tied units at each node (`B(W_k, u) = q_k`), all
lex-positive. Node 0 is strict. -/
def ties42_1 : List VecZ := [![0, 2, 0, -2, 0, 9, 5, 5]]
def ties42_2 : List VecZ := [![1, -1, -1, -2, 1, 7, 4, 4], ![1, 0, 0, 2, 0, -8, -6, -5],
  ![1, 0, 1, 5, 0, -20, -13, -12], ![2, 0, 0, 0, 0, 0, -1, 0]]
def ties42_3 : List VecZ := [![0, 1, -2, -11, 1, 44, 28, 26], ![0, 1, -2, -9, 1, 36, 23, 21],
  ![0, 2, -2, -11, 1, 45, 28, 26], ![0, 2, -1, -7, 0, 29, 18, 17],
  ![0, 2, -1, -7, 1, 29, 18, 17], ![0, 2, 0, -4, 0, 17, 11, 10], ![0, 2, 0, -3, 0, 12, 8, 7],
  ![1, 1, -2, -10, 1, 41, 25, 24], ![1, 1, -2, -9, 1, 36, 22, 21],
  ![1, 1, -1, -6, 0, 24, 15, 14], ![1, 1, -1, -6, 1, 24, 15, 14], ![1, 1, 0, -2, 0, 8, 5, 5],
  ![1, 2, 0, -4, 0, 17, 10, 10], ![1, 2, 0, -2, 0, 9, 5, 5]]

theorem root42_0 : ∀ u ∈ unitList, polarC lam42 u < 42 := by decide +kernel
theorem root42_1 : ∀ u ∈ unitList, polarC W42_1 u ≤ 14 ∧ (polarC W42_1 u = 14 → lexsign u = 1) := by
  decide +kernel
theorem root42_2 : ∀ u ∈ unitList, polarC W42_2 u ≤ 5 ∧ (polarC W42_2 u = 5 → lexsign u = 1) := by
  decide +kernel
theorem root42_3 : ∀ u ∈ unitList, polarC W42_3 u ≤ 2 ∧ (polarC W42_3 u = 2 → lexsign u = 1) := by
  decide +kernel

theorem tiesEq42_1 : unitList.filter (fun u => decide (polarC W42_1 u = 14)) = ties42_1 :=
  list_eq_of_coords (by decide +kernel)
theorem tiesEq42_2 : unitList.filter (fun u => decide (polarC W42_2 u = 5)) = ties42_2 :=
  list_eq_of_coords (by decide +kernel)
theorem tiesEq42_3 : unitList.filter (fun u => decide (polarC W42_3 u = 2)) = ties42_3 :=
  list_eq_of_coords (by decide +kernel)

theorem lexsign_W42_3 : lexsign W42_3 = 1 := by decide +kernel

theorem twos_iff_of_two {W : VecZ} (hW : latticeN W = 2) (c : VecZ) :
    (latticeN c = 2 ∧ phys c = (2 : ℝ) • node W 2) ↔ c = W := by
  rw [two_smul_node_two]
  constructor
  · rintro ⟨_, h⟩
    exact phys_injective h
  · rintro rfl
    exact ⟨hW, rfl⟩

/-- Exact nearest sets at the tied nodes of `w42`. -/
theorem nearest_w42_1 (c : VecZ) : c ∈ nearest (node W42_1 14) ↔ c = 0 ∨ c ∈ ties42_1 := by
  rw [mem_nearest_node (by norm_num) cert42_N1 (by norm_num) (fun u hu => (root42_1 u hu).1),
    tiesEq42_1]
  have := no_two_of_lt (node_lt_half (by norm_num) cert42_N1 (by norm_num)) c
  tauto

theorem nearest_w42_2 (c : VecZ) : c ∈ nearest (node W42_2 5) ↔ c = 0 ∨ c ∈ ties42_2 := by
  rw [mem_nearest_node (by norm_num) cert42_N2 (by norm_num) (fun u hu => (root42_2 u hu).1),
    tiesEq42_2]
  have := no_two_of_lt (node_lt_half (by norm_num) cert42_N2 (by norm_num)) c
  tauto

/-- The boundary node `x₃ = W₃ / 2` of `w42` has `N(x₃) = 1/2`; its nearest set is `0`, the 14
tied units and the norm-2 point `2 x₃ = W₃`. -/
theorem nearest_w42_3 (c : VecZ) :
    c ∈ nearest (node W42_3 2) ↔ c = 0 ∨ c ∈ ties42_3 ∨ c = W42_3 := by
  rw [mem_nearest_node (by norm_num) cert42_N3 (by norm_num) (fun u hu => (root42_3 u hu).1),
    tiesEq42_3, twos_iff_of_two (by rw [cert42_N3]; rfl)]

theorem nodes42_normSq :
    normSq (node lam42 42) = 14 / 42 ∧ normSq (node W42_1 14) = 5 / 14 ∧
      normSq (node W42_2 5) = 2 / 5 ∧ normSq (node W42_3 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normSq_node_eq (by norm_num) cert42_N0]; norm_num
  · rw [normSq_node_eq (by norm_num) cert42_N1]; norm_num
  · rw [normSq_node_eq (by norm_num) cert42_N2]; norm_num
  · rw [normSq_node_eq (by norm_num) cert42_N3]; norm_num

theorem w42_admissible : Admissible .lexmin x0_42 w42C := by
  refine ⟨by rw [cfChain_w42]; simp, ?_⟩
  rw [cfChain_w42]
  intro y hy
  simp only [nodes42, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact isRound_zero_of_nearest (nearest_eq_zero_of_strict
      (node_lt_half (by norm_num) cert42_N0 (by norm_num))
      (node_strict _ _ (by norm_num) root42_0)) _
  · exact node_isRound_lt _ (by norm_num) cert42_N1 (by norm_num) root42_1
  · exact node_isRound_lt _ (by norm_num) cert42_N2 (by norm_num) root42_2
  · exact node_isRound_two _ cert42_N3 root42_3 lexsign_W42_3
  · exact isRound_zero_of_nearest nearest_zero _

/-- `w42` is NOT tie-free: the unit of `ties42_1` is tied with `0` at `x₁`. -/
theorem w42_not_tieFree : ¬TieFree x0_42 w42C := by
  rintro ⟨_, h⟩
  have hx : node W42_1 14 ∈ cfChain x0_42 w42C := by rw [cfChain_w42]; simp [nodes42]
  have h1 := h _ hx
  have hm : (![0, 2, 0, -2, 0, 9, 5, 5] : VecZ) ∈ nearest (node W42_1 14) :=
    (nearest_w42_1 _).2 (Or.inr (by simp [ties42_1]))
  rw [h1] at hm
  have := congrFun (show (![0, 2, 0, -2, 0, 9, 5, 5] : VecZ) = 0 from hm) 1
  simp at this

/-- `w42` is NOT lexmax-admissible with its own digits (its ties are lex-positive). -/
theorem w42_not_lexmax : ¬Admissible .lexmax x0_42 w42C := by
  rintro ⟨_, h⟩
  have hx : node W42_1 14 ∈ cfChain x0_42 w42C := by rw [cfChain_w42]; simp [nodes42]
  have h1 := (h _ hx).2 ![0, 2, 0, -2, 0, 9, 5, 5] ((nearest_w42_1 _).2 (Or.inr (by simp [ties42_1])))
    (fun e => by have := congrFun e 1; simp at this)
  rw [sub_zero] at h1
  have h2 : lexsign (![0, 2, 0, -2, 0, 9, 5, 5] : VecZ) = 1 := by decide +kernel
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- (4b) `w42` is an actual lexmin-admissible cusp (with ties) with `α ≠ 0`, `N(α) = 42` and
`τ = -1`. -/
theorem w42_cusp :
    Admissible .lexmin x0_42 w42C ∧ x0_42 = node lam42 42 ∧
      x0_42 = star (PR w42 1 0) (octInv (PR w42 0 0)) ∧
      PR w42 0 0 ≠ 0 ∧ normSq (PR w42 0 0) = 42 ∧ tau (PR w42) = -1 :=
  ⟨w42_admissible, rfl, x0_w42, al_w42_ne_zero, normSq_al_w42, tau_w42⟩

/-! ### The lexmax image of `w42` (negated cusp and digits) -/

def w42nC : List VecZ :=
  [![1, 1, -1, -5, -1, 19, 12, 11], ![1, 3, 1, 1, -1, -3, -3, -2],
    ![-2, 1, -1, -4, 1, 16, 11, 9], ![-1, 3, -2, -13, 1, 53, 34, 31]]

theorem w42nC_eq : w42C.map Neg.neg = w42nC := by
  simp only [w42C, w42nC, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨funext ?_, funext ?_, funext ?_, funext ?_⟩ <;> decide +kernel

noncomputable def w42n : List VecR := w42nC.map phys

def S42n_1 : Matrix (Fin 2) (Fin 2) VecZ := !![![-1, 3, -2, -13, 1, 53, 34, 31], oneC; oneC, 0]
def S42n_2 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![2, -4, 0, 6, 0, -24, -17, -14], ![-2, 1, -1, -4, 1, 16, 11, 9];
    ![-1, 3, -2, -13, 1, 53, 34, 31], oneC]
def S42n_3 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![4, 6, 1, -8, 0, 36, 19, 21], ![0, -4, 2, 15, 0, -62, -38, -36];
    ![2, -4, 0, 6, 0, -24, -17, -14], ![-2, 1, -1, -4, 1, 16, 11, 9]]

def be42n : VecZ := ![3, -3, -5, -11, 2, 45, 25, 26]
def ga42n : VecZ := ![4, 6, 1, -8, 0, 36, 19, 21]

def S42n : Matrix (Fin 2) (Fin 2) VecZ := !![al42, be42n; ga42n, de42]

theorem step42n_1 : mmulC (AC ![-1, 3, -2, -13, 1, 53, 34, 31]) idC = S42n_1 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step42n_2 : mmulC (AC ![-2, 1, -1, -4, 1, 16, 11, 9]) S42n_1 = S42n_2 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step42n_3 : mmulC (AC ![1, 3, 1, 1, -1, -3, -3, -2]) S42n_2 = S42n_3 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step42n_4 : mmulC (AC ![1, 1, -1, -5, -1, 19, 12, 11]) S42n_3 = S42n := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem PRC_w42n : PRC w42nC = S42n := by
  show mmulC (AC ![1, 1, -1, -5, -1, 19, 12, 11]) (mmulC (AC ![1, 3, 1, 1, -1, -3, -3, -2])
    (mmulC (AC ![-2, 1, -1, -4, 1, 16, 11, 9])
      (mmulC (AC ![-1, 3, -2, -13, 1, 53, 34, 31]) idC))) = S42n
  rw [step42n_1, step42n_2, step42n_3, step42n_4]

theorem ab42n : latticeProduct al42 be42n = ![45, 6, -19, -82, 1, 327, 182, 190] :=
  lp_of_forall (by decide +kernel)

theorem abg42n : latticeProduct ![45, 6, -19, -82, 1, 327, 182, 190] ga42n =
    ![90, 141, 28, -198, -21, 839, 477, 493] :=
  lp_of_forall (by decide +kernel)

theorem bg42n : latticeProduct be42n ga42n = ![18, 9, -22, -96, 3, 391, 231, 227] :=
  lp_of_forall (by decide +kernel)

theorem tauC_S42n : tauC S42n = -1 := by
  show -polarC (assocC al42 be42n ga42n) de42 = -1
  rw [assocC, ab42n, abg42n, bg42n, a_bg42]
  decide +kernel

theorem tau_w42n : tau (PR w42n) = -1 := by
  rw [w42n, tau_octavian, PRC_w42n, tauC_S42n]
  norm_num

theorem normSq_al_w42n : normSq (PR w42n 0 0) = 42 := by
  rw [w42n, PR_map, PRC_w42n, physM_apply]
  show normSq (phys al42) = 42
  rw [normSq_phys]
  have h : latticeN al42 = 42 := by decide +kernel
  rw [h]
  norm_num

theorem al_w42n_ne_zero : PR w42n 0 0 ≠ 0 := by
  intro h
  have h1 := normSq_al_w42n
  rw [h, normSq_zero'] at h1
  norm_num at h1

/-- (4b) The lexmax image: `-x₀ = (-λ)/42` with the negated digits is lexmax-admissible, with
`N(α) = 42` and `τ = -1`. -/
theorem w42_lexmax_image :
    Admissible .lexmax (node (-lam42) 42) w42nC ∧ PR w42n 0 0 ≠ 0 ∧
      normSq (PR w42n 0 0) = 42 ∧ tau (PR w42n) = -1 := by
  refine ⟨?_, al_w42n_ne_zero, normSq_al_w42n, tau_w42n⟩
  have h := admissible_neg w42_admissible
  rwa [w42nC_eq, x0_42, ← node_neg] at h

/-! ## (4c) `w64`: lexmin with ties (V230 s8 record `lexmin`) -/

def lam64 : VecZ := ![-32, 2, -18, -66, 23, 241, 187, 137]
def W64_1 : VecZ := ![0, -18, 18, 98, -7, -401, -251, -233]
def W64_2 : VecZ := ![5, -2, -3, -8, 2, 31, 16, 18]
def W64_3 : VecZ := ![1, 2, 1, 2, 0, -7, -5, -4]

noncomputable def x0_64 : VecR := node lam64 64

noncomputable def nodes64 : List VecR :=
  [node lam64 64, node W64_1 16, node W64_2 5, node W64_3 2]

theorem cert64_N0 : latticeN lam64 = 64 * 16 := by decide +kernel
theorem cert64_N1 : latticeN W64_1 = 16 * 5 := by decide +kernel
theorem cert64_N2 : latticeN W64_2 = 5 * 2 := by decide +kernel
theorem cert64_N3 : latticeN W64_3 = 2 * 1 := by decide +kernel

theorem cert64_W1 : conjCoefficients lam64 - (16 : ℤ) • d64a = W64_1 :=
  funext (by decide +kernel)
theorem cert64_W2 : conjCoefficients W64_1 - (5 : ℤ) • d64b = W64_2 :=
  funext (by decide +kernel)
theorem cert64_W3 : conjCoefficients W64_2 - (2 : ℤ) • d64c = W64_3 :=
  funext (by decide +kernel)
theorem cert64_W4 : conjCoefficients W64_3 - (1 : ℤ) • d64d = 0 :=
  funext (by decide +kernel)

theorem cfChain_w64 : cfChain x0_64 w64C = nodes64 ++ [0] := by
  simp only [cfChain, x0_64, w64C, nodes64, List.map_cons, List.map_nil, gaussChain,
    List.cons_append, List.nil_append]
  rw [chain_step lam64 W64_1 d64a 64 16 (by norm_num) (by norm_num) cert64_N0 cert64_W1,
    chain_step W64_1 W64_2 d64b 16 5 (by norm_num) (by norm_num) cert64_N1 cert64_W2,
    chain_step W64_2 W64_3 d64c 5 2 (by norm_num) (by norm_num) cert64_N2 cert64_W3,
    chain_step W64_3 0 d64d 2 1 (by norm_num) (by norm_num) cert64_N3 cert64_W4, node_zero]

theorem PR_w64 : PR w64 = physM S64 := by
  rw [w64, PR_map, PRC_w64]

theorem normSq_al_w64 : normSq (PR w64 0 0) = 64 := by
  rw [PR_w64, physM_apply]
  show normSq (phys al64) = 64
  rw [normSq_phys]
  have h : latticeN al64 = 64 := by decide +kernel
  rw [h]
  norm_num

theorem al_w64_ne_zero : PR w64 0 0 ≠ 0 := by
  intro h
  have h1 := normSq_al_w64
  rw [h, normSq_zero'] at h1
  norm_num at h1

theorem lam64_eq : latticeProduct ga64 (conjCoefficients al64) = lam64 :=
  lp_of_forall (by decide +kernel)

theorem x0_w64 : x0_64 = star (PR w64 1 0) (octInv (PR w64 0 0)) := by
  have hN := normSq_al_w64
  rw [PR_w64, physM_apply] at hN
  rw [PR_w64, physM_apply, physM_apply, octInv, hN]
  show node lam64 64 = star (phys ga64) ((64 : ℝ)⁻¹ • octConj (phys al64))
  have hc : octConj (phys al64) = phys (conjCoefficients al64) := octConj_phys al64
  rw [hc, star_smul_right, phys_mul, lam64_eq, node]
  norm_num

/-- Tie data of `w64` (lexmin): nodes 0 and 1 are strict. -/
def ties64_2 : List VecZ := [![1, -1, -2, -6, 1, 24, 14, 14], ![1, -1, -1, -2, 1, 7, 4, 4],
  ![1, 0, 0, 0, 0, 0, -1, 0], ![2, 0, 0, 0, 0, 0, -1, 0]]
def ties64_3 : List VecZ := [![0, 0, 1, 4, 0, -16, -10, -9], ![0, 1, 0, -1, 0, 5, 3, 3],
  ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 3, 0, -12, -7, -7], ![0, 1, 1, 4, 0, -15, -10, -9],
  ![0, 2, -1, -7, 1, 29, 18, 17], ![0, 2, 2, 5, -1, -19, -12, -11],
  ![1, 0, -1, -3, 1, 12, 7, 7], ![1, 0, 2, 9, -1, -36, -23, -21], ![1, 1, 0, -2, 0, 8, 5, 5],
  ![1, 1, 0, -1, 0, 5, 2, 3], ![1, 1, 1, 2, 0, -7, -5, -4], ![1, 1, 1, 3, 0, -12, -8, -7],
  ![1, 2, 0, -2, 0, 9, 5, 5]]

theorem root64_0 : ∀ u ∈ unitList, polarC lam64 u < 64 := by decide +kernel
theorem root64_1 : ∀ u ∈ unitList, polarC W64_1 u < 16 := by decide +kernel
theorem root64_2 : ∀ u ∈ unitList, polarC W64_2 u ≤ 5 ∧ (polarC W64_2 u = 5 → lexsign u = 1) := by
  decide +kernel
theorem root64_3 : ∀ u ∈ unitList, polarC W64_3 u ≤ 2 ∧ (polarC W64_3 u = 2 → lexsign u = 1) := by
  decide +kernel

theorem tiesEq64_2 : unitList.filter (fun u => decide (polarC W64_2 u = 5)) = ties64_2 :=
  list_eq_of_coords (by decide +kernel)
theorem tiesEq64_3 : unitList.filter (fun u => decide (polarC W64_3 u = 2)) = ties64_3 :=
  list_eq_of_coords (by decide +kernel)

theorem lexsign_W64_3 : lexsign W64_3 = 1 := by decide +kernel

theorem nearest_w64_2 (c : VecZ) : c ∈ nearest (node W64_2 5) ↔ c = 0 ∨ c ∈ ties64_2 := by
  rw [mem_nearest_node (by norm_num) cert64_N2 (by norm_num) (fun u hu => (root64_2 u hu).1),
    tiesEq64_2]
  have := no_two_of_lt (node_lt_half (by norm_num) cert64_N2 (by norm_num)) c
  tauto

/-- The boundary node `x₃ = W₃ / 2` of `w64` has `N(x₃) = 1/2`; its nearest set is `0`, the 14
tied units and the norm-2 point `2 x₃ = W₃`. -/
theorem nearest_w64_3 (c : VecZ) :
    c ∈ nearest (node W64_3 2) ↔ c = 0 ∨ c ∈ ties64_3 ∨ c = W64_3 := by
  rw [mem_nearest_node (by norm_num) cert64_N3 (by norm_num) (fun u hu => (root64_3 u hu).1),
    tiesEq64_3, twos_iff_of_two (by rw [cert64_N3]; rfl)]

theorem nodes64_normSq :
    normSq (node lam64 64) = 16 / 64 ∧ normSq (node W64_1 16) = 5 / 16 ∧
      normSq (node W64_2 5) = 2 / 5 ∧ normSq (node W64_3 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normSq_node_eq (by norm_num) cert64_N0]; norm_num
  · rw [normSq_node_eq (by norm_num) cert64_N1]; norm_num
  · rw [normSq_node_eq (by norm_num) cert64_N2]; norm_num
  · rw [normSq_node_eq (by norm_num) cert64_N3]; norm_num

theorem w64_admissible : Admissible .lexmin x0_64 w64C := by
  refine ⟨by rw [cfChain_w64]; simp, ?_⟩
  rw [cfChain_w64]
  intro y hy
  simp only [nodes64, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact isRound_zero_of_nearest (nearest_eq_zero_of_strict
      (node_lt_half (by norm_num) cert64_N0 (by norm_num))
      (node_strict _ _ (by norm_num) root64_0)) _
  · exact isRound_zero_of_nearest (nearest_eq_zero_of_strict
      (node_lt_half (by norm_num) cert64_N1 (by norm_num))
      (node_strict _ _ (by norm_num) root64_1)) _
  · exact node_isRound_lt _ (by norm_num) cert64_N2 (by norm_num) root64_2
  · exact node_isRound_two _ cert64_N3 root64_3 lexsign_W64_3
  · exact isRound_zero_of_nearest nearest_zero _

theorem w64_not_tieFree : ¬TieFree x0_64 w64C := by
  rintro ⟨_, h⟩
  have hx : node W64_2 5 ∈ cfChain x0_64 w64C := by rw [cfChain_w64]; simp [nodes64]
  have h1 := h _ hx
  have hm : (![2, 0, 0, 0, 0, 0, -1, 0] : VecZ) ∈ nearest (node W64_2 5) :=
    (nearest_w64_2 _).2 (Or.inr (by simp [ties64_2]))
  rw [h1] at hm
  have := congrFun (show (![2, 0, 0, 0, 0, 0, -1, 0] : VecZ) = 0 from hm) 0
  simp at this

/-- (4c) `w64` is an actual lexmin-admissible cusp (with ties) with `α ≠ 0`, `N(α) = 64` and
`τ = -1` (V232 `tau_w64`). -/
theorem w64_cusp :
    Admissible .lexmin x0_64 w64C ∧ x0_64 = node lam64 64 ∧
      x0_64 = star (PR w64 1 0) (octInv (PR w64 0 0)) ∧
      PR w64 0 0 ≠ 0 ∧ normSq (PR w64 0 0) = 64 ∧ tau (PR w64) = -1 :=
  ⟨w64_admissible, rfl, x0_w64, al_w64_ne_zero, normSq_al_w64, tau_w64⟩

end DesertOctavian.V235
