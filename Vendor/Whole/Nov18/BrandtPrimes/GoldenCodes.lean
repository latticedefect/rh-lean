-- MOVED from intake/raw/plans_2026-11-18/brandt_primes/GoldenCodes.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov18.TwoSheets

/-!
# The extended quadratic-residue codes at 167, 191 and 199

For a prime `p ≡ −1 mod 8` the coordinates are `𝔽_p ∪ {∞}`: bit `x` for `x ∈ 𝔽_p`, bit `p` for `∞`. `qrShift p k`
is the indicator of `{y² + k : 0 < y < p}`, the shift by `k` of the nonzero squares, with the bit at `∞` set. That bit
is the parity bit: `(p − 1)/2` is odd. A code is `spanCode`, the closure of `∅` and a list of masks under symmetric
difference.

Proved for `p = 167, 191, 199` (`code167`, `code191`, `code199`, each a `QRFacts`):
* the span of the first `(p + 1)/2` shifts is the span of all `p` shifts. Every other shift is a sum of those
  generators, by certificates the kernel checks;
* the code is doubly even, and any two of its words meet in an even number of places. This follows from the
  generators' weights and their pairwise meets (`doublyEven_span`, `pairs_of_pairsEven`);
* `swapP p` swaps `0` and `∞` and sends `x` to `−x^{p−2}`, which is `−1/x` (`swap167_neg_inv`: `x · swapP p x ≡ −1`).
  It is an involution and maps the code into itself (`span_image_closed`);
* the code is self-dual (`selfDual167`, `selfDual191`, `selfDual199`): a word is in the code exactly when it meets every
  word evenly. The proof uses two complementary information sets with, for each coordinate, a word meeting its set in
  that coordinate alone (`selfDual_of_cert`).

With `TwoSheets`, at length `8m` with `m = 21, 24, 25`:
* `sheets167` and `sheets199`: the odd sheet `sheetB` is even and has no vector of norm 2, and the rung multiplier
  `eisMult m` is negative on the whole line (`m = 21, 25` are odd);
* `sheets191`: the odd sheet is not even, and the rung multiplier is not negative on the whole line (`m = 24`).

Not proved here:
* the number of words, `2^((p+1)/2)`;
* the minimum weight, which would show `sheet0` has no roots;
* the rest of the `PSL₂(p)` action;
* a theta series of the rank-168 and rank-200 lattices `sheet0 ∪ sheetB`.

On the proof path: this is `TwoSheets`' sheet route at the Brandt levels `p` with golden blocks and `p + 1 = 8m`. There
the odd sheet is even exactly when `eisMult m` is negative on the whole line.
-/

namespace RH.GoldenCodes

open Finset RH.TwoSheets

variable {n : ℕ}

/-! ## 1. The span of a list of masks -/

/-- The words spanned by a list of masks: `∅`, the masks' supports, and symmetric differences. On the sheet route: the
binary code whose sheets `TwoSheets` builds. -/
inductive InSpan (n : ℕ) (G : List ℕ) : Finset (Fin n) → Prop
  | zero : InSpan n G ∅
  | gen {g : ℕ} : g ∈ G → InSpan n G (supp n g)
  | add {a b : Finset (Fin n)} : InSpan n G a → InSpan n G b → InSpan n G (symmDiff a b)

/-- The code spanned by a list of masks, as a set of supports. On the sheet route: the `C` of `TwoSheets.sheetB`. -/
def spanCode (n : ℕ) (G : List ℕ) : Set (Finset (Fin n)) := {c | InSpan n G c}

theorem card_symmDiff_add (s t : Finset (Fin n)) :
    (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  have hd : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
  have hu : symmDiff s t = s \ t ∪ t \ s := rfl
  rw [Finset.inter_comm t s] at h2
  rw [hu, Finset.card_union_of_disjoint hd]
  omega

theorem symmDiff_inter (a b c : Finset (Fin n)) : symmDiff a b ∩ c = symmDiff (a ∩ c) (b ∩ c) := by
  ext i; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto

theorem inter_symmDiff (c a b : Finset (Fin n)) : c ∩ symmDiff a b = symmDiff (c ∩ a) (c ∩ b) := by
  ext i; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto

theorem supp_xor (a b : ℕ) : supp n (a ^^^ b) = symmDiff (supp n a) (supp n b) := by
  ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem supp_land (a b : ℕ) : supp n (a &&& b) = supp n a ∩ supp n b := by
  ext i; simp [supp]

theorem supp_zero : supp n 0 = ∅ := by ext i; simp [supp]

/-- If every generator has weight divisible by 4 and any two generators meet evenly, then every word of the span has
weight divisible by 4 and any two words meet evenly. On the sheet route: the `DoublyEven` hypothesis of
`TwoSheets.sheetB_even_iff`, from finitely many checks. -/
theorem doublyEven_span {G : List ℕ} (hw : ∀ g ∈ G, (supp n g).card % 4 = 0)
    (ho : ∀ g ∈ G, ∀ h ∈ G, (supp n g ∩ supp n h).card % 2 = 0) :
    DoublyEven (spanCode n G) ∧ ∀ c ∈ spanCode n G, ∀ d ∈ spanCode n G, (c ∩ d).card % 2 = 0 := by
  have og : ∀ c, InSpan n G c → ∀ h ∈ G, (c ∩ supp n h).card % 2 = 0 := by
    intro c hc
    induction hc with
    | zero => intro h _; simp
    | gen hg => intro h hh; exact ho _ hg h hh
    | @add a b _ _ iha ihb =>
      intro h hh
      have := card_symmDiff_add (a ∩ supp n h) (b ∩ supp n h)
      rw [symmDiff_inter]; have := iha h hh; have := ihb h hh; omega
  have oo : ∀ c, InSpan n G c → ∀ d, InSpan n G d → (c ∩ d).card % 2 = 0 := by
    intro c hc d hd
    induction hd with
    | zero => simp
    | gen hg => exact og c hc _ hg
    | @add a b _ _ iha ihb =>
      have := card_symmDiff_add (c ∩ a) (c ∩ b)
      rw [inter_symmDiff]; omega
  refine ⟨fun c hc => ?_, fun c hc d hd => oo c hc d hd⟩
  induction hc with
  | zero => simp
  | gen hg => exact hw _ hg
  | @add a b ha hb iha ihb =>
    have := card_symmDiff_add a b
    have := oo a ha b hb
    omega

/-- The XOR of the generators at a list of indices. -/
def xorOf (G : List ℕ) (idx : List ℕ) : ℕ := (idx.map (fun i => G.getD i 0)).foldr (· ^^^ ·) 0

/-- The XOR of generators at valid indices is a word of the span. On the sheet route: how a kernel-checked certificate
puts a mask in the code. -/
theorem mem_of_xorOf {G : List ℕ} {idx : List ℕ} (h : ∀ i ∈ idx, i < G.length) :
    InSpan n G (supp n (xorOf G idx)) := by
  induction idx with
  | nil => simp only [xorOf, List.map_nil, List.foldr_nil, supp_zero]; exact InSpan.zero
  | cons i t ih =>
    simp only [xorOf, List.map_cons, List.foldr_cons] at *
    rw [supp_xor]
    refine InSpan.add (InSpan.gen ?_) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.getD_eq_getElem _ _ (h i List.mem_cons_self)]
    exact List.getElem_mem _

theorem span_mono {G H : List ℕ} (h : ∀ g ∈ G, g ∈ H) {c : Finset (Fin n)} (hc : InSpan n G c) :
    InSpan n H c := by
  induction hc with
  | zero => exact InSpan.zero
  | gen hg => exact InSpan.gen (h _ hg)
  | add _ _ iha ihb => exact InSpan.add iha ihb

theorem span_of_mem {G H : List ℕ} (h : ∀ g ∈ G, InSpan n H (supp n g)) {c : Finset (Fin n)}
    (hc : InSpan n G c) : InSpan n H c := by
  induction hc with
  | zero => exact InSpan.zero
  | gen hg => exact h _ hg
  | add _ _ iha ihb => exact InSpan.add iha ihb

/-- Every mask meets every later mask of the list in an even number of places. -/
def pairsEven (n : ℕ) : List ℕ → Bool
  | [] => true
  | g :: t => t.all (fun h => wt n (g &&& h) % 2 == 0) && pairsEven n t

/-- If the weights are divisible by 4 (so each mask meets itself evenly), `pairsEven` gives every pair. On the sheet
route: halves the kernel's work for `doublyEven_span`. -/
theorem pairs_of_pairsEven {G : List ℕ} (hw : ∀ g ∈ G, (supp n g).card % 4 = 0)
    (hp : pairsEven n G = true) : ∀ g ∈ G, ∀ h ∈ G, (supp n g ∩ supp n h).card % 2 = 0 := by
  induction G with
  | nil => intro g hg; simp at hg
  | cons a t ih =>
    simp only [pairsEven, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    have ha : ∀ h ∈ t, (supp n a ∩ supp n h).card % 2 = 0 := fun h hh => by
      rw [← supp_land, card_supp]; exact hp.1 h hh
    have iht := ih (fun g hg => hw g (List.mem_cons_of_mem _ hg)) hp.2
    intro g hg h hh
    rcases List.mem_cons.1 hg with e1 | m1 <;> rcases List.mem_cons.1 hh with e2 | m2
    · rw [e1, e2, Finset.inter_self]; have := hw a List.mem_cons_self; omega
    · rw [e1]; exact ha h m2
    · rw [e2, Finset.inter_comm]; exact ha g m1
    · exact iht g m1 h m2

/-! ## 2. A map of the coordinates -/

theorem testBit_foldl_or (f : ℕ → ℕ) (l : List ℕ) (acc j : ℕ) :
    (l.foldl (fun acc i => acc ||| (1 <<< f i)) acc).testBit j =
      (acc.testBit j || l.any (fun i => decide (f i = j))) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, List.any_cons, Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]

theorem mem_supp {n w : ℕ} {i : Fin n} : i ∈ supp n w ↔ w.testBit i = true := by simp [supp]

/-- A map of `ℕ`, read on the coordinates `Fin (n + 1)`. -/
def finMod (f : ℕ → ℕ) (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) := ⟨f i % (n + 1), Nat.mod_lt _ n.succ_pos⟩

theorem supp_permMask {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n + 1, f i < n + 1) (w : ℕ) :
    supp (n + 1) (permMask f (n + 1) w) = (supp (n + 1) w).image (finMod f n) := by
  ext j
  rw [mem_supp, mem_image, permMask, testBit_foldl_or, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, mem_supp]
  constructor
  · rintro ⟨x, ⟨hx, hwx⟩, hfx⟩
    exact ⟨⟨x, hx⟩, hwx, Fin.ext (by simp only [finMod]; rw [hfx, Nat.mod_eq_of_lt j.2])⟩
  · rintro ⟨x, hwx, rfl⟩
    exact ⟨x, ⟨x.2, hwx⟩, by simp [finMod, Nat.mod_eq_of_lt (hf x x.2)]⟩

theorem finMod_injective {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n + 1, f i < n + 1 ∧ f (f i) = i) :
    Function.Injective (finMod f n) := by
  intro a b h
  have h' : f a = f b := by
    have := congrArg Fin.val h
    simpa [finMod, Nat.mod_eq_of_lt (hf a a.2).1, Nat.mod_eq_of_lt (hf b b.2).1] using this
  apply Fin.ext
  rw [← (hf a a.2).2, ← (hf b b.2).2, h']

/-- An involution of the coordinates that maps each generator into the span maps the whole span into itself. On the
sheet route: the swap `x ↦ −1/x` preserves the code, from one check per generator. -/
theorem span_image_closed {G : List ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n + 1, f i < n + 1 ∧ f (f i) = i)
    (hg : ∀ g ∈ G, InSpan (n + 1) G (supp (n + 1) (permMask f (n + 1) g))) {c : Finset (Fin (n + 1))}
    (hc : InSpan (n + 1) G c) : InSpan (n + 1) G (c.image (finMod f n)) := by
  induction hc with
  | zero => rw [Finset.image_empty]; exact InSpan.zero
  | gen hg' => rw [← supp_permMask (fun i hi => (hf i hi).1)]; exact hg _ hg'
  | add _ _ iha ihb => rw [Finset.image_symmDiff _ _ (finMod_injective hf)]; exact InSpan.add iha ihb

/-! ## 3. Self-duality from two information sets -/

/-- A code is self-dual when a word lies in it exactly when it meets every word of the code in an even number of
places. On the sheet route: with `DoublyEven`, the code of an even unimodular sheet pair. -/
def SelfDual (C : Set (Finset (Fin n))) : Prop := ∀ d, d ∈ C ↔ ∀ c ∈ C, (c ∩ d).card % 2 = 0

theorem symmDiff_singleton_of_not_mem {A : Finset (Fin n)} {a : Fin n} (ha : a ∉ A) :
    symmDiff A {a} = insert a A := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  by_cases hx : x = a
  · subst hx; simp [ha]
  · simp [hx]

/-- A self-orthogonal span is self-dual if two sets `S`, `T` cover the coordinates and each coordinate `i` has a word
meeting `S` (when `i ∈ S`) or `T` (when `i ∉ S`) in `i` alone. On the sheet route: self-duality from `n` kernel checks
instead of a dimension count. -/
theorem selfDual_of_cert {G : List ℕ}
    (horth : ∀ c ∈ spanCode n G, ∀ d ∈ spanCode n G, (c ∩ d).card % 2 = 0)
    (S T : Finset (Fin n)) (hcov : ∀ i, i ∈ S ∨ i ∈ T)
    (hS : ∀ i ∈ S, ∃ u ∈ spanCode n G, u ∩ S = {i})
    (hT : ∀ j ∈ T, j ∉ S → ∃ w ∈ spanCode n G, w ∩ T = {j}) :
    SelfDual (spanCode n G) := by
  intro d
  refine ⟨fun hd c hc => horth c hc d hd, fun hd => ?_⟩
  have hA : ∀ A : Finset (Fin n), A ⊆ S → ∃ h ∈ spanCode n G, h ∩ S = A := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, InSpan.zero, by simp⟩
    | @insert a A ha ih =>
      intro hsub
      obtain ⟨h, hh, hhS⟩ := ih ((Finset.subset_insert a A).trans hsub)
      obtain ⟨u, hu, huS⟩ := hS a (hsub (Finset.mem_insert_self a A))
      refine ⟨symmDiff h u, InSpan.add hh hu, ?_⟩
      rw [symmDiff_inter, hhS, huS, symmDiff_singleton_of_not_mem ha]
  obtain ⟨h, hh, hhS⟩ := hA (d ∩ S) Finset.inter_subset_right
  have horthE : ∀ c ∈ spanCode n G, (c ∩ symmDiff d h).card % 2 = 0 := by
    intro c hc
    have h1 := card_symmDiff_add (c ∩ d) (c ∩ h)
    rw [inter_symmDiff]
    have h2 := hd c hc
    have h3 := horth c hc h hh
    omega
  have heS : symmDiff d h ∩ S = ∅ := by rw [symmDiff_inter, hhS, symmDiff_self]; rfl
  have hnot : ∀ j, j ∉ symmDiff d h := by
    intro j hj
    by_cases hjS : j ∈ S
    · have : j ∈ symmDiff d h ∩ S := Finset.mem_inter.2 ⟨hj, hjS⟩
      rw [heS] at this; simp at this
    · have hjT : j ∈ T := (hcov j).resolve_left hjS
      obtain ⟨w, hw, hwT⟩ := hT j hjT hjS
      have hjw : j ∈ w := (Finset.mem_inter.1 (hwT ▸ Finset.mem_singleton_self j)).1
      have hwe : w ∩ symmDiff d h = {j} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxw, hxe⟩
          have hxS : x ∉ S := fun hxS => by
            have : x ∈ symmDiff d h ∩ S := Finset.mem_inter.2 ⟨hxe, hxS⟩
            rw [heS] at this; simp at this
          have : x ∈ w ∩ T := Finset.mem_inter.2 ⟨hxw, (hcov x).resolve_left hxS⟩
          rw [hwT] at this; simpa using this
        · rintro rfl; exact ⟨hjw, hj⟩
      have := horthE w hw
      rw [hwe] at this; simp at this
  have hdh : d = h := by
    ext x
    have := hnot x
    simp only [Finset.mem_symmDiff] at this
    tauto
  rw [hdh]; exact hh

theorem supp_one_shiftLeft (i : Fin n) : supp n (1 <<< (i : ℕ)) = {i} := by
  ext j
  rw [mem_supp, Nat.one_shiftLeft, Nat.testBit_two_pow, Finset.mem_singleton, decide_eq_true_eq]
  exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩

/-- `selfDual_of_cert` with `S`, `T` given as masks and each coordinate's word as a sum of generators. On the sheet
route: one statement per prime, the checks done by the kernel. -/
theorem selfDual_of_masks {k : ℕ} {G : List ℕ} {mS mT : ℕ} {D : List (List ℕ)} (hlen : G.length = k)
    (horth : ∀ c ∈ spanCode n G, ∀ d ∈ spanCode n G, (c ∩ d).card % 2 = 0)
    (hcov : ∀ i ∈ List.range n, mS.testBit i = true ∨ mT.testBit i = true)
    (hD : ∀ i ∈ List.range n, (∀ t ∈ D.getD i [], t < k) ∧
      xorOf G (D.getD i []) &&& (if mS.testBit i then mS else mT) = 1 <<< i) :
    SelfDual (spanCode n G) := by
  have key : ∀ (i : Fin n) (m : ℕ), (if mS.testBit i then mS else mT) = m →
      ∃ u ∈ spanCode n G, u ∩ supp n m = {i} := by
    intro i m hm
    obtain ⟨hb, he⟩ := hD i (List.mem_range.2 i.2)
    refine ⟨supp n (xorOf G (D.getD i [])), mem_of_xorOf (fun t ht => hlen ▸ hb t ht), ?_⟩
    rw [← supp_land, ← hm, he, supp_one_shiftLeft]
  refine selfDual_of_cert horth (supp n mS) (supp n mT) ?_ ?_ ?_
  · intro i
    rcases hcov i (List.mem_range.2 i.2) with h | h
    · exact Or.inl (mem_supp.2 h)
    · exact Or.inr (mem_supp.2 h)
  · intro i hi; exact key i mS (if_pos (mem_supp.1 hi))
  · intro j _ hjS
    exact key j mT (if_neg (fun h => hjS (mem_supp.2 h)))

/-! ## 4. The quadratic-residue shifts and the swap -/

/-- The shift by `k` of the nonzero squares mod `p` (bits `y² + k mod p`, `0 < y < p`), with the bit at `∞ = p` set.
On the sheet route: the generators of the code at level `p`. -/
def qrShift (p k : ℕ) : ℕ :=
  ((List.range p).tail.foldl (fun acc y => acc ||| (1 <<< ((y * y + k) % p))) 0) ||| (1 <<< p)

/-- The map of the coordinates `0, …, p − 1, ∞ = p`: `∞ ↦ 0`, `0 ↦ ∞`, `x ↦ −x^{p−2} mod p`. On the sheet route: the
swap of `P¹(𝔽_p)` under which the code is checked. -/
def swapP (p x : ℕ) : ℕ := if x = p then 0 else if x = 0 then p else (p - x ^ (p - 2) % p) % p

/-- What the checks at one prime give: the span of `G` is the span of all `p` shifts. It is doubly even, any two of
its words meet evenly, and it contains `∅`. The swap maps it into itself. On the sheet route: the hypotheses
`TwoSheets` asks of a code. -/
def QRFacts (p : ℕ) (G : List ℕ) : Prop :=
  spanCode (p + 1) G = spanCode (p + 1) ((List.range p).map (qrShift p)) ∧
  DoublyEven (spanCode (p + 1) G) ∧
  (∀ c ∈ spanCode (p + 1) G, ∀ d ∈ spanCode (p + 1) G, (c ∩ d).card % 2 = 0) ∧
  (∅ : Finset (Fin (p + 1))) ∈ spanCode (p + 1) G ∧
  (∀ c ∈ spanCode (p + 1) G, c.image (finMod (swapP p) p) ∈ spanCode (p + 1) G)

/-- `QRFacts` from finitely many checks: the generators are the first `k` shifts. The other shifts are sums of
generators (`SC`). The generators have weights divisible by 4 and meet evenly. Each generator's swap image is a sum of
generators (`SW`). The swap is an involution. On the sheet route: one statement per prime, the checks done by the
kernel. -/
theorem qr_facts {p k : ℕ} {G : List ℕ} {SC SW : List (List ℕ)}
    (hG : G = (List.range k).map (qrShift p)) (hk : k ≤ p)
    (hw : ∀ g ∈ G, wt (p + 1) g % 4 = 0) (ho : pairsEven (p + 1) G = true)
    (hsc : ∀ j ∈ List.range (p - k), (∀ i ∈ SC.getD j [], i < k) ∧
      qrShift p (k + j) = xorOf G (SC.getD j []))
    (hsw : ∀ i ∈ List.range k, (∀ t ∈ SW.getD i [], t < k) ∧
      permMask (swapP p) (p + 1) (G.getD i 0) = xorOf G (SW.getD i []))
    (hinv : ∀ x ∈ List.range (p + 1), swapP p x < p + 1 ∧ swapP p (swapP p x) = x) :
    QRFacts p G := by
  have hlen : G.length = k := by rw [hG]; simp
  have hshift : ∀ j < p, InSpan (p + 1) G (supp (p + 1) (qrShift p j)) := by
    intro j hj
    by_cases hjk : j < k
    · exact InSpan.gen (by rw [hG]; exact List.mem_map.2 ⟨j, List.mem_range.2 hjk, rfl⟩)
    · obtain ⟨hb, he⟩ := hsc (j - k) (List.mem_range.2 (by omega))
      rw [show k + (j - k) = j by omega] at he
      rw [he]
      exact mem_of_xorOf (fun i hi => hlen ▸ hb i hi)
  have hw' : ∀ g ∈ G, (supp (p + 1) g).card % 4 = 0 := fun g hg => by rw [card_supp]; exact hw g hg
  obtain ⟨hde, horth⟩ := doublyEven_span hw' (pairs_of_pairsEven hw' ho)
  refine ⟨?_, hde, horth, InSpan.zero, ?_⟩
  · ext c
    constructor
    · intro hc
      refine span_mono (fun g hg => ?_) hc
      rw [hG] at hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      exact List.mem_map.2 ⟨j, List.mem_range.2 (by have := List.mem_range.1 hj; omega), rfl⟩
    · intro hc
      refine span_of_mem (fun g hg => ?_) hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      exact hshift j (List.mem_range.1 hj)
  · intro c hc
    refine span_image_closed (fun i hi => hinv i (List.mem_range.2 hi)) ?_ hc
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
    obtain ⟨hb, he⟩ := hsw i (List.mem_range.2 (hlen ▸ hi))
    rw [← List.getD_eq_getElem _ 0 hi, he]
    exact mem_of_xorOf (fun t ht => hlen ▸ hb t ht)

/-! ## 5. The data and the kernel's checks -/

-- BEGIN GENERATED (scratch/gen_golden_codes.py)
/-- The generators at `p = 167`: the first 84 shifts (indices `0 … 83`). -/
def gens167 : List ℕ :=
  [193131079720736452984402108404707037970495391488990,
   199189949863117332438732558221729849425031417477052,
   211307690147879091347393457855775472334103469453176,
   235543170717402609164715257123866718152247573405424,
   284014131856449644799358855660049209788535781309920,
   193883844556188142538574394144729966545152831617985,
   200695479534020711547077129701775706574346297735042,
   214318749489685849564082600815867186632733229969156,
   241565289401016125598093543044050146749507094437384,
   296058369223676677666115427500416066983054823373840,
   217972319290642208272087537825463680934190915745825,
   248872429002928843014103417063243135352422465990722,
   310672648427502112498135175538802044188885566480516,
   247200877698293077936127033902235635345852401959177,
   307329545818230582342182409216787044175745438417426,
   240514672479750017624221501258205635319572145832997,
   293957135381144461718371343928727044123184926165066,
   213769851605577776376599370682085635214451121328277,
   240467493632799979223127082776487043912942877155626,
   293862777687244384916182506965289861309926388810324,
   213581136217777622772221696755211269587934046618793,
   240090062857199672014371734922738312659908727736658,
   293107916136043770498671811257792398803858089972388,
   212071413115376393937200305340216344575797448942921,
   237070616652397214344328952092748462635635532384914,
   287069023726438855158586245597812698755311699268900,
   199993628296166563257029174020256944478704667535945,
   212915047013977552983986689452829662441449969570962,
   238757884449599532437901720317975098366940573640996,
   290443559320843491345731782048265970217921781781064,
   206742699484975835631320246921163487403924832560273,
   226413189391596097732568835254642748291890299619618,
   265754169204836621935066011921601270067821233738308,
   344436128831317670340060365255518313619683101975688,
   314727838505924193619977413335668174207447472949521,
   255311257855137240179811509495967895382976214897187,
   323550306131918906829551360404251564249993064293446,
   272956193107126666598959403633134675468067397585037,
   358840176635897759667847148678585124420175429669146,
   343535934115084372275550980181801795808432128336437,
   312927449073457597490958643188235138584945525671019,
   251710478990204047921773969201101824137972320340183,
   316348748402052522313476279814519421759985275179438,
   258553077647393897566809242453670390488051819357021,
   330033945716432221603546826319656554460144273213114,
   285923472276153296146950335463944655888369815424373,
   197702525395595445233757353752520858744820899846891,
   208332841212835316937443048917357490973682434192854,
   229593472847315060344814439247030755431405502884780,
   272114736116274547159557219906377284346851640268632,
   357157262654193520789042781225070342177743915036336,
   340170106151675894517942245274772231323569099070817,
   306195793146640641975741173374176009615219467139779,
   238247167136570136891339029572983566198520203277703,
   289422124694784700252606400558282905881081041054478,
   204699830232858253445069483941197358730243351107101,
   222327450887360933360067309294710490944527336713274,
   257582692196366293190062960001736755373095307925620,
   328093174814377012850054261415789284230231250350312,
   282041930472042878639965205656210115428543769698769,
   189939441787374610219787094137051777825168808395683,
   192806673996393646909502529686419329134378251290438,
   198541138414431720288933400785154431752797137079948,
   210010067250507867047795142982624636989634908658968,
   232947924922660160565518627377565047463310451817008,
   278823640266964747600965596167445868410661538133088,
   370575070955573921671859533747207510305363710765248,
   367005722754436696283575750319046567578808690528641,
   359867026352162245507008183462724682125698650055427,
   345589633547613343953873049750080911219478569108999,
   317034847938515540847602782324793369407038407216143,
   259925276720319934635062247474218285782158083430431,
   332778343862284295740052836360752345048356801359934,
   291412268567857444419962355546136237064794871718013,
   208680117979003741779781393916904021097671012434171,
   230288026379651910029491129246123815679382659367414,
   273503843180948246528910599904563404842805953233900,
   359935476783540919527749541221442583169652540966872,
   345726534410370691995355765267516713307386350931889,
   317308649664030236930568213359664973582853970861923,
   260472880171349326800993109543961494133789210721991,
   333873550764343080071914560500238761751619055943054,
   293602682371975013083685803825109070471319380884253,
   213060945587238879107228290474849687910720030766651]

/-- For `j = 84 … 166`: the generators whose sum is shift `j`. -/
def shiftCert167 : List (List ℕ) :=
  [[0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 25, 27, 28, 30, 32, 33, 35, 36, 39, 41, 42, 43, 44, 47, 49, 50, 53, 54, 55, 56, 61, 64, 65, 66, 67, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82],
   [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 26, 28, 29, 31, 33, 34, 36, 37, 40, 42, 43, 44, 45, 48, 50, 51, 54, 55, 56, 57, 62, 65, 66, 67, 68, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83],
   [0, 1, 4, 6, 9, 11, 13, 17, 18, 20, 24, 28, 29, 33, 34, 36, 37, 38, 39, 42, 45, 46, 47, 50, 51, 52, 53, 54, 57, 58, 61, 63, 64, 65, 68, 69, 70, 73, 81],
   [1, 2, 5, 7, 10, 12, 14, 18, 19, 21, 25, 29, 30, 34, 35, 37, 38, 39, 40, 43, 46, 47, 48, 51, 52, 53, 54, 55, 58, 59, 62, 64, 65, 66, 69, 70, 71, 74, 82],
   [2, 3, 6, 8, 11, 13, 15, 19, 20, 22, 26, 30, 31, 35, 36, 38, 39, 40, 41, 44, 47, 48, 49, 52, 53, 54, 55, 56, 59, 60, 63, 65, 66, 67, 70, 71, 72, 75, 83],
   [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 17, 19, 22, 25, 28, 30, 31, 33, 35, 37, 40, 43, 44, 45, 47, 48, 57, 60, 65, 68, 70, 71, 74, 75, 77, 78, 79, 80, 82],
   [1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 18, 20, 23, 26, 29, 31, 32, 34, 36, 38, 41, 44, 45, 46, 48, 49, 58, 61, 66, 69, 71, 72, 75, 76, 78, 79, 80, 81, 83],
   [0, 1, 4, 5, 13, 14, 16, 17, 20, 22, 23, 24, 25, 28, 36, 37, 41, 43, 44, 45, 46, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 74, 75, 78, 81],
   [1, 2, 5, 6, 14, 15, 17, 18, 21, 23, 24, 25, 26, 29, 37, 38, 42, 44, 45, 46, 47, 54, 55, 56, 57, 60, 62, 63, 65, 66, 67, 75, 76, 79, 82],
   [2, 3, 6, 7, 15, 16, 18, 19, 22, 24, 25, 26, 27, 30, 38, 39, 43, 45, 46, 47, 48, 55, 56, 57, 58, 61, 63, 64, 66, 67, 68, 76, 77, 80, 83],
   [0, 1, 2, 4, 5, 6, 10, 11, 12, 14, 21, 22, 26, 30, 31, 32, 33, 35, 36, 40, 41, 42, 43, 46, 48, 50, 53, 54, 55, 57, 58, 59, 61, 62, 66, 68, 69, 70, 72, 73, 74, 75, 76, 79, 80, 81, 82],
   [1, 2, 3, 5, 6, 7, 11, 12, 13, 15, 22, 23, 27, 31, 32, 33, 34, 36, 37, 41, 42, 43, 44, 47, 49, 51, 54, 55, 56, 58, 59, 60, 62, 63, 67, 69, 70, 71, 73, 74, 75, 76, 77, 80, 81, 82, 83],
   [0, 1, 4, 5, 10, 11, 13, 17, 19, 20, 21, 22, 24, 25, 27, 30, 34, 36, 37, 38, 39, 41, 45, 47, 48, 49, 52, 53, 54, 57, 59, 60, 63, 65, 66, 67, 68, 71, 73, 79, 80, 81, 83],
   [0, 3, 7, 8, 10, 16, 17, 18, 19, 26, 27, 30, 31, 32, 33, 36, 37, 38, 40, 41, 43, 44, 46, 47, 48, 56, 58, 60, 65, 68, 69, 70, 73, 75, 76, 77, 78, 79, 81],
   [1, 4, 8, 9, 11, 17, 18, 19, 20, 27, 28, 31, 32, 33, 34, 37, 38, 39, 41, 42, 44, 45, 47, 48, 49, 57, 59, 61, 66, 69, 70, 71, 74, 76, 77, 78, 79, 80, 82],
   [2, 5, 9, 10, 12, 18, 19, 20, 21, 28, 29, 32, 33, 34, 35, 38, 39, 40, 42, 43, 45, 46, 48, 49, 50, 58, 60, 62, 67, 70, 71, 72, 75, 77, 78, 79, 80, 81, 83],
   [0, 1, 2, 5, 7, 8, 12, 13, 14, 16, 17, 23, 25, 27, 28, 29, 32, 34, 40, 42, 46, 51, 53, 54, 55, 56, 59, 63, 64, 65, 66, 67, 68, 70, 71, 74, 75, 77, 81],
   [1, 2, 3, 6, 8, 9, 13, 14, 15, 17, 18, 24, 26, 28, 29, 30, 33, 35, 41, 43, 47, 52, 54, 55, 56, 57, 60, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 78, 82],
   [2, 3, 4, 7, 9, 10, 14, 15, 16, 18, 19, 25, 27, 29, 30, 31, 34, 36, 42, 44, 48, 53, 55, 56, 57, 58, 61, 65, 66, 67, 68, 69, 70, 72, 73, 76, 77, 79, 83],
   [0, 1, 2, 4, 6, 7, 12, 14, 15, 21, 22, 23, 25, 26, 27, 31, 33, 36, 37, 39, 41, 42, 44, 45, 47, 50, 53, 55, 57, 58, 59, 61, 62, 64, 65, 68, 69, 71, 72, 75, 76, 79, 82],
   [1, 2, 3, 5, 7, 8, 13, 15, 16, 22, 23, 24, 26, 27, 28, 32, 34, 37, 38, 40, 42, 43, 45, 46, 48, 51, 54, 56, 58, 59, 60, 62, 63, 65, 66, 69, 70, 72, 73, 76, 77, 80, 83],
   [0, 1, 4, 5, 7, 9, 10, 11, 12, 19, 20, 21, 22, 24, 29, 30, 32, 36, 38, 42, 46, 50, 52, 53, 54, 56, 57, 59, 60, 63, 65, 71, 72, 75, 76, 79, 80, 81, 82],
   [1, 2, 5, 6, 8, 10, 11, 12, 13, 20, 21, 22, 23, 25, 30, 31, 33, 37, 39, 43, 47, 51, 53, 54, 55, 57, 58, 60, 61, 64, 66, 72, 73, 76, 77, 80, 81, 82, 83],
   [0, 1, 5, 8, 9, 10, 13, 16, 17, 19, 20, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 52, 53, 58, 59, 62, 64, 66, 70, 72, 75, 76, 79, 80, 81, 83],
   [0, 3, 5, 7, 8, 9, 12, 16, 18, 19, 22, 23, 26, 29, 30, 31, 33, 34, 37, 40, 47, 48, 51, 55, 56, 59, 60, 61, 63, 64, 66, 70, 71, 72, 74, 75, 78, 79, 81],
   [1, 4, 6, 8, 9, 10, 13, 17, 19, 20, 23, 24, 27, 30, 31, 32, 34, 35, 38, 41, 48, 49, 52, 56, 57, 60, 61, 62, 64, 65, 67, 71, 72, 73, 75, 76, 79, 80, 82],
   [2, 5, 7, 9, 10, 11, 14, 18, 20, 21, 24, 25, 28, 31, 32, 33, 35, 36, 39, 42, 49, 50, 53, 57, 58, 61, 62, 63, 65, 66, 68, 72, 73, 74, 76, 77, 80, 81, 83],
   [0, 1, 2, 5, 7, 14, 15, 16, 17, 20, 23, 26, 27, 28, 29, 30, 34, 35, 37, 39, 40, 41, 42, 44, 47, 49, 51, 53, 55, 56, 58, 59, 61, 62, 63, 65, 69, 70, 72, 76, 79, 80, 81],
   [1, 2, 3, 6, 8, 15, 16, 17, 18, 21, 24, 27, 28, 29, 30, 31, 35, 36, 38, 40, 41, 42, 43, 45, 48, 50, 52, 54, 56, 57, 59, 60, 62, 63, 64, 66, 70, 71, 73, 77, 80, 81, 82],
   [2, 3, 4, 7, 9, 16, 17, 18, 19, 22, 25, 28, 29, 30, 31, 32, 36, 37, 39, 41, 42, 43, 44, 46, 49, 51, 53, 55, 57, 58, 60, 61, 63, 64, 65, 67, 71, 72, 74, 78, 81, 82, 83],
   [0, 1, 2, 4, 6, 7, 11, 12, 14, 16, 18, 21, 22, 25, 26, 27, 28, 29, 31, 35, 36, 37, 38, 39, 40, 41, 45, 49, 52, 53, 55, 58, 59, 62, 67, 68, 70, 74, 76, 77, 78, 80, 83],
   [0, 6, 10, 11, 13, 14, 15, 16, 20, 21, 25, 26, 29, 33, 35, 37, 38, 40, 43, 44, 46, 47, 49, 55, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 80, 81, 82],
   [1, 7, 11, 12, 14, 15, 16, 17, 21, 22, 26, 27, 30, 34, 36, 38, 39, 41, 44, 45, 47, 48, 50, 56, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83],
   [0, 1, 3, 5, 6, 7, 10, 11, 13, 14, 15, 18, 19, 20, 21, 25, 30, 31, 32, 33, 36, 37, 40, 41, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55, 56, 57, 62, 63, 64, 68, 69, 71, 77, 79, 80, 83],
   [0, 3, 4, 5, 10, 15, 17, 23, 25, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 39, 43, 45, 46, 48, 50, 51, 52, 53, 57, 58, 61, 63, 66, 67, 69, 73, 74, 75, 76, 77, 79, 81, 82],
   [1, 4, 5, 6, 11, 16, 18, 24, 26, 27, 28, 29, 31, 32, 35, 36, 37, 38, 39, 40, 44, 46, 47, 49, 51, 52, 53, 54, 58, 59, 62, 64, 67, 68, 70, 74, 75, 76, 77, 78, 80, 82, 83],
   [0, 1, 3, 8, 10, 11, 14, 16, 20, 21, 22, 23, 29, 35, 37, 38, 40, 42, 43, 44, 45, 48, 49, 52, 56, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 80, 81, 82, 83],
   [0, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 24, 25, 27, 28, 32, 33, 35, 38, 42, 45, 46, 47, 54, 55, 56, 57, 60, 62, 66, 68, 69, 71, 76, 77, 78, 79, 80, 81, 83],
   [0, 2, 3, 4, 9, 12, 14, 15, 19, 22, 23, 26, 27, 29, 30, 32, 34, 35, 41, 42, 44, 46, 48, 49, 50, 53, 54, 57, 58, 63, 64, 65, 66, 69, 73, 74, 75, 76, 81],
   [1, 3, 4, 5, 10, 13, 15, 16, 20, 23, 24, 27, 28, 30, 31, 33, 35, 36, 42, 43, 45, 47, 49, 50, 51, 54, 55, 58, 59, 64, 65, 66, 67, 70, 74, 75, 76, 77, 82],
   [2, 4, 5, 6, 11, 14, 16, 17, 21, 24, 25, 28, 29, 31, 32, 34, 36, 37, 43, 44, 46, 48, 50, 51, 52, 55, 56, 59, 60, 65, 66, 67, 68, 71, 75, 76, 77, 78, 83],
   [0, 1, 2, 8, 10, 11, 14, 15, 16, 18, 19, 20, 21, 23, 26, 27, 28, 29, 36, 37, 38, 39, 41, 42, 43, 45, 50, 51, 52, 54, 55, 57, 60, 64, 65, 68, 69, 70, 73, 74, 75, 80, 82],
   [1, 2, 3, 9, 11, 12, 15, 16, 17, 19, 20, 21, 22, 24, 27, 28, 29, 30, 37, 38, 39, 40, 42, 43, 44, 46, 51, 52, 53, 55, 56, 58, 61, 65, 66, 69, 70, 71, 74, 75, 76, 81, 83],
   [0, 1, 4, 5, 6, 7, 8, 11, 13, 14, 18, 19, 27, 29, 31, 32, 33, 35, 36, 38, 40, 42, 45, 49, 50, 52, 55, 57, 59, 61, 62, 64, 65, 71, 73, 74, 78, 79, 80],
   [1, 2, 5, 6, 7, 8, 9, 12, 14, 15, 19, 20, 28, 30, 32, 33, 34, 36, 37, 39, 41, 43, 46, 50, 51, 53, 56, 58, 60, 62, 63, 65, 66, 72, 74, 75, 79, 80, 81],
   [2, 3, 6, 7, 8, 9, 10, 13, 15, 16, 20, 21, 29, 31, 33, 34, 35, 37, 38, 40, 42, 44, 47, 51, 52, 54, 57, 59, 61, 63, 64, 66, 67, 73, 75, 76, 80, 81, 82],
   [3, 4, 7, 8, 9, 10, 11, 14, 16, 17, 21, 22, 30, 32, 34, 35, 36, 38, 39, 41, 43, 45, 48, 52, 53, 55, 58, 60, 62, 64, 65, 67, 68, 74, 76, 77, 81, 82, 83],
   [0, 1, 2, 3, 4, 6, 7, 9, 14, 15, 16, 18, 19, 20, 21, 25, 27, 28, 30, 31, 32, 37, 40, 41, 43, 46, 47, 50, 55, 59, 63, 64, 67, 68, 69, 70, 72, 73, 74, 76, 79, 80, 83],
   [0, 4, 6, 11, 12, 14, 15, 23, 25, 26, 27, 29, 30, 31, 35, 36, 38, 39, 43, 48, 49, 50, 51, 53, 54, 55, 60, 61, 66, 67, 68, 69, 71, 72, 76, 78, 79, 81, 82],
   [1, 5, 7, 12, 13, 15, 16, 24, 26, 27, 28, 30, 31, 32, 36, 37, 39, 40, 44, 49, 50, 51, 52, 54, 55, 56, 61, 62, 67, 68, 69, 70, 72, 73, 77, 79, 80, 82, 83],
   [0, 1, 3, 5, 7, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30, 31, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 47, 49, 51, 52, 54, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 79, 81, 82, 83],
   [0, 3, 4, 5, 7, 10, 13, 16, 17, 19, 24, 25, 27, 28, 31, 33, 35, 37, 38, 40, 42, 45, 46, 47, 48, 49, 52, 54, 56, 58, 61, 62, 63, 68, 69, 74, 75, 79, 83],
   [0, 2, 3, 4, 7, 10, 12, 16, 18, 19, 21, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 42, 44, 46, 48, 54, 56, 57, 59, 61, 62, 63, 65, 66, 67, 69, 72, 73, 74, 77, 78, 79, 82],
   [1, 3, 4, 5, 8, 11, 13, 17, 19, 20, 22, 23, 24, 27, 28, 30, 31, 34, 35, 36, 39, 43, 45, 47, 49, 55, 57, 58, 60, 62, 63, 64, 66, 67, 68, 70, 73, 74, 75, 78, 79, 80, 83],
   [0, 1, 3, 4, 7, 8, 9, 10, 11, 16, 17, 18, 19, 22, 24, 27, 29, 30, 31, 33, 37, 39, 40, 41, 42, 43, 46, 47, 48, 49, 53, 54, 55, 58, 59, 63, 66, 68, 69, 70, 71, 72, 73, 77, 78, 81, 82],
   [1, 2, 4, 5, 8, 9, 10, 11, 12, 17, 18, 19, 20, 23, 25, 28, 30, 31, 32, 34, 38, 40, 41, 42, 43, 44, 47, 48, 49, 50, 54, 55, 56, 59, 60, 64, 67, 69, 70, 71, 72, 73, 74, 78, 79, 82, 83],
   [0, 1, 7, 8, 9, 13, 14, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 45, 47, 48, 51, 53, 54, 57, 60, 64, 66, 67, 68, 71, 76, 77, 78, 82, 83],
   [0, 3, 5, 6, 7, 9, 11, 12, 15, 16, 18, 20, 21, 22, 24, 26, 29, 31, 33, 35, 36, 37, 39, 41, 42, 43, 44, 46, 47, 48, 50, 52, 53, 56, 58, 64, 66, 68, 69, 70, 73, 74, 75, 76, 80, 82, 83],
   [0, 2, 3, 4, 5, 11, 13, 14, 20, 28, 33, 34, 35, 37, 38, 39, 40, 41, 45, 48, 50, 51, 55, 56, 57, 59, 61, 64, 66, 69, 71, 72, 73, 78, 79, 80, 81, 82, 83],
   [0, 2, 4, 7, 8, 10, 11, 15, 16, 17, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 38, 40, 43, 44, 46, 47, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 64, 66, 75, 76, 77, 78, 81, 83],
   [0, 2, 6, 7, 9, 10, 14, 18, 19, 22, 24, 25, 26, 27, 29, 31, 32, 34, 36, 42, 43, 45, 48, 49, 50, 51, 52, 58, 59, 62, 63, 64, 66, 70, 72, 73, 74, 75, 80],
   [1, 3, 7, 8, 10, 11, 15, 19, 20, 23, 25, 26, 27, 28, 30, 32, 33, 35, 37, 43, 44, 46, 49, 50, 51, 52, 53, 59, 60, 63, 64, 65, 67, 71, 73, 74, 75, 76, 81],
   [2, 4, 8, 9, 11, 12, 16, 20, 21, 24, 26, 27, 28, 29, 31, 33, 34, 36, 38, 44, 45, 47, 50, 51, 52, 53, 54, 60, 61, 64, 65, 66, 68, 72, 74, 75, 76, 77, 82],
   [3, 5, 9, 10, 12, 13, 17, 21, 22, 25, 27, 28, 29, 30, 32, 34, 35, 37, 39, 45, 46, 48, 51, 52, 53, 54, 55, 61, 62, 65, 66, 67, 69, 73, 75, 76, 77, 78, 83],
   [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 16, 17, 18, 19, 20, 21, 25, 26, 27, 29, 31, 32, 38, 39, 40, 41, 42, 43, 44, 46, 50, 52, 61, 62, 63, 64, 65, 68, 72, 73, 75, 80, 82],
   [1, 2, 3, 4, 5, 6, 8, 9, 13, 14, 17, 18, 19, 20, 21, 22, 26, 27, 28, 30, 32, 33, 39, 40, 41, 42, 43, 44, 45, 47, 51, 53, 62, 63, 64, 65, 66, 69, 73, 74, 76, 81, 83],
   [0, 1, 4, 8, 9, 11, 12, 15, 16, 17, 18, 25, 29, 30, 31, 32, 34, 35, 36, 39, 40, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 61, 63, 72, 73, 76, 78, 79, 80],
   [1, 2, 5, 9, 10, 12, 13, 16, 17, 18, 19, 26, 30, 31, 32, 33, 35, 36, 37, 40, 41, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 62, 64, 73, 74, 77, 79, 80, 81],
   [2, 3, 6, 10, 11, 13, 14, 17, 18, 19, 20, 27, 31, 32, 33, 34, 36, 37, 38, 41, 42, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 63, 65, 74, 75, 78, 80, 81, 82],
   [3, 4, 7, 11, 12, 14, 15, 18, 19, 20, 21, 28, 32, 33, 34, 35, 37, 38, 39, 42, 43, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 64, 66, 75, 76, 79, 81, 82, 83],
   [0, 1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 17, 23, 25, 27, 28, 29, 30, 32, 34, 38, 40, 41, 42, 47, 51, 52, 55, 57, 59, 60, 61, 64, 66, 70, 72, 73, 74, 75, 78, 79, 83],
   [0, 4, 6, 10, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 36, 44, 47, 48, 49, 50, 52, 54, 55, 58, 60, 62, 64, 66, 70, 71, 72, 77, 78, 82],
   [1, 5, 7, 11, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 37, 45, 48, 49, 50, 51, 53, 55, 56, 59, 61, 63, 65, 67, 71, 72, 73, 78, 79, 83],
   [0, 1, 3, 5, 7, 10, 11, 14, 16, 24, 26, 29, 30, 31, 32, 34, 35, 36, 38, 39, 41, 42, 43, 44, 46, 47, 51, 52, 53, 55, 57, 60, 61, 62, 65, 67, 68, 70, 75, 76, 77, 78, 82],
   [1, 2, 4, 6, 8, 11, 12, 15, 17, 25, 27, 30, 31, 32, 33, 35, 36, 37, 39, 40, 42, 43, 44, 45, 47, 48, 52, 53, 54, 56, 58, 61, 62, 63, 66, 68, 69, 71, 76, 77, 78, 79, 83],
   [0, 1, 6, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 46, 47, 48, 50, 56, 57, 59, 61, 62, 63, 65, 66, 69, 73, 74, 75, 76, 82],
   [1, 2, 7, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 35, 36, 38, 39, 40, 41, 43, 46, 47, 48, 49, 51, 57, 58, 60, 62, 63, 64, 66, 67, 70, 74, 75, 76, 77, 83],
   [0, 1, 5, 6, 7, 13, 14, 15, 17, 24, 29, 30, 35, 37, 40, 43, 48, 52, 53, 54, 55, 56, 58, 59, 63, 66, 68, 70, 71, 72, 73, 74, 79, 80, 82],
   [1, 2, 6, 7, 8, 14, 15, 16, 18, 25, 30, 31, 36, 38, 41, 44, 49, 53, 54, 55, 56, 57, 59, 60, 64, 67, 69, 71, 72, 73, 74, 75, 80, 81, 83],
   [0, 1, 5, 6, 9, 10, 11, 12, 14, 15, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 33, 35, 36, 37, 41, 43, 44, 45, 47, 49, 53, 57, 58, 60, 64, 66, 67, 68, 77, 78, 79, 80, 81],
   [1, 2, 6, 7, 10, 11, 12, 13, 15, 16, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 42, 44, 45, 46, 48, 50, 54, 58, 59, 61, 65, 67, 68, 69, 78, 79, 80, 81, 82],
   [2, 3, 7, 8, 11, 12, 13, 14, 16, 17, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 35, 37, 38, 39, 43, 45, 46, 47, 49, 51, 55, 59, 60, 62, 66, 68, 69, 70, 79, 80, 81, 82, 83],
   [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 29, 31, 32, 34, 35, 38, 40, 41, 42, 43, 46, 48, 49, 52, 53, 54, 55, 60, 63, 64, 65, 66, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83]]

/-- For each generator: the generators whose sum is its image under `swapP 167`. -/
def swapCert167 : List (List ℕ) :=
  [[2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [1, 2, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 29, 31, 32, 34, 35, 38, 40, 41, 42, 43, 46, 48, 49, 52, 53, 54, 55, 60, 63, 64, 65, 66, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83],
   [0, 83],
   [1, 2, 5, 7, 14, 15, 16, 17, 20, 23, 26, 27, 28, 29, 30, 34, 35, 37, 39, 40, 41, 42, 44, 47, 49, 51, 53, 55, 56, 58, 59, 61, 62, 63, 65, 69, 70, 72, 76, 79, 80, 81],
   [1, 2, 8, 10, 11, 14, 15, 16, 18, 19, 20, 21, 23, 26, 27, 28, 29, 36, 37, 38, 39, 41, 42, 43, 45, 50, 51, 52, 54, 55, 57, 60, 64, 65, 68, 69, 70, 73, 74, 75, 80, 82],
   [0, 1, 8, 10, 14, 17, 19, 21, 24, 25, 28, 29, 30, 31, 32, 33, 36, 37, 38, 40, 41, 42, 43, 46, 47, 48, 50, 52, 53, 55, 57, 58, 60, 63, 65, 67, 68, 73, 74, 79, 81, 82, 83],
   [0, 1, 2, 4, 5, 8, 9, 10, 11, 12, 17, 18, 19, 20, 23, 25, 28, 30, 31, 32, 34, 38, 40, 41, 42, 43, 44, 47, 48, 49, 50, 54, 55, 56, 59, 60, 64, 67, 69, 70, 71, 72, 73, 74, 78, 79, 82, 83],
   [2, 4, 7, 8, 10, 11, 15, 16, 17, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 38, 40, 43, 44, 46, 47, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 64, 66, 75, 76, 77, 78, 81, 83],
   [0, 2, 4, 8, 9, 11, 12, 16, 20, 21, 24, 26, 27, 28, 29, 31, 33, 34, 36, 38, 44, 45, 47, 50, 51, 52, 53, 54, 60, 61, 64, 65, 66, 68, 72, 74, 75, 76, 77, 82],
   [0, 37],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [1, 4, 5, 13, 14, 16, 17, 20, 22, 23, 24, 25, 28, 36, 37, 41, 43, 44, 45, 46, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 74, 75, 78, 81],
   [0, 3, 4, 7, 11, 12, 14, 15, 18, 19, 20, 21, 28, 32, 33, 34, 35, 37, 38, 39, 42, 43, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 64, 66, 75, 76, 79, 81, 82, 83],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 79, 82, 83],
   [4, 6, 10, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 36, 44, 47, 48, 49, 50, 52, 54, 55, 58, 60, 62, 64, 66, 70, 71, 72, 77, 78, 82],
   [0, 1, 4, 6, 7, 8, 9, 11, 12, 13, 16, 17, 21, 22, 23, 24, 25, 27, 28, 34, 35, 36, 38, 40, 41, 44, 45, 50, 51, 52, 54, 56, 58, 59, 64, 65, 66, 68, 73, 74, 78, 80, 83],
   [0, 73],
   [0, 2, 3, 8, 9, 10, 13, 18, 21, 22, 24, 26, 27, 29, 36, 38, 40, 41, 43, 50, 52, 54, 55, 57, 58, 61, 63, 72, 73, 74, 77, 78, 81, 82, 83],
   [0, 2, 3, 4, 7, 9, 10, 14, 15, 16, 18, 19, 25, 27, 29, 30, 31, 34, 36, 42, 44, 48, 53, 55, 56, 57, 58, 61, 65, 66, 67, 68, 69, 70, 72, 73, 76, 77, 79, 83],
   [0, 1, 3, 4, 5, 10, 13, 15, 16, 20, 23, 24, 27, 28, 30, 31, 33, 35, 36, 42, 43, 45, 47, 49, 50, 51, 54, 55, 58, 59, 64, 65, 66, 67, 70, 74, 75, 76, 77, 82],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 25, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [1, 6, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 46, 47, 48, 50, 56, 57, 59, 61, 62, 63, 65, 66, 69, 73, 74, 75, 76, 82],
   [0, 2, 3, 6, 7, 8, 9, 10, 13, 15, 16, 20, 21, 29, 31, 33, 34, 35, 37, 38, 40, 42, 44, 47, 51, 52, 54, 57, 59, 61, 63, 64, 66, 67, 73, 75, 76, 80, 81, 82],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 29, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [0, 1, 2, 7, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 35, 36, 38, 39, 40, 41, 43, 46, 47, 48, 49, 51, 57, 58, 60, 62, 63, 64, 66, 67, 70, 74, 75, 76, 77, 83],
   [0, 20],
   [0, 3, 4, 5, 7, 9, 10, 13, 14, 15, 16, 21, 22, 24, 26, 29, 31, 32, 33, 35, 36, 37, 38, 42, 43, 44, 46, 47, 49, 51, 52, 53, 56, 59, 60, 63, 65, 69, 70, 71, 74, 76, 77, 79, 81, 82, 83],
   [0, 68],
   [1, 5, 6, 7, 13, 14, 15, 17, 24, 29, 30, 35, 37, 40, 43, 48, 52, 53, 54, 55, 56, 58, 59, 63, 66, 68, 70, 71, 72, 73, 74, 79, 80, 82],
   [0, 23],
   [1, 6, 8, 9, 10, 13, 14, 15, 16, 20, 21, 23, 24, 27, 28, 31, 32, 38, 39, 46, 47, 48, 52, 53, 54, 57, 59, 62, 63, 64, 65, 70, 71, 72, 73, 74, 77, 80, 81, 82, 83],
   [0, 70],
   [1, 3, 8, 10, 11, 14, 16, 20, 21, 22, 23, 29, 35, 37, 38, 40, 42, 43, 44, 45, 48, 49, 52, 56, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 80, 81, 82, 83],
   [1, 4, 6, 9, 11, 13, 17, 18, 20, 24, 28, 29, 33, 34, 36, 37, 38, 39, 42, 45, 46, 47, 50, 51, 52, 53, 54, 57, 58, 61, 63, 64, 65, 68, 69, 70, 73, 81],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [0, 51],
   [2, 5, 7, 9, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [0, 1, 3, 7, 8, 10, 11, 15, 19, 20, 23, 25, 26, 27, 28, 30, 32, 33, 35, 37, 43, 44, 46, 49, 50, 51, 52, 53, 59, 60, 63, 64, 65, 67, 71, 73, 74, 75, 76, 81],
   [1, 2, 3, 4, 7, 8, 10, 11, 12, 16, 17, 20, 21, 22, 28, 33, 35, 37, 38, 39, 41, 45, 48, 49, 50, 51, 52, 54, 55, 56, 59, 62, 63, 67, 68, 71, 74, 77, 78, 80, 82],
   [0, 1, 2, 4, 7, 11, 12, 16, 17, 20, 22, 23, 25, 31, 33, 39, 43, 45, 49, 50, 51, 53, 56, 58, 63, 64, 65, 67, 68, 70, 75, 77, 80, 81, 82],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [1, 5, 6, 9, 10, 11, 12, 14, 15, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 33, 35, 36, 37, 41, 43, 44, 45, 47, 49, 53, 57, 58, 60, 64, 66, 67, 68, 77, 78, 79, 80, 81],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 70, 71, 73, 75, 77, 79, 82, 83],
   [1, 2, 3, 4, 5, 7, 8, 12, 13, 16, 17, 18, 19, 20, 21, 25, 26, 27, 29, 31, 32, 38, 39, 40, 41, 42, 43, 44, 46, 50, 52, 61, 62, 63, 64, 65, 68, 72, 73, 75, 80, 82],
   [0, 2, 3, 6, 9, 10, 11, 13, 15, 18, 19, 20, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 44, 46, 51, 53, 54, 57, 59, 60, 68, 69, 71, 74, 76, 77, 79, 80],
   [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 23, 24, 28, 30, 32, 36, 39, 42, 43, 44, 45, 49, 50, 51, 52, 54, 56, 58, 60, 61, 64, 69, 73, 74, 75, 76, 78, 80, 83],
   [3, 4, 5, 7, 10, 13, 16, 17, 19, 24, 25, 27, 28, 31, 33, 35, 37, 38, 40, 42, 45, 46, 47, 48, 49, 52, 54, 56, 58, 61, 62, 63, 68, 69, 74, 75, 79, 83],
   [0, 80],
   [0, 1, 2, 5, 6, 14, 15, 17, 18, 21, 23, 24, 25, 26, 29, 37, 38, 42, 44, 45, 46, 47, 54, 55, 56, 57, 60, 62, 63, 65, 66, 67, 75, 76, 79, 82],
   [0, 10],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 63, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [0, 34],
   [1, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 29, 30, 38, 40, 41, 42, 44, 45, 47, 52, 55, 58, 59, 60, 62, 64, 65, 67, 68, 70, 74, 76, 78, 80, 81, 82],
   [0, 1, 2, 6, 7, 10, 11, 12, 13, 15, 16, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 42, 44, 45, 46, 48, 50, 54, 58, 59, 61, 65, 67, 68, 69, 78, 79, 80, 81, 82],
   [0, 41],
   [0, 1, 2, 3, 5, 6, 7, 11, 12, 13, 15, 22, 23, 27, 31, 32, 33, 34, 36, 37, 41, 42, 43, 44, 47, 49, 51, 54, 55, 56, 58, 59, 60, 62, 63, 67, 69, 70, 71, 73, 74, 75, 76, 77, 80, 81, 82, 83],
   [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24, 25, 27, 29, 32, 33, 35, 37, 38, 39, 40, 41, 43, 45, 46, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 63, 64, 66, 70, 71, 72, 75, 76, 77, 78, 80, 82, 83],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [0, 52],
   [0, 35],
   [0, 53],
   [0, 60],
   [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 14, 17, 18, 19, 20, 21, 22, 26, 27, 28, 30, 32, 33, 39, 40, 41, 42, 43, 44, 45, 47, 51, 53, 62, 63, 64, 65, 66, 69, 73, 74, 76, 81, 83],
   [0, 43],
   [1, 5, 6, 8, 10, 12, 13, 14, 15, 18, 19, 21, 23, 24, 25, 27, 33, 34, 37, 43, 44, 47, 48, 49, 50, 51, 52, 53, 55, 58, 66, 67, 69, 70, 72, 74, 77, 79, 80, 81, 82],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [0, 2, 3, 4, 6, 8, 9, 12, 13, 14, 15, 20, 21, 23, 25, 28, 30, 31, 32, 34, 35, 36, 37, 41, 42, 43, 45, 46, 48, 50, 51, 52, 55, 58, 59, 62, 64, 68, 69, 70, 73, 75, 76, 78, 80, 81, 82],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [0, 1, 2, 4, 6, 8, 10, 11, 12, 14, 16, 18, 21, 23, 24, 29, 30, 32, 34, 35, 37, 40, 41, 42, 43, 45, 47, 48, 49, 51, 54, 55, 56, 58, 60, 61, 62, 65, 66, 70, 74, 75, 77, 78, 80, 82, 83],
   [0, 1, 4, 6, 8, 9, 10, 13, 17, 19, 20, 23, 24, 27, 30, 31, 32, 34, 35, 38, 41, 48, 49, 52, 56, 57, 60, 61, 62, 64, 65, 67, 71, 72, 73, 75, 76, 79, 80, 82],
   [2, 5, 7, 10, 12, 13, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [3, 5, 6, 7, 8, 10, 11, 12, 15, 16, 20, 21, 22, 23, 24, 26, 27, 33, 34, 35, 37, 39, 40, 43, 44, 49, 50, 51, 53, 55, 57, 58, 63, 64, 65, 67, 72, 73, 77, 79, 82],
   [3, 4, 5, 10, 15, 17, 23, 25, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 39, 43, 45, 46, 48, 50, 51, 52, 53, 57, 58, 61, 63, 66, 67, 69, 73, 74, 75, 76, 77, 79, 81, 82],
   [0, 1, 5, 7, 11, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 37, 45, 48, 49, 50, 51, 53, 55, 56, 59, 61, 63, 65, 67, 71, 72, 73, 78, 79, 83],
   [0, 13],
   [3, 5, 6, 7, 11, 12, 14, 16, 17, 18, 20, 21, 23, 24, 30, 32, 42, 43, 49, 55, 56, 59, 60, 63, 64, 65, 66, 70, 71, 73, 74, 77, 78, 79, 80, 81, 83],
   [3, 5, 6, 10, 12, 13, 15, 18, 21, 22, 23, 25, 26, 31, 33, 34, 36, 37, 39, 41, 45, 46, 50, 51, 52, 54, 55, 59, 60, 61, 63, 67, 68, 70, 71, 73, 75, 76, 79, 80, 82],
   [2, 5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83],
   [1, 3, 5, 7, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30, 31, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 47, 49, 51, 52, 54, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 79, 81, 82, 83],
   [1, 3, 5, 6, 7, 8, 10, 12, 13, 15, 17, 18, 19, 23, 28, 29, 33, 34, 35, 37, 40, 42, 45, 47, 51, 58, 62, 63, 75, 79, 80, 81, 83],
   [5, 7, 10, 12, 13, 16, 19, 21, 23, 24, 27, 30, 31, 33, 34, 36, 37, 38, 41, 43, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 70, 71, 73, 75, 77, 79, 82, 83]]

/-- Two information sets: `infoS167` and its complement `infoT167`. -/
def infoS167 : ℕ := 374144419156711147060143297832555339197851935703040

def infoT167 : ℕ := 19342813113834066795298815

set_option maxRecDepth 100000 in
/-- For each coordinate `i`: the generators whose sum meets the information set of `i` in `i` alone. -/
def dualCert167 : List (List ℕ) :=
  [[1, 2, 3, 4, 6, 9, 11, 13, 14, 16, 18, 22, 24, 25, 27, 28, 30, 33, 36, 39, 40, 45, 47, 49, 50, 53, 54, 57, 60, 64, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 81],
   [2, 3, 4, 5, 7, 10, 12, 14, 15, 17, 19, 23, 25, 26, 28, 29, 31, 34, 37, 40, 41, 46, 48, 50, 51, 54, 55, 58, 61, 65, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 82],
   [1, 2, 5, 8, 9, 14, 15, 20, 22, 25, 26, 28, 29, 32, 33, 35, 36, 38, 39, 40, 41, 42, 45, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 62, 64, 66, 68, 69, 73, 75, 78, 83],
   [0, 1, 5, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 22, 25, 26, 28, 29, 32, 34, 35, 37, 40, 44, 46, 47, 49, 50, 51, 52, 57, 58, 60, 63, 64, 66, 69, 72, 73, 75, 77, 78, 80, 82],
   [3, 4, 8, 10, 11, 12, 14, 15, 20, 21, 22, 23, 24, 25, 26, 28, 29, 35, 38, 39, 40, 41, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 65, 67, 68, 69, 71, 72, 73, 75, 77, 78, 83],
   [0, 7, 8, 10, 11, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 29, 30, 32, 35, 36, 39, 43, 44, 45, 49, 50, 52, 53, 56, 57, 58, 59, 62, 65, 67, 70, 71, 72, 74, 76, 79, 80, 81, 82],
   [2, 3, 4, 6, 8, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 31, 37, 39, 44, 46, 47, 49, 51, 58, 59, 63, 64, 66, 69, 70, 73, 74, 76, 79, 80, 82, 83],
   [0, 3, 8, 10, 12, 14, 15, 17, 19, 22, 25, 26, 27, 35, 38, 41, 42, 43, 44, 47, 48, 50, 52, 55, 56, 57, 59, 61, 64, 66, 68, 69, 70, 73, 74, 75, 77, 78, 82, 83],
   [0, 1, 5, 7, 8, 10, 11, 12, 15, 16, 17, 19, 21, 24, 26, 27, 28, 32, 35, 36, 39, 40, 41, 48, 49, 51, 53, 55, 58, 61, 62, 66, 68, 70, 73, 74, 75, 76, 79, 80, 81, 82, 83],
   [0, 1, 2, 4, 5, 6, 7, 10, 11, 16, 19, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 35, 36, 37, 43, 44, 45, 49, 50, 52, 54, 55, 57, 59, 60, 61, 62, 63, 65, 66, 68, 73, 74, 75, 76, 77, 78, 83],
   [0, 1, 2, 3, 4, 6, 9, 10, 11, 13, 18, 19, 21, 22, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 46, 50, 51, 53, 57, 58, 62, 63, 64, 65, 68, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82],
   [5, 6, 7, 9, 10, 12, 13, 16, 18, 19, 20, 23, 24, 25, 26, 28, 29, 31, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 49, 50, 51, 52, 53, 57, 58, 59, 60, 63, 65, 66, 68, 70, 71, 78, 79, 80, 82, 83],
   [0, 4, 5, 6, 9, 11, 12, 14, 18, 23, 25, 26, 27, 29, 30, 36, 38, 39, 40, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 64, 65, 68, 72, 73, 78, 79, 82, 83],
   [0, 2, 3, 8, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 31, 32, 33, 35, 36, 37, 40, 42, 43, 44, 49, 50, 51, 52, 57, 58, 59, 60, 61, 64, 67, 69, 70, 72, 75, 76, 77, 78, 82, 83],
   [0, 1, 3, 5, 7, 8, 10, 13, 14, 15, 16, 19, 20, 22, 25, 26, 27, 33, 34, 35, 36, 37, 38, 40, 42, 50, 51, 52, 53, 55, 56, 57, 58, 59, 62, 66, 67, 69, 70, 76, 77, 79, 80, 81, 82, 83],
   [0, 3, 4, 5, 7, 9, 10, 12, 15, 19, 22, 25, 26, 30, 32, 33, 34, 37, 38, 42, 44, 47, 49, 50, 51, 52, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 71, 72, 73, 74, 75, 76, 79, 81, 83],
   [0, 2, 3, 4, 7, 12, 13, 14, 17, 19, 21, 22, 25, 26, 28, 30, 31, 32, 34, 36, 38, 41, 42, 44, 45, 47, 48, 49, 51, 52, 54, 55, 58, 59, 60, 62, 69, 70, 78, 79],
   [2, 5, 6, 8, 9, 11, 15, 16, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 40, 42, 43, 46, 47, 48, 52, 54, 55, 56, 57, 59, 61, 63, 64, 68, 69, 72, 74, 75, 76, 77, 80, 81],
   [1, 2, 4, 7, 10, 11, 12, 13, 14, 17, 18, 21, 22, 26, 28, 29, 31, 32, 37, 38, 39, 40, 41, 43, 44, 45, 48, 50, 54, 55, 56, 58, 62, 65, 68, 71, 72, 73, 74, 78, 79, 82],
   [1, 4, 5, 6, 8, 9, 12, 15, 16, 19, 23, 24, 25, 28, 29, 32, 36, 38, 41, 42, 44, 46, 47, 50, 51, 53, 54, 55, 56, 59, 60, 63, 64, 66, 68, 70, 71, 73, 76, 77, 80, 81, 83],
   [0, 2, 4, 6, 8, 12, 16, 18, 19, 21, 23, 25, 26, 29, 30, 32, 33, 35, 37, 39, 40, 41, 44, 47, 48, 51, 52, 54, 64, 66, 68, 72, 73, 74, 77, 80],
   [1, 3, 5, 7, 9, 13, 17, 19, 20, 22, 24, 26, 27, 30, 31, 33, 34, 36, 38, 40, 41, 42, 45, 48, 49, 52, 53, 55, 65, 67, 69, 73, 74, 75, 78, 81],
   [2, 4, 6, 8, 10, 14, 18, 20, 21, 23, 25, 27, 28, 31, 32, 34, 35, 37, 39, 41, 42, 43, 46, 49, 50, 53, 54, 56, 66, 68, 70, 74, 75, 76, 79, 82],
   [1, 2, 4, 5, 6, 7, 13, 14, 15, 16, 18, 19, 21, 25, 26, 27, 29, 30, 32, 35, 38, 39, 42, 43, 44, 45, 49, 51, 53, 55, 60, 64, 67, 68, 70, 72, 74, 79, 80, 81, 83],
   [0, 1, 10, 11, 12, 15, 21, 23, 25, 26, 31, 32, 35, 40, 41, 42, 45, 46, 47, 49, 52, 53, 55, 64, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 81],
   [1, 2, 11, 12, 13, 16, 22, 24, 26, 27, 32, 33, 36, 41, 42, 43, 46, 47, 48, 50, 53, 54, 56, 65, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 82],
   [2, 3, 12, 13, 14, 17, 23, 25, 27, 28, 33, 34, 37, 42, 43, 44, 47, 48, 49, 51, 54, 55, 57, 66, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83],
   [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 36, 38, 39, 41, 42, 45, 47, 48, 52, 53, 54, 58, 61, 64, 65, 66, 69, 71, 76, 78, 81],
   [4, 5, 7, 8, 12, 17, 19, 20, 21, 23, 26, 31, 34, 35, 36, 37, 42, 43, 45, 46, 47, 48, 50, 55, 57, 59, 60, 62, 64, 65, 66, 67, 68, 69, 71, 74, 75, 76, 81, 82],
   [1, 2, 3, 4, 5, 8, 11, 14, 16, 20, 21, 25, 28, 30, 32, 33, 35, 37, 38, 39, 40, 43, 44, 45, 46, 48, 50, 51, 53, 54, 56, 57, 58, 61, 63, 64, 65, 66, 67, 71, 74, 79, 81, 82, 83],
   [0, 2, 3, 6, 7, 8, 10, 13, 15, 18, 19, 20, 22, 23, 24, 26, 29, 31, 32, 33, 34, 35, 36, 38, 39, 42, 43, 46, 47, 49, 51, 52, 54, 56, 58, 59, 60, 61, 62, 64, 69, 71, 72, 73, 75, 78, 81, 83],
   [0, 1, 3, 5, 10, 11, 12, 13, 14, 16, 17, 18, 25, 27, 30, 33, 34, 36, 37, 39, 41, 42, 45, 47, 48, 50, 52, 53, 56, 59, 62, 63, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 79, 80, 81],
   [1, 2, 4, 6, 11, 12, 13, 14, 15, 17, 18, 19, 26, 28, 31, 34, 35, 37, 38, 40, 42, 43, 46, 48, 49, 51, 53, 54, 57, 60, 63, 64, 67, 68, 69, 70, 71, 72, 73, 75, 77, 79, 80, 81, 82],
   [2, 3, 5, 7, 12, 13, 14, 15, 16, 18, 19, 20, 27, 29, 32, 35, 36, 38, 39, 41, 43, 44, 47, 49, 50, 52, 54, 55, 58, 61, 64, 65, 68, 69, 70, 71, 72, 73, 74, 76, 78, 80, 81, 82, 83],
   [0, 3, 5, 6, 7, 9, 10, 12, 14, 15, 16, 18, 23, 24, 28, 30, 32, 33, 35, 36, 37, 39, 41, 43, 48, 50, 51, 53, 57, 59, 60, 61, 62, 67, 68, 70, 72, 74, 75, 77, 78, 79, 80, 83],
   [0, 1, 5, 6, 9, 11, 12, 15, 16, 18, 20, 21, 23, 25, 29, 31, 32, 33, 34, 35, 36, 37, 38, 41, 43, 45, 49, 51, 52, 54, 55, 56, 57, 58, 62, 63, 65, 66, 67, 75, 76, 79, 82],
   [1, 2, 6, 7, 10, 12, 13, 16, 17, 19, 21, 22, 24, 26, 30, 32, 33, 34, 35, 36, 37, 38, 39, 42, 44, 46, 50, 52, 53, 55, 56, 57, 58, 59, 63, 64, 66, 67, 68, 76, 77, 80, 83],
   [0, 2, 3, 4, 5, 9, 10, 11, 12, 14, 19, 21, 22, 24, 25, 27, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 44, 47, 51, 53, 54, 55, 58, 59, 61, 64, 66, 71, 73, 77, 80, 82],
   [1, 3, 4, 5, 6, 10, 11, 12, 13, 15, 20, 22, 23, 25, 26, 28, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 45, 48, 52, 54, 55, 56, 59, 60, 62, 65, 67, 72, 74, 78, 81, 83],
   [0, 1, 3, 4, 8, 10, 13, 17, 19, 20, 22, 24, 25, 26, 28, 29, 30, 32, 34, 38, 40, 42, 46, 47, 50, 54, 57, 60, 63, 64, 65, 67, 68, 70, 72, 74, 76, 77, 78, 80],
   [3, 5, 6, 13, 16, 20, 21, 22, 23, 24, 26, 28, 29, 31, 35, 36, 40, 41, 43, 45, 48, 49, 50, 51, 53, 54, 55, 57, 58, 60, 61, 65, 66, 70, 72, 73, 74, 76, 78],
   [1, 2, 3, 7, 9, 11, 13, 16, 17, 18, 21, 23, 28, 29, 32, 33, 37, 39, 40, 41, 42, 44, 45, 46, 47, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 72, 73, 76, 81],
   [1, 6, 8, 9, 10, 11, 12, 13, 16, 17, 19, 25, 27, 28, 29, 34, 36, 38, 39, 41, 42, 43, 46, 48, 49, 50, 52, 56, 58, 59, 61, 62, 63, 64, 65, 67, 72, 73, 75, 76, 79, 81, 82],
   [1, 3, 4, 6, 7, 10, 12, 16, 17, 20, 22, 24, 25, 26, 27, 29, 33, 35, 36, 37, 42, 43, 44, 45, 51, 54, 59, 62, 63, 65, 66, 69, 70, 71, 72, 73, 75, 79, 80, 81, 82, 83],
   [0, 1, 3, 4, 6, 10, 12, 13, 14, 16, 18, 19, 20, 22, 26, 32, 33, 34, 35, 37, 38, 39, 41, 42, 45, 46, 47, 49, 50, 52, 53, 54, 56, 60, 61, 63, 65, 71, 75, 77, 78, 79, 81, 83],
   [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 18, 24, 27, 32, 33, 34, 36, 38, 39, 41, 44, 45, 46, 47, 48, 50, 51, 53, 54, 56, 60, 62, 64, 65, 67, 68, 69, 71, 72, 73, 76, 79, 81],
   [1, 2, 3, 9, 10, 11, 12, 13, 15, 16, 19, 25, 28, 33, 34, 35, 37, 39, 40, 42, 45, 46, 47, 48, 49, 51, 52, 54, 55, 57, 61, 63, 65, 66, 68, 69, 70, 72, 73, 74, 77, 80, 82],
   [2, 3, 4, 10, 11, 12, 13, 14, 16, 17, 20, 26, 29, 34, 35, 36, 38, 40, 41, 43, 46, 47, 48, 49, 50, 52, 53, 55, 56, 58, 62, 64, 66, 67, 69, 70, 71, 73, 74, 75, 78, 81, 83],
   [0, 3, 7, 8, 9, 10, 11, 14, 15, 19, 20, 23, 24, 27, 30, 32, 36, 37, 39, 40, 43, 45, 47, 48, 49, 50, 51, 53, 54, 55, 59, 60, 61, 63, 66, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81],
   [2, 3, 6, 8, 10, 12, 13, 14, 15, 18, 20, 21, 22, 27, 30, 31, 36, 37, 38, 39, 41, 44, 45, 46, 47, 48, 51, 52, 53, 55, 56, 57, 61, 62, 67, 68, 69, 72, 73, 80, 82],
   [3, 4, 7, 9, 11, 13, 14, 15, 16, 19, 21, 22, 23, 28, 31, 32, 37, 38, 39, 40, 42, 45, 46, 47, 48, 49, 52, 53, 54, 56, 57, 58, 62, 63, 68, 69, 70, 73, 74, 81, 83],
   [0, 7, 9, 13, 14, 15, 16, 18, 19, 21, 22, 29, 33, 35, 38, 39, 42, 44, 45, 46, 47, 48, 49, 50, 53, 54, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 73, 74, 75, 78, 80, 81],
   [2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 23, 24, 25, 27, 28, 33, 34, 43, 46, 48, 51, 53, 55, 59, 61, 62, 65, 66, 67, 70, 72, 77, 82],
   [3, 4, 5, 7, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 24, 25, 26, 28, 29, 34, 35, 44, 47, 49, 52, 54, 56, 60, 62, 63, 66, 67, 68, 71, 73, 78, 83],
   [0, 6, 7, 9, 11, 15, 18, 22, 23, 24, 25, 26, 27, 29, 30, 32, 36, 40, 41, 42, 43, 44, 48, 50, 53, 56, 60, 63, 64, 65, 66, 71, 72, 73, 74, 78, 79, 80, 81, 82],
   [1, 7, 8, 10, 12, 16, 19, 23, 24, 25, 26, 27, 28, 30, 31, 33, 37, 41, 42, 43, 44, 45, 49, 51, 54, 57, 61, 64, 65, 66, 67, 72, 73, 74, 75, 79, 80, 81, 82, 83],
   [0, 2, 4, 5, 7, 10, 11, 12, 18, 19, 21, 23, 25, 26, 27, 28, 29, 31, 34, 35, 38, 40, 41, 46, 50, 52, 56, 57, 58, 60, 61, 62, 69, 71, 74, 75, 76, 78, 83],
   [0, 1, 3, 4, 6, 7, 9, 10, 11, 17, 18, 21, 22, 23, 26, 27, 28, 29, 30, 36, 39, 40, 43, 44, 45, 47, 51, 53, 55, 56, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82],
   [1, 2, 4, 5, 7, 8, 10, 11, 12, 18, 19, 22, 23, 24, 27, 28, 29, 30, 31, 37, 40, 41, 44, 45, 46, 48, 52, 54, 56, 57, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83],
   [0, 2, 3, 4, 6, 7, 10, 11, 17, 18, 21, 25, 28, 29, 30, 31, 35, 38, 40, 43, 44, 46, 47, 49, 53, 56, 58, 62, 64, 66, 70, 72, 74, 75, 77, 79, 83],
   [0, 2, 4, 6, 10, 14, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 31, 33, 35, 42, 43, 45, 48, 49, 53, 55, 56, 57, 59, 61, 63, 64, 66, 70, 71, 72, 74, 77, 79, 82],
   [2, 4, 5, 6, 7, 9, 13, 14, 15, 16, 17, 19, 21, 25, 26, 29, 32, 33, 34, 39, 40, 43, 44, 45, 46, 47, 53, 56, 58, 62, 65, 67, 68, 69, 70, 73, 74, 76, 77, 78, 79, 80, 81, 83],
   [0, 3, 4, 6, 9, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 26, 27, 30, 32, 33, 34, 42, 43, 46, 47, 48, 54, 55, 56, 59, 60, 61, 63, 65, 67, 70, 73, 74, 75, 77, 79],
   [2, 3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 20, 23, 30, 31, 34, 35, 36, 39, 40, 43, 44, 45, 48, 50, 53, 54, 55, 56, 61, 62, 66, 69, 70, 72, 77, 78, 79, 80, 81],
   [1, 2, 7, 8, 9, 10, 12, 13, 14, 19, 21, 22, 25, 27, 28, 30, 31, 32, 33, 35, 37, 39, 41, 44, 46, 47, 50, 51, 53, 55, 56, 60, 62, 63, 64, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 80, 82],
   [1, 4, 6, 8, 10, 15, 16, 18, 20, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 38, 39, 42, 48, 49, 50, 51, 52, 53, 56, 60, 61, 63, 65, 71, 72, 73, 78, 83],
   [0, 1, 3, 6, 8, 9, 10, 12, 14, 20, 22, 23, 24, 26, 31, 36, 40, 41, 42, 44, 47, 51, 52, 55, 56, 57, 62, 65, 67, 70, 75, 76, 77, 78, 80, 82],
   [3, 6, 7, 10, 14, 15, 16, 18, 21, 22, 23, 28, 30, 32, 33, 36, 37, 39, 40, 41, 42, 43, 47, 48, 49, 50, 52, 54, 56, 58, 60, 63, 64, 66, 69, 70, 72, 74, 75, 78, 83],
   [0, 5, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 29, 31, 32, 33, 34, 35, 37, 38, 45, 48, 49, 50, 51, 53, 56, 59, 60, 64, 66, 68, 69, 70, 75, 76, 78, 79, 80, 81, 82],
   [1, 6, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 30, 32, 33, 34, 35, 36, 38, 39, 46, 49, 50, 51, 52, 54, 57, 60, 61, 65, 67, 69, 70, 71, 76, 77, 79, 80, 81, 82, 83],
   [0, 2, 4, 5, 8, 9, 10, 11, 14, 15, 19, 21, 22, 31, 32, 33, 34, 36, 37, 39, 41, 42, 43, 44, 45, 47, 50, 51, 52, 53, 56, 57, 58, 60, 62, 65, 67, 69, 70, 72, 73, 77, 83],
   [0, 2, 7, 8, 9, 14, 15, 17, 19, 21, 25, 27, 28, 30, 34, 36, 37, 38, 39, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 63, 64, 65, 67, 68, 71, 72, 75, 76, 77, 79, 80, 82],
   [2, 4, 6, 8, 10, 11, 13, 14, 15, 20, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 38, 41, 42, 45, 46, 48, 51, 52, 54, 56, 58, 59, 65, 66, 70, 71, 73, 74, 75, 78, 79, 80, 83],
   [0, 3, 4, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 49, 52, 53, 56, 59, 61, 65, 68, 69, 72, 73, 74, 75, 76, 78, 79, 82],
   [2, 3, 5, 6, 12, 13, 15, 17, 19, 20, 21, 22, 26, 29, 30, 31, 32, 33, 35, 37, 38, 41, 42, 46, 48, 49, 62, 64, 66, 68, 71, 72, 73, 80, 81, 83],
   [0, 1, 2, 4, 5, 8, 10, 11, 12, 13, 17, 18, 19, 25, 28, 31, 34, 35, 38, 41, 44, 53, 54, 55, 56, 61, 63, 64, 66, 69, 70, 75, 76, 77, 78, 79, 80, 81],
   [4, 5, 12, 16, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 40, 42, 47, 49, 50, 53, 55, 56, 60, 62, 65, 67, 68, 69, 72, 74, 75, 78, 80, 82],
   [1, 2, 3, 4, 5, 9, 11, 14, 16, 17, 18, 20, 21, 22, 23, 24, 26, 29, 31, 34, 39, 40, 41, 43, 45, 47, 48, 49, 51, 53, 56, 60, 61, 63, 64, 66, 71, 72, 73, 74, 77, 83],
   [0, 2, 3, 6, 7, 8, 9, 13, 15, 20, 22, 25, 27, 30, 43, 45, 46, 48, 49, 50, 52, 54, 55, 56, 60, 62, 64, 66, 68, 69, 71, 72, 74, 75, 80, 81, 82],
   [2, 6, 7, 8, 10, 11, 13, 18, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 36, 39, 40, 44, 45, 46, 51, 54, 55, 56, 60, 61, 63, 64, 65, 67, 68, 71, 73, 74, 77, 79, 82, 83],
   [0, 1, 2, 5, 6, 9, 10, 16, 17, 20, 21, 24, 26, 30, 31, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 45, 46, 49, 50, 52, 53, 54, 57, 62, 67, 68, 69, 70, 73, 76, 77, 79, 82, 83],
   [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 19, 20, 22, 23, 24, 25, 27, 31, 34, 36, 37, 38, 42, 46, 47, 50, 51, 53, 54, 56, 57, 58, 60, 61, 63, 65, 66, 67, 70, 73, 74, 77, 81, 82, 83],
   [0, 1, 2, 3, 6, 8, 14, 17, 18, 19, 25, 26, 28, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 51, 52, 54, 56, 58, 59, 60, 62, 64, 65, 69, 73, 74, 75, 80, 81, 83],
   [0, 1, 2, 3, 5, 8, 10, 12, 13, 15, 17, 21, 23, 24, 26, 27, 29, 32, 35, 38, 39, 44, 46, 48, 49, 52, 53, 56, 59, 63, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 80],
   [1, 3, 4, 9, 16, 18, 21, 22, 25, 27, 29, 31, 32, 33, 34, 36, 37, 39, 40, 44, 45, 47, 48, 50, 51, 52, 53, 55, 57, 59, 62, 63, 66, 68, 75, 80, 81, 83],
   [0, 6, 7, 8, 9, 11, 12, 14, 18, 20, 22, 26, 29, 31, 32, 33, 38, 42, 43, 46, 53, 57, 58, 59, 60, 61, 62, 65, 68, 69, 70, 72, 73, 74, 77, 78, 79, 83],
   [0, 2, 3, 5, 6, 9, 11, 13, 14, 15, 16, 17, 20, 22, 25, 28, 34, 35, 36, 41, 42, 49, 50, 53, 55, 56, 58, 59, 60, 62, 63, 64, 65, 67, 69, 71, 72, 76, 77, 82],
   [1, 3, 4, 6, 7, 10, 12, 14, 15, 16, 17, 18, 21, 23, 26, 29, 35, 36, 37, 42, 43, 50, 51, 54, 56, 57, 59, 60, 61, 63, 64, 65, 66, 68, 70, 72, 73, 77, 78, 83],
   [0, 6, 9, 10, 12, 13, 14, 15, 16, 20, 22, 23, 24, 27, 28, 29, 31, 34, 35, 36, 38, 40, 41, 42, 44, 45, 48, 49, 54, 55, 56, 58, 59, 60, 63, 66, 68, 69, 70, 71, 72, 76, 77, 81, 82, 83],
   [0, 2, 3, 5, 6, 8, 12, 13, 15, 19, 20, 22, 24, 27, 29, 33, 37, 44, 45, 46, 47, 53, 54, 57, 59, 60, 65, 66, 69, 71, 74, 75, 76, 79, 80, 83],
   [0, 1, 2, 3, 5, 8, 10, 11, 12, 13, 16, 17, 18, 19, 21, 25, 29, 31, 35, 37, 38, 40, 41, 42, 43, 46, 47, 49, 51, 52, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 73, 74, 75, 78, 79, 80, 82, 83],
   [0, 4, 5, 7, 8, 9, 10, 13, 16, 18, 21, 23, 25, 26, 27, 28, 33, 35, 38, 48, 49, 52, 54, 55, 57, 58, 59, 60, 63, 69, 70, 72, 73, 77, 78, 81, 82, 83],
   [0, 1, 2, 4, 7, 12, 18, 20, 22, 23, 24, 26, 27, 30, 31, 35, 36, 37, 39, 40, 41, 42, 43, 45, 48, 50, 51, 52, 53, 54, 55, 57, 58, 60, 62, 63, 65, 67, 68, 71, 72, 76, 77, 81],
   [1, 2, 3, 5, 8, 13, 19, 21, 23, 24, 25, 27, 28, 31, 32, 36, 37, 38, 40, 41, 42, 43, 44, 46, 49, 51, 52, 53, 54, 55, 56, 58, 59, 61, 63, 64, 66, 68, 69, 72, 73, 77, 78, 82],
   [1, 2, 6, 14, 16, 18, 20, 21, 24, 26, 27, 28, 31, 34, 36, 38, 40, 41, 42, 43, 48, 51, 54, 56, 60, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 78, 79, 80, 81],
   [2, 3, 7, 15, 17, 19, 21, 22, 25, 27, 28, 29, 32, 35, 37, 39, 41, 42, 43, 44, 49, 52, 55, 57, 61, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 79, 80, 81, 82],
   [1, 8, 9, 20, 21, 23, 25, 26, 27, 28, 30, 31, 32, 34, 37, 38, 39, 42, 43, 47, 48, 51, 52, 55, 56, 57, 58, 59, 63, 65, 67, 69, 70, 71, 72, 76, 77, 82],
   [1, 2, 3, 4, 10, 16, 18, 24, 25, 26, 28, 34, 35, 36, 37, 38, 43, 45, 47, 49, 50, 51, 55, 56, 58, 60, 62, 63, 64, 70, 71, 72, 73, 75, 77, 78, 80, 81],
   [2, 3, 4, 5, 11, 17, 19, 25, 26, 27, 29, 35, 36, 37, 38, 39, 44, 46, 48, 50, 51, 52, 56, 57, 59, 61, 63, 64, 65, 71, 72, 73, 74, 76, 78, 79, 81, 82],
   [3, 4, 5, 6, 12, 18, 20, 26, 27, 28, 30, 36, 37, 38, 39, 40, 45, 47, 49, 51, 52, 53, 57, 58, 60, 62, 64, 65, 66, 72, 73, 74, 75, 77, 79, 80, 82, 83],
   [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 16, 17, 20, 22, 23, 25, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 42, 43, 44, 46, 47, 48, 49, 52, 55, 56, 58, 59, 63, 64, 70, 72, 77, 79, 81, 82, 83],
   [0, 1, 3, 6, 7, 8, 10, 13, 15, 19, 20, 21, 24, 26, 28, 29, 32, 33, 35, 36, 38, 39, 40, 42, 44, 47, 50, 51, 52, 53, 54, 60, 61, 62, 63, 67, 68, 70, 71, 72, 74, 76, 77, 79, 80, 81],
   [1, 2, 4, 7, 8, 9, 11, 14, 16, 20, 21, 22, 25, 27, 29, 30, 33, 34, 36, 37, 39, 40, 41, 43, 45, 48, 51, 52, 53, 54, 55, 61, 62, 63, 64, 68, 69, 71, 72, 73, 75, 77, 78, 80, 81, 82],
   [1, 2, 4, 5, 8, 10, 12, 15, 16, 17, 18, 23, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 39, 41, 42, 45, 46, 47, 48, 49, 50, 51, 54, 56, 57, 59, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 82],
   [2, 3, 5, 6, 9, 11, 13, 16, 17, 18, 19, 24, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43, 46, 47, 48, 49, 50, 51, 52, 55, 57, 58, 60, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 83],
   [0, 1, 2, 4, 5, 8, 11, 16, 18, 21, 22, 23, 29, 31, 33, 34, 36, 37, 38, 39, 40, 42, 48, 51, 52, 54, 55, 58, 59, 64, 65, 68, 71, 73, 79, 81],
   [1, 2, 3, 5, 6, 9, 12, 17, 19, 22, 23, 24, 30, 32, 34, 35, 37, 38, 39, 40, 41, 43, 49, 52, 53, 55, 56, 59, 60, 65, 66, 69, 72, 74, 80, 82],
   [1, 2, 6, 7, 9, 10, 13, 16, 20, 21, 22, 23, 24, 27, 29, 32, 34, 35, 37, 38, 41, 42, 45, 47, 48, 51, 52, 54, 55, 56, 59, 60, 61, 62, 63, 67, 68, 70, 73, 80],
   [1, 2, 4, 7, 8, 9, 10, 11, 14, 16, 17, 18, 23, 24, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 56, 59, 60, 61, 64, 66, 69, 71, 74, 75, 80, 83],
   [0, 3, 4, 6, 7, 14, 15, 20, 23, 24, 25, 32, 33, 34, 36, 37, 38, 39, 40, 42, 44, 46, 47, 49, 50, 54, 56, 59, 60, 63, 64, 68, 73, 74, 75, 77, 78, 79, 82, 83],
   [0, 1, 2, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 38, 39, 42, 47, 49, 50, 52, 54, 55, 56, 59, 60, 62, 63, 67, 68, 69, 70, 72, 73, 75, 77, 80, 81, 82],
   [2, 4, 7, 9, 10, 11, 12, 13, 15, 17, 19, 20, 24, 26, 30, 33, 36, 37, 43, 44, 45, 47, 52, 56, 59, 60, 61, 62, 64, 66, 69, 70, 71, 73, 74, 75, 76, 78, 80, 82],
   [3, 5, 8, 10, 11, 12, 13, 14, 16, 18, 20, 21, 25, 27, 31, 34, 37, 38, 44, 45, 46, 48, 53, 57, 60, 61, 62, 63, 65, 67, 70, 71, 72, 74, 75, 76, 77, 79, 81, 83],
   [0, 2, 5, 7, 8, 10, 13, 15, 18, 20, 21, 22, 23, 26, 29, 30, 31, 32, 34, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 51, 52, 56, 57, 58, 59, 65, 66, 67, 70, 71, 74, 75, 79, 80, 81, 83],
   [0, 2, 5, 7, 9, 10, 12, 17, 20, 24, 25, 28, 31, 36, 38, 40, 48, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 68, 70, 71, 73, 74, 77, 78, 79, 81],
   [4, 6, 8, 9, 10, 11, 13, 16, 22, 26, 27, 31, 33, 34, 36, 40, 41, 44, 45, 47, 48, 49, 50, 52, 56, 58, 60, 61, 63, 65, 68, 69, 71, 72, 74, 78, 79, 81, 82, 83],
   [0, 2, 4, 6, 8, 18, 19, 20, 27, 29, 30, 31, 32, 40, 43, 46, 50, 52, 53, 54, 56, 63, 65, 66, 67, 68, 69, 74, 75, 76, 77, 78, 80, 81],
   [4, 5, 7, 16, 18, 19, 20, 22, 25, 27, 28, 29, 30, 34, 36, 37, 39, 40, 41, 45, 48, 50, 52, 54, 59, 62, 63, 64, 67, 69, 70, 76, 77, 78, 79, 80, 82, 83],
   [0, 1, 2, 3, 7, 10, 11, 12, 14, 16, 22, 25, 26, 27, 29, 31, 32, 33, 36, 37, 38, 39, 40, 43, 44, 46, 47, 50, 51, 54, 56, 60, 61, 63, 66, 67, 68, 71, 72, 73, 74, 75, 76, 81, 82, 83],
   [0, 1, 3, 5, 6, 7, 9, 10, 13, 14, 15, 18, 19, 20, 26, 27, 29, 31, 32, 33, 35, 38, 39, 42, 43, 44, 47, 49, 54, 55, 56, 59, 63, 65, 69, 70, 75, 78, 79, 81],
   [2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 22, 25, 28, 29, 30, 31, 37, 43, 47, 51, 52, 53, 56, 59, 60, 62, 63, 64, 68, 70, 71, 75, 76, 79, 81, 82, 83],
   [0, 1, 2, 4, 5, 6, 9, 14, 15, 17, 22, 25, 26, 27, 28, 29, 31, 33, 35, 36, 38, 39, 41, 42, 43, 47, 48, 49, 50, 52, 55, 56, 57, 60, 63, 66, 67, 69, 70, 71, 73, 74, 75, 78, 79, 83],
   [0, 8, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 25, 26, 29, 33, 34, 35, 37, 40, 41, 47, 48, 51, 54, 55, 57, 58, 65, 66, 68, 71, 73, 77, 78, 82],
   [1, 9, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 26, 27, 30, 34, 35, 36, 38, 41, 42, 48, 49, 52, 55, 56, 58, 59, 66, 67, 69, 72, 74, 78, 79, 83],
   [0, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 18, 21, 22, 24, 27, 29, 30, 34, 36, 39, 40, 41, 45, 48, 50, 51, 52, 53, 54, 60, 61, 62, 63, 64, 65, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83],
   [0, 2, 3, 9, 11, 13, 16, 20, 21, 27, 31, 32, 33, 36, 37, 39, 40, 43, 44, 46, 47, 50, 51, 52, 56, 62, 63, 67, 70, 72, 74, 80, 81, 83],
   [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 18, 19, 20, 21, 22, 23, 29, 30, 31, 32, 33, 35, 38, 42, 43, 44, 47, 49, 53, 54, 56, 59, 61, 62, 65, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 83],
   [0, 4, 5, 9, 11, 14, 16, 17, 24, 25, 27, 28, 31, 34, 35, 41, 42, 45, 47, 48, 49, 53, 56, 57, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 74, 82],
   [1, 5, 6, 10, 12, 15, 17, 18, 25, 26, 28, 29, 32, 35, 36, 42, 43, 46, 48, 49, 50, 54, 57, 58, 61, 62, 63, 64, 65, 66, 68, 69, 71, 72, 75, 83],
   [0, 4, 5, 8, 9, 10, 12, 13, 14, 16, 17, 20, 23, 26, 27, 28, 31, 33, 34, 35, 36, 40, 41, 42, 44, 45, 47, 48, 50, 52, 54, 55, 56, 57, 58, 61, 66, 68, 69, 74, 77, 78, 79, 81, 82, 83],
   [0, 1, 2, 4, 7, 8, 12, 13, 15, 19, 20, 21, 23, 24, 27, 30, 31, 32, 36, 40, 46, 52, 53, 54, 55, 58, 61, 63, 64, 65, 68, 69, 72, 73, 74, 75, 76, 77, 80, 81],
   [2, 4, 5, 8, 13, 14, 18, 20, 24, 27, 28, 29, 34, 36, 39, 40, 41, 44, 45, 48, 50, 51, 52, 54, 56, 57, 63, 64, 65, 68, 69, 70, 73, 74, 76, 77, 78, 80, 82, 83],
   [0, 1, 2, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 22, 23, 27, 29, 32, 33, 36, 37, 39, 40, 43, 44, 45, 46, 47, 50, 51, 52, 54, 56, 57, 58, 61, 67, 69, 71, 72, 73, 76, 80, 81, 82, 83],
   [0, 1, 3, 4, 5, 6, 7, 13, 14, 16, 19, 20, 21, 24, 29, 31, 33, 35, 38, 42, 43, 44, 46, 47, 49, 53, 54, 55, 56, 58, 61, 63, 64, 65, 67, 76, 78, 79],
   [2, 3, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 20, 27, 29, 30, 31, 33, 37, 40, 43, 51, 52, 53, 54, 56, 63, 64, 65, 75, 77, 79, 81, 83],
   [0, 1, 2, 4, 5, 9, 11, 12, 14, 15, 18, 20, 22, 23, 25, 27, 31, 33, 34, 35, 36, 38, 39, 42, 43, 47, 49, 50, 52, 56, 57, 61, 67, 70, 72, 73, 74, 75, 77, 79],
   [2, 4, 5, 6, 9, 10, 12, 13, 15, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 35, 43, 45, 47, 52, 55, 58, 59, 63, 66, 71, 73, 74, 76, 78, 81, 83],
   [0, 2, 3, 4, 8, 9, 12, 13, 16, 17, 18, 24, 25, 26, 27, 31, 32, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 49, 51, 52, 53, 54, 57, 60, 61, 62, 63, 65, 68, 70, 73, 75, 76, 78, 81, 83],
   [0, 2, 4, 6, 7, 8, 9, 11, 12, 13, 16, 18, 20, 21, 22, 23, 26, 30, 35, 37, 38, 39, 45, 46, 49, 52, 56, 58, 62, 63, 65, 67, 69, 70, 71, 72, 73, 75, 78, 80],
   [1, 3, 5, 7, 8, 9, 10, 12, 13, 14, 17, 19, 21, 22, 23, 24, 27, 31, 36, 38, 39, 40, 46, 47, 50, 53, 57, 59, 63, 64, 66, 68, 70, 71, 72, 73, 74, 76, 79, 81],
   [1, 2, 3, 6, 8, 10, 11, 13, 14, 15, 16, 20, 21, 23, 24, 27, 28, 29, 31, 33, 34, 36, 41, 44, 45, 50, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 77, 81, 82, 83],
   [0, 1, 4, 5, 6, 8, 9, 10, 15, 19, 20, 23, 24, 27, 29, 33, 34, 36, 37, 39, 41, 43, 44, 45, 46, 47, 49, 50, 51, 58, 59, 60, 63, 68, 69, 76, 77, 79, 80, 83],
   [0, 3, 8, 9, 12, 14, 17, 19, 22, 23, 24, 27, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 59, 60, 65, 66, 67, 69, 72, 73, 74, 75, 76, 79, 81, 82],
   [3, 10, 13, 15, 16, 20, 21, 22, 23, 24, 27, 28, 29, 31, 32, 35, 36, 38, 41, 42, 45, 46, 48, 49, 51, 54, 56, 59, 60, 61, 62, 63, 67, 70, 73, 74, 76, 77, 81, 82],
   [1, 3, 9, 11, 14, 17, 18, 23, 24, 27, 28, 30, 31, 34, 40, 42, 43, 44, 45, 46, 48, 49, 51, 53, 59, 60, 61, 64, 66, 71, 74, 77, 78, 80, 81, 82],
   [2, 4, 10, 12, 15, 18, 19, 24, 25, 28, 29, 31, 32, 35, 41, 43, 44, 45, 46, 47, 49, 50, 52, 54, 60, 61, 62, 65, 67, 72, 75, 78, 79, 81, 82, 83],
   [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 23, 25, 26, 28, 31, 32, 33, 34, 35, 36, 37, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 59, 64, 65, 66, 67, 70, 72, 74, 77, 78, 80, 81],
   [1, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 24, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 55, 56, 57, 58, 60, 65, 66, 67, 68, 71, 73, 75, 78, 79, 81, 82],
   [1, 2, 3, 5, 6, 8, 10, 11, 12, 14, 15, 19, 20, 21, 22, 28, 29, 30, 31, 32, 35, 38, 40, 42, 43, 44, 46, 47, 49, 50, 53, 54, 56, 58, 61, 62, 63, 67, 69, 72, 74, 75, 76, 79, 81, 82],
   [2, 3, 4, 6, 7, 9, 11, 12, 13, 15, 16, 20, 21, 22, 23, 29, 30, 31, 32, 33, 36, 39, 41, 43, 44, 45, 47, 48, 50, 51, 54, 55, 57, 59, 62, 63, 64, 68, 70, 73, 75, 76, 77, 80, 82, 83],
   [0, 1, 2, 4, 6, 11, 13, 19, 20, 24, 25, 27, 28, 31, 34, 35, 36, 37, 39, 40, 41, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 58, 60, 61, 63, 66, 67, 69, 70, 71, 72, 73, 75, 79, 80, 81, 82, 83],
   [0, 1, 3, 4, 6, 8, 9, 10, 11, 17, 18, 19, 21, 23, 25, 26, 30, 31, 32, 34, 36, 38, 43, 44, 45, 46, 47, 53, 55, 56, 57, 63, 65, 71, 77, 78, 79, 80],
   [1, 2, 4, 5, 7, 9, 10, 11, 12, 18, 19, 20, 22, 24, 26, 27, 31, 32, 33, 35, 37, 39, 44, 45, 46, 47, 48, 54, 56, 57, 58, 64, 66, 72, 78, 79, 80, 81],
   [2, 3, 5, 6, 8, 10, 11, 12, 13, 19, 20, 21, 23, 25, 27, 28, 32, 33, 34, 36, 38, 40, 45, 46, 47, 48, 49, 55, 57, 58, 59, 65, 67, 73, 79, 80, 81, 82],
   [1, 6, 7, 11, 12, 13, 14, 16, 18, 20, 24, 25, 26, 27, 28, 31, 32, 35, 36, 40, 41, 44, 45, 46, 49, 51, 52, 53, 55, 56, 57, 58, 60, 62, 63, 74, 75, 82],
   [1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 26, 28, 31, 34, 39, 40, 41, 42, 44, 46, 48, 51, 54, 55, 56, 58, 61, 62, 64, 66, 68, 76, 80, 81],
   [2, 3, 4, 5, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 23, 27, 29, 32, 35, 40, 41, 42, 43, 45, 47, 49, 52, 55, 56, 57, 59, 62, 63, 65, 67, 69, 77, 81, 82],
   [1, 5, 6, 10, 11, 14, 15, 17, 19, 20, 22, 24, 25, 27, 28, 29, 30, 31, 32, 34, 37, 39, 40, 41, 42, 43, 45, 46, 47, 51, 52, 55, 56, 58, 59, 60, 62, 64, 70, 75, 78, 80, 81, 82],
   [2, 6, 7, 11, 12, 15, 16, 18, 20, 21, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 38, 40, 41, 42, 43, 44, 46, 47, 48, 52, 53, 56, 57, 59, 60, 61, 63, 65, 71, 76, 79, 81, 82, 83],
   [0, 1, 2, 5, 6, 10, 11, 13, 14, 20, 23, 24, 25, 26, 28, 29, 31, 34, 35, 45, 48, 50, 55, 56, 57, 58, 60, 62, 65, 67, 70, 73, 74, 75, 76, 78, 79, 83],
   [0, 1, 3, 4, 5, 8, 9, 10, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 34, 36, 37, 40, 41, 42, 43, 45, 46, 48, 52, 54, 58, 62, 64, 65, 66, 67, 70, 71, 72, 73, 75, 78, 80, 81, 82, 83],
   [0, 3, 4, 7, 8, 9, 12, 14, 17, 18, 23, 24, 26, 29, 30, 36, 37, 38, 39, 46, 50, 54, 56, 59, 61, 63, 64, 68, 70, 71, 75, 77, 78, 80, 81, 83],
   [0, 1, 2, 6, 7, 11, 12, 13, 14, 15, 17, 20, 23, 24, 25, 27, 28, 29, 34, 35, 38, 39, 41, 42, 43, 45, 47, 48, 49, 52, 54, 55, 56, 59, 60, 61, 63, 67, 68, 69, 70, 71, 73, 74, 77, 83],
   [0, 5, 6, 10, 11, 13, 15, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 32, 33, 40, 41, 46, 47, 48, 54, 57, 60, 62, 65, 66, 67, 68, 69, 71, 73, 76, 77, 79, 80, 82],
   [1, 6, 7, 11, 12, 14, 16, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 33, 34, 41, 42, 47, 48, 49, 55, 58, 61, 63, 66, 67, 68, 69, 70, 72, 74, 77, 78, 80, 81, 83],
   [0, 4, 5, 6, 9, 10, 11, 13, 14, 15, 18, 21, 22, 23, 24, 25, 26, 30, 37, 40, 41, 45, 50, 51, 52, 54, 57, 61, 63, 65, 69, 71, 72, 74, 75, 76, 77, 83],
   [0, 2, 3, 8, 15, 17, 20, 21, 24, 26, 28, 30, 31, 32, 33, 35, 36, 38, 39, 43, 44, 46, 47, 49, 50, 51, 52, 54, 56, 58, 61, 62, 65, 67, 74, 79, 80, 82],
   [0, 1, 4, 6, 8, 10, 12, 13, 17, 19, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 36, 40, 42, 45, 46, 47, 49, 50, 52, 53, 56, 59, 60, 62, 64, 67, 70, 71, 73, 76, 78, 81, 83]]

theorem gens167_eq : gens167 = (List.range 84).map (qrShift 167) := by decide +kernel

set_option maxRecDepth 100000 in
theorem w167 : ∀ g ∈ gens167, wt (167 + 1) g % 4 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem o167 : pairsEven (167 + 1) gens167 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc167 : ∀ j ∈ List.range (167 - 84), (∀ i ∈ shiftCert167.getD j [], i < 84) ∧
    qrShift 167 (84 + j) = xorOf gens167 (shiftCert167.getD j []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem sw167 : ∀ i ∈ List.range 84, (∀ t ∈ swapCert167.getD i [], t < 84) ∧
    permMask (swapP 167) (167 + 1) (gens167.getD i 0) = xorOf gens167 (swapCert167.getD i []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem inv167 : ∀ x ∈ List.range (167 + 1), swapP 167 x < 167 + 1 ∧ swapP 167 (swapP 167 x) = x := by decide +kernel

/-- `swapP 167` is `x ↦ −1/x` on `𝔽_167ˣ`: `x · swapP 167 x ≡ −1 (mod 167)` for `0 < x < 167`. On the sheet route: names the
swap. -/
theorem swap167_neg_inv : ∀ x ∈ List.range 167, 0 < x → x * swapP 167 x % 167 = 166 := by decide +kernel

/-- At `p = 167`: the extended quadratic-residue code (the span of the 167 shifts, `84` generators) is doubly even,
any two words meet evenly, and the swap `x ↦ −1/x` maps it into itself. On the sheet route: the code `TwoSheets` needs
at `D = 168`. -/
theorem code167 : QRFacts 167 gens167 := qr_facts gens167_eq (by norm_num) w167 o167 sc167 sw167 inv167

set_option maxRecDepth 100000 in
theorem cov167 : ∀ i ∈ List.range (167 + 1), infoS167.testBit i = true ∨ infoT167.testBit i = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dual167 : ∀ i ∈ List.range (167 + 1), (∀ t ∈ dualCert167.getD i [], t < 84) ∧
    xorOf gens167 (dualCert167.getD i []) &&& (if infoS167.testBit i then infoS167 else infoT167) = 1 <<< i := by
  decide +kernel

/-- At `p = 167`: the extended quadratic-residue code is self-dual: a word lies in it exactly when it meets every word of
the code evenly. On the sheet route: the code `TwoSheets` needs at `D = 168` is doubly even and self-dual. -/
theorem selfDual167 : SelfDual (spanCode (167 + 1) gens167) :=
  selfDual_of_masks (by rw [gens167_eq, List.length_map, List.length_range]) code167.2.2.1 cov167 dual167

/-- The generators at `p = 191`: the first 96 shifts (indices `0 … 95`). -/
def gens191 : List ℕ :=
  [3164803104500726760314671148160065364897701385156194449278,
   3191055341308113138711447584716297521744225048080371642108,
   3243559814922885895505000457828761835437272373928726027768,
   3348568762152431409092106204053690462823367025625434799088,
   3558586656611522436266317696503547717595556329018852341728,
   3978622445529704490614740681403262227139934935805687427008,
   4818694023366068599311586651202691246228692149379357597568,
   3360286311345456434787383879197716076355028854294680682241,
   3582021754997572487656873046791598944658879986357344108034,
   4025492642301804593395851381979364681266582250482670959620,
   4912434416910268804873808052354896154481986778733324662792,
   3547767098433856845911826681502125892861618113002614812689,
   3956983329174373309905758651400418577672058503773212368930,
   4775415790655406237893622591197003947292939285314407481412,
   3273729845924131711951455759186341478483523126164780449929,
   3408908824154923041985016806768849748915868530097543643410,
   3679266780616505702052138901933866289780559337963070030372,
   4219982693539671022186383092263899371509940953694122804296,
   5301414519386001662454871472923965534968704185156228352144,
   4325727303385322561073953522640264653835052925848422191393,
   5512903739077304740230012333676696099618928129464827126338,
   4748705742767928716624235244145725783135500814465619739781,
   3220309750149176669412681065083785150168646184467204966667,
   3302068632605012956907467418563737092286114646702392676886,
   3465586397516685531897040125523640976521051571172768097324,
   3792621927340030681876185539443448744990925420113518938200,
   4446692986986720981834476367283064281930673117995020619952,
   5754835106280101581751058022962295355810168513758023983456,
   5232568477173522399666326622716924295517981583052013454017,
   4188035218960364035496863822226182174933607721639992395139,
   5237519570227387689075832932848531141816037721047967533830,
   4197937405068094614315876442489395867529719997631900554765,
   5257323942442848846713858173374958527008262273031783853082,
   4237546149499016929591926923542250637914169101599533193269,
   5336541431304693477265959135480668067777160480967049130090,
   4395981127222706190696128847753669719451965517470063747285,
   5653411386752071999474362983903506230852753312708110238122,
   5029721038117463235112936544599346045603151180952185963349,
   3782340340848245706390083665991025675103946917440337413803,
   4426129814003151030862272620378218142156716112648657571158,
   5713708760312961679806650529152603076262254503065297885868,
   5150315785239242595777511635097539736422153561666561258841,
   4023529835091804427719233846987413056741951678869088004787,
   4908508802490268473520572982370992905432725635506158753126,
   3539915869593856183205356541534319394763095826548282993357,
   3941280871494371984492818371464805581475013930864548730266,
   4744010875295403587067742031325777954898850139497080204084,
   3210920015204126410299694639443889493695344834530125895273,
   3283289162714912438681494567283945779339511946828234534098,
   3428027457736484495445094422964058350627846171424451811748,
   3717504047779628608972294134324283493204514620616886367048,
   4296457227865916836026693557044733778357851519001755477648,
   5454363588038493290135492402485634348664525315771493698848,
   4631625440690305816435195381763602281226695187078952884801,
   6124700013687271250952496051923371354402212651925888513154,
   5972298291987861738069202680639076292702069859387742513413,
   5667494848589042712302615938070486169301784274311450513931,
   5057887961791404660769442452933305922501213104158866514967,
   3838674188196128557703095482658945428900070763853698517039,
   4538797508698916733488296253714057649748963805475379777630,
   5939044149704493085058697795824282091446749888718742298812,
   5600986564022305406281606168440897766791144332973450084729,
   4924871392657930048727422913674129117479933221482865656563,
   3572641049929179333619056404140591818857510998501696800231,
   4006731232165018285320218096677350429663844274771376344014,
   4874911596636696188722541481750867651276510827310735431580,
   3472721457886711613609293540294068886450666210157436350265,
   3806892048080082845300692368984304564850154698082855444082,
   4475233228466825308683490026364775921649131673933693631716,
   5811915589240310235449085341125718635247085625635370006984,
   5346729443093939707062381259043770854391815806806705501073,
   4416357150801198650288973094879875292681276169149376489251,
   5694163433909056918660051478155917377311374616066735722054,
   5111225132431433073484313533104168338520393787669436931213,
   3945348529476185383132837643000670260938432130874839349531,
   4752146191259030384347780574397507313825686539517661442614,
   3227190647131380004859771725587348211549017634571288372333,
   3315830426569419627801648739570863215046857546910559488218,
   3493109985445498873685402767537893222042537371589101719988,
   3847669103197657365452910823471953236033897020946186183528,
   4556787338701974348987926935340073264016616319660355110608,
   5975023809710608316057959159076313319982054917088692964768,
   5672945884034535868280128894944960223861754389713351416641,
   5068790032682390972724468366682254031621153334962668320387,
   3860478329978101181613147310156841647139951225461302127879,
   4582405792262861981308399908709850086228724728690586999310,
   6026260716832383580698905105815866964406271735149156742172,
   5775419698278086397562020788424067512710188025834278971449,
   5273737661169492031288252153640468609318020607204523430003,
   4270373586952303298740714884073270802533685769945012347111,
   5402196306211266215563535056542708397016193817658007437774,
   4527290877035851667291280689877750377930032190851980362653,
   5916030886378362952664666668151667547808886659471943468858,
   5554960037370045141493543913095668679515417874479852424821,
   4832818339353409519151298402983670942928480304495670336747,
   3388534943320138274466807382759675469754605164527306160599]

/-- For `j = 96 … 190`: the generators whose sum is shift `j`. -/
def shiftCert191 : List (List ℕ) :=
  [[0, 1, 7, 8, 11, 12, 16, 17, 18, 20, 23, 24, 26, 28, 29, 32, 34, 37, 38, 39, 40, 42, 45, 49, 50, 52, 53, 54, 55, 56, 58, 59, 62, 65, 68, 69, 70, 71, 73, 74, 75, 77, 78, 80, 82, 85, 89],
   [1, 2, 8, 9, 12, 13, 17, 18, 19, 21, 24, 25, 27, 29, 30, 33, 35, 38, 39, 40, 41, 43, 46, 50, 51, 53, 54, 55, 56, 57, 59, 60, 63, 66, 69, 70, 71, 72, 74, 75, 76, 78, 79, 81, 83, 86, 90],
   [2, 3, 9, 10, 13, 14, 18, 19, 20, 22, 25, 26, 28, 30, 31, 34, 36, 39, 40, 41, 42, 44, 47, 51, 52, 54, 55, 56, 57, 58, 60, 61, 64, 67, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 84, 87, 91],
   [3, 4, 10, 11, 14, 15, 19, 20, 21, 23, 26, 27, 29, 31, 32, 35, 37, 40, 41, 42, 43, 45, 48, 52, 53, 55, 56, 57, 58, 59, 61, 62, 65, 68, 71, 72, 73, 74, 76, 77, 78, 80, 81, 83, 85, 88, 92],
   [4, 5, 11, 12, 15, 16, 20, 21, 22, 24, 27, 28, 30, 32, 33, 36, 38, 41, 42, 43, 44, 46, 49, 53, 54, 56, 57, 58, 59, 60, 62, 63, 66, 69, 72, 73, 74, 75, 77, 78, 79, 81, 82, 84, 86, 89, 93],
   [5, 6, 12, 13, 16, 17, 21, 22, 23, 25, 28, 29, 31, 33, 34, 37, 39, 42, 43, 44, 45, 47, 50, 54, 55, 57, 58, 59, 60, 61, 63, 64, 67, 70, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 87, 90, 94],
   [6, 7, 13, 14, 17, 18, 22, 23, 24, 26, 29, 30, 32, 34, 35, 38, 40, 43, 44, 45, 46, 48, 51, 55, 56, 58, 59, 60, 61, 62, 64, 65, 68, 71, 74, 75, 76, 77, 79, 80, 81, 83, 84, 86, 88, 91, 95],
   [0, 1, 11, 12, 14, 15, 16, 17, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 46, 47, 50, 53, 54, 55, 57, 58, 60, 61, 63, 66, 68, 70, 71, 72, 73, 74, 76, 81, 84, 87, 92],
   [1, 2, 12, 13, 15, 16, 17, 18, 20, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 47, 48, 51, 54, 55, 56, 58, 59, 61, 62, 64, 67, 69, 71, 72, 73, 74, 75, 77, 82, 85, 88, 93],
   [2, 3, 13, 14, 16, 17, 18, 19, 21, 22, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 48, 49, 52, 55, 56, 57, 59, 60, 62, 63, 65, 68, 70, 72, 73, 74, 75, 76, 78, 83, 86, 89, 94],
   [3, 4, 14, 15, 17, 18, 19, 20, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 49, 50, 53, 56, 57, 58, 60, 61, 63, 64, 66, 69, 71, 73, 74, 75, 76, 77, 79, 84, 87, 90, 95],
   [0, 1, 4, 5, 7, 8, 11, 12, 15, 17, 19, 21, 26, 28, 30, 31, 33, 35, 36, 41, 44, 46, 48, 49, 51, 52, 53, 55, 56, 57, 61, 64, 67, 68, 69, 71, 72, 73, 76, 82, 88, 89, 91],
   [1, 2, 5, 6, 8, 9, 12, 13, 16, 18, 20, 22, 27, 29, 31, 32, 34, 36, 37, 42, 45, 47, 49, 50, 52, 53, 54, 56, 57, 58, 62, 65, 68, 69, 70, 72, 73, 74, 77, 83, 89, 90, 92],
   [2, 3, 6, 7, 9, 10, 13, 14, 17, 19, 21, 23, 28, 30, 32, 33, 35, 37, 38, 43, 46, 48, 50, 51, 53, 54, 55, 57, 58, 59, 63, 66, 69, 70, 71, 73, 74, 75, 78, 84, 90, 91, 93],
   [3, 4, 7, 8, 10, 11, 14, 15, 18, 20, 22, 24, 29, 31, 33, 34, 36, 38, 39, 44, 47, 49, 51, 52, 54, 55, 56, 58, 59, 60, 64, 67, 70, 71, 72, 74, 75, 76, 79, 85, 91, 92, 94],
   [4, 5, 8, 9, 11, 12, 15, 16, 19, 21, 23, 25, 30, 32, 34, 35, 37, 39, 40, 45, 48, 50, 52, 53, 55, 56, 57, 59, 60, 61, 65, 68, 71, 72, 73, 75, 76, 77, 80, 86, 92, 93, 95],
   [0, 1, 5, 6, 7, 8, 9, 10, 11, 13, 18, 22, 23, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 45, 46, 50, 51, 52, 55, 57, 59, 60, 61, 65, 66, 68, 70, 71, 72, 75, 76, 80, 81, 82, 85, 87, 89, 93, 94],
   [1, 2, 6, 7, 8, 9, 10, 11, 12, 14, 19, 23, 24, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 46, 47, 51, 52, 53, 56, 58, 60, 61, 62, 66, 67, 69, 71, 72, 73, 76, 77, 81, 82, 83, 86, 88, 90, 94, 95],
   [0, 1, 2, 3, 9, 10, 13, 15, 16, 17, 18, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 55, 56, 57, 58, 61, 63, 65, 67, 69, 71, 72, 75, 80, 83, 84, 85, 87, 91, 95],
   [0, 2, 3, 4, 7, 8, 10, 12, 14, 19, 20, 23, 27, 28, 30, 31, 33, 36, 38, 39, 40, 41, 43, 44, 46, 48, 51, 52, 53, 54, 55, 57, 64, 65, 66, 69, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 84, 86, 88, 89, 92],
   [1, 3, 4, 5, 8, 9, 11, 13, 15, 20, 21, 24, 28, 29, 31, 32, 34, 37, 39, 40, 41, 42, 44, 45, 47, 49, 52, 53, 54, 55, 56, 58, 65, 66, 67, 70, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 85, 87, 89, 90, 93],
   [2, 4, 5, 6, 9, 10, 12, 14, 16, 21, 22, 25, 29, 30, 32, 33, 35, 38, 40, 41, 42, 43, 45, 46, 48, 50, 53, 54, 55, 56, 57, 59, 66, 67, 68, 71, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 86, 88, 90, 91, 94],
   [3, 5, 6, 7, 10, 11, 13, 15, 17, 22, 23, 26, 30, 31, 33, 34, 36, 39, 41, 42, 43, 44, 46, 47, 49, 51, 54, 55, 56, 57, 58, 60, 67, 68, 69, 72, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 87, 89, 91, 92, 95],
   [0, 1, 4, 6, 14, 17, 20, 26, 27, 28, 29, 31, 35, 38, 39, 43, 44, 47, 48, 49, 53, 54, 57, 61, 62, 65, 71, 74, 76, 77, 79, 81, 84, 86, 88, 89, 90, 92, 93],
   [1, 2, 5, 7, 15, 18, 21, 27, 28, 29, 30, 32, 36, 39, 40, 44, 45, 48, 49, 50, 54, 55, 58, 62, 63, 66, 72, 75, 77, 78, 80, 82, 85, 87, 89, 90, 91, 93, 94],
   [2, 3, 6, 8, 16, 19, 22, 28, 29, 30, 31, 33, 37, 40, 41, 45, 46, 49, 50, 51, 55, 56, 59, 63, 64, 67, 73, 76, 78, 79, 81, 83, 86, 88, 90, 91, 92, 94, 95],
   [0, 1, 3, 4, 8, 9, 11, 12, 16, 18, 24, 26, 28, 30, 31, 37, 39, 40, 41, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 62, 64, 69, 70, 71, 73, 75, 78, 79, 84, 85, 87, 91, 92, 93, 95],
   [0, 2, 4, 5, 7, 8, 9, 10, 11, 13, 16, 18, 19, 20, 23, 24, 25, 26, 27, 28, 31, 34, 37, 39, 41, 45, 46, 47, 48, 49, 53, 60, 61, 62, 63, 68, 69, 72, 73, 75, 76, 77, 78, 79, 82, 86, 88, 89, 92, 93, 94],
   [1, 3, 5, 6, 8, 9, 10, 11, 12, 14, 17, 19, 20, 21, 24, 25, 26, 27, 28, 29, 32, 35, 38, 40, 42, 46, 47, 48, 49, 50, 54, 61, 62, 63, 64, 69, 70, 73, 74, 76, 77, 78, 79, 80, 83, 87, 89, 90, 93, 94, 95],
   [0, 1, 2, 4, 6, 8, 9, 10, 13, 15, 16, 17, 21, 22, 23, 24, 25, 27, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 47, 48, 51, 52, 53, 54, 56, 58, 59, 63, 64, 68, 69, 73, 79, 81, 82, 84, 85, 88, 89, 90, 91, 94, 95],
   [0, 2, 3, 5, 8, 9, 10, 12, 14, 20, 22, 25, 29, 31, 32, 33, 35, 40, 41, 43, 44, 45, 46, 48, 50, 56, 57, 58, 60, 62, 64, 68, 71, 73, 75, 77, 78, 83, 86, 90, 91, 92, 95],
   [0, 3, 4, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 28, 29, 30, 33, 36, 37, 38, 39, 40, 41, 44, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 61, 62, 63, 68, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 84, 85, 87, 89, 91, 92, 93],
   [1, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 25, 29, 30, 31, 34, 37, 38, 39, 40, 41, 42, 45, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 62, 63, 64, 69, 71, 72, 73, 74, 76, 77, 78, 80, 81, 83, 85, 86, 88, 90, 92, 93, 94],
   [2, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 26, 30, 31, 32, 35, 38, 39, 40, 41, 42, 43, 46, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 63, 64, 65, 70, 72, 73, 74, 75, 77, 78, 79, 81, 82, 84, 86, 87, 89, 91, 93, 94, 95],
   [0, 1, 3, 6, 8, 9, 10, 13, 15, 17, 19, 21, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 41, 43, 44, 45, 47, 52, 57, 60, 62, 64, 66, 68, 69, 70, 76, 77, 79, 83, 87, 88, 89, 90, 92, 94, 95],
   [0, 2, 4, 8, 9, 10, 12, 14, 17, 22, 23, 24, 26, 27, 30, 35, 40, 44, 46, 48, 49, 50, 52, 54, 55, 56, 59, 61, 62, 63, 67, 68, 73, 74, 75, 82, 84, 85, 88, 90, 91, 93, 95],
   [0, 3, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 25, 26, 27, 29, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 47, 51, 52, 54, 57, 58, 59, 60, 63, 64, 65, 70, 71, 73, 76, 77, 78, 80, 82, 83, 86, 91, 92, 94],
   [1, 4, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 21, 26, 27, 28, 30, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 48, 52, 53, 55, 58, 59, 60, 61, 64, 65, 66, 71, 72, 74, 77, 78, 79, 81, 83, 84, 87, 92, 93, 95],
   [0, 1, 2, 5, 8, 9, 10, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 31, 32, 33, 36, 37, 41, 43, 44, 45, 50, 52, 55, 58, 60, 61, 66, 67, 68, 69, 70, 71, 72, 74, 77, 79, 84, 88, 89, 93, 94],
   [1, 2, 3, 6, 9, 10, 11, 15, 16, 17, 20, 21, 23, 24, 25, 27, 28, 32, 33, 34, 37, 38, 42, 44, 45, 46, 51, 53, 56, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 75, 78, 80, 85, 89, 90, 94, 95],
   [0, 1, 2, 3, 4, 8, 10, 20, 21, 22, 23, 25, 32, 33, 35, 37, 40, 42, 43, 46, 47, 49, 50, 53, 55, 56, 57, 58, 59, 60, 63, 65, 72, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 89, 90, 91, 95],
   [0, 2, 3, 4, 5, 7, 8, 9, 12, 16, 17, 18, 20, 21, 22, 28, 29, 32, 33, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 55, 57, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 74, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 91, 92],
   [1, 3, 4, 5, 6, 8, 9, 10, 13, 17, 18, 19, 21, 22, 23, 29, 30, 33, 34, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 58, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 75, 76, 77, 80, 82, 84, 86, 87, 88, 90, 91, 92, 93],
   [2, 4, 5, 6, 7, 9, 10, 11, 14, 18, 19, 20, 22, 23, 24, 30, 31, 34, 35, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 59, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 76, 77, 78, 81, 83, 85, 87, 88, 89, 91, 92, 93, 94],
   [3, 5, 6, 7, 8, 10, 11, 12, 15, 19, 20, 21, 23, 24, 25, 31, 32, 35, 36, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 60, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 77, 78, 79, 82, 84, 86, 88, 89, 90, 92, 93, 94, 95],
   [0, 1, 4, 6, 9, 13, 17, 18, 21, 22, 23, 25, 28, 29, 33, 34, 36, 38, 39, 41, 42, 43, 44, 46, 47, 48, 50, 51, 54, 57, 58, 61, 62, 64, 66, 71, 72, 77, 79, 82, 83, 87, 90, 91, 93, 94, 95],
   [0, 2, 5, 8, 10, 11, 12, 14, 16, 17, 19, 20, 22, 28, 30, 32, 35, 38, 43, 44, 47, 48, 50, 51, 53, 54, 56, 63, 67, 68, 69, 70, 71, 72, 74, 75, 77, 82, 83, 84, 85, 88, 89, 91, 92, 94, 95],
   [0, 3, 6, 7, 8, 9, 13, 15, 16, 21, 24, 26, 28, 31, 32, 33, 34, 36, 37, 38, 40, 42, 44, 48, 50, 51, 53, 56, 57, 58, 59, 62, 64, 65, 72, 74, 76, 77, 80, 82, 83, 84, 86, 90, 92, 93, 95],
   [0, 4, 9, 10, 11, 12, 14, 18, 20, 22, 23, 24, 25, 26, 27, 28, 33, 35, 40, 41, 42, 43, 50, 51, 53, 55, 56, 57, 60, 62, 63, 66, 68, 69, 70, 71, 74, 80, 81, 82, 83, 84, 87, 89, 91, 93, 94],
   [1, 5, 10, 11, 12, 13, 15, 19, 21, 23, 24, 25, 26, 27, 28, 29, 34, 36, 41, 42, 43, 44, 51, 52, 54, 56, 57, 58, 61, 63, 64, 67, 69, 70, 71, 72, 75, 81, 82, 83, 84, 85, 88, 90, 92, 94, 95],
   [0, 1, 2, 6, 7, 8, 13, 14, 17, 18, 22, 23, 25, 27, 30, 32, 34, 35, 38, 39, 40, 43, 44, 49, 50, 54, 56, 57, 64, 69, 72, 74, 75, 76, 77, 78, 80, 83, 84, 86, 91, 93, 95],
   [0, 2, 3, 9, 11, 12, 14, 15, 16, 17, 19, 20, 29, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 44, 49, 51, 52, 53, 54, 56, 57, 59, 62, 68, 69, 71, 74, 76, 79, 80, 81, 82, 84, 87, 89, 92, 94],
   [1, 3, 4, 10, 12, 13, 15, 16, 17, 18, 20, 21, 30, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 50, 52, 53, 54, 55, 57, 58, 60, 63, 69, 70, 72, 75, 77, 80, 81, 82, 83, 85, 88, 90, 93, 95],
   [0, 1, 2, 4, 5, 7, 8, 12, 13, 14, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 35, 36, 42, 43, 44, 45, 46, 49, 50, 51, 52, 61, 62, 64, 65, 68, 69, 74, 75, 76, 77, 80, 81, 83, 84, 85, 86, 91, 94],
   [1, 2, 3, 5, 6, 8, 9, 13, 14, 15, 20, 21, 22, 23, 24, 25, 27, 29, 30, 32, 33, 34, 36, 37, 43, 44, 45, 46, 47, 50, 51, 52, 53, 62, 63, 65, 66, 69, 70, 75, 76, 77, 78, 81, 82, 84, 85, 86, 87, 92, 95],
   [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 25, 29, 30, 31, 32, 33, 35, 39, 40, 42, 44, 46, 47, 48, 49, 50, 51, 55, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 73, 74, 75, 76, 79, 80, 83, 86, 87, 88, 89, 93],
   [1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 26, 30, 31, 32, 33, 34, 36, 40, 41, 43, 45, 47, 48, 49, 50, 51, 52, 56, 57, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 74, 75, 76, 77, 80, 81, 84, 87, 88, 89, 90, 94],
   [2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 27, 31, 32, 33, 34, 35, 37, 41, 42, 44, 46, 48, 49, 50, 51, 52, 53, 57, 58, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 75, 76, 77, 78, 81, 82, 85, 88, 89, 90, 91, 95],
   [0, 1, 3, 4, 5, 6, 8, 9, 13, 14, 15, 16, 21, 25, 26, 29, 33, 35, 36, 37, 39, 40, 43, 47, 51, 55, 56, 61, 66, 67, 72, 73, 74, 75, 76, 79, 80, 83, 85, 86, 90, 91, 92],
   [1, 2, 4, 5, 6, 7, 9, 10, 14, 15, 16, 17, 22, 26, 27, 30, 34, 36, 37, 38, 40, 41, 44, 48, 52, 56, 57, 62, 67, 68, 73, 74, 75, 76, 77, 80, 81, 84, 86, 87, 91, 92, 93],
   [2, 3, 5, 6, 7, 8, 10, 11, 15, 16, 17, 18, 23, 27, 28, 31, 35, 37, 38, 39, 41, 42, 45, 49, 53, 57, 58, 63, 68, 69, 74, 75, 76, 77, 78, 81, 82, 85, 87, 88, 92, 93, 94],
   [3, 4, 6, 7, 8, 9, 11, 12, 16, 17, 18, 19, 24, 28, 29, 32, 36, 38, 39, 40, 42, 43, 46, 50, 54, 58, 59, 64, 69, 70, 75, 76, 77, 78, 79, 82, 83, 86, 88, 89, 93, 94, 95],
   [0, 1, 4, 5, 9, 10, 11, 13, 16, 19, 23, 24, 25, 26, 28, 30, 32, 33, 34, 38, 41, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 54, 56, 58, 60, 62, 68, 69, 73, 74, 75, 76, 79, 82, 83, 84, 85, 87, 90, 94, 95],
   [0, 2, 5, 6, 7, 8, 10, 14, 16, 18, 23, 25, 27, 28, 31, 32, 33, 35, 37, 38, 40, 43, 44, 46, 48, 49, 51, 56, 57, 58, 61, 62, 63, 65, 68, 71, 73, 76, 78, 82, 83, 84, 86, 88, 89, 91, 95],
   [0, 3, 6, 9, 12, 15, 16, 18, 19, 20, 23, 33, 36, 37, 40, 41, 42, 44, 47, 53, 54, 55, 56, 57, 63, 64, 65, 66, 68, 70, 71, 72, 73, 75, 78, 79, 80, 82, 83, 84, 87, 90, 92],
   [1, 4, 7, 10, 13, 16, 17, 19, 20, 21, 24, 34, 37, 38, 41, 42, 43, 45, 48, 54, 55, 56, 57, 58, 64, 65, 66, 67, 69, 71, 72, 73, 74, 76, 79, 80, 81, 83, 84, 85, 88, 91, 93],
   [2, 5, 8, 11, 14, 17, 18, 20, 21, 22, 25, 35, 38, 39, 42, 43, 44, 46, 49, 55, 56, 57, 58, 59, 65, 66, 67, 68, 70, 72, 73, 74, 75, 77, 80, 81, 82, 84, 85, 86, 89, 92, 94],
   [3, 6, 9, 12, 15, 18, 19, 21, 22, 23, 26, 36, 39, 40, 43, 44, 45, 47, 50, 56, 57, 58, 59, 60, 66, 67, 68, 69, 71, 73, 74, 75, 76, 78, 81, 82, 83, 85, 86, 87, 90, 93, 95],
   [0, 1, 4, 8, 10, 11, 12, 13, 17, 18, 19, 22, 26, 27, 28, 29, 32, 34, 38, 39, 41, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 65, 67, 71, 72, 73, 76, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 91, 94],
   [1, 2, 5, 9, 11, 12, 13, 14, 18, 19, 20, 23, 27, 28, 29, 30, 33, 35, 39, 40, 42, 43, 45, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 66, 68, 72, 73, 74, 77, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 92, 95],
   [0, 1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 26, 30, 31, 32, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 51, 57, 63, 64, 65, 67, 68, 70, 71, 77, 81, 86, 87, 88, 90, 91, 93],
   [1, 2, 3, 4, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 31, 32, 33, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 52, 58, 64, 65, 66, 68, 69, 71, 72, 78, 82, 87, 88, 89, 91, 92, 94],
   [2, 3, 4, 5, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 32, 33, 34, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50, 51, 53, 59, 65, 66, 67, 69, 70, 72, 73, 79, 83, 88, 89, 90, 92, 93, 95],
   [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 19, 21, 22, 23, 28, 32, 33, 35, 37, 38, 41, 44, 46, 47, 48, 50, 51, 53, 55, 56, 58, 59, 60, 62, 65, 66, 67, 69, 75, 77, 78, 82, 84, 85, 90, 91, 93, 94],
   [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 20, 22, 23, 24, 29, 33, 34, 36, 38, 39, 42, 45, 47, 48, 49, 51, 52, 54, 56, 57, 59, 60, 61, 63, 66, 67, 68, 70, 76, 78, 79, 83, 85, 86, 91, 92, 94, 95],
   [0, 1, 2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 20, 21, 25, 26, 28, 29, 30, 32, 35, 38, 42, 43, 45, 46, 48, 54, 56, 57, 59, 60, 61, 64, 65, 67, 70, 73, 74, 75, 78, 79, 82, 84, 85, 86, 87, 89, 92, 93, 95],
   [0, 2, 3, 4, 6, 8, 10, 12, 15, 17, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 40, 42, 43, 44, 45, 46, 47, 50, 52, 53, 54, 56, 57, 59, 60, 61, 66, 69, 70, 73, 76, 77, 78, 79, 82, 83, 86, 87, 88, 89, 90, 93, 94],
   [1, 3, 4, 5, 7, 9, 11, 13, 16, 18, 20, 21, 22, 23, 24, 25, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 51, 53, 54, 55, 57, 58, 60, 61, 62, 67, 70, 71, 74, 77, 78, 79, 80, 83, 84, 87, 88, 89, 90, 91, 94, 95],
   [0, 1, 2, 4, 5, 6, 7, 10, 11, 14, 16, 18, 19, 20, 21, 22, 25, 28, 30, 33, 35, 36, 37, 44, 46, 47, 48, 50, 53, 61, 63, 65, 69, 70, 72, 73, 74, 77, 79, 81, 82, 84, 88, 90, 91, 92, 95],
   [0, 2, 3, 5, 6, 15, 16, 18, 19, 21, 22, 24, 28, 31, 32, 36, 39, 40, 42, 47, 48, 50, 51, 52, 53, 55, 56, 58, 59, 64, 65, 66, 68, 69, 77, 83, 91, 92, 93],
   [1, 3, 4, 6, 7, 16, 17, 19, 20, 22, 23, 25, 29, 32, 33, 37, 40, 41, 43, 48, 49, 51, 52, 53, 54, 56, 57, 59, 60, 65, 66, 67, 69, 70, 78, 84, 92, 93, 94],
   [2, 4, 5, 7, 8, 17, 18, 20, 21, 23, 24, 26, 30, 33, 34, 38, 41, 42, 44, 49, 50, 52, 53, 54, 55, 57, 58, 60, 61, 66, 67, 68, 70, 71, 79, 85, 93, 94, 95],
   [0, 1, 3, 5, 6, 7, 9, 11, 12, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 35, 37, 38, 40, 43, 49, 51, 52, 61, 65, 67, 70, 72, 73, 74, 75, 77, 78, 82, 85, 86, 89, 94, 95],
   [0, 2, 4, 6, 10, 11, 13, 16, 21, 22, 27, 30, 33, 34, 36, 37, 40, 41, 42, 44, 45, 49, 54, 55, 56, 58, 59, 65, 66, 69, 70, 76, 77, 79, 80, 82, 83, 85, 86, 87, 89, 90, 95],
   [0, 3, 5, 8, 14, 16, 18, 20, 22, 24, 26, 29, 31, 32, 35, 39, 40, 41, 43, 46, 49, 52, 53, 54, 57, 58, 60, 62, 65, 66, 67, 68, 69, 73, 74, 75, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91],
   [1, 4, 6, 9, 15, 17, 19, 21, 23, 25, 27, 30, 32, 33, 36, 40, 41, 42, 44, 47, 50, 53, 54, 55, 58, 59, 61, 63, 66, 67, 68, 69, 70, 74, 75, 76, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92],
   [2, 5, 7, 10, 16, 18, 20, 22, 24, 26, 28, 31, 33, 34, 37, 41, 42, 43, 45, 48, 51, 54, 55, 56, 59, 60, 62, 64, 67, 68, 69, 70, 71, 75, 76, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93],
   [3, 6, 8, 11, 17, 19, 21, 23, 25, 27, 29, 32, 34, 35, 38, 42, 43, 44, 46, 49, 52, 55, 56, 57, 60, 61, 63, 65, 68, 69, 70, 71, 72, 76, 77, 78, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94],
   [4, 7, 9, 12, 18, 20, 22, 24, 26, 28, 30, 33, 35, 36, 39, 43, 44, 45, 47, 50, 53, 56, 57, 58, 61, 62, 64, 66, 69, 70, 71, 72, 73, 77, 78, 79, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95],
   [0, 1, 5, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 31, 32, 36, 38, 39, 42, 44, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 63, 67, 68, 69, 72, 75, 77, 79, 82, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95],
   [0, 2, 6, 7, 13, 14, 16, 19, 21, 22, 23, 24, 25, 27, 33, 34, 38, 42, 43, 47, 51, 55, 57, 59, 62, 64, 65, 71, 74, 75, 76, 77, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94, 95],
   [0, 3, 11, 12, 14, 15, 16, 18, 22, 25, 29, 32, 35, 37, 38, 40, 42, 43, 44, 45, 48, 49, 50, 53, 54, 55, 59, 60, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 76, 80, 82, 83, 84, 85, 86, 87, 88, 92, 93, 94, 95],
   [0, 4, 7, 8, 11, 13, 15, 18, 19, 20, 24, 28, 29, 30, 32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 46, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 72, 78, 80, 81, 82, 83, 84, 86, 87, 88, 93, 94, 95],
   [0, 5, 7, 9, 11, 14, 17, 18, 19, 21, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 39, 40, 41, 43, 44, 47, 49, 50, 55, 56, 58, 60, 61, 63, 64, 66, 70, 71, 74, 75, 77, 78, 79, 80, 81, 83, 84, 87, 88, 94, 95],
   [0, 6, 7, 10, 11, 15, 16, 17, 19, 22, 23, 25, 27, 28, 31, 33, 36, 37, 38, 39, 41, 44, 48, 49, 51, 52, 53, 54, 55, 57, 58, 61, 64, 67, 68, 69, 70, 72, 73, 74, 76, 77, 79, 81, 84, 88, 95]]

/-- For each generator: the generators whose sum is its image under `swapP 191`. -/
def swapCert191 : List (List ℕ) :=
  [[7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [6, 7, 10, 11, 15, 16, 17, 19, 22, 23, 25, 27, 28, 31, 33, 36, 37, 38, 39, 41, 44, 48, 49, 51, 52, 53, 54, 55, 57, 58, 61, 64, 67, 68, 69, 70, 72, 73, 74, 76, 77, 79, 81, 84, 88, 95],
   [0, 95],
   [3, 4, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 24, 28, 29, 30, 33, 36, 37, 38, 39, 40, 41, 44, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 61, 62, 63, 68, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 84, 85, 87, 89, 91, 92, 93],
   [3, 6, 7, 8, 9, 13, 15, 16, 21, 24, 26, 28, 31, 32, 33, 34, 36, 37, 38, 40, 42, 44, 48, 50, 51, 53, 56, 57, 58, 59, 62, 64, 65, 72, 74, 76, 77, 80, 82, 83, 84, 86, 90, 92, 93, 95],
   [0, 38],
   [2, 5, 6, 7, 8, 10, 14, 16, 18, 23, 25, 27, 28, 31, 32, 33, 35, 37, 38, 40, 43, 44, 46, 48, 49, 51, 56, 57, 58, 61, 62, 63, 65, 68, 71, 73, 76, 78, 82, 83, 84, 86, 88, 89, 91, 95],
   [2, 3, 6, 9, 10, 11, 13, 14, 16, 17, 18, 21, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 40, 41, 43, 45, 47, 54, 57, 59, 62, 64, 66, 68, 69, 71, 74, 76, 79, 82, 83, 89, 92, 94, 95],
   [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 31, 32, 33, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 52, 58, 64, 65, 66, 68, 69, 71, 72, 78, 82, 87, 88, 89, 91, 92, 94],
   [0, 3, 4, 14, 15, 17, 18, 19, 20, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 49, 50, 53, 56, 57, 58, 60, 61, 63, 64, 66, 69, 71, 73, 74, 75, 76, 77, 79, 84, 87, 90, 95],
   [0, 19],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 52, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [2, 3, 5, 6, 15, 16, 18, 19, 21, 22, 24, 28, 31, 32, 36, 39, 40, 42, 47, 48, 50, 51, 52, 53, 55, 56, 58, 59, 64, 65, 66, 68, 69, 77, 83, 91, 92, 93],
   [0, 44],
   [1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 31, 32, 33, 35, 37, 38, 40, 41, 43, 44, 48, 52, 55, 58, 64, 65, 66, 68, 69, 73, 77, 79, 81, 83, 85, 86, 87, 89, 90, 91, 93, 94],
   [0, 3, 5, 6, 7, 8, 10, 11, 12, 15, 19, 20, 21, 23, 24, 25, 31, 32, 35, 36, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 60, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 77, 78, 79, 82, 84, 86, 88, 89, 90, 92, 93, 94, 95],
   [2, 4, 6, 10, 11, 13, 16, 21, 22, 27, 30, 33, 34, 36, 37, 40, 41, 42, 44, 45, 49, 54, 55, 56, 58, 59, 65, 66, 69, 70, 76, 77, 79, 80, 82, 83, 85, 86, 87, 89, 90, 95],
   [1, 2, 6, 7, 8, 13, 14, 17, 18, 22, 23, 25, 27, 30, 32, 34, 35, 38, 39, 40, 43, 44, 49, 50, 54, 56, 57, 64, 69, 72, 74, 75, 76, 77, 78, 80, 83, 84, 86, 91, 93, 95],
   [0, 53],
   [7, 10, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 2, 3, 13, 14, 16, 17, 18, 19, 21, 22, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 48, 49, 52, 55, 56, 57, 59, 60, 62, 63, 65, 68, 70, 72, 73, 74, 75, 76, 78, 83, 86, 89, 94],
   [4, 5, 7, 12, 15, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 34, 35, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 59, 60, 64, 66, 68, 69, 70, 72, 74, 76, 77, 81, 83, 86, 90, 91, 92, 94, 95],
   [7, 11, 16, 18, 19, 23, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 83],
   [0, 3, 6, 8, 11, 17, 19, 21, 23, 25, 27, 29, 32, 34, 35, 38, 42, 43, 44, 46, 49, 52, 55, 56, 57, 60, 61, 63, 65, 68, 69, 70, 71, 72, 76, 77, 78, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94],
   [0, 84],
   [0, 22],
   [0, 3, 4, 10, 11, 14, 15, 19, 20, 21, 23, 26, 27, 29, 31, 32, 35, 37, 40, 41, 42, 43, 45, 48, 52, 53, 55, 56, 57, 58, 59, 61, 62, 65, 68, 71, 72, 73, 74, 76, 77, 78, 80, 81, 83, 85, 88, 92],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 70],
   [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 18, 19, 21, 23, 25, 27, 30, 31, 33, 34, 37, 38, 39, 41, 43, 45, 46, 48, 50, 53, 56, 58, 61, 62, 63, 64, 66, 67, 68, 70, 72, 74, 78, 80, 82, 84, 85, 86, 89, 93, 94, 95],
   [1, 5, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 31, 32, 36, 38, 39, 42, 44, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 63, 67, 68, 69, 72, 75, 77, 79, 82, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 81, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 73],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 60, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [1, 3, 4, 8, 9, 11, 12, 16, 18, 24, 26, 28, 30, 31, 37, 39, 40, 41, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 62, 64, 69, 70, 71, 73, 75, 78, 79, 84, 85, 87, 91, 92, 93, 95],
   [0, 3, 6, 7, 9, 11, 12, 15, 20, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 42, 44, 45, 46, 48, 50, 51, 54, 56, 57, 58, 62, 65, 66, 71, 72, 76, 80, 87, 89, 91, 93, 94, 95],
   [5, 7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [2, 5, 8, 10, 11, 12, 14, 16, 17, 19, 20, 22, 28, 30, 32, 35, 38, 43, 44, 47, 48, 50, 51, 53, 54, 56, 63, 67, 68, 69, 70, 71, 72, 74, 75, 77, 82, 83, 84, 85, 88, 89, 91, 92, 94, 95],
   [0, 1, 3, 4, 10, 12, 13, 15, 16, 17, 18, 20, 21, 30, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 50, 52, 53, 54, 55, 57, 58, 60, 63, 69, 70, 72, 75, 77, 80, 81, 82, 83, 85, 88, 90, 93, 95],
   [2, 4, 5, 8, 11, 16, 17, 19, 20, 21, 24, 27, 29, 31, 33, 35, 36, 40, 42, 44, 45, 46, 47, 48, 49, 51, 52, 54, 57, 60, 61, 62, 63, 64, 66, 67, 71, 73, 75, 76, 78, 82, 83, 84, 85, 89, 90, 91, 92],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 25, 29, 30, 31, 32, 33, 35, 39, 40, 42, 44, 46, 47, 48, 49, 50, 51, 55, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 73, 74, 75, 76, 79, 80, 83, 86, 87, 88, 89, 93],
   [7, 11, 13, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [1, 2, 4, 5, 6, 7, 10, 11, 14, 16, 18, 19, 20, 21, 22, 25, 28, 30, 33, 35, 36, 37, 44, 46, 47, 48, 50, 53, 61, 63, 65, 69, 70, 72, 73, 74, 77, 79, 81, 82, 84, 88, 90, 91, 92, 95],
   [2, 3, 4, 5, 7, 8, 9, 12, 16, 17, 18, 20, 21, 22, 28, 29, 32, 33, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 55, 57, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 74, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 91, 92],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 65, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [3, 11, 12, 14, 15, 16, 18, 22, 25, 29, 32, 35, 37, 38, 40, 42, 43, 44, 45, 48, 49, 50, 53, 54, 55, 59, 60, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 76, 80, 82, 83, 84, 85, 86, 87, 88, 92, 93, 94, 95],
   [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 26, 30, 31, 32, 33, 34, 36, 40, 41, 43, 45, 47, 48, 49, 50, 51, 52, 56, 57, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 74, 75, 76, 77, 80, 81, 84, 87, 88, 89, 90, 94],
   [0, 42],
   [0, 1, 3, 4, 6, 7, 16, 17, 19, 20, 22, 23, 25, 29, 32, 33, 37, 40, 41, 43, 48, 49, 51, 52, 53, 54, 56, 57, 59, 60, 65, 66, 67, 69, 70, 78, 84, 92, 93, 94],
   [0, 11],
   [7, 11, 16, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 1, 5, 10, 11, 12, 13, 15, 19, 21, 23, 24, 25, 26, 27, 28, 29, 34, 36, 41, 42, 43, 44, 51, 52, 54, 56, 57, 58, 61, 63, 64, 67, 69, 70, 71, 72, 75, 81, 82, 83, 84, 85, 88, 90, 92, 94, 95],
   [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 29, 31, 32, 33, 35, 37, 42, 43, 46, 50, 52, 54, 55, 56, 59, 62, 69, 70, 75, 76, 78, 81, 83, 85, 88, 92, 93],
   [1, 4, 6, 7, 8, 9, 10, 13, 14, 17, 19, 21, 23, 28, 29, 31, 32, 33, 34, 36, 37, 39, 42, 43, 45, 46, 47, 50, 51, 52, 59, 60, 61, 62, 63, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 81, 82, 87, 89, 90, 91, 94],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 67, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [1, 2, 3, 6, 7, 9, 10, 15, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 40, 41, 42, 44, 47, 48, 50, 55, 56, 58, 59, 61, 63, 64, 67, 69, 71, 72, 76, 79, 80, 82, 83, 84, 85, 91, 92, 93],
   [2, 4, 5, 7, 8, 9, 10, 11, 13, 16, 18, 19, 20, 23, 24, 25, 26, 27, 28, 31, 34, 37, 39, 41, 45, 46, 47, 48, 49, 53, 60, 61, 62, 63, 68, 69, 72, 73, 75, 76, 77, 78, 79, 82, 86, 88, 89, 92, 93, 94],
   [0, 35],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 72, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 77, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [1, 2, 7, 8, 9, 11, 12, 13, 16, 17, 21, 23, 24, 25, 26, 31, 33, 34, 36, 39, 43, 45, 47, 48, 54, 56, 57, 58, 59, 60, 62, 64, 66, 68, 69, 71, 72, 73, 74, 81, 82, 84, 86, 89, 91, 92, 93, 94, 95],
   [4, 7, 8, 11, 13, 15, 18, 19, 20, 24, 28, 29, 30, 32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 46, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 72, 78, 80, 81, 82, 83, 84, 86, 87, 88, 93, 94, 95],
   [0, 47],
   [0, 1, 2, 3, 4, 7, 8, 10, 11, 16, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 41, 42, 43, 45, 48, 49, 51, 56, 57, 59, 60, 62, 64, 65, 68, 70, 72, 73, 77, 80, 81, 83, 84, 85, 86, 92, 93, 94],
   [0, 57],
   [3, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 25, 26, 27, 29, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 47, 51, 52, 54, 57, 58, 59, 60, 63, 64, 65, 70, 71, 73, 76, 77, 78, 80, 82, 83, 86, 91, 92, 94],
   [0, 1, 2, 4, 5, 6, 7, 9, 10, 14, 15, 16, 17, 22, 26, 27, 30, 34, 36, 37, 38, 40, 41, 44, 48, 52, 56, 57, 62, 67, 68, 73, 74, 75, 76, 77, 80, 81, 84, 86, 87, 91, 92, 93],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 61],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 80, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 28],
   [2, 3, 7, 9, 10, 11, 13, 14, 16, 20, 22, 23, 25, 27, 28, 29, 35, 38, 39, 42, 44, 45, 46, 48, 50, 52, 53, 54, 56, 57, 60, 61, 62, 63, 67, 68, 71, 72, 77, 78, 80, 83, 87, 89, 90, 92, 93, 94, 95],
   [0, 62],
   [0, 71],
   [0, 29],
   [0, 74],
   [0, 33],
   [4, 9, 11, 12, 16, 19, 20, 22, 23, 24, 27, 28, 29, 31, 33, 34, 38, 39, 40, 41, 43, 44, 46, 48, 51, 55, 56, 57, 61, 63, 66, 68, 69, 71, 72, 75, 76, 77, 82, 83, 84, 85, 86, 87, 88],
   [7, 11, 16, 18, 19, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [7, 11, 16, 18, 19, 23, 25, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95],
   [0, 2, 5, 7, 10, 16, 18, 20, 22, 24, 26, 28, 31, 33, 34, 37, 41, 42, 43, 45, 48, 51, 54, 55, 56, 59, 60, 62, 64, 67, 68, 69, 70, 71, 75, 76, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93],
   [1, 2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 20, 21, 25, 26, 28, 29, 30, 32, 35, 38, 42, 43, 45, 46, 48, 54, 56, 57, 59, 60, 61, 64, 65, 67, 70, 73, 74, 75, 78, 79, 82, 84, 85, 86, 87, 89, 92, 93, 95],
   [7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 91, 92, 93, 94, 95],
   [6, 11, 13, 14, 16, 17, 19, 22, 24, 27, 31, 32, 36, 41, 43, 44, 47, 50, 53, 56, 59, 60, 61, 63, 65, 70, 71, 73, 74, 77, 78, 80, 81, 82, 86, 88, 89, 90, 92, 93, 94],
   [0, 1, 7, 12, 14, 15, 17, 18, 20, 23, 25, 28, 32, 33, 37, 42, 44, 45, 48, 51, 54, 57, 60, 61, 62, 64, 66, 71, 72, 74, 75, 78, 79, 81, 82, 83, 87, 89, 90, 91, 93, 94, 95],
   [0, 87],
   [1, 2, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 22, 24, 26, 27, 30, 31, 33, 35, 39, 40, 41, 42, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 73, 75, 82, 84, 85, 86, 89, 90, 93],
   [1, 4, 8, 10, 11, 12, 13, 17, 18, 19, 22, 26, 27, 28, 29, 32, 34, 38, 39, 41, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 65, 67, 71, 72, 73, 76, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 91, 94],
   [0, 2, 3, 4, 8, 10, 11, 12, 14, 16, 18, 20, 26, 28, 29, 33, 34, 35, 39, 43, 44, 45, 47, 50, 52, 54, 57, 58, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 77, 79, 80, 81, 83, 86, 88, 90, 91, 93, 94, 95],
   [1, 4, 5, 8, 9, 10, 13, 14, 17, 21, 22, 23, 25, 26, 27, 35, 36, 37, 39, 42, 46, 50, 52, 54, 56, 57, 68, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 84, 85, 86, 88, 89, 91, 95],
   [2, 7, 11, 16, 18, 19, 23, 26, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 45, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 64, 68, 70, 73, 75, 76, 78, 79, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95]]

/-- Two information sets: `infoS191` and its complement `infoT191`. -/
def infoS191 : ℕ := 6277101735386680763835789423128438253588091106870490562560

def infoT191 : ℕ := 79228162514264337593543950335

set_option maxRecDepth 100000 in
/-- For each coordinate `i`: the generators whose sum meets the information set of `i` in `i` alone. -/
def dualCert191 : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 18, 19, 20, 24, 27, 32, 35, 39, 42, 46, 47, 48, 49, 50, 51, 53, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 73, 74, 75, 76, 79, 80, 82, 85, 88, 89, 91, 95],
   [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 29, 32, 33, 34, 36, 37, 38, 39, 42, 43, 45, 47, 48, 51, 53, 55, 56, 58, 60, 63, 64, 66, 67, 69, 71, 73, 76, 78, 81, 82, 83, 85, 86, 90, 92],
   [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 30, 33, 34, 35, 37, 38, 39, 40, 43, 44, 46, 48, 49, 52, 54, 56, 57, 59, 61, 64, 65, 67, 68, 70, 72, 74, 77, 79, 82, 83, 84, 86, 87, 91, 93],
   [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 18, 19, 20, 21, 23, 25, 26, 27, 28, 31, 34, 35, 36, 38, 39, 40, 41, 44, 45, 47, 49, 50, 53, 55, 57, 58, 60, 62, 65, 66, 68, 69, 71, 73, 75, 78, 80, 83, 84, 85, 87, 88, 92, 94],
   [3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 19, 20, 21, 22, 24, 26, 27, 28, 29, 32, 35, 36, 37, 39, 40, 41, 42, 45, 46, 48, 50, 51, 54, 56, 58, 59, 61, 63, 66, 67, 69, 70, 72, 74, 76, 79, 81, 84, 85, 86, 88, 89, 93, 95],
   [0, 1, 4, 5, 6, 9, 10, 11, 13, 14, 16, 17, 21, 22, 24, 25, 26, 27, 30, 32, 33, 34, 36, 39, 41, 43, 45, 46, 47, 50, 51, 53, 54, 56, 57, 58, 60, 64, 65, 67, 69, 74, 78, 86, 87, 90, 94],
   [1, 2, 5, 6, 7, 10, 11, 12, 14, 15, 17, 18, 22, 23, 25, 26, 27, 28, 31, 33, 34, 35, 37, 40, 42, 44, 46, 47, 48, 51, 52, 54, 55, 57, 58, 59, 61, 65, 66, 68, 70, 75, 79, 87, 88, 91, 95],
   [0, 4, 5, 8, 9, 10, 11, 15, 17, 18, 24, 32, 36, 37, 40, 41, 43, 46, 49, 51, 53, 54, 58, 59, 60, 61, 62, 63, 64, 68, 69, 70, 77, 78, 79, 80, 89, 91, 92, 95],
   [0, 5, 6, 7, 8, 9, 10, 17, 19, 20, 23, 24, 25, 26, 28, 29, 32, 33, 34, 39, 40, 41, 44, 45, 47, 49, 53, 56, 58, 60, 61, 63, 64, 68, 73, 74, 75, 77, 79, 81, 82, 85, 89, 90, 92, 93],
   [1, 6, 7, 8, 9, 10, 11, 18, 20, 21, 24, 25, 26, 27, 29, 30, 33, 34, 35, 40, 41, 42, 45, 46, 48, 50, 54, 57, 59, 61, 62, 64, 65, 69, 74, 75, 76, 78, 80, 82, 83, 86, 90, 91, 93, 94],
   [2, 7, 8, 9, 10, 11, 12, 19, 21, 22, 25, 26, 27, 28, 30, 31, 34, 35, 36, 41, 42, 43, 46, 47, 49, 51, 55, 58, 60, 62, 63, 65, 66, 70, 75, 76, 77, 79, 81, 83, 84, 87, 91, 92, 94, 95],
   [0, 2, 4, 5, 6, 7, 8, 11, 16, 17, 19, 20, 22, 31, 32, 34, 36, 38, 40, 42, 43, 44, 45, 46, 50, 51, 54, 55, 59, 68, 70, 79, 80, 82, 84, 85, 91, 92, 93],
   [1, 3, 5, 6, 7, 8, 9, 12, 17, 18, 20, 21, 23, 32, 33, 35, 37, 39, 41, 43, 44, 45, 46, 47, 51, 52, 55, 56, 60, 69, 71, 80, 81, 83, 85, 86, 92, 93, 94],
   [2, 4, 6, 7, 8, 9, 10, 13, 18, 19, 21, 22, 24, 33, 34, 36, 38, 40, 42, 44, 45, 46, 47, 48, 52, 53, 56, 57, 61, 70, 72, 81, 82, 84, 86, 87, 93, 94, 95],
   [0, 2, 4, 6, 8, 11, 12, 13, 14, 16, 17, 20, 22, 25, 26, 27, 28, 29, 38, 39, 40, 41, 43, 49, 51, 52, 53, 55, 56, 57, 58, 61, 62, 63, 64, 66, 67, 68, 70, 73, 76, 77, 78, 79, 82, 83, 85, 87, 91, 94],
   [1, 3, 5, 7, 9, 12, 13, 14, 15, 17, 18, 21, 23, 26, 27, 28, 29, 30, 39, 40, 41, 42, 44, 50, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 65, 67, 68, 69, 71, 74, 77, 78, 79, 80, 83, 84, 86, 88, 92, 95],
   [0, 3, 5, 7, 8, 9, 12, 14, 15, 17, 18, 22, 23, 24, 26, 30, 31, 34, 35, 37, 38, 41, 42, 43, 46, 47, 48, 52, 53, 56, 57, 58, 59, 60, 61, 65, 67, 69, 71, 72, 75, 76, 77, 80, 81, 84, 85, 87, 88, 89, 91, 93, 95],
   [0, 4, 6, 7, 9, 10, 11, 12, 13, 15, 17, 19, 20, 25, 26, 27, 28, 29, 31, 34, 35, 36, 37, 40, 43, 44, 45, 47, 48, 50, 52, 55, 56, 57, 60, 61, 65, 66, 69, 71, 72, 74, 75, 76, 80, 81, 86, 88, 90, 92, 94],
   [2, 3, 4, 6, 7, 9, 12, 14, 16, 19, 21, 24, 26, 28, 29, 30, 36, 37, 38, 39, 41, 42, 44, 45, 47, 50, 56, 57, 59, 63, 64, 65, 69, 70, 72, 74, 77, 79, 80, 81, 85, 87, 88, 93],
   [1, 2, 6, 7, 9, 11, 15, 17, 18, 19, 22, 24, 25, 29, 30, 31, 32, 35, 37, 38, 40, 43, 45, 47, 49, 50, 53, 57, 59, 60, 61, 62, 63, 67, 69, 70, 71, 74, 76, 78, 79, 81, 85, 86, 91, 94, 95],
   [0, 1, 2, 3, 10, 11, 17, 19, 24, 25, 28, 29, 30, 31, 33, 34, 36, 37, 40, 41, 42, 44, 45, 46, 48, 49, 51, 52, 53, 55, 56, 59, 60, 61, 63, 64, 65, 69, 72, 73, 74, 78, 79, 85, 86, 87, 89, 92, 95],
   [0, 1, 5, 6, 7, 9, 10, 11, 13, 16, 17, 18, 19, 20, 23, 25, 27, 28, 30, 31, 32, 40, 41, 42, 43, 48, 49, 50, 51, 53, 55, 57, 60, 62, 63, 65, 67, 68, 71, 73, 74, 75, 76, 77, 78, 80, 86, 87, 90, 91, 93, 95],
   [0, 1, 3, 4, 5, 8, 9, 11, 13, 14, 16, 18, 20, 21, 23, 24, 27, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 55, 58, 67, 69, 70, 71, 72, 74, 75, 81, 87, 92, 94, 95],
   [0, 1, 3, 7, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 36, 37, 39, 40, 41, 42, 43, 44, 49, 50, 52, 54, 55, 59, 61, 63, 64, 66, 67, 72, 73, 75, 77, 78, 79, 82, 91, 93],
   [1, 2, 4, 8, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 37, 38, 40, 41, 42, 43, 44, 45, 50, 51, 53, 55, 56, 60, 62, 64, 65, 67, 68, 73, 74, 76, 78, 79, 80, 83, 92, 94],
   [1, 4, 6, 8, 10, 11, 13, 15, 16, 17, 19, 20, 23, 25, 26, 28, 29, 31, 32, 34, 38, 41, 43, 44, 45, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 62, 64, 67, 68, 73, 76, 77, 81, 82, 84, 85, 88, 89, 91, 93],
   [1, 3, 4, 6, 7, 8, 10, 12, 13, 14, 16, 17, 19, 21, 26, 29, 30, 33, 44, 45, 47, 54, 55, 57, 60, 61, 62, 64, 66, 67, 68, 73, 75, 76, 77, 78, 79, 80, 83, 86, 88, 90, 91, 92, 94, 95],
   [0, 3, 6, 8, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23, 26, 28, 29, 30, 31, 35, 37, 38, 40, 47, 51, 52, 54, 58, 62, 64, 65, 66, 69, 70, 71, 74, 80, 81, 84, 87, 88, 89, 92, 93],
   [2, 3, 5, 6, 7, 8, 10, 12, 15, 16, 17, 18, 21, 23, 29, 30, 31, 35, 36, 38, 41, 42, 46, 47, 49, 50, 51, 52, 55, 58, 61, 62, 64, 69, 70, 71, 72, 73, 74, 76, 79, 80, 81, 90, 91, 93, 94, 95],
   [0, 1, 3, 4, 6, 9, 12, 13, 19, 20, 22, 23, 26, 28, 29, 30, 31, 34, 36, 38, 40, 43, 45, 47, 48, 49, 51, 54, 55, 58, 63, 68, 69, 72, 78, 81, 85, 89, 91, 92, 94, 95],
   [0, 2, 4, 5, 8, 10, 11, 12, 13, 14, 16, 17, 18, 21, 26, 27, 28, 30, 31, 34, 35, 38, 40, 41, 42, 44, 45, 46, 48, 53, 54, 58, 62, 64, 65, 68, 71, 74, 75, 77, 78, 79, 80, 85, 86, 89, 90, 92, 93, 95],
   [0, 1, 2, 4, 7, 10, 11, 14, 15, 16, 18, 22, 23, 26, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 48, 49, 51, 52, 56, 59, 61, 64, 65, 67, 68, 69, 70, 71, 72, 75, 77, 80, 81, 86, 87, 88, 90, 93, 94, 95],
   [0, 2, 3, 5, 7, 15, 18, 19, 20, 26, 27, 28, 29, 33, 34, 35, 41, 43, 44, 45, 54, 55, 56, 57, 58, 59, 60, 66, 72, 74, 75, 76, 77, 80, 81, 85, 87, 88, 91, 94, 95],
   [0, 3, 4, 6, 7, 11, 12, 17, 18, 19, 21, 23, 24, 26, 27, 30, 32, 35, 36, 37, 38, 39, 40, 44, 46, 49, 50, 52, 53, 54, 57, 60, 61, 62, 65, 67, 68, 69, 70, 71, 74, 76, 80, 81, 85, 86, 88, 92, 95],
   [0, 1, 2, 3, 6, 8, 9, 10, 16, 17, 18, 20, 22, 23, 24, 25, 26, 29, 31, 33, 34, 35, 36, 39, 41, 46, 48, 50, 52, 53, 56, 58, 62, 64, 67, 69, 72, 75, 76, 78, 79, 81, 82, 86, 87, 88, 89, 91, 93, 95],
   [0, 2, 3, 4, 8, 9, 10, 12, 16, 19, 20, 21, 25, 27, 28, 29, 30, 35, 36, 38, 39, 45, 47, 50, 51, 52, 55, 56, 57, 58, 62, 63, 69, 71, 74, 75, 76, 78, 79, 83, 85, 87, 88, 90, 92, 94],
   [1, 3, 4, 5, 9, 10, 11, 13, 17, 20, 21, 22, 26, 28, 29, 30, 31, 36, 37, 39, 40, 46, 48, 51, 52, 53, 56, 57, 58, 59, 63, 64, 70, 72, 75, 76, 77, 79, 80, 84, 86, 88, 89, 91, 93, 95],
   [0, 3, 7, 9, 11, 13, 14, 16, 17, 18, 19, 21, 22, 26, 28, 30, 31, 32, 34, 35, 41, 45, 46, 48, 49, 51, 53, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 70, 73, 79, 80, 81, 85, 87, 88, 89, 90, 91, 92, 94, 95],
   [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 20, 22, 26, 28, 31, 32, 33, 34, 36, 37, 38, 40, 42, 45, 48, 49, 50, 51, 55, 57, 58, 59, 60, 62, 63, 69, 70, 74, 76, 77, 78, 79, 80, 81, 82, 86, 89, 90, 92, 93],
   [1, 2, 3, 4, 6, 7, 8, 9, 10, 14, 15, 16, 17, 19, 21, 23, 27, 29, 32, 33, 34, 35, 37, 38, 39, 41, 43, 46, 49, 50, 51, 52, 56, 58, 59, 60, 61, 63, 64, 70, 71, 75, 77, 78, 79, 80, 81, 82, 83, 87, 90, 91, 93, 94],
   [1, 6, 7, 13, 15, 16, 17, 19, 22, 27, 28, 30, 32, 33, 34, 36, 38, 40, 44, 46, 48, 49, 52, 57, 58, 60, 63, 66, 67, 69, 71, 72, 73, 74, 75, 78, 81, 83, 84, 85, 89, 92, 94],
   [1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 19, 23, 24, 27, 28, 29, 31, 32, 33, 34, 37, 41, 42, 45, 46, 48, 51, 62, 63, 65, 66, 68, 69, 70, 72, 80, 84, 86, 88, 89, 90, 91, 93],
   [1, 3, 7, 9, 12, 13, 14, 15, 17, 19, 25, 27, 28, 29, 30, 33, 34, 38, 39, 43, 48, 50, 51, 52, 53, 58, 59, 61, 62, 65, 70, 71, 74, 75, 76, 79, 80, 81, 82, 87, 88, 90, 92, 94, 95],
   [0, 3, 5, 6, 7, 8, 9, 12, 14, 15, 17, 18, 19, 20, 23, 27, 30, 31, 37, 38, 39, 44, 45, 46, 47, 48, 49, 53, 55, 56, 59, 60, 61, 62, 64, 67, 68, 70, 72, 75, 78, 79, 80, 81, 82, 83, 89, 93],
   [2, 3, 5, 7, 11, 15, 16, 21, 27, 28, 31, 35, 38, 40, 42, 45, 51, 53, 54, 56, 57, 58, 59, 60, 64, 66, 67, 68, 71, 74, 75, 81, 83, 84, 85, 88, 89, 90, 91, 94, 95],
   [0, 1, 3, 4, 6, 7, 11, 18, 20, 22, 23, 24, 26, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 49, 50, 53, 56, 57, 60, 61, 62, 67, 70, 71, 72, 73, 74, 76, 77, 78, 80, 84, 86, 90, 91, 92, 95],
   [0, 1, 3, 6, 8, 9, 10, 13, 16, 17, 21, 24, 25, 26, 28, 29, 34, 39, 40, 41, 42, 43, 44, 45, 48, 50, 52, 55, 56, 57, 58, 62, 64, 66, 67, 70, 72, 73, 74, 75, 76, 81, 85, 87, 88, 92, 93, 95],
   [0, 1, 3, 5, 6, 11, 12, 13, 14, 16, 18, 19, 22, 23, 25, 28, 30, 34, 37, 38, 41, 42, 43, 44, 47, 48, 49, 52, 53, 54, 55, 57, 58, 59, 61, 64, 65, 66, 70, 73, 74, 75, 78, 79, 82, 86, 89, 91, 93, 94, 95],
   [0, 2, 4, 6, 8, 11, 13, 14, 15, 16, 18, 19, 28, 31, 32, 34, 35, 37, 40, 43, 44, 48, 52, 60, 66, 67, 68, 69, 70, 73, 76, 77, 78, 79, 82, 83, 85, 87, 89, 90, 92, 94, 95],
   [0, 3, 5, 8, 9, 11, 14, 15, 18, 19, 23, 24, 26, 28, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 50, 52, 54, 55, 56, 58, 59, 61, 62, 65, 67, 73, 75, 79, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 95],
   [0, 4, 6, 7, 8, 9, 10, 11, 15, 17, 18, 19, 23, 25, 26, 27, 28, 32, 35, 36, 39, 41, 43, 49, 50, 51, 52, 54, 57, 58, 60, 63, 65, 66, 69, 70, 71, 73, 75, 76, 77, 78, 82, 83, 84, 86, 87, 90, 91, 92, 94],
   [2, 3, 4, 6, 7, 12, 13, 16, 26, 28, 29, 32, 33, 35, 36, 37, 39, 40, 44, 46, 47, 48, 49, 52, 55, 62, 63, 65, 69, 70, 71, 72, 73, 75, 77, 78, 80, 82, 83, 84, 87, 89, 92, 93],
   [3, 4, 5, 7, 8, 13, 14, 17, 27, 29, 30, 33, 34, 36, 37, 38, 40, 41, 45, 47, 48, 49, 50, 53, 56, 63, 64, 66, 70, 71, 72, 73, 74, 76, 78, 79, 81, 83, 84, 85, 88, 90, 93, 94],
   [4, 5, 6, 8, 9, 14, 15, 18, 28, 30, 31, 34, 35, 37, 38, 39, 41, 42, 46, 48, 49, 50, 51, 54, 57, 64, 65, 67, 71, 72, 73, 74, 75, 77, 79, 80, 82, 84, 85, 86, 89, 91, 94, 95],
   [0, 2, 3, 4, 12, 13, 15, 17, 23, 26, 27, 28, 31, 32, 34, 36, 37, 39, 42, 43, 45, 46, 48, 49, 50, 54, 56, 58, 61, 63, 64, 65, 67, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 90, 91, 92],
   [1, 3, 4, 5, 13, 14, 16, 18, 24, 27, 28, 29, 32, 33, 35, 37, 38, 40, 43, 44, 46, 47, 49, 50, 51, 55, 57, 59, 62, 64, 65, 66, 68, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 84, 86, 87, 88, 89, 91, 92, 93],
   [1, 3, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 41, 42, 44, 45, 46, 49, 52, 53, 56, 59, 60, 61, 62, 64, 72, 77, 80, 81, 83, 87, 90, 91, 92, 93, 94, 95],
   [0, 3, 5, 6, 7, 11, 13, 14, 15, 17, 18, 21, 23, 25, 27, 30, 31, 33, 36, 38, 39, 40, 42, 43, 48, 50, 51, 52, 53, 55, 56, 57, 60, 62, 64, 65, 66, 67, 68, 70, 71, 73, 76, 77, 79, 81, 82, 84, 92, 93, 94],
   [2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 26, 27, 28, 31, 34, 35, 37, 40, 41, 42, 43, 44, 46, 47, 48, 50, 52, 54, 56, 57, 59, 62, 64, 68, 71, 72, 73, 75, 76, 77, 78, 79, 83, 88, 89, 91, 93, 94],
   [1, 2, 5, 9, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 36, 38, 39, 41, 43, 44, 45, 46, 50, 55, 57, 59, 60, 61, 62, 64, 66, 67, 72, 75, 77, 78, 82, 84, 85, 88, 90, 91, 92, 94],
   [2, 3, 6, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 30, 37, 39, 40, 42, 44, 45, 46, 47, 51, 56, 58, 60, 61, 62, 63, 65, 67, 68, 73, 76, 78, 79, 83, 85, 86, 89, 91, 92, 93, 95],
   [0, 1, 3, 4, 8, 12, 14, 19, 21, 22, 24, 25, 28, 29, 30, 31, 32, 34, 37, 39, 41, 42, 43, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 61, 63, 64, 65, 66, 70, 71, 73, 75, 78, 79, 82, 84, 85, 86, 87, 89, 90, 92, 93, 94],
   [3, 6, 8, 10, 11, 15, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 38, 39, 40, 43, 44, 46, 53, 54, 55, 56, 57, 61, 63, 69, 71, 72, 73, 75, 82, 83, 86, 87, 89, 90, 93, 94],
   [4, 7, 9, 11, 12, 16, 19, 20, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 39, 40, 41, 44, 45, 47, 54, 55, 56, 57, 58, 62, 64, 70, 72, 73, 74, 76, 83, 84, 87, 88, 90, 91, 94, 95],
   [0, 2, 3, 4, 6, 7, 8, 9, 16, 19, 20, 21, 23, 24, 25, 31, 32, 33, 34, 37, 38, 41, 42, 47, 51, 52, 54, 57, 58, 59, 61, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 78, 79, 84, 85, 89, 92],
   [1, 3, 4, 5, 7, 8, 9, 10, 17, 20, 21, 22, 24, 25, 26, 32, 33, 34, 35, 38, 39, 42, 43, 48, 52, 53, 55, 58, 59, 60, 62, 65, 66, 67, 68, 69, 71, 74, 75, 76, 77, 79, 80, 85, 86, 90, 93],
   [2, 4, 5, 6, 8, 9, 10, 11, 18, 21, 22, 23, 25, 26, 27, 33, 34, 35, 36, 39, 40, 43, 44, 49, 53, 54, 56, 59, 60, 61, 63, 66, 67, 68, 69, 70, 72, 75, 76, 77, 78, 80, 81, 86, 87, 91, 94],
   [1, 2, 4, 7, 8, 12, 13, 18, 20, 22, 23, 26, 28, 32, 34, 36, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 57, 58, 59, 60, 63, 65, 66, 68, 70, 71, 74, 75, 77, 78, 80, 81, 85, 87, 89, 91, 92],
   [1, 4, 6, 10, 11, 14, 18, 20, 21, 23, 29, 32, 33, 37, 38, 39, 40, 41, 43, 45, 51, 52, 53, 54, 55, 56, 60, 62, 63, 65, 71, 72, 73, 74, 78, 80, 81, 85, 86, 89, 90, 91, 92, 93, 95],
   [0, 1, 2, 5, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 32, 33, 37, 41, 44, 45, 46, 49, 50, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 77, 78, 79, 80, 81, 85, 86, 87, 89, 90, 91, 92, 93, 94],
   [4, 5, 8, 10, 11, 13, 16, 17, 21, 22, 23, 29, 30, 31, 32, 33, 34, 35, 38, 39, 45, 48, 49, 53, 60, 61, 70, 71, 72, 74, 75, 76, 78, 81, 85, 86, 87, 89, 90, 92, 93, 94],
   [5, 6, 9, 11, 12, 14, 17, 18, 22, 23, 24, 30, 31, 32, 33, 34, 35, 36, 39, 40, 46, 49, 50, 54, 61, 62, 71, 72, 73, 75, 76, 77, 79, 82, 86, 87, 88, 90, 91, 93, 94, 95],
   [0, 2, 3, 4, 5, 9, 15, 16, 17, 18, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 38, 41, 45, 46, 48, 50, 52, 54, 56, 61, 62, 64, 66, 67, 68, 70, 71, 72, 73, 74, 79, 80, 83, 87, 89, 92, 94],
   [2, 8, 9, 11, 13, 16, 17, 20, 24, 25, 26, 28, 29, 30, 33, 34, 35, 37, 48, 50, 55, 57, 58, 59, 61, 64, 66, 68, 71, 72, 76, 79, 81, 82, 84, 85, 89, 90, 91, 93],
   [3, 9, 10, 12, 14, 17, 18, 21, 25, 26, 27, 29, 30, 31, 34, 35, 36, 38, 49, 51, 56, 58, 59, 60, 62, 65, 67, 69, 72, 73, 77, 80, 82, 83, 85, 86, 90, 91, 92, 94],
   [4, 10, 11, 13, 15, 18, 19, 22, 26, 27, 28, 30, 31, 32, 35, 36, 37, 39, 50, 52, 57, 59, 60, 61, 63, 66, 68, 70, 73, 74, 78, 81, 83, 84, 86, 87, 91, 92, 93, 95],
   [0, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 17, 20, 26, 31, 32, 33, 34, 35, 36, 45, 46, 47, 48, 52, 53, 54, 55, 56, 58, 60, 62, 63, 66, 68, 69, 70, 74, 75, 76, 77, 78, 82, 84, 85, 87, 91, 92, 93, 94, 95],
   [0, 3, 4, 5, 10, 14, 15, 16, 17, 20, 21, 23, 24, 26, 27, 28, 29, 33, 35, 36, 38, 39, 40, 42, 45, 46, 47, 48, 50, 52, 57, 58, 61, 62, 63, 64, 65, 67, 68, 73, 74, 76, 79, 80, 82, 83, 86, 88, 89, 92, 93, 94, 95],
   [0, 1, 2, 3, 7, 9, 10, 11, 12, 13, 15, 18, 19, 21, 22, 23, 24, 25, 26, 30, 35, 36, 38, 39, 41, 43, 45, 49, 52, 53, 54, 55, 56, 58, 59, 61, 62, 65, 67, 69, 70, 71, 74, 75, 76, 78, 79, 80, 81, 83, 84, 87, 88, 89, 90, 91, 93, 94],
   [5, 6, 9, 12, 14, 16, 18, 22, 23, 25, 26, 31, 32, 35, 36, 37, 40, 44, 47, 48, 49, 51, 54, 55, 56, 57, 58, 60, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 77, 81, 84, 90, 92, 94],
   [1, 2, 3, 4, 5, 7, 8, 9, 11, 15, 17, 18, 20, 23, 26, 33, 35, 36, 37, 38, 39, 41, 42, 45, 46, 47, 51, 52, 53, 55, 56, 57, 63, 64, 67, 68, 70, 71, 72, 76, 78, 79, 80, 88, 89, 93],
   [2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 19, 21, 24, 27, 34, 36, 37, 38, 39, 40, 42, 43, 46, 47, 48, 52, 53, 54, 56, 57, 58, 64, 65, 68, 69, 71, 72, 73, 77, 79, 80, 81, 89, 90, 94],
   [3, 4, 5, 6, 7, 9, 10, 11, 13, 17, 19, 20, 22, 25, 28, 35, 37, 38, 39, 40, 41, 43, 44, 47, 48, 49, 53, 54, 55, 57, 58, 59, 65, 66, 69, 70, 72, 73, 74, 78, 80, 81, 82, 90, 91, 95],
   [0, 1, 4, 5, 6, 10, 14, 16, 17, 21, 24, 28, 32, 34, 36, 37, 41, 44, 48, 52, 53, 60, 62, 65, 66, 67, 68, 69, 77, 78, 79, 80, 81, 83, 85, 89, 91, 92],
   [3, 4, 7, 8, 9, 10, 13, 15, 17, 19, 20, 22, 24, 25, 27, 29, 32, 33, 37, 38, 39, 45, 46, 47, 48, 50, 51, 54, 58, 59, 62, 64, 65, 68, 70, 73, 74, 75, 76, 78, 81, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95],
   [0, 2, 3, 6, 7, 8, 11, 12, 13, 14, 17, 18, 19, 20, 21, 25, 27, 29, 30, 33, 35, 37, 39, 45, 49, 54, 56, 59, 60, 61, 64, 65, 67, 68, 69, 70, 74, 75, 78, 82, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95],
   [0, 3, 4, 9, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 29, 30, 31, 32, 36, 37, 39, 42, 45, 46, 49, 52, 53, 54, 56, 57, 58, 59, 60, 61, 66, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 93, 94, 95],
   [0, 4, 5, 7, 8, 10, 11, 14, 15, 22, 25, 26, 28, 29, 30, 31, 33, 34, 39, 42, 43, 45, 46, 47, 49, 52, 56, 57, 60, 61, 65, 67, 68, 69, 70, 71, 73, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 94, 95],
   [0, 1, 2, 3, 4, 7, 8, 10, 11, 13, 15, 17, 19, 28, 30, 31, 32, 37, 38, 43, 44, 45, 50, 51, 52, 53, 54, 55, 56, 57, 58, 62, 63, 64, 67, 69, 72, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93],
   [6, 10, 12, 13, 14, 16, 19, 24, 27, 29, 31, 33, 35, 38, 42, 44, 45, 47, 48, 49, 50, 52, 54, 55, 56, 57, 61, 62, 66, 67, 68, 69, 70, 74, 76, 77, 78, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95],
   [0, 1, 8, 12, 13, 14, 15, 16, 18, 23, 24, 25, 26, 29, 30, 36, 37, 38, 40, 42, 43, 46, 48, 51, 52, 54, 57, 59, 63, 65, 67, 73, 74, 79, 80, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95],
   [0, 2, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 23, 25, 27, 28, 29, 30, 31, 32, 34, 40, 41, 42, 43, 44, 45, 47, 50, 54, 56, 59, 60, 62, 64, 65, 66, 69, 70, 71, 73, 77, 78, 81, 82, 84, 88, 90, 91, 92, 93, 94, 95],
   [0, 3, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 23, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 72, 73, 75, 77, 79, 80, 83, 91, 92, 93, 94, 95],
   [0, 4, 7, 10, 14, 15, 17, 19, 22, 23, 26, 28, 29, 31, 35, 36, 37, 41, 44, 47, 51, 56, 57, 60, 61, 63, 64, 65, 67, 71, 75, 76, 77, 81, 82, 84, 85, 89, 92, 93, 94, 95],
   [0, 5, 7, 12, 15, 17, 26, 27, 28, 30, 34, 36, 39, 40, 48, 49, 50, 53, 54, 55, 56, 57, 59, 61, 64, 66, 69, 70, 71, 72, 73, 74, 75, 76, 80, 83, 86, 89, 90, 93, 94, 95],
   [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 17, 18, 19, 23, 26, 31, 34, 38, 41, 45, 46, 47, 48, 49, 50, 52, 57, 58, 60, 61, 62, 63, 64, 65, 66, 68, 72, 73, 74, 75, 78, 79, 81, 84, 87, 88, 90, 94],
   [1, 8, 12, 14, 17, 19, 20, 21, 22, 24, 25, 27, 29, 31, 32, 39, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 55, 57, 64, 65, 67, 69, 71, 72, 74, 75, 76, 77, 79, 82, 84, 88, 95],
   [0, 2, 7, 9, 11, 13, 14, 15, 16, 19, 20, 27, 30, 31, 32, 33, 34, 37, 38, 41, 43, 45, 48, 50, 52, 53, 57, 59, 62, 64, 65, 66, 67, 75, 77, 79, 83, 84, 88, 95],
   [0, 1, 3, 7, 8, 10, 11, 12, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 32, 33, 35, 37, 39, 40, 41, 43, 47, 49, 53, 56, 57, 59, 60, 62, 63, 64, 65, 66, 70, 72, 73, 79, 88, 95],
   [0, 1, 2, 4, 7, 8, 9, 12, 13, 14, 20, 22, 24, 25, 31, 33, 36, 37, 43, 46, 47, 48, 50, 51, 56, 59, 60, 61, 62, 63, 65, 66, 68, 70, 71, 72, 74, 76, 78, 79, 84, 85, 88, 95],
   [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 22, 27, 28, 31, 32, 40, 41, 42, 43, 46, 48, 49, 52, 54, 56, 58, 59, 60, 61, 63, 66, 68, 69, 70, 71, 75, 76, 77, 78, 84, 86, 88, 95],
   [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 17, 18, 20, 21, 22, 25, 26, 27, 29, 31, 32, 33, 34, 37, 38, 40, 46, 49, 50, 51, 53, 54, 55, 56, 58, 60, 61, 68, 69, 71, 73, 77, 80, 84, 87, 88, 95],
   [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 14, 16, 25, 30, 31, 32, 33, 35, 37, 39, 40, 42, 43, 44, 46, 50, 52, 55, 58, 61, 64, 67, 68, 69, 73, 74, 76, 79, 80, 81, 84, 95],
   [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 23, 24, 28, 29, 31, 33, 36, 37, 39, 41, 42, 43, 44, 47, 49, 50, 51, 52, 54, 55, 58, 71, 73, 78, 81, 89],
   [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 21, 24, 25, 29, 30, 32, 34, 37, 38, 40, 42, 43, 44, 45, 48, 50, 51, 52, 53, 55, 56, 59, 72, 74, 79, 82, 90],
   [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 25, 26, 30, 31, 33, 35, 38, 39, 41, 43, 44, 45, 46, 49, 51, 52, 53, 54, 56, 57, 60, 73, 75, 80, 83, 91],
   [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 23, 26, 27, 31, 32, 34, 36, 39, 40, 42, 44, 45, 46, 47, 50, 52, 53, 54, 55, 57, 58, 61, 74, 76, 81, 84, 92],
   [1, 4, 6, 7, 9, 10, 11, 13, 16, 17, 18, 21, 25, 28, 29, 31, 33, 35, 37, 39, 40, 44, 48, 49, 50, 52, 54, 56, 57, 58, 59, 62, 64, 65, 67, 69, 71, 72, 74, 76, 79, 84, 85, 88, 93, 95],
   [0, 2, 5, 8, 10, 12, 16, 17, 21, 23, 25, 27, 28, 29, 30, 31, 32, 36, 37, 42, 43, 44, 45, 46, 47, 49, 50, 53, 54, 55, 56, 60, 62, 63, 64, 65, 66, 67, 75, 76, 77, 78, 79, 84, 86, 88, 94, 95],
   [0, 1, 3, 6, 7, 9, 13, 14, 16, 17, 19, 21, 23, 24, 25, 27, 29, 30, 32, 33, 34, 40, 41, 42, 45, 48, 50, 55, 58, 59, 61, 62, 63, 65, 66, 70, 72, 73, 77, 84, 87, 88],
   [1, 2, 4, 7, 8, 10, 14, 15, 17, 18, 20, 22, 24, 25, 26, 28, 30, 31, 33, 34, 35, 41, 42, 43, 46, 49, 51, 56, 59, 60, 62, 63, 64, 66, 67, 71, 73, 74, 78, 85, 88, 89],
   [2, 3, 5, 8, 9, 11, 15, 16, 18, 19, 21, 23, 25, 26, 27, 29, 31, 32, 34, 35, 36, 42, 43, 44, 47, 50, 52, 57, 60, 61, 63, 64, 65, 67, 68, 72, 74, 75, 79, 86, 89, 90],
   [1, 3, 4, 6, 8, 9, 10, 14, 16, 21, 25, 26, 28, 29, 30, 31, 33, 35, 36, 37, 39, 41, 46, 47, 48, 49, 50, 52, 55, 57, 58, 61, 62, 66, 67, 68, 71, 72, 73, 74, 77, 79, 80, 82, 84, 87, 88, 90, 91, 95],
   [0, 2, 4, 5, 9, 10, 14, 15, 16, 17, 18, 19, 21, 23, 25, 28, 29, 30, 32, 36, 41, 43, 44, 46, 48, 49, 50, 53, 54, 57, 63, 64, 69, 70, 74, 75, 76, 79, 81, 83, 84, 91, 92, 95],
   [0, 3, 5, 6, 7, 8, 10, 12, 15, 19, 22, 23, 28, 30, 31, 32, 33, 34, 38, 39, 40, 44, 47, 51, 52, 53, 56, 59, 62, 64, 68, 69, 73, 74, 76, 78, 84, 89, 92, 93],
   [4, 6, 7, 9, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 25, 27, 33, 34, 35, 40, 43, 44, 46, 47, 48, 49, 50, 51, 54, 55, 60, 63, 64, 67, 70, 71, 72, 76, 82, 84, 85, 88, 90, 93, 94, 95],
   [0, 5, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 24, 25, 27, 31, 35, 36, 37, 38, 40, 42, 43, 45, 46, 48, 49, 50, 52, 54, 55, 57, 58, 59, 61, 62, 65, 67, 70, 71, 76, 77, 78, 79, 80, 83, 84, 86, 88, 91, 94],
   [1, 6, 9, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 25, 26, 28, 32, 36, 37, 38, 39, 41, 43, 44, 46, 47, 49, 50, 51, 53, 55, 56, 58, 59, 60, 62, 63, 66, 68, 71, 72, 77, 78, 79, 80, 81, 84, 85, 87, 89, 92, 95],
   [0, 2, 10, 11, 12, 13, 15, 16, 17, 25, 28, 29, 31, 33, 34, 39, 41, 43, 45, 46, 48, 50, 52, 58, 60, 61, 62, 63, 68, 69, 70, 76, 81, 82, 84, 86, 89, 90, 93, 95],
   [0, 3, 7, 8, 13, 14, 20, 23, 24, 28, 30, 35, 37, 38, 39, 44, 45, 46, 47, 50, 51, 52, 54, 55, 56, 58, 61, 63, 64, 65, 68, 73, 74, 75, 78, 80, 83, 87, 89, 90, 91, 94],
   [1, 4, 8, 9, 14, 15, 21, 24, 25, 29, 31, 36, 38, 39, 40, 45, 46, 47, 48, 51, 52, 53, 55, 56, 57, 59, 62, 64, 65, 66, 69, 74, 75, 76, 79, 81, 84, 88, 90, 91, 92, 95],
   [0, 2, 5, 7, 9, 10, 11, 14, 15, 18, 19, 21, 23, 27, 28, 30, 31, 32, 34, 38, 39, 42, 43, 44, 48, 49, 51, 52, 53, 59, 60, 62, 63, 64, 65, 66, 68, 72, 73, 75, 77, 78, 79, 82, 84, 88, 91, 92, 93, 95],
   [0, 3, 6, 7, 10, 15, 17, 18, 19, 22, 23, 26, 31, 33, 34, 35, 37, 38, 42, 43, 44, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 75, 76, 77, 79, 82, 83, 92, 93, 94],
   [4, 7, 11, 12, 14, 16, 17, 18, 21, 22, 23, 25, 29, 31, 34, 35, 36, 38, 41, 46, 47, 49, 50, 51, 52, 53, 55, 56, 59, 60, 61, 62, 63, 68, 74, 75, 78, 79, 80, 82, 83, 88, 93, 94],
   [5, 8, 12, 13, 15, 17, 18, 19, 22, 23, 24, 26, 30, 32, 35, 36, 37, 39, 42, 47, 48, 50, 51, 52, 53, 54, 56, 57, 60, 61, 62, 63, 64, 69, 75, 76, 79, 80, 81, 83, 84, 89, 94, 95],
   [0, 1, 6, 7, 8, 9, 11, 12, 13, 14, 17, 19, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 39, 42, 43, 45, 48, 50, 51, 56, 57, 59, 61, 63, 64, 68, 69, 71, 73, 74, 75, 76, 78, 81, 84, 89, 90, 95],
   [0, 2, 9, 10, 11, 13, 14, 15, 16, 17, 23, 24, 27, 30, 33, 35, 38, 39, 42, 43, 44, 45, 46, 50, 51, 53, 54, 55, 56, 57, 59, 60, 64, 68, 71, 72, 73, 76, 78, 79, 80, 89, 90, 91],
   [3, 8, 10, 11, 15, 16, 18, 19, 20, 21, 22, 27, 28, 29, 32, 34, 36, 40, 41, 49, 50, 53, 54, 56, 58, 60, 61, 64, 67, 71, 73, 75, 76, 80, 81, 82, 84, 88, 90, 91, 92, 95],
   [0, 4, 7, 9, 12, 14, 17, 18, 20, 25, 26, 27, 29, 30, 31, 33, 34, 35, 38, 40, 43, 44, 46, 47, 50, 55, 56, 58, 61, 64, 65, 67, 70, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 88, 91, 92, 93, 95],
   [0, 1, 5, 7, 8, 10, 11, 13, 14, 15, 16, 22, 23, 25, 30, 32, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 48, 54, 58, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 81, 82, 83, 88, 92, 93, 94, 95],
   [0, 2, 6, 7, 9, 14, 15, 18, 20, 28, 29, 31, 32, 33, 34, 36, 41, 42, 43, 44, 45, 46, 47, 50, 52, 53, 54, 56, 58, 62, 66, 67, 69, 70, 72, 76, 78, 80, 83, 84, 85, 93, 94, 95],
   [0, 3, 10, 11, 12, 15, 17, 18, 19, 20, 21, 23, 24, 26, 28, 30, 33, 35, 38, 39, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 62, 63, 65, 67, 69, 74, 75, 78, 79, 80, 81, 82, 84, 86, 89, 94, 95],
   [0, 4, 7, 8, 13, 17, 19, 21, 22, 23, 25, 26, 27, 28, 31, 32, 36, 37, 38, 41, 42, 44, 47, 48, 51, 54, 55, 56, 57, 62, 63, 64, 65, 66, 69, 71, 73, 74, 76, 77, 78, 79, 81, 83, 87, 89, 90, 95],
   [0, 1, 5, 7, 8, 9, 11, 16, 19, 20, 21, 24, 25, 29, 31, 32, 33, 34, 39, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 54, 55, 59, 62, 63, 65, 66, 68, 73, 74, 75, 76, 77, 82, 85, 89, 90, 91, 95],
   [0, 2, 6, 7, 9, 10, 11, 16, 18, 21, 22, 23, 24, 25, 28, 29, 30, 33, 35, 37, 38, 39, 41, 46, 47, 48, 54, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 76, 80, 82, 83, 85, 86, 89, 90, 91, 92],
   [1, 3, 7, 8, 10, 11, 12, 17, 19, 22, 23, 24, 25, 26, 29, 30, 31, 34, 36, 38, 39, 40, 42, 47, 48, 49, 55, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 77, 81, 83, 84, 86, 87, 90, 91, 92, 93],
   [1, 2, 4, 9, 11, 13, 14, 17, 18, 19, 21, 22, 23, 26, 29, 30, 35, 37, 40, 44, 45, 46, 47, 48, 51, 52, 53, 55, 56, 57, 60, 61, 62, 66, 68, 70, 71, 73, 74, 76, 77, 78, 79, 85, 87, 91, 92, 93, 94, 95],
   [0, 1, 2, 3, 5, 7, 8, 10, 11, 14, 15, 16, 17, 19, 22, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 40, 41, 42, 46, 47, 48, 50, 55, 57, 59, 61, 63, 65, 67, 68, 70, 72, 73, 79, 82, 85, 86, 88, 89, 92, 93, 94, 95],
   [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 17, 19, 20, 21, 22, 25, 26, 29, 30, 32, 33, 34, 35, 44, 46, 48, 49, 54, 57, 59, 60, 66, 67, 69, 70, 71, 72, 74, 76, 78, 79, 83, 84, 85, 86, 87, 88, 90, 93, 94],
   [1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 16, 18, 20, 21, 22, 23, 26, 27, 30, 31, 33, 34, 35, 36, 45, 47, 49, 50, 55, 58, 60, 61, 67, 68, 70, 71, 72, 73, 75, 77, 79, 80, 84, 85, 86, 87, 88, 89, 91, 94, 95],
   [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 24, 25, 26, 32, 35, 36, 38, 40, 41, 42, 43, 44, 47, 48, 50, 54, 57, 58, 61, 64, 67, 69, 70, 71, 74, 79, 81, 84, 86, 87, 90, 92],
   [3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 24, 26, 29, 31, 32, 33, 36, 37, 42, 46, 47, 48, 50, 52, 53, 57, 58, 59, 62, 64, 67, 68, 69, 70, 74, 76, 77, 79, 80, 84, 85, 87, 91, 93, 95],
   [0, 1, 4, 5, 6, 10, 13, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 33, 39, 40, 42, 43, 45, 47, 48, 50, 51, 52, 55, 56, 60, 62, 63, 73, 74, 81, 82, 86, 88, 89, 92, 94],
   [2, 5, 6, 7, 8, 11, 12, 16, 18, 19, 23, 24, 26, 28, 30, 32, 34, 39, 40, 45, 47, 48, 50, 55, 56, 61, 63, 65, 67, 69, 71, 72, 76, 77, 79, 83, 84, 87, 88, 89, 90, 93],
   [1, 3, 6, 7, 9, 13, 14, 21, 22, 32, 33, 35, 39, 40, 43, 44, 45, 47, 48, 50, 52, 53, 55, 56, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 82, 85, 89, 90, 91, 94, 95],
   [0, 2, 4, 8, 10, 11, 15, 16, 18, 19, 21, 25, 26, 27, 28, 31, 33, 36, 37, 38, 42, 43, 45, 47, 48, 49, 53, 58, 59, 62, 63, 64, 66, 69, 71, 73, 74, 75, 77, 78, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92],
   [3, 5, 8, 9, 11, 14, 16, 21, 24, 25, 26, 28, 31, 34, 37, 38, 41, 45, 47, 48, 51, 52, 53, 54, 55, 57, 59, 60, 63, 69, 70, 71, 77, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95],
   [0, 1, 4, 6, 7, 8, 9, 10, 11, 15, 16, 18, 20, 22, 23, 24, 25, 27, 28, 34, 35, 37, 40, 45, 46, 48, 50, 59, 60, 61, 62, 64, 65, 68, 69, 72, 73, 74, 75, 77, 79, 80, 82, 85, 86, 87, 88, 90, 91, 92, 93, 94],
   [1, 2, 5, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 23, 24, 25, 26, 28, 29, 35, 36, 38, 41, 46, 47, 49, 51, 60, 61, 62, 63, 65, 66, 69, 70, 73, 74, 75, 76, 78, 80, 81, 83, 86, 87, 88, 89, 91, 92, 93, 94, 95],
   [0, 1, 2, 3, 6, 7, 9, 10, 13, 16, 22, 23, 25, 27, 28, 30, 32, 34, 36, 38, 40, 45, 47, 48, 49, 53, 54, 55, 56, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 73, 76, 78, 79, 80, 81, 84, 85, 87, 88, 90, 92, 93, 94, 95],
   [0, 1, 2, 3, 4, 8, 10, 16, 17, 18, 19, 21, 22, 24, 25, 27, 29, 33, 34, 35, 38, 39, 40, 42, 43, 44, 47, 48, 49, 50, 51, 55, 58, 60, 65, 66, 69, 72, 73, 74, 76, 77, 78, 81, 82, 84, 86, 91, 93, 94],
   [2, 3, 4, 5, 8, 9, 11, 12, 14, 18, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 40, 46, 47, 48, 53, 55, 56, 57, 59, 61, 64, 65, 66, 69, 70, 71, 72, 73, 76, 78, 83, 84, 85, 87, 88, 92, 94],
   [3, 4, 5, 6, 9, 10, 12, 13, 15, 19, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 41, 47, 48, 49, 54, 56, 57, 58, 60, 62, 65, 66, 67, 70, 71, 72, 73, 74, 77, 79, 84, 85, 86, 88, 89, 93, 95],
   [0, 4, 5, 6, 10, 13, 18, 19, 20, 21, 22, 27, 29, 30, 32, 33, 36, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 54, 55, 56, 61, 62, 63, 64, 66, 70, 71, 74, 75, 76, 79, 84, 86, 87, 88, 90, 94, 95],
   [0, 5, 6, 8, 12, 14, 16, 17, 18, 19, 21, 22, 24, 26, 29, 30, 31, 32, 33, 38, 39, 40, 41, 44, 47, 48, 51, 53, 54, 57, 58, 59, 63, 64, 67, 68, 69, 70, 72, 73, 74, 76, 78, 82, 87, 88, 91, 95],
   [0, 1, 6, 9, 11, 13, 14, 15, 16, 17, 20, 21, 26, 28, 30, 32, 33, 37, 38, 39, 43, 44, 45, 46, 47, 48, 49, 51, 52, 55, 56, 57, 60, 62, 65, 67, 69, 71, 72, 74, 75, 76, 77, 78, 80, 83, 84, 85, 92, 95],
   [0, 1, 2, 10, 11, 12, 15, 17, 19, 23, 25, 26, 28, 29, 33, 37, 39, 41, 42, 43, 45, 48, 49, 50, 51, 52, 53, 54, 59, 61, 62, 63, 64, 66, 67, 75, 77, 80, 81, 86, 88, 89, 93, 95],
   [0, 1, 2, 3, 7, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 37, 41, 47, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 63, 65, 70, 72, 73, 79, 80, 81, 82, 84, 85, 87, 88, 90, 94, 95],
   [0, 2, 3, 4, 7, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 28, 30, 31, 34, 37, 39, 40, 45, 48, 49, 51, 52, 55, 57, 60, 61, 62, 64, 65, 66, 68, 69, 70, 75, 77, 78, 81, 83, 86, 88, 91, 95],
   [0, 3, 4, 5, 7, 11, 13, 14, 15, 19, 20, 22, 24, 28, 31, 34, 35, 37, 39, 41, 42, 45, 46, 54, 55, 59, 61, 63, 66, 67, 68, 73, 74, 75, 76, 77, 79, 80, 84, 85, 87, 92],
   [4, 5, 6, 15, 16, 17, 19, 22, 23, 24, 27, 31, 35, 36, 38, 39, 40, 41, 42, 44, 45, 49, 50, 51, 52, 53, 56, 57, 60, 62, 65, 68, 71, 72, 78, 79, 80, 81, 82, 84, 85, 86, 93, 95],
   [0, 5, 6, 11, 14, 17, 19, 20, 21, 22, 24, 26, 27, 31, 32, 34, 36, 38, 39, 44, 45, 47, 50, 52, 53, 56, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 76, 78, 81, 82, 83, 84, 86, 87, 88, 89, 94, 95],
   [0, 1, 6, 11, 12, 14, 15, 16, 19, 20, 26, 31, 32, 33, 34, 35, 38, 39, 41, 42, 43, 44, 45, 47, 48, 53, 56, 58, 59, 60, 63, 65, 69, 71, 72, 73, 76, 77, 78, 80, 82, 83, 87, 90],
   [1, 2, 7, 12, 13, 15, 16, 17, 20, 21, 27, 32, 33, 34, 35, 36, 39, 40, 42, 43, 44, 45, 46, 48, 49, 54, 57, 59, 60, 61, 64, 66, 70, 72, 73, 74, 77, 78, 79, 81, 83, 84, 88, 91],
   [1, 2, 3, 12, 13, 16, 18, 19, 20, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 51, 52, 53, 57, 58, 60, 61, 62, 64, 69, 72, 73, 76, 77, 78, 80, 85, 88, 89, 92, 95],
   [0, 2, 3, 4, 7, 11, 13, 16, 17, 18, 20, 22, 23, 27, 29, 30, 31, 32, 33, 35, 36, 42, 43, 44, 46, 47, 51, 52, 53, 56, 57, 61, 63, 64, 65, 67, 68, 72, 74, 76, 77, 80, 81, 84, 85, 86, 88, 90, 93, 95],
   [0, 3, 4, 5, 7, 11, 14, 16, 19, 20, 21, 26, 29, 30, 31, 33, 36, 38, 39, 40, 42, 43, 44, 47, 48, 49, 50, 55, 56, 57, 59, 64, 66, 70, 71, 74, 80, 81, 86, 87, 91, 94],
   [1, 4, 5, 6, 8, 12, 15, 17, 20, 21, 22, 27, 30, 31, 32, 34, 37, 39, 40, 41, 43, 44, 45, 48, 49, 50, 51, 56, 57, 58, 60, 65, 67, 71, 72, 75, 81, 82, 87, 88, 92, 95],
   [0, 2, 5, 6, 9, 11, 13, 14, 19, 25, 26, 27, 32, 33, 34, 35, 37, 43, 45, 47, 49, 50, 52, 54, 56, 61, 62, 64, 66, 67, 70, 78, 79, 80, 82, 83, 84, 85, 93, 95],
   [0, 3, 6, 8, 10, 11, 14, 15, 16, 17, 18, 23, 24, 27, 29, 32, 33, 35, 36, 37, 39, 40, 42, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 58, 59, 63, 67, 69, 70, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 86, 89, 94],
   [1, 4, 7, 9, 11, 12, 15, 16, 17, 18, 19, 24, 25, 28, 30, 33, 34, 36, 37, 38, 40, 41, 43, 45, 46, 47, 49, 50, 52, 53, 55, 57, 58, 59, 60, 64, 68, 70, 71, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 87, 90, 95],
   [0, 1, 2, 5, 7, 10, 11, 13, 19, 23, 24, 25, 28, 31, 32, 35, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 55, 60, 61, 62, 68, 70, 72, 73, 74, 76, 78, 79, 81, 82, 83, 84, 86, 88, 89, 91],
   [2, 3, 6, 11, 17, 19, 21, 22, 26, 27, 31, 33, 36, 39, 42, 43, 44, 48, 51, 55, 56, 57, 61, 62, 63, 64, 65, 67, 72, 73, 76, 80, 83, 85, 87, 88, 89, 90, 92, 95],
   [0, 3, 4, 11, 12, 14, 16, 19, 20, 21, 25, 26, 31, 32, 38, 41, 42, 45, 46, 47, 49, 51, 52, 54, 59, 63, 65, 66, 67, 70, 72, 74, 76, 77, 78, 79, 80, 81, 85, 86, 90, 91, 93, 95],
   [0, 4, 5, 7, 8, 11, 13, 15, 16, 18, 21, 22, 23, 24, 27, 28, 29, 33, 34, 37, 38, 40, 43, 45, 46, 47, 48, 49, 54, 56, 58, 59, 60, 62, 64, 65, 66, 67, 69, 70, 74, 79, 81, 85, 86, 87, 89, 91, 92, 94],
   [5, 6, 9, 16, 20, 21, 23, 27, 28, 30, 31, 32, 34, 35, 38, 43, 45, 48, 51, 52, 53, 59, 60, 61, 63, 64, 66, 68, 69, 70, 72, 74, 76, 77, 79, 80, 84, 86, 87, 90, 92, 93],
   [6, 7, 10, 17, 21, 22, 24, 28, 29, 31, 32, 33, 35, 36, 39, 44, 46, 49, 52, 53, 54, 60, 61, 62, 64, 65, 67, 69, 70, 71, 73, 75, 77, 78, 80, 81, 85, 87, 88, 91, 93, 94],
   [7, 8, 11, 18, 22, 23, 25, 29, 30, 32, 33, 34, 36, 37, 40, 45, 47, 50, 53, 54, 55, 61, 62, 63, 65, 66, 68, 70, 71, 72, 74, 76, 78, 79, 81, 82, 86, 88, 89, 92, 94, 95],
   [0, 1, 7, 9, 11, 16, 17, 18, 19, 20, 28, 29, 30, 31, 32, 33, 35, 39, 40, 41, 42, 45, 46, 48, 49, 50, 51, 52, 53, 58, 59, 63, 64, 65, 66, 67, 68, 70, 72, 74, 78, 79, 83, 85, 87, 90, 93, 95],
   [0, 2, 7, 10, 11, 16, 19, 21, 23, 24, 26, 28, 30, 31, 33, 36, 37, 38, 39, 41, 43, 45, 46, 47, 51, 55, 56, 58, 60, 62, 64, 66, 67, 70, 74, 77, 78, 79, 82, 84, 85, 86, 88, 89, 91, 94],
   [3, 11, 14, 19, 21, 34, 37, 38, 40, 41, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56, 59, 61, 63, 64, 68, 69, 72, 74, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92],
   [4, 12, 15, 20, 22, 35, 38, 39, 41, 42, 43, 44, 46, 49, 50, 51, 52, 54, 56, 57, 60, 62, 64, 65, 69, 70, 73, 75, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93],
   [5, 13, 16, 21, 23, 36, 39, 40, 42, 43, 44, 45, 47, 50, 51, 52, 53, 55, 57, 58, 61, 63, 65, 66, 70, 71, 74, 76, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94],
   [6, 14, 17, 22, 24, 37, 40, 41, 43, 44, 45, 46, 48, 51, 52, 53, 54, 56, 58, 59, 62, 64, 66, 67, 71, 72, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95],
   [0, 11, 14, 15, 16, 19, 21, 22, 26, 27, 28, 31, 34, 37, 40, 43, 45, 49, 51, 52, 53, 55, 56, 58, 60, 62, 63, 64, 65, 70, 79, 81, 82, 85, 86, 87, 90, 91, 92, 93, 94, 95],
   [0, 7, 8, 11, 15, 18, 22, 24, 26, 27, 34, 35, 37, 39, 40, 41, 42, 44, 45, 46, 49, 55, 57, 58, 61, 62, 63, 64, 66, 68, 69, 70, 73, 74, 75, 77, 78, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95],
   [0, 7, 9, 11, 17, 18, 19, 20, 24, 25, 26, 27, 29, 32, 34, 35, 36, 37, 39, 41, 43, 46, 47, 49, 52, 53, 54, 55, 63, 64, 67, 68, 73, 76, 77, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95],
   [0, 7, 10, 11, 16, 17, 19, 21, 23, 24, 25, 27, 29, 30, 32, 33, 34, 35, 36, 39, 44, 45, 47, 48, 49, 52, 58, 59, 62, 64, 70, 71, 73, 75, 81, 82, 83, 86, 87, 88, 91, 93, 94, 95],
   [0, 7, 16, 22, 23, 25, 29, 30, 31, 32, 33, 35, 36, 38, 39, 42, 46, 48, 52, 54, 55, 56, 58, 60, 62, 63, 68, 69, 70, 72, 73, 75, 76, 77, 78, 80, 83, 84, 85, 87, 88, 92, 94, 95],
   [0, 7, 11, 12, 16, 18, 20, 28, 29, 30, 31, 33, 36, 38, 42, 43, 45, 47, 50, 52, 54, 57, 58, 61, 62, 63, 64, 65, 68, 75, 76, 79, 80, 81, 82, 84, 86, 88, 93, 95],
   [0, 7, 11, 13, 16, 18, 19, 20, 21, 23, 24, 26, 28, 30, 31, 38, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 63, 64, 66, 68, 70, 71, 73, 74, 75, 76, 78, 81, 83, 87, 94],
   [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 16, 17, 19, 20, 22, 25, 27, 31, 32, 33, 37, 40, 42, 44, 45, 47, 48, 49, 50, 54, 55, 57, 59, 60, 61, 64, 65, 66, 68, 69, 72, 76, 77, 79, 84, 88, 95]]

theorem gens191_eq : gens191 = (List.range 96).map (qrShift 191) := by decide +kernel

set_option maxRecDepth 100000 in
theorem w191 : ∀ g ∈ gens191, wt (191 + 1) g % 4 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem o191 : pairsEven (191 + 1) gens191 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc191 : ∀ j ∈ List.range (191 - 96), (∀ i ∈ shiftCert191.getD j [], i < 96) ∧
    qrShift 191 (96 + j) = xorOf gens191 (shiftCert191.getD j []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem sw191 : ∀ i ∈ List.range 96, (∀ t ∈ swapCert191.getD i [], t < 96) ∧
    permMask (swapP 191) (191 + 1) (gens191.getD i 0) = xorOf gens191 (swapCert191.getD i []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem inv191 : ∀ x ∈ List.range (191 + 1), swapP 191 x < 191 + 1 ∧ swapP 191 (swapP 191 x) = x := by decide +kernel

/-- `swapP 191` is `x ↦ −1/x` on `𝔽_191ˣ`: `x · swapP 191 x ≡ −1 (mod 191)` for `0 < x < 191`. On the sheet route: names the
swap. -/
theorem swap191_neg_inv : ∀ x ∈ List.range 191, 0 < x → x * swapP 191 x % 191 = 190 := by decide +kernel

/-- At `p = 191`: the extended quadratic-residue code (the span of the 191 shifts, `96` generators) is doubly even,
any two words meet evenly, and the swap `x ↦ −1/x` maps it into itself. On the sheet route: the code `TwoSheets` needs
at `D = 192`. -/
theorem code191 : QRFacts 191 gens191 := qr_facts gens191_eq (by norm_num) w191 o191 sc191 sw191 inv191

set_option maxRecDepth 100000 in
theorem cov191 : ∀ i ∈ List.range (191 + 1), infoS191.testBit i = true ∨ infoT191.testBit i = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dual191 : ∀ i ∈ List.range (191 + 1), (∀ t ∈ dualCert191.getD i [], t < 96) ∧
    xorOf gens191 (dualCert191.getD i []) &&& (if infoS191.testBit i then infoS191 else infoT191) = 1 <<< i := by
  decide +kernel

/-- At `p = 191`: the extended quadratic-residue code is self-dual: a word lies in it exactly when it meets every word of
the code evenly. On the sheet route: the code `TwoSheets` needs at `D = 192` is doubly even and self-dual. -/
theorem selfDual191 : SelfDual (spanCode (191 + 1) gens191) :=
  selfDual_of_masks (by rw [gens191_eq, List.length_map, List.length_range]) code191.2.2.1 cov191 dual191

/-- The generators at `p = 199`: the first 100 shifts (indices `0 … 99`). -/
def gens199 : List ℕ :=
  [917078143429014320490232495302386583480410885031214131275702,
   1030687264728533503209483944434191865699720273171031844900716,
   1257905507327571868647986842697802430138339049450667272150744,
   908872970396153461754011593054442257754475105118541709000113,
   1014276918662811785737042139938303214247848713345687000349538,
   1225084815196128433703103233706025127234595929799977583048388,
   843231586133266591864244375070887651946988865817162330795401,
   882994150137038045957507703971194002632876234742928243940114,
   962519278144580954144034361771806704004650972594460070229540,
   1121569534159666770517087677373032106748200448297523722808392,
   1439670046189838403263194308575482912235299399703651027966096,
   1272402048120686530984426524809803221948395805624509220630817,
   937866051982382786426890957278443841374588617466225605960259,
   1072263081835270435082800868386306381488075738041054794269830,
   1341057141541045732394620690602031461715049979190713170888972,
   1075176238823101189247279288862900320907896964598633506476569,
   1346883455516707240723577531555219340554692432305870595302450,
   1086828866774424205905192970769276078587181870828948355303525,
   1370188711419353274039404895367970855913262244766500292956362,
   1133439378579716272536847698394779109304321495750207750611349,
   1463409735029937407302714350618976917347541494609019083572010,
   1319881425800884539063466608896791232172879995435245331842645,
   1032824807342778802584971125452419861823556997087697828383915,
   1262180592556062467398961204734258422386012497283999239117142,
   917423140853134659255960317127354242249822000785205642932909,
   1031377259576774180740939588084127183238542504679014868215130,
   1259285497024053223710898129997673065215983512466633318779572,
   911632949789116171879834167654183527909764031150473802257769,
   1019796877448737205988687289137785754558426565409551186864850,
   1236124732767979274206393532104990207855751633927705956079012,
   865311421276968272870824971868817813189300274072619076856649,
   927153820424441407970668897567054325117499051253841736062610,
   1050838618719387678170356748963527348973896605616287054474532,
   1298208215309280218569732451756473396686691714341177691298376,
   989478386359570161597502811171784190851180434899562547295377,
   1175487750589645185424024576172987080441259372907728676940066,
   1547506479049795233077068106175392859621417248924060936229444,
   1488074913840600190612174120009623116720631504065329037157513,
   1369211783422210105682386147678083630919060014347865239013651,
   1131485522585429935822810203015004659315917034912937642725927,
   1459502023041364733874639359859428017370732572934478867801166,
   1312066001823739192207316627377693432219262152086164900300957,
   1017193959388488108872671162414224261916321310389536965300539,
   1230918896647481079974361278657867222571541123887677512950390,
   854899749035971884406760464974571842620879253992562190599405,
   906330475942448631042539883778562383980657011093727963548122,
   1009191929755402124314098721386543466700212525296059509445556,
   1214914837381309110857216396602505632139323553700722601240424,
   822891630503627946172470700863848661756444113618652367179473,
   842314238877760754573960355557116022251786730345908316708258,
   881159455626026371376939664943650743242471963800420215765828,
   958849889122557604982898283716720185223842430709444013880968,
   1114230756115620072194815521262859069186583364527491610111248,
   1424992490101745006618649996355136837112065232163586802571808,
   1243046935944499737695337900369111071701927470544380769842241,
   879155827630009199848713708397059540881651947305968704383107,
   954842633130523261926446370623537780502202397720540991115526,
   1106216244131551386081911695076494259743303298549685564580364,
   1408963466133607634392842343982407218225505100207974711510040,
   1210988888008224993243722595623651833928807206633156587718705,
   815039731757459710945483098906141065335411419483520340136035,
   826610441385424284119985151641700829409721342075644262621382,
   849751860641353430468989257112820357558341187259892107592076,
   896034699153211723166997468055059413855580877628387797533464,
   988600376176928308563013889939537526450060258365379177416240,
   1173731730224361479355046733708493751639019019839361937181792,
   1543994438319227820939112421246406202016936542787327456712896,
   1481050832379465366336262750151649801511670091791862078124417,
   1355163620499940457130563407962137000501137189800931320947459,
   1103389196740890638719164723583111398480071385819069806593543,
   1403309371352286139667348400995641495699041274746743195536398,
   1199680698445582003792734709650120388875879555710693555771421,
   1595892374761668869814488373129659476490657614529990693892154,
   1584846705264347464087014653918156350459112235277188552482933,
   1562755366269704652632067215495150098396021476771584269664491,
   1518572688280419029722172338649137594269839959760375704027607,
   1430207332301847783902382584957112586017476925737958572753839,
   1253476620344705292262803077573062569512750857693124310206303,
   900015196430420308983644062804962536503298721603455785111231,
   996561370731345480196307079439343771745495946315515152571774,
   1189653719333195822621633112708106242229890395739633887492860,
   1575838416536896507472285179245631183198679294587871357335032,
   1544738788814802739402608266150099763875155595392949879368689,
   1482539533370615203263254439959036925228108197003106923436003,
   1358141022482240130984546787576911247934013400223421011570631,
   1109344000705489986427131482812659893345823806664049187839887,
   1415218979281484835083281919454738485430546116436701958029086,
   1223499914303979394624601746568314368338889239090611080756797,
   840061784348968513707241400795466134155575484398429326212219,
   876654546568441889643501755420350967050049471905462234773750,
   949840071007388641516022464670120632838997446919528051896812,
   1096211119885282145261063883169659964416893396947659686142936,
   1388953217641069152751146720168738627572685297003922954635184,
   1170968391023148029960331347996314652623167600225053073968993,
   1538467759916800922149681649822048003985233703558709730287298,
   1469997475574611568757401207302933405448264413334626625273221,
   1333056906890232861972840322264704208374325832886460415245067,
   1059175769521475448403718552188245814226448671990127995188759,
   1314882516913455759036456058205910327191795847088859572726830,
   1022826989567921242530950024070658051861388700394926310152285]

/-- For `j = 100 … 198`: the generators whose sum is shift `j`. -/
def shiftCert199 : List (List ℕ) :=
  [[0, 1, 2, 4, 5, 6, 8, 13, 16, 17, 20, 21, 22, 25, 28, 29, 30, 31, 32, 34, 40, 41, 42, 46, 47, 48, 50, 52, 54, 55, 56, 60, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 76, 79, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98],
   [1, 2, 3, 5, 6, 7, 9, 14, 17, 18, 21, 22, 23, 26, 29, 30, 31, 32, 33, 35, 41, 42, 43, 47, 48, 49, 51, 53, 55, 56, 57, 61, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 77, 80, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99],
   [0, 1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 33, 36, 40, 41, 43, 44, 46, 47, 49, 55, 57, 58, 60, 63, 67, 69, 70, 72, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 94, 96, 99],
   [0, 5, 11, 13, 14, 18, 19, 24, 26, 31, 32, 37, 40, 44, 45, 46, 52, 54, 55, 58, 59, 60, 61, 62, 63, 65, 66, 69, 70, 72, 75, 77, 80, 84, 86, 88, 89, 90, 91, 92, 93, 96, 98],
   [1, 6, 12, 14, 15, 19, 20, 25, 27, 32, 33, 38, 41, 45, 46, 47, 53, 55, 56, 59, 60, 61, 62, 63, 64, 66, 67, 70, 71, 73, 76, 78, 81, 85, 87, 89, 90, 91, 92, 93, 94, 97, 99],
   [0, 1, 4, 5, 6, 7, 8, 15, 17, 22, 25, 26, 29, 30, 31, 32, 33, 39, 40, 41, 50, 52, 55, 57, 61, 66, 67, 69, 73, 74, 76, 77, 83, 85, 87, 89, 94, 96, 97],
   [1, 2, 5, 6, 7, 8, 9, 16, 18, 23, 26, 27, 30, 31, 32, 33, 34, 40, 41, 42, 51, 53, 56, 58, 62, 67, 68, 70, 74, 75, 77, 78, 84, 86, 88, 90, 95, 97, 98],
   [2, 3, 6, 7, 8, 9, 10, 17, 19, 24, 27, 28, 31, 32, 33, 34, 35, 41, 42, 43, 52, 54, 57, 59, 63, 68, 69, 71, 75, 76, 78, 79, 85, 87, 89, 91, 96, 98, 99],
   [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 16, 17, 18, 21, 22, 30, 31, 33, 35, 36, 40, 41, 43, 44, 46, 47, 48, 50, 52, 53, 54, 56, 58, 62, 63, 65, 66, 68, 70, 71, 73, 77, 80, 82, 83, 85, 87, 89, 91, 93, 95, 96, 98, 99],
   [0, 3, 5, 7, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 25, 28, 29, 30, 36, 37, 40, 44, 45, 46, 49, 50, 51, 52, 53, 56, 57, 59, 60, 62, 65, 67, 68, 73, 74, 76, 78, 79, 81, 82, 84, 85, 87, 89, 91, 93, 94, 95, 98, 99],
   [0, 2, 5, 11, 12, 14, 15, 16, 19, 24, 25, 26, 28, 32, 34, 37, 38, 40, 42, 45, 48, 51, 53, 55, 56, 57, 58, 61, 62, 64, 65, 71, 72, 73, 74, 75, 76, 77, 80, 87, 89, 91, 93, 94, 97, 98, 99],
   [0, 2, 3, 4, 5, 8, 12, 15, 21, 22, 26, 27, 28, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 43, 47, 48, 49, 50, 55, 57, 58, 59, 60, 64, 68, 69, 71, 74, 75, 77, 78, 79, 81, 82, 83, 85, 86, 87, 89, 91, 93, 94, 96, 97, 99],
   [0, 2, 3, 8, 9, 17, 20, 21, 23, 25, 27, 30, 33, 35, 36, 39, 42, 43, 44, 46, 47, 49, 51, 52, 54, 55, 58, 59, 61, 62, 63, 64, 66, 68, 70, 71, 73, 75, 78, 80, 84, 85, 89, 91, 93, 94, 96],
   [1, 3, 4, 9, 10, 18, 21, 22, 24, 26, 28, 31, 34, 36, 37, 40, 43, 44, 45, 47, 48, 50, 52, 53, 55, 56, 59, 60, 62, 63, 64, 65, 67, 69, 71, 72, 74, 76, 79, 81, 85, 86, 90, 92, 94, 95, 97],
   [2, 4, 5, 10, 11, 19, 22, 23, 25, 27, 29, 32, 35, 37, 38, 41, 44, 45, 46, 48, 49, 51, 53, 54, 56, 57, 60, 61, 63, 64, 65, 66, 68, 70, 72, 73, 75, 77, 80, 82, 86, 87, 91, 93, 95, 96, 98],
   [3, 5, 6, 11, 12, 20, 23, 24, 26, 28, 30, 33, 36, 38, 39, 42, 45, 46, 47, 49, 50, 52, 54, 55, 57, 58, 61, 62, 64, 65, 66, 67, 69, 71, 73, 74, 76, 78, 81, 83, 87, 88, 92, 94, 96, 97, 99],
   [0, 1, 2, 5, 7, 8, 12, 16, 17, 20, 22, 24, 27, 28, 30, 32, 37, 39, 41, 42, 43, 51, 52, 53, 54, 58, 59, 60, 64, 67, 69, 70, 71, 73, 74, 75, 76, 77, 83, 84, 85, 86, 87, 90, 91, 92, 96],
   [1, 2, 3, 6, 8, 9, 13, 17, 18, 21, 23, 25, 28, 29, 31, 33, 38, 40, 42, 43, 44, 52, 53, 54, 55, 59, 60, 61, 65, 68, 70, 71, 72, 74, 75, 76, 77, 78, 84, 85, 86, 87, 88, 91, 92, 93, 97],
   [2, 3, 4, 7, 9, 10, 14, 18, 19, 22, 24, 26, 29, 30, 32, 34, 39, 41, 43, 44, 45, 53, 54, 55, 56, 60, 61, 62, 66, 69, 71, 72, 73, 75, 76, 77, 78, 79, 85, 86, 87, 88, 89, 92, 93, 94, 98],
   [3, 4, 5, 8, 10, 11, 15, 19, 20, 23, 25, 27, 30, 31, 33, 35, 40, 42, 44, 45, 46, 54, 55, 56, 57, 61, 62, 63, 67, 70, 72, 73, 74, 76, 77, 78, 79, 80, 86, 87, 88, 89, 90, 93, 94, 95, 99],
   [0, 1, 2, 8, 9, 11, 12, 13, 17, 22, 24, 25, 26, 29, 30, 36, 40, 42, 43, 45, 48, 50, 52, 54, 57, 58, 60, 65, 66, 69, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 92, 93, 94, 97, 98],
   [1, 2, 3, 9, 10, 12, 13, 14, 18, 23, 25, 26, 27, 30, 31, 37, 41, 43, 44, 46, 49, 51, 53, 55, 58, 59, 61, 66, 67, 70, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 93, 94, 95, 98, 99],
   [0, 1, 3, 5, 6, 8, 10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 34, 38, 40, 41, 44, 45, 46, 48, 55, 59, 63, 64, 65, 66, 67, 69, 72, 73, 74, 77, 78, 80, 84, 86, 89, 90, 91, 92, 93, 94, 97, 98, 99],
   [0, 5, 7, 8, 9, 11, 12, 13, 15, 18, 23, 26, 27, 29, 32, 34, 35, 39, 40, 45, 48, 49, 50, 52, 54, 55, 62, 63, 67, 69, 70, 71, 72, 74, 75, 76, 78, 81, 82, 83, 86, 88, 89, 94, 96, 97, 99],
   [0, 2, 4, 5, 9, 10, 12, 14, 17, 19, 20, 21, 22, 24, 25, 27, 29, 31, 32, 33, 34, 35, 36, 42, 47, 48, 49, 51, 52, 53, 54, 60, 62, 65, 66, 69, 70, 75, 77, 84, 85, 86, 88, 91, 92, 93, 96],
   [1, 3, 5, 6, 10, 11, 13, 15, 18, 20, 21, 22, 23, 25, 26, 28, 30, 32, 33, 34, 35, 36, 37, 43, 48, 49, 50, 52, 53, 54, 55, 61, 63, 66, 67, 70, 71, 76, 78, 85, 86, 87, 89, 92, 93, 94, 97],
   [2, 4, 6, 7, 11, 12, 14, 16, 19, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 44, 49, 50, 51, 53, 54, 55, 56, 62, 64, 67, 68, 71, 72, 77, 79, 86, 87, 88, 90, 93, 94, 95, 98],
   [3, 5, 7, 8, 12, 13, 15, 17, 20, 22, 23, 24, 25, 27, 28, 30, 32, 34, 35, 36, 37, 38, 39, 45, 50, 51, 52, 54, 55, 56, 57, 63, 65, 68, 69, 72, 73, 78, 80, 87, 88, 89, 91, 94, 95, 96, 99],
   [0, 1, 2, 5, 9, 14, 17, 18, 20, 22, 23, 24, 26, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 47, 48, 50, 51, 53, 54, 57, 58, 60, 62, 63, 65, 68, 70, 71, 72, 74, 76, 81, 82, 83, 85, 86, 87, 91, 93, 98],
   [1, 2, 3, 6, 10, 15, 18, 19, 21, 23, 24, 25, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 48, 49, 51, 52, 54, 55, 58, 59, 61, 63, 64, 66, 69, 71, 72, 73, 75, 77, 82, 83, 84, 86, 87, 88, 92, 94, 99],
   [0, 1, 3, 5, 6, 7, 8, 11, 13, 17, 19, 21, 24, 26, 29, 30, 31, 35, 36, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 53, 54, 59, 63, 66, 67, 68, 69, 70, 71, 74, 78, 79, 82, 84, 86, 90, 91, 92, 96, 97, 98],
   [1, 2, 4, 6, 7, 8, 9, 12, 14, 18, 20, 22, 25, 27, 30, 31, 32, 36, 37, 38, 39, 40, 43, 44, 45, 47, 48, 49, 50, 54, 55, 60, 64, 67, 68, 69, 70, 71, 72, 75, 79, 80, 83, 85, 87, 91, 92, 93, 97, 98, 99],
   [0, 1, 3, 4, 6, 7, 9, 10, 15, 16, 17, 19, 20, 22, 23, 25, 26, 29, 30, 33, 34, 37, 38, 39, 42, 44, 45, 47, 49, 51, 52, 54, 60, 61, 62, 63, 64, 66, 70, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 94, 95, 96, 97, 99],
   [0, 6, 7, 10, 11, 13, 18, 22, 23, 24, 25, 26, 27, 28, 29, 32, 35, 38, 39, 41, 42, 43, 45, 47, 53, 54, 56, 60, 61, 66, 67, 68, 69, 72, 73, 76, 79, 80, 81, 84, 87, 89, 93],
   [1, 7, 8, 11, 12, 14, 19, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 39, 40, 42, 43, 44, 46, 48, 54, 55, 57, 61, 62, 67, 68, 69, 70, 73, 74, 77, 80, 81, 82, 85, 88, 90, 94],
   [2, 8, 9, 12, 13, 15, 20, 24, 25, 26, 27, 28, 29, 30, 31, 34, 37, 40, 41, 43, 44, 45, 47, 49, 55, 56, 58, 62, 63, 68, 69, 70, 71, 74, 75, 78, 81, 82, 83, 86, 89, 91, 95],
   [3, 9, 10, 13, 14, 16, 21, 25, 26, 27, 28, 29, 30, 31, 32, 35, 38, 41, 42, 44, 45, 46, 48, 50, 56, 57, 59, 63, 64, 69, 70, 71, 72, 75, 76, 79, 82, 83, 84, 87, 90, 92, 96],
   [4, 10, 11, 14, 15, 17, 22, 26, 27, 28, 29, 30, 31, 32, 33, 36, 39, 42, 43, 45, 46, 47, 49, 51, 57, 58, 60, 64, 65, 70, 71, 72, 73, 76, 77, 80, 83, 84, 85, 88, 91, 93, 97],
   [5, 11, 12, 15, 16, 18, 23, 27, 28, 29, 30, 31, 32, 33, 34, 37, 40, 43, 44, 46, 47, 48, 50, 52, 58, 59, 61, 65, 66, 71, 72, 73, 74, 77, 78, 81, 84, 85, 86, 89, 92, 94, 98],
   [6, 12, 13, 16, 17, 19, 24, 28, 29, 30, 31, 32, 33, 34, 35, 38, 41, 44, 45, 47, 48, 49, 51, 53, 59, 60, 62, 66, 67, 72, 73, 74, 75, 78, 79, 82, 85, 86, 87, 90, 93, 95, 99],
   [0, 1, 2, 4, 5, 6, 7, 8, 14, 16, 18, 21, 22, 28, 33, 35, 36, 39, 40, 41, 45, 47, 49, 55, 56, 61, 62, 64, 65, 66, 67, 69, 71, 72, 74, 75, 80, 82, 85, 89, 90, 92, 93, 94, 95, 97, 98],
   [1, 2, 3, 5, 6, 7, 8, 9, 15, 17, 19, 22, 23, 29, 34, 36, 37, 40, 41, 42, 46, 48, 50, 56, 57, 62, 63, 65, 66, 67, 68, 70, 72, 73, 75, 76, 81, 83, 86, 90, 91, 93, 94, 95, 96, 98, 99],
   [0, 1, 3, 5, 7, 9, 10, 13, 17, 18, 21, 22, 23, 24, 25, 28, 29, 31, 32, 34, 35, 37, 38, 40, 43, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 65, 67, 72, 74, 77, 79, 83, 84, 85, 86, 88, 89, 90, 93, 94, 98, 99],
   [0, 5, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 31, 33, 34, 35, 36, 38, 39, 40, 42, 44, 46, 48, 49, 51, 53, 54, 57, 58, 59, 60, 61, 62, 64, 65, 69, 71, 72, 75, 76, 78, 79, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 98, 99],
   [0, 2, 4, 5, 8, 11, 12, 13, 14, 15, 16, 18, 19, 24, 27, 28, 30, 31, 35, 36, 37, 39, 42, 43, 45, 46, 48, 49, 56, 58, 59, 61, 64, 68, 69, 70, 71, 77, 80, 81, 82, 84, 86, 87, 88, 90, 91, 92, 94, 96, 99],
   [0, 2, 3, 4, 8, 9, 12, 14, 15, 19, 21, 22, 30, 34, 36, 37, 38, 41, 42, 43, 44, 48, 49, 52, 54, 55, 56, 57, 59, 63, 64, 66, 68, 70, 73, 76, 78, 79, 81, 86, 90, 96, 98],
   [1, 3, 4, 5, 9, 10, 13, 15, 16, 20, 22, 23, 31, 35, 37, 38, 39, 42, 43, 44, 45, 49, 50, 53, 55, 56, 57, 58, 60, 64, 65, 67, 69, 71, 74, 77, 79, 80, 82, 87, 91, 97, 99],
   [0, 1, 8, 10, 11, 13, 14, 20, 22, 23, 24, 25, 28, 29, 30, 31, 34, 36, 38, 39, 41, 42, 43, 44, 45, 47, 48, 51, 52, 55, 57, 58, 59, 60, 61, 62, 63, 64, 69, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 85, 86, 87, 89, 90, 91, 93, 95, 96, 97],
   [1, 2, 9, 11, 12, 14, 15, 21, 23, 24, 25, 26, 29, 30, 31, 32, 35, 37, 39, 40, 42, 43, 44, 45, 46, 48, 49, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 70, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 86, 87, 88, 90, 91, 92, 94, 96, 97, 98],
   [2, 3, 10, 12, 13, 15, 16, 22, 24, 25, 26, 27, 30, 31, 32, 33, 36, 38, 40, 41, 43, 44, 45, 46, 47, 49, 50, 53, 54, 57, 59, 60, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 78, 80, 81, 82, 83, 84, 87, 88, 89, 91, 92, 93, 95, 97, 98, 99],
   [0, 1, 2, 3, 5, 6, 8, 11, 14, 20, 21, 22, 23, 26, 27, 29, 30, 33, 37, 39, 40, 44, 45, 51, 52, 56, 58, 61, 67, 68, 69, 71, 74, 78, 81, 84, 86, 87, 91, 94, 95, 97, 99],
   [0, 3, 5, 7, 8, 9, 12, 13, 15, 16, 17, 20, 23, 24, 25, 27, 29, 32, 38, 42, 45, 47, 48, 50, 53, 54, 55, 56, 57, 59, 60, 63, 64, 65, 66, 70, 71, 73, 75, 76, 83, 86, 89, 90, 91, 93, 97],
   [1, 4, 6, 8, 9, 10, 13, 14, 16, 17, 18, 21, 24, 25, 26, 28, 30, 33, 39, 43, 46, 48, 49, 51, 54, 55, 56, 57, 58, 60, 61, 64, 65, 66, 67, 71, 72, 74, 76, 77, 84, 87, 90, 91, 92, 94, 98],
   [2, 5, 7, 9, 10, 11, 14, 15, 17, 18, 19, 22, 25, 26, 27, 29, 31, 34, 40, 44, 47, 49, 50, 52, 55, 56, 57, 58, 59, 61, 62, 65, 66, 67, 68, 72, 73, 75, 77, 78, 85, 88, 91, 92, 93, 95, 99],
   [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 31, 34, 35, 40, 42, 45, 46, 47, 51, 52, 53, 54, 55, 57, 58, 59, 64, 65, 67, 71, 72, 74, 78, 82, 83, 85, 87, 88, 90, 91, 94, 95, 97, 98],
   [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 32, 35, 36, 41, 43, 46, 47, 48, 52, 53, 54, 55, 56, 58, 59, 60, 65, 66, 68, 72, 73, 75, 79, 83, 84, 86, 88, 89, 91, 92, 95, 96, 98, 99],
   [0, 1, 3, 7, 8, 12, 14, 15, 16, 19, 22, 23, 24, 27, 30, 32, 33, 34, 36, 37, 40, 41, 44, 46, 49, 50, 52, 53, 57, 59, 61, 62, 63, 64, 65, 67, 68, 71, 72, 74, 79, 80, 82, 83, 84, 86, 88, 91, 95, 98, 99],
   [0, 5, 6, 9, 15, 21, 22, 23, 24, 29, 30, 32, 33, 35, 37, 38, 40, 45, 46, 48, 51, 52, 53, 55, 56, 58, 71, 75, 76, 79, 80, 81, 82, 84, 86, 88, 90, 91, 93, 95, 97, 98, 99],
   [0, 2, 4, 5, 7, 8, 10, 13, 17, 20, 21, 23, 24, 28, 29, 32, 33, 36, 38, 39, 40, 42, 48, 49, 50, 53, 55, 57, 59, 60, 62, 63, 64, 65, 66, 68, 69, 71, 73, 77, 79, 80, 81, 86, 88, 90, 93, 94, 95, 97, 99],
   [0, 2, 3, 4, 9, 11, 13, 14, 16, 17, 18, 20, 24, 28, 31, 32, 33, 37, 39, 42, 43, 46, 47, 48, 49, 51, 52, 55, 58, 61, 62, 67, 68, 70, 71, 73, 74, 76, 78, 79, 80, 81, 83, 85, 86, 88, 90, 92, 93, 94, 97],
   [1, 3, 4, 5, 10, 12, 14, 15, 17, 18, 19, 21, 25, 29, 32, 33, 34, 38, 40, 43, 44, 47, 48, 49, 50, 52, 53, 56, 59, 62, 63, 68, 69, 71, 72, 74, 75, 77, 79, 80, 81, 82, 84, 86, 87, 89, 91, 93, 94, 95, 98],
   [2, 4, 5, 6, 11, 13, 15, 16, 18, 19, 20, 22, 26, 30, 33, 34, 35, 39, 41, 44, 45, 48, 49, 50, 51, 53, 54, 57, 60, 63, 64, 69, 70, 72, 73, 75, 76, 78, 80, 81, 82, 83, 85, 87, 88, 90, 92, 94, 95, 96, 99],
   [0, 1, 2, 3, 4, 7, 8, 12, 13, 14, 19, 22, 23, 25, 27, 28, 29, 30, 32, 35, 36, 41, 45, 47, 48, 49, 51, 56, 58, 60, 61, 62, 63, 66, 68, 69, 70, 72, 74, 77, 81, 84, 85, 87, 90, 92, 98],
   [1, 2, 3, 4, 5, 8, 9, 13, 14, 15, 20, 23, 24, 26, 28, 29, 30, 31, 33, 36, 37, 42, 46, 48, 49, 50, 52, 57, 59, 61, 62, 63, 64, 67, 69, 70, 71, 73, 75, 78, 82, 85, 86, 88, 91, 93, 99],
   [0, 1, 3, 8, 9, 10, 13, 14, 15, 17, 20, 22, 24, 27, 28, 37, 38, 40, 41, 42, 43, 46, 48, 49, 51, 52, 53, 54, 55, 56, 58, 66, 69, 70, 73, 74, 82, 85, 88, 90, 91, 93, 94, 95, 96, 97, 98],
   [1, 2, 4, 9, 10, 11, 14, 15, 16, 18, 21, 23, 25, 28, 29, 38, 39, 41, 42, 43, 44, 47, 49, 50, 52, 53, 54, 55, 56, 57, 59, 67, 70, 71, 74, 75, 83, 86, 89, 91, 92, 94, 95, 96, 97, 98, 99],
   [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 19, 20, 21, 24, 25, 26, 28, 31, 32, 34, 39, 41, 43, 44, 45, 46, 47, 51, 52, 53, 57, 58, 62, 63, 64, 65, 66, 69, 73, 75, 79, 82, 83, 84, 85, 86, 88, 89, 91, 99],
   [0, 6, 7, 8, 9, 11, 12, 14, 17, 26, 27, 28, 30, 31, 33, 34, 35, 41, 44, 45, 50, 53, 55, 56, 58, 59, 60, 62, 67, 68, 69, 70, 71, 72, 73, 74, 79, 80, 82, 84, 88, 91, 93, 95, 96, 97, 98],
   [1, 7, 8, 9, 10, 12, 13, 15, 18, 27, 28, 29, 31, 32, 34, 35, 36, 42, 45, 46, 51, 54, 56, 57, 59, 60, 61, 63, 68, 69, 70, 71, 72, 73, 74, 75, 80, 81, 83, 85, 89, 92, 94, 96, 97, 98, 99],
   [0, 1, 4, 5, 6, 9, 10, 11, 14, 17, 19, 20, 21, 22, 25, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 48, 50, 54, 56, 57, 58, 61, 63, 65, 66, 68, 70, 74, 75, 79, 81, 83, 84, 85, 87, 88, 89, 91, 92, 96, 99],
   [0, 4, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 23, 25, 26, 28, 29, 30, 31, 35, 36, 37, 38, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 63, 65, 67, 68, 72, 73, 75, 79, 80, 83, 84, 87, 91, 95, 96, 98],
   [1, 5, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 24, 26, 27, 29, 30, 31, 32, 36, 37, 38, 39, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 64, 66, 68, 69, 73, 74, 76, 80, 81, 84, 85, 88, 92, 96, 97, 99],
   [0, 1, 4, 5, 8, 9, 10, 12, 14, 15, 16, 18, 19, 21, 22, 27, 29, 33, 34, 37, 38, 39, 41, 45, 47, 49, 51, 53, 55, 58, 59, 61, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 83, 87, 88, 90, 91, 92, 95, 96],
   [1, 2, 5, 6, 9, 10, 11, 13, 15, 16, 17, 19, 20, 22, 23, 28, 30, 34, 35, 38, 39, 40, 42, 46, 48, 50, 52, 54, 56, 59, 60, 62, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 84, 88, 89, 91, 92, 93, 96, 97],
   [2, 3, 6, 7, 10, 11, 12, 14, 16, 17, 18, 20, 21, 23, 24, 29, 31, 35, 36, 39, 40, 41, 43, 47, 49, 51, 53, 55, 57, 60, 61, 63, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 85, 89, 90, 92, 93, 94, 97, 98],
   [3, 4, 7, 8, 11, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 30, 32, 36, 37, 40, 41, 42, 44, 48, 50, 52, 54, 56, 58, 61, 62, 64, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 86, 90, 91, 93, 94, 95, 98, 99],
   [0, 1, 2, 6, 9, 12, 14, 17, 18, 19, 21, 23, 26, 28, 29, 30, 32, 33, 34, 37, 38, 40, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 64, 66, 67, 69, 70, 73, 74, 75, 77, 78, 80, 81, 82, 86, 88, 89, 90, 93, 94, 97, 98, 99],
   [0, 3, 4, 5, 6, 7, 8, 10, 15, 16, 17, 18, 19, 21, 24, 25, 27, 28, 32, 33, 35, 38, 39, 40, 42, 44, 49, 51, 53, 56, 57, 58, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 74, 75, 78, 81, 85, 86, 88, 92, 93, 94, 96, 97, 99],
   [0, 2, 7, 9, 11, 13, 18, 19, 21, 26, 30, 31, 32, 33, 36, 39, 42, 43, 45, 46, 47, 48, 55, 56, 57, 58, 59, 60, 66, 67, 69, 70, 72, 74, 75, 83, 85, 88, 90, 91, 92, 94, 96],
   [1, 3, 8, 10, 12, 14, 19, 20, 22, 27, 31, 32, 33, 34, 37, 40, 43, 44, 46, 47, 48, 49, 56, 57, 58, 59, 60, 61, 67, 68, 70, 71, 73, 75, 76, 84, 86, 89, 91, 92, 93, 95, 97],
   [2, 4, 9, 11, 13, 15, 20, 21, 23, 28, 32, 33, 34, 35, 38, 41, 44, 45, 47, 48, 49, 50, 57, 58, 59, 60, 61, 62, 68, 69, 71, 72, 74, 76, 77, 85, 87, 90, 92, 93, 94, 96, 98],
   [3, 5, 10, 12, 14, 16, 21, 22, 24, 29, 33, 34, 35, 36, 39, 42, 45, 46, 48, 49, 50, 51, 58, 59, 60, 61, 62, 63, 69, 70, 72, 73, 75, 77, 78, 86, 88, 91, 93, 94, 95, 97, 99],
   [0, 1, 2, 5, 8, 11, 15, 16, 20, 21, 23, 28, 29, 31, 32, 35, 36, 37, 41, 42, 43, 48, 49, 51, 54, 55, 56, 59, 61, 65, 66, 68, 69, 70, 72, 74, 78, 82, 83, 85, 86, 88, 90, 91, 93, 94, 97],
   [1, 2, 3, 6, 9, 12, 16, 17, 21, 22, 24, 29, 30, 32, 33, 36, 37, 38, 42, 43, 44, 49, 50, 52, 55, 56, 57, 60, 62, 66, 67, 69, 70, 71, 73, 75, 79, 83, 84, 86, 87, 89, 91, 92, 94, 95, 98],
   [2, 3, 4, 7, 10, 13, 17, 18, 22, 23, 25, 30, 31, 33, 34, 37, 38, 39, 43, 44, 45, 50, 51, 53, 56, 57, 58, 61, 63, 67, 68, 70, 71, 72, 74, 76, 80, 84, 85, 87, 88, 90, 92, 93, 95, 96, 99],
   [0, 1, 2, 3, 6, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 35, 38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 55, 56, 57, 58, 59, 60, 63, 65, 66, 75, 76, 77, 79, 81, 82, 83, 87, 90, 92, 94, 95, 98],
   [1, 2, 3, 4, 7, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 36, 39, 40, 42, 43, 45, 46, 48, 49, 51, 52, 56, 57, 58, 59, 60, 61, 64, 66, 67, 76, 77, 78, 80, 82, 83, 84, 88, 91, 93, 95, 96, 99],
   [0, 1, 3, 6, 15, 17, 18, 19, 23, 24, 26, 27, 29, 34, 37, 42, 43, 44, 48, 49, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 66, 67, 69, 71, 72, 73, 76, 77, 78, 81, 82, 84, 86, 87, 88, 90, 91, 93, 94, 95, 98],
   [1, 2, 4, 7, 16, 18, 19, 20, 24, 25, 27, 28, 30, 35, 38, 43, 44, 45, 49, 50, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 67, 68, 70, 72, 73, 74, 77, 78, 79, 82, 83, 85, 87, 88, 89, 91, 92, 94, 95, 96, 99],
   [0, 1, 3, 4, 6, 13, 16, 19, 22, 26, 30, 32, 34, 36, 39, 40, 41, 42, 44, 45, 47, 48, 51, 52, 54, 57, 58, 59, 61, 62, 64, 72, 74, 75, 76, 78, 80, 82, 84, 85, 87, 91, 98],
   [1, 2, 4, 5, 7, 14, 17, 20, 23, 27, 31, 33, 35, 37, 40, 41, 42, 43, 45, 46, 48, 49, 52, 53, 55, 58, 59, 60, 62, 63, 65, 73, 75, 76, 77, 79, 81, 83, 85, 86, 88, 92, 99],
   [0, 1, 3, 4, 13, 15, 16, 17, 18, 20, 22, 24, 25, 29, 30, 31, 36, 38, 40, 43, 44, 48, 49, 52, 53, 55, 59, 61, 62, 65, 68, 69, 71, 72, 73, 74, 77, 78, 79, 80, 83, 84, 85, 88, 90, 91, 92, 95, 96, 97, 98],
   [1, 2, 4, 5, 14, 16, 17, 18, 19, 21, 23, 25, 26, 30, 31, 32, 37, 39, 41, 44, 45, 49, 50, 53, 54, 56, 60, 62, 63, 66, 69, 70, 72, 73, 74, 75, 78, 79, 80, 81, 84, 85, 86, 89, 91, 92, 93, 96, 97, 98, 99],
   [0, 1, 3, 4, 8, 13, 15, 16, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 33, 34, 38, 41, 45, 47, 48, 51, 52, 56, 57, 60, 61, 62, 65, 66, 67, 68, 69, 70, 72, 74, 75, 80, 81, 83, 88, 89, 91, 94, 95, 96, 99],
   [0, 6, 8, 9, 13, 14, 19, 21, 26, 27, 32, 35, 39, 40, 41, 47, 49, 50, 53, 54, 55, 56, 57, 58, 60, 61, 64, 65, 67, 70, 72, 75, 79, 81, 83, 84, 85, 86, 87, 88, 91, 93, 98],
   [1, 7, 9, 10, 14, 15, 20, 22, 27, 28, 33, 36, 40, 41, 42, 48, 50, 51, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 68, 71, 73, 76, 80, 82, 84, 85, 86, 87, 88, 89, 92, 94, 99],
   [0, 1, 4, 5, 6, 10, 11, 13, 15, 17, 20, 22, 23, 25, 30, 31, 32, 37, 40, 43, 46, 47, 48, 49, 50, 51, 54, 57, 58, 59, 64, 65, 67, 68, 71, 73, 74, 76, 77, 79, 81, 82, 91, 92, 96, 97, 98],
   [1, 2, 5, 6, 7, 11, 12, 14, 16, 18, 21, 23, 24, 26, 31, 32, 33, 38, 41, 44, 47, 48, 49, 50, 51, 52, 55, 58, 59, 60, 65, 66, 68, 69, 72, 74, 75, 77, 78, 80, 82, 83, 92, 93, 97, 98, 99],
   [0, 1, 3, 4, 5, 7, 12, 15, 16, 19, 20, 21, 24, 27, 28, 29, 30, 31, 33, 39, 40, 41, 45, 46, 47, 49, 51, 53, 54, 55, 59, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 75, 78, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99]]

/-- For each generator: the generators whose sum is its image under `swapP 199`. -/
def swapCert199 : List (List ℕ) :=
  [[2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [1, 3, 4, 5, 7, 12, 15, 16, 19, 20, 21, 24, 27, 28, 29, 30, 31, 33, 39, 40, 41, 45, 46, 47, 49, 51, 53, 54, 55, 59, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 75, 78, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99],
   [0, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 2, 3, 10, 12, 13, 15, 16, 22, 24, 25, 26, 27, 30, 31, 32, 33, 36, 38, 40, 41, 43, 44, 45, 46, 47, 49, 50, 53, 54, 57, 59, 60, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 78, 80, 81, 82, 83, 84, 87, 88, 89, 91, 92, 93, 95, 97, 98, 99],
   [2, 3, 4, 9, 11, 13, 14, 16, 17, 18, 20, 24, 28, 31, 32, 33, 37, 39, 42, 43, 46, 47, 48, 49, 51, 52, 55, 58, 61, 62, 67, 68, 70, 71, 73, 74, 76, 78, 79, 80, 81, 83, 85, 86, 88, 90, 92, 93, 94, 97],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [1, 3, 5, 7, 9, 10, 13, 17, 18, 21, 22, 23, 24, 25, 28, 29, 31, 32, 34, 35, 37, 38, 40, 43, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 65, 67, 72, 74, 77, 79, 83, 84, 85, 86, 88, 89, 90, 93, 94, 98, 99],
   [0, 2, 3, 6, 7, 10, 11, 12, 14, 16, 17, 18, 20, 21, 23, 24, 29, 31, 35, 36, 39, 40, 41, 43, 47, 49, 51, 53, 55, 57, 60, 61, 63, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 85, 89, 90, 92, 93, 94, 97, 98],
   [0, 22],
   [0, 1, 3, 8, 10, 12, 14, 19, 20, 22, 27, 31, 32, 33, 34, 37, 40, 43, 44, 46, 47, 48, 49, 56, 57, 58, 59, 60, 61, 67, 68, 70, 71, 73, 75, 76, 84, 86, 89, 91, 92, 93, 95, 97],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 18, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 1, 3, 7, 9, 10, 11, 17, 23, 27, 33, 37, 39, 40, 41, 44, 45, 47, 50, 52, 53, 56, 57, 60, 62, 66, 71, 72, 73, 74, 75, 78, 82, 83, 84, 86, 89, 90, 92, 93, 94, 98, 99],
   [0, 2, 5, 7, 9, 10, 11, 14, 15, 17, 18, 19, 22, 25, 26, 27, 29, 31, 34, 40, 44, 47, 49, 50, 52, 55, 56, 57, 58, 59, 61, 62, 65, 66, 67, 68, 72, 73, 75, 77, 78, 85, 88, 91, 92, 93, 95, 99],
   [0, 71],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 53, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 87],
   [1, 5, 6, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 25, 29, 30, 31, 32, 38, 45, 47, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 74, 75, 82, 84, 86, 88, 89, 92, 94, 96, 97, 98, 99],
   [0, 11],
   [0, 3, 5, 7, 8, 10, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 36, 39, 40, 44, 46, 48, 50, 51, 54, 55, 60, 62, 64, 74, 75, 76, 77, 78, 82, 83, 87, 88, 89, 90, 92, 93, 98, 99],
   [1, 3, 4, 6, 13, 16, 19, 22, 26, 30, 32, 34, 36, 39, 40, 41, 42, 44, 45, 47, 48, 51, 52, 54, 57, 58, 59, 61, 62, 64, 72, 74, 75, 76, 78, 80, 82, 84, 85, 87, 91, 98],
   [3, 4, 5, 8, 10, 12, 13, 15, 16, 21, 22, 24, 30, 34, 35, 38, 40, 41, 42, 43, 48, 49, 51, 54, 56, 60, 61, 64, 66, 67, 68, 70, 71, 74, 78, 82, 89, 90, 91, 92, 99],
   [2, 3, 5, 8, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 1, 2, 5, 6, 9, 10, 11, 13, 15, 16, 17, 19, 20, 22, 23, 28, 30, 34, 35, 38, 39, 40, 42, 46, 48, 50, 52, 54, 56, 59, 60, 62, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 84, 88, 89, 91, 92, 93, 96, 97],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [1, 3, 4, 13, 15, 16, 17, 18, 20, 22, 24, 25, 29, 30, 31, 36, 38, 40, 43, 44, 48, 49, 52, 53, 55, 59, 61, 62, 65, 68, 69, 71, 72, 73, 74, 77, 78, 79, 80, 83, 84, 85, 88, 90, 91, 92, 95, 96, 97, 98],
   [1, 2, 6, 9, 12, 14, 17, 18, 19, 21, 23, 26, 28, 29, 30, 32, 33, 34, 37, 38, 40, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 64, 66, 67, 69, 70, 73, 74, 75, 77, 78, 80, 81, 82, 86, 88, 89, 90, 93, 94, 97, 98, 99],
   [0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 14, 18, 20, 21, 23, 24, 30, 32, 35, 36, 39, 41, 42, 43, 44, 49, 50, 51, 54, 55, 57, 58, 59, 61, 65, 70, 71, 74, 75, 76, 77, 78, 80, 87, 90, 91, 92, 95, 96, 97, 99],
   [0, 2, 8, 9, 12, 13, 15, 20, 24, 25, 26, 27, 28, 29, 30, 31, 34, 37, 40, 41, 43, 44, 45, 47, 49, 55, 56, 58, 62, 63, 68, 69, 70, 71, 74, 75, 78, 81, 82, 83, 86, 89, 91, 95],
   [0, 48],
   [3, 4, 5, 6, 7, 8, 9, 10, 14, 19, 20, 21, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 42, 43, 45, 47, 49, 53, 55, 57, 58, 59, 66, 68, 69, 70, 71, 76, 78, 79, 82, 85, 86, 88, 89, 90, 91, 95, 96, 99],
   [0, 77],
   [5, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 31, 33, 34, 35, 36, 38, 39, 40, 42, 44, 46, 48, 49, 51, 53, 54, 57, 58, 59, 60, 61, 62, 64, 65, 69, 71, 72, 75, 76, 78, 79, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 98, 99],
   [0, 6],
   [0, 3, 4, 7, 9, 11, 12, 13, 16, 17, 21, 22, 29, 30, 36, 38, 39, 43, 44, 45, 47, 48, 49, 51, 53, 54, 55, 56, 58, 60, 63, 65, 67, 68, 70, 71, 72, 73, 76, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 95, 96, 97, 98],
   [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 16, 17, 18, 21, 22, 30, 31, 33, 35, 36, 40, 41, 43, 44, 46, 47, 48, 50, 52, 53, 54, 56, 58, 62, 63, 65, 66, 68, 70, 71, 73, 77, 80, 82, 83, 85, 87, 89, 91, 93, 95, 96, 98, 99],
   [1, 4, 5, 6, 7, 8, 15, 17, 22, 25, 26, 29, 30, 31, 32, 33, 39, 40, 41, 50, 52, 55, 57, 61, 66, 67, 69, 73, 74, 76, 77, 83, 85, 87, 89, 94, 96, 97],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 91, 93, 94, 96, 98, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [6, 8, 9, 13, 14, 19, 21, 26, 27, 32, 35, 39, 40, 41, 47, 49, 50, 53, 54, 55, 56, 57, 58, 60, 61, 64, 65, 67, 70, 72, 75, 79, 81, 83, 84, 85, 86, 87, 88, 91, 93, 98],
   [1, 3, 4, 5, 8, 12, 14, 15, 18, 20, 21, 22, 24, 25, 29, 30, 32, 33, 38, 39, 40, 41, 45, 49, 51, 52, 53, 55, 58, 62, 64, 66, 69, 71, 72, 74, 75, 76, 77, 78, 82, 83, 85, 86, 87, 92, 93, 95, 97],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 90, 91, 93, 94, 96, 98, 99],
   [0, 37],
   [1, 2, 3, 5, 6, 8, 9, 10, 11, 14, 15, 16, 19, 22, 23, 24, 25, 27, 28, 30, 38, 40, 41, 42, 43, 44, 46, 50, 51, 53, 54, 55, 57, 58, 60, 61, 63, 69, 71, 72, 73, 77, 81, 82, 90, 92, 96, 97, 98],
   [0, 84],
   [0, 1, 2, 3, 4, 7, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 36, 39, 40, 42, 43, 45, 46, 48, 49, 51, 52, 56, 57, 58, 59, 60, 61, 64, 66, 67, 76, 77, 78, 80, 82, 83, 84, 88, 91, 93, 95, 96, 99],
   [0, 3, 5, 7, 8, 12, 13, 15, 17, 20, 22, 23, 24, 25, 27, 28, 30, 32, 34, 35, 36, 37, 38, 39, 45, 50, 51, 52, 54, 55, 56, 57, 63, 65, 68, 69, 72, 73, 78, 80, 87, 88, 89, 91, 94, 95, 96, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 29, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 1, 7, 8, 11, 12, 14, 19, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 39, 40, 42, 43, 44, 46, 48, 54, 55, 57, 61, 62, 67, 68, 69, 70, 73, 74, 77, 80, 81, 82, 85, 88, 90, 94],
   [0, 1, 7, 9, 10, 14, 15, 20, 22, 27, 28, 33, 36, 40, 41, 42, 48, 50, 51, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 68, 71, 73, 76, 80, 82, 84, 85, 86, 87, 88, 89, 92, 94, 99],
   [0, 39],
   [0, 88],
   [0, 15],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 2, 3, 7, 10, 13, 15, 16, 18, 20, 22, 24, 26, 27, 28, 29, 30, 33, 34, 35, 39, 42, 43, 44, 47, 48, 49, 51, 52, 55, 56, 57, 58, 59, 63, 64, 66, 71, 74, 75, 77, 81, 83, 85, 86, 87, 88, 91, 93, 97, 98],
   [6, 7, 8, 9, 11, 12, 14, 17, 26, 27, 28, 30, 31, 33, 34, 35, 41, 44, 45, 50, 53, 55, 56, 58, 59, 60, 62, 67, 68, 69, 70, 71, 72, 73, 74, 79, 80, 82, 84, 88, 91, 93, 95, 96, 97, 98],
   [0, 1, 2, 4, 5, 14, 16, 17, 18, 19, 21, 23, 25, 26, 30, 31, 32, 37, 39, 41, 44, 45, 49, 50, 53, 54, 56, 60, 62, 63, 66, 69, 70, 72, 73, 74, 75, 78, 79, 80, 81, 84, 85, 86, 89, 91, 92, 93, 96, 97, 98, 99],
   [0, 24],
   [0, 1, 2, 3, 4, 11, 14, 15, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 32, 34, 37, 38, 39, 40, 41, 42, 43, 44, 49, 50, 53, 54, 55, 56, 57, 61, 62, 63, 68, 69, 71, 73, 74, 75, 78, 79, 81, 82, 83, 85, 88, 89, 90, 92, 93, 94, 95, 98, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 4, 10, 11, 14, 15, 17, 22, 26, 27, 28, 29, 30, 31, 32, 33, 36, 39, 42, 43, 45, 46, 47, 49, 51, 57, 58, 60, 64, 65, 70, 71, 72, 73, 76, 77, 80, 83, 84, 85, 88, 91, 93, 97],
   [0, 5, 11, 12, 15, 16, 18, 23, 27, 28, 29, 30, 31, 32, 33, 34, 37, 40, 43, 44, 46, 47, 48, 50, 52, 58, 59, 61, 65, 66, 71, 72, 73, 74, 77, 78, 81, 84, 85, 86, 89, 92, 94, 98],
   [0, 60],
   [0, 1, 5, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 24, 26, 27, 29, 30, 31, 32, 36, 37, 38, 39, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 64, 66, 68, 69, 73, 74, 76, 80, 81, 84, 85, 88, 92, 96, 97, 99],
   [1, 2, 3, 5, 6, 8, 11, 14, 20, 21, 22, 23, 26, 27, 29, 30, 33, 37, 39, 40, 44, 45, 51, 52, 56, 58, 61, 67, 68, 69, 71, 74, 78, 81, 84, 86, 87, 91, 94, 95, 97, 99],
   [0, 3],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 79, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 3, 4, 8, 11, 14, 16, 17, 19, 21, 23, 25, 27, 28, 29, 30, 31, 34, 35, 36, 40, 43, 44, 45, 48, 49, 50, 52, 53, 56, 57, 58, 59, 60, 64, 65, 67, 72, 75, 76, 78, 82, 84, 86, 87, 88, 89, 92, 94, 98, 99],
   [0, 54],
   [2, 3, 5, 8, 9, 10, 11, 12, 14, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 1, 4, 6, 8, 9, 10, 13, 14, 16, 17, 18, 21, 24, 25, 26, 28, 30, 33, 39, 43, 46, 48, 49, 51, 54, 55, 56, 57, 58, 60, 61, 64, 65, 66, 67, 71, 72, 74, 76, 77, 84, 87, 90, 91, 92, 94, 98],
   [0, 1, 2, 3, 4, 6, 8, 12, 14, 16, 17, 19, 21, 23, 24, 25, 28, 30, 31, 32, 34, 35, 36, 37, 41, 44, 45, 47, 48, 51, 59, 61, 62, 63, 64, 65, 67, 68, 69, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 93, 94, 98],
   [1, 5, 8, 11, 13, 14, 16, 18, 20, 22, 24, 25, 26, 27, 28, 31, 32, 33, 37, 40, 41, 42, 45, 46, 47, 49, 50, 53, 54, 55, 56, 57, 61, 62, 64, 69, 72, 73, 75, 79, 81, 83, 84, 85, 86, 89, 91, 95, 96],
   [0, 1, 2, 6, 7, 9, 10, 12, 13, 16, 17, 19, 20, 21, 22, 23, 26, 28, 29, 31, 32, 33, 35, 36, 37, 38, 39, 40, 45, 46, 48, 49, 50, 51, 53, 56, 57, 58, 62, 63, 64, 68, 71, 72, 74, 76, 77, 79, 84, 85, 86, 87, 89, 90, 92, 93, 94, 97, 99],
   [0, 3, 4, 9, 10, 13, 14, 15, 18, 19, 20, 22, 23, 27, 31, 32, 33, 35, 36, 37, 39, 40, 44, 46, 47, 48, 49, 50, 51, 54, 57, 61, 62, 66, 67, 68, 71, 72, 76, 78, 80, 81, 84, 85, 86, 88, 89, 90, 92, 93, 98],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 31, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [1, 2, 6, 8, 9, 12, 13, 15, 16, 18, 21, 24, 25, 26, 34, 35, 36, 37, 40, 42, 44, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 69, 71, 72, 77, 82, 86, 91, 92, 96, 97, 98, 99],
   [0, 68],
   [0, 97],
   [0, 1, 3, 4, 9, 10, 18, 21, 22, 24, 26, 28, 31, 34, 36, 37, 40, 43, 44, 45, 47, 48, 50, 52, 53, 55, 56, 59, 60, 62, 63, 64, 65, 67, 69, 71, 72, 74, 76, 79, 81, 85, 86, 90, 92, 94, 95, 97],
   [0, 1, 3, 9, 10, 12, 15, 21, 22, 24, 29, 30, 31, 33, 35, 36, 37, 40, 41, 44, 45, 47, 48, 49, 50, 55, 57, 58, 61, 62, 64, 65, 67, 68, 74, 76, 77, 83, 86, 87, 88, 89, 90, 96, 97, 98, 99],
   [0, 1, 2, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 29, 30, 32, 33, 34, 37, 40, 45, 47, 48, 49, 50, 51, 53, 55, 61, 62, 63, 70, 71, 73, 81, 84, 85, 86, 88, 89, 90, 95, 96, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 2, 3, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 22, 23, 26, 28, 30, 31, 33, 37, 42, 43, 46, 47, 50, 51, 52, 55, 56, 57, 60, 61, 63, 64, 65, 67, 75, 76, 78, 80, 82, 84, 85, 86, 87, 88, 90, 92, 94, 99],
   [0, 2, 3, 4, 7, 9, 10, 14, 18, 19, 22, 24, 26, 29, 30, 32, 34, 39, 41, 43, 44, 45, 53, 54, 55, 56, 60, 61, 62, 66, 69, 71, 72, 73, 75, 76, 77, 78, 79, 85, 86, 87, 88, 89, 92, 93, 94, 98],
   [2, 3, 5, 8, 9, 10, 11, 12, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 52, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 38],
   [0, 42],
   [1, 3, 8, 9, 10, 13, 14, 15, 17, 20, 22, 24, 27, 28, 37, 38, 40, 41, 42, 43, 46, 48, 49, 51, 52, 53, 54, 55, 56, 58, 66, 69, 70, 73, 74, 82, 85, 88, 90, 91, 93, 94, 95, 96, 97, 98],
   [0, 93],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 92, 93, 94, 96, 98, 99],
   [0, 1, 2, 3, 4, 5, 8, 9, 13, 14, 15, 20, 23, 24, 26, 28, 29, 30, 31, 33, 36, 37, 42, 46, 48, 49, 50, 52, 57, 59, 61, 62, 63, 64, 67, 69, 70, 71, 73, 75, 78, 82, 85, 86, 88, 91, 93, 99],
   [1, 4, 6, 8, 9, 10, 13, 14, 18, 19, 26, 27, 33, 35, 36, 40, 41, 42, 44, 45, 46, 48, 50, 51, 52, 53, 55, 57, 60, 62, 64, 65, 67, 68, 69, 70, 73, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 92, 93, 94, 95],
   [3, 4, 8, 9, 12, 16, 19, 20, 24, 25, 27, 28, 29, 30, 33, 35, 37, 38, 40, 41, 42, 43, 46, 47, 48, 49, 50, 53, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 73, 75, 76, 78, 80, 85, 86, 89, 94, 95, 99],
   [2, 3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 80, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99],
   [0, 67],
   [3, 5, 8, 9, 10, 11, 12, 16, 20, 22, 23, 24, 28, 30, 32, 33, 40, 42, 43, 44, 45, 47, 50, 51, 54, 56, 57, 58, 59, 62, 64, 66, 67, 69, 70, 72, 76, 77, 78, 82, 85, 87, 89, 91, 93, 94, 96, 98, 99]]

/-- Two information sets: `infoS199` and its complement `infoT199`. -/
def infoS199 : ℕ := 1606938044258990275541962092339894951921974764381296132096000

def infoT199 : ℕ := 1267650600228229401496703205375

set_option maxRecDepth 100000 in
/-- For each coordinate `i`: the generators whose sum meets the information set of `i` in `i` alone. -/
def dualCert199 : List (List ℕ) :=
  [[5, 6, 7, 11, 12, 25, 26, 27, 30, 31, 32, 36, 37, 38, 39, 41, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 61, 63, 64, 67, 68, 69, 73, 74, 75, 79, 80, 81, 82, 83, 86, 88, 89, 93, 96, 99],
   [0, 1, 2, 4, 5, 7, 12, 16, 17, 20, 21, 22, 25, 26, 27, 29, 30, 33, 34, 37, 38, 39, 41, 44, 45, 46, 48, 49, 51, 53, 56, 57, 59, 63, 66, 70, 71, 72, 73, 74, 75, 79, 80, 81, 84, 85, 86, 88, 91, 92, 93, 94, 95, 96, 98],
   [1, 2, 3, 7, 8, 11, 12, 13, 17, 18, 21, 22, 23, 25, 28, 32, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 47, 48, 51, 53, 56, 57, 59, 60, 61, 63, 68, 69, 71, 72, 76, 79, 83, 85, 87, 88, 92, 94, 95, 97],
   [2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 18, 19, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 35, 39, 42, 45, 50, 51, 53, 56, 57, 59, 60, 62, 63, 67, 68, 70, 72, 74, 75, 77, 79, 81, 82, 83, 84, 95, 98, 99],
   [0, 1, 2, 3, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 37, 38, 39, 42, 44, 46, 47, 49, 52, 53, 54, 55, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 78, 81, 82, 83, 84, 87, 90, 91, 92, 95, 96, 97, 98],
   [1, 2, 3, 4, 5, 10, 14, 15, 16, 17, 18, 20, 22, 23, 24, 27, 28, 33, 34, 36, 37, 40, 41, 44, 45, 46, 47, 49, 51, 52, 55, 59, 60, 61, 65, 66, 70, 80, 81, 84, 85, 86, 89, 91, 92, 97, 98],
   [2, 3, 4, 5, 6, 11, 15, 16, 17, 18, 19, 21, 23, 24, 25, 28, 29, 34, 35, 37, 38, 41, 42, 45, 46, 47, 48, 50, 52, 53, 56, 60, 61, 62, 66, 67, 71, 81, 82, 85, 86, 87, 90, 92, 93, 98, 99],
   [0, 1, 2, 3, 5, 6, 8, 11, 13, 18, 19, 21, 24, 25, 27, 28, 30, 34, 35, 37, 40, 44, 46, 48, 54, 55, 57, 58, 59, 60, 63, 65, 66, 68, 71, 74, 75, 76, 80, 81, 82, 83, 85, 86, 88, 90, 92, 93, 94, 95, 97, 98],
   [1, 2, 3, 4, 5, 9, 11, 14, 19, 20, 22, 27, 28, 29, 30, 32, 35, 37, 39, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 60, 63, 66, 68, 72, 73, 74, 76, 77, 79, 80, 84, 87, 88, 91, 94, 95, 98],
   [2, 3, 4, 7, 10, 11, 15, 20, 21, 23, 25, 26, 27, 28, 29, 32, 33, 37, 39, 40, 41, 43, 45, 47, 50, 55, 58, 59, 63, 68, 77, 78, 79, 82, 83, 85, 86, 92, 93, 95],
   [3, 4, 6, 7, 8, 16, 21, 22, 24, 25, 28, 29, 31, 32, 33, 34, 36, 37, 39, 40, 42, 43, 49, 50, 52, 53, 54, 58, 60, 61, 63, 67, 68, 73, 74, 75, 78, 81, 82, 84, 87, 88, 89, 94, 99],
   [0, 1, 2, 5, 9, 11, 12, 13, 16, 20, 21, 23, 25, 27, 28, 30, 32, 33, 35, 36, 39, 41, 42, 47, 49, 50, 54, 58, 60, 64, 65, 66, 67, 68, 69, 71, 72, 79, 80, 81, 82, 83, 87, 88, 89, 91, 92, 97, 98, 99],
   [0, 3, 4, 6, 7, 8, 10, 11, 14, 16, 20, 24, 27, 31, 33, 38, 39, 44, 47, 48, 49, 50, 53, 58, 60, 62, 68, 69, 70, 71, 73, 74, 75, 76, 82, 83, 84, 85, 87, 88, 89, 91, 93, 95, 97],
   [1, 4, 6, 8, 9, 15, 17, 21, 26, 27, 28, 30, 31, 34, 36, 37, 38, 40, 41, 43, 44, 45, 46, 52, 53, 56, 58, 64, 67, 68, 70, 71, 72, 73, 76, 77, 79, 80, 81, 82, 84, 85, 90, 92, 93, 94, 98, 99],
   [0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 26, 31, 32, 34, 35, 36, 40, 41, 43, 45, 46, 49, 51, 54, 55, 57, 58, 60, 61, 62, 66, 67, 68, 69, 73, 75, 76, 77, 78, 82, 83, 86, 87, 90, 92, 93, 94, 97, 98],
   [1, 2, 7, 9, 10, 13, 14, 18, 19, 21, 22, 25, 26, 30, 31, 33, 35, 38, 39, 42, 43, 47, 48, 49, 51, 53, 54, 55, 62, 64, 70, 73, 75, 76, 77, 78, 80, 81, 82, 84, 86, 87, 89, 91, 94, 95, 96, 98],
   [2, 3, 8, 10, 11, 14, 15, 19, 20, 22, 23, 26, 27, 31, 32, 34, 36, 39, 40, 43, 44, 48, 49, 50, 52, 54, 55, 56, 63, 65, 71, 74, 76, 77, 78, 79, 81, 82, 83, 85, 87, 88, 90, 92, 95, 96, 97, 99],
   [0, 1, 2, 3, 7, 8, 9, 13, 15, 17, 22, 23, 24, 26, 29, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 45, 47, 50, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 71, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 99],
   [0, 3, 7, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 33, 35, 38, 46, 47, 48, 49, 53, 55, 57, 63, 67, 68, 71, 74, 76, 77, 78, 79, 81, 82, 83, 84, 86, 88, 89, 92, 93, 94, 95, 96, 98, 99],
   [0, 2, 5, 6, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 32, 36, 39, 40, 41, 42, 46, 49, 52, 55, 58, 60, 62, 63, 65, 66, 71, 73, 75, 76, 77, 78, 80, 84, 86, 88, 91, 92, 94, 98, 99],
   [0, 2, 3, 4, 5, 7, 8, 11, 12, 15, 18, 19, 22, 24, 27, 30, 31, 32, 33, 34, 37, 43, 46, 48, 52, 53, 54, 55, 59, 60, 61, 62, 65, 67, 68, 69, 71, 73, 74, 77, 78, 81, 82, 83, 86, 88, 90, 91, 96, 97, 98, 99],
   [0, 2, 3, 5, 6, 7, 9, 11, 17, 19, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 35, 36, 37, 39, 40, 42, 43, 51, 54, 56, 58, 59, 63, 65, 67, 68, 69, 70, 71, 76, 78, 79, 80, 81, 82, 83, 84, 85, 89, 90, 95],
   [1, 3, 4, 6, 7, 8, 10, 12, 18, 20, 22, 23, 24, 26, 27, 28, 30, 32, 33, 34, 36, 37, 38, 40, 41, 43, 44, 52, 55, 57, 59, 60, 64, 66, 68, 69, 70, 71, 72, 77, 79, 80, 81, 82, 83, 84, 85, 86, 90, 91, 96],
   [2, 4, 5, 7, 8, 9, 11, 13, 19, 21, 23, 24, 25, 27, 28, 29, 31, 33, 34, 35, 37, 38, 39, 41, 42, 44, 45, 53, 56, 58, 60, 61, 65, 67, 69, 70, 71, 72, 73, 78, 80, 81, 82, 83, 84, 85, 86, 87, 91, 92, 97],
   [3, 7, 8, 9, 10, 11, 14, 20, 22, 24, 27, 28, 29, 31, 34, 35, 37, 40, 41, 42, 44, 45, 48, 49, 50, 51, 52, 53, 56, 57, 58, 62, 63, 64, 66, 67, 69, 70, 71, 72, 75, 80, 84, 85, 87, 89, 92, 96, 98, 99],
   [0, 1, 2, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 20, 22, 23, 31, 34, 35, 36, 38, 40, 43, 45, 47, 48, 49, 51, 53, 55, 56, 57, 58, 59, 60, 62, 66, 67, 69, 70, 79, 81, 82, 83, 87, 89, 91, 92, 95, 96, 98, 99],
   [0, 3, 4, 5, 7, 8, 10, 11, 12, 14, 18, 20, 22, 23, 24, 25, 28, 29, 30, 31, 34, 35, 36, 37, 39, 40, 42, 44, 47, 49, 55, 57, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 72, 73, 76, 79, 80, 84, 85, 86, 87, 89, 91, 95, 98, 99],
   [0, 2, 5, 6, 7, 9, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 28, 30, 31, 32, 34, 35, 39, 41, 42, 44, 45, 47, 48, 49, 50, 51, 53, 55, 56, 61, 63, 68, 70, 72, 73, 75, 76, 77, 86, 88, 91, 95, 96, 97, 98],
   [1, 3, 5, 8, 10, 11, 12, 16, 17, 18, 20, 21, 23, 24, 27, 28, 29, 30, 33, 35, 37, 38, 39, 40, 41, 42, 44, 45, 53, 57, 58, 59, 61, 62, 63, 67, 68, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 92, 93, 97, 98],
   [2, 4, 5, 7, 9, 13, 17, 18, 19, 21, 22, 24, 26, 27, 28, 29, 32, 34, 37, 40, 42, 44, 45, 48, 49, 50, 51, 52, 53, 56, 60, 61, 62, 67, 72, 73, 74, 75, 76, 77, 78, 84, 86, 87, 94, 96, 98],
   [3, 5, 6, 8, 10, 14, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 33, 35, 38, 41, 43, 45, 46, 49, 50, 51, 52, 53, 54, 57, 61, 62, 63, 68, 73, 74, 75, 76, 77, 78, 79, 85, 87, 88, 95, 97, 99],
   [0, 1, 2, 6, 8, 9, 12, 13, 15, 16, 17, 19, 22, 23, 24, 27, 30, 31, 37, 38, 40, 43, 46, 49, 50, 52, 54, 59, 60, 61, 63, 64, 65, 66, 67, 69, 71, 72, 77, 78, 79, 81, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 99],
   [0, 3, 4, 8, 9, 10, 11, 12, 14, 18, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 34, 36, 37, 40, 41, 42, 43, 49, 50, 58, 59, 64, 68, 70, 71, 73, 74, 75, 76, 78, 79, 81, 82, 85, 86, 88, 89, 93, 95, 96, 99],
   [0, 2, 6, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 29, 31, 33, 34, 35, 37, 38, 40, 43, 44, 46, 47, 48, 51, 52, 54, 55, 56, 59, 62, 63, 64, 66, 68, 73, 74, 75, 77, 80, 85, 88, 91, 92, 93, 94, 95, 98],
   [1, 3, 5, 6, 9, 10, 13, 16, 17, 18, 20, 21, 22, 24, 26, 28, 31, 34, 35, 37, 43, 45, 46, 47, 50, 51, 54, 55, 57, 58, 59, 60, 61, 65, 68, 73, 76, 78, 79, 80, 82, 83, 88, 92, 94, 95],
   [2, 4, 5, 10, 12, 14, 17, 18, 19, 21, 22, 23, 26, 29, 30, 31, 35, 37, 39, 41, 43, 47, 49, 50, 53, 54, 55, 60, 62, 63, 64, 66, 67, 68, 73, 75, 77, 82, 84, 86, 88, 95, 99],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 29, 30, 31, 32, 34, 37, 39, 43, 47, 48, 49, 50, 53, 54, 56, 58, 59, 60, 62, 63, 64, 66, 68, 69, 71, 72, 75, 78, 80, 81, 83, 89, 90, 91, 92, 95, 96, 97, 98, 99],
   [0, 3, 5, 6, 9, 11, 12, 18, 19, 21, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 42, 43, 47, 48, 50, 53, 54, 57, 58, 62, 63, 64, 66, 69, 70, 71, 73, 74, 75, 79, 80, 82, 84, 85, 87, 93, 95, 96],
   [1, 4, 5, 10, 11, 13, 19, 20, 22, 29, 30, 33, 34, 35, 39, 40, 41, 46, 50, 52, 53, 55, 56, 61, 65, 68, 69, 70, 71, 72, 73, 76, 79, 82, 85, 89, 93, 94, 97, 99],
   [0, 1, 4, 8, 11, 12, 13, 14, 16, 17, 22, 23, 25, 28, 29, 32, 35, 36, 46, 48, 50, 51, 52, 53, 55, 57, 60, 63, 64, 65, 68, 70, 74, 76, 77, 79, 80, 82, 85, 87, 88, 89, 91, 92, 93, 94, 96, 97],
   [1, 2, 6, 7, 9, 11, 13, 14, 15, 17, 18, 23, 24, 25, 27, 29, 31, 32, 33, 38, 39, 41, 43, 44, 46, 47, 48, 50, 59, 63, 65, 66, 67, 68, 71, 73, 74, 77, 78, 79, 82, 90, 92, 94, 95, 96, 97, 98, 99],
   [0, 1, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 29, 31, 33, 39, 41, 44, 45, 46, 49, 50, 51, 52, 54, 55, 56, 62, 63, 65, 67, 71, 73, 74, 75, 76, 78, 80, 82, 85, 86, 87, 88, 89, 90, 92, 99],
   [0, 7, 11, 14, 15, 17, 18, 19, 23, 27, 28, 29, 31, 41, 45, 48, 51, 53, 54, 57, 60, 62, 65, 69, 71, 73, 74, 75, 77, 81, 82, 85, 92, 95, 96, 97, 98],
   [1, 8, 12, 15, 16, 18, 19, 20, 24, 28, 29, 30, 32, 42, 46, 49, 52, 54, 55, 58, 61, 63, 66, 70, 72, 74, 75, 76, 78, 82, 83, 86, 93, 96, 97, 98, 99],
   [0, 1, 4, 7, 8, 9, 11, 12, 19, 22, 25, 26, 27, 28, 30, 31, 33, 34, 36, 37, 38, 39, 40, 42, 44, 49, 50, 51, 56, 58, 60, 61, 64, 65, 66, 72, 73, 74, 77, 79, 80, 81, 83, 84, 85, 90, 91, 92, 94, 95],
   [1, 2, 6, 7, 8, 9, 10, 11, 13, 20, 23, 25, 28, 29, 30, 34, 35, 36, 40, 44, 45, 46, 48, 49, 53, 54, 56, 57, 58, 62, 63, 64, 65, 66, 68, 69, 78, 79, 83, 84, 85, 88, 89, 91, 92, 95, 99],
   [0, 1, 3, 4, 9, 10, 13, 14, 16, 17, 20, 22, 24, 27, 28, 30, 31, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 51, 53, 54, 57, 60, 61, 62, 63, 64, 69, 70, 71, 72, 74, 75, 76, 79, 81, 84, 86, 87, 89, 91, 93, 95, 96, 97, 98, 99],
   [0, 6, 8, 10, 11, 13, 14, 15, 16, 18, 20, 22, 23, 30, 34, 35, 36, 39, 43, 44, 45, 48, 50, 51, 56, 58, 60, 61, 66, 68, 69, 70, 75, 77, 79, 80, 83, 86, 89, 91, 93, 94, 95, 99],
   [0, 2, 4, 8, 9, 13, 14, 15, 19, 20, 22, 23, 24, 26, 27, 28, 29, 31, 34, 35, 38, 39, 42, 43, 45, 46, 47, 52, 53, 55, 57, 58, 60, 65, 66, 69, 70, 72, 74, 75, 78, 84, 85, 91, 94, 96, 97, 98, 99],
   [0, 2, 3, 4, 6, 8, 9, 10, 13, 14, 15, 17, 22, 23, 24, 27, 31, 34, 35, 36, 39, 41, 42, 43, 44, 50, 52, 53, 55, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 75, 82, 83, 87, 88, 89, 90, 91, 93, 96, 99],
   [0, 2, 3, 5, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 34, 35, 38, 39, 45, 47, 49, 54, 55, 56, 58, 63, 64, 67, 68, 69, 70, 72, 73, 74, 75, 80, 81, 83, 84, 85, 87, 88, 89, 94, 95, 98, 99],
   [0, 2, 3, 5, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 23, 24, 26, 27, 29, 31, 32, 33, 34, 35, 36, 39, 41, 42, 47, 52, 54, 57, 59, 60, 62, 63, 66, 70, 72, 74, 75, 79, 81, 83, 84, 87, 91, 92, 93, 97, 98, 99],
   [0, 2, 3, 6, 7, 8, 9, 10, 13, 15, 17, 18, 19, 22, 24, 25, 26, 29, 30, 32, 33, 35, 38, 39, 44, 47, 48, 49, 51, 59, 62, 63, 64, 65, 66, 72, 73, 74, 81, 82, 84, 87, 88, 90, 91, 93, 94, 95, 97],
   [1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 16, 18, 19, 20, 23, 32, 33, 34, 37, 38, 40, 41, 43, 44, 45, 46, 51, 53, 54, 56, 58, 59, 60, 61, 65, 66, 68, 69, 79, 80, 81, 85, 86, 91, 92, 93, 94, 95, 98, 99],
   [0, 1, 5, 6, 8, 9, 10, 12, 15, 16, 19, 22, 24, 26, 27, 28, 29, 33, 35, 36, 37, 40, 41, 43, 45, 46, 49, 51, 52, 53, 54, 57, 58, 65, 69, 70, 71, 72, 74, 75, 76, 82, 85, 86, 90, 91, 93, 94, 96, 97, 98],
   [1, 2, 6, 7, 9, 10, 11, 13, 16, 17, 20, 23, 25, 27, 28, 29, 30, 34, 36, 37, 38, 41, 42, 44, 46, 47, 50, 52, 53, 54, 55, 58, 59, 66, 70, 71, 72, 73, 75, 76, 77, 83, 86, 87, 91, 92, 94, 95, 97, 98, 99],
   [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 25, 26, 32, 34, 35, 37, 38, 39, 40, 41, 43, 45, 46, 50, 51, 52, 53, 59, 62, 63, 64, 65, 66, 67, 68, 69, 74, 77, 78, 79, 82, 83, 84, 85, 86, 89, 90, 91, 97, 99],
   [0, 7, 11, 12, 14, 15, 16, 19, 20, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 44, 48, 50, 51, 53, 55, 56, 62, 67, 70, 71, 72, 73, 75, 76, 78, 80, 82, 84, 88, 89, 93, 95, 96, 97],
   [1, 5, 6, 7, 8, 11, 13, 15, 16, 17, 20, 21, 23, 24, 25, 26, 28, 29, 33, 34, 35, 38, 40, 41, 43, 44, 45, 46, 48, 50, 53, 57, 58, 59, 61, 64, 67, 69, 71, 72, 75, 76, 77, 80, 82, 85, 86, 88, 90, 93, 94, 97, 98, 99],
   [0, 1, 4, 6, 9, 11, 13, 14, 18, 20, 24, 25, 28, 30, 35, 37, 38, 40, 41, 43, 45, 46, 53, 54, 55, 61, 66, 67, 68, 70, 71, 73, 74, 75, 77, 78, 80, 83, 85, 86, 89, 90, 92, 94, 97],
   [1, 2, 6, 10, 11, 14, 15, 19, 21, 27, 29, 30, 32, 37, 42, 43, 47, 48, 49, 50, 51, 52, 53, 55, 58, 59, 61, 62, 63, 64, 71, 72, 73, 76, 78, 80, 82, 83, 84, 87, 88, 89, 90, 91, 95, 96, 98, 99],
   [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 17, 21, 25, 29, 32, 33, 34, 38, 40, 41, 42, 43, 44, 46, 47, 49, 51, 53, 55, 59, 66, 68, 69, 71, 74, 76, 77, 81, 82, 84, 86, 87, 93, 95, 98, 99],
   [0, 7, 9, 12, 14, 17, 18, 20, 21, 25, 26, 28, 29, 31, 32, 33, 35, 39, 40, 43, 44, 45, 46, 55, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 86, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99],
   [0, 2, 4, 5, 6, 10, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 31, 33, 36, 42, 44, 45, 48, 50, 52, 54, 55, 60, 62, 67, 73, 74, 77, 78, 80, 82, 83, 85, 86, 88, 89, 94, 97, 99],
   [0, 2, 3, 4, 7, 8, 11, 13, 18, 19, 22, 25, 26, 27, 30, 31, 37, 40, 41, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 60, 61, 62, 64, 65, 66, 69, 71, 72, 73, 74, 75, 76, 78, 81, 82, 84, 85, 88, 91, 92, 93, 96, 97],
   [1, 3, 4, 5, 8, 9, 12, 14, 19, 20, 23, 26, 27, 28, 31, 32, 38, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 61, 62, 63, 65, 66, 67, 70, 72, 73, 74, 75, 76, 77, 79, 82, 83, 85, 86, 89, 92, 93, 94, 97, 98],
   [2, 4, 7, 9, 10, 11, 12, 13, 15, 20, 21, 24, 25, 26, 28, 29, 30, 31, 33, 36, 37, 38, 41, 42, 45, 46, 47, 48, 55, 58, 59, 61, 62, 66, 69, 71, 76, 77, 78, 79, 81, 82, 84, 87, 88, 89, 90, 94, 95, 96, 98],
   [3, 5, 8, 10, 11, 12, 13, 14, 16, 21, 22, 25, 26, 27, 29, 30, 31, 32, 34, 37, 38, 39, 42, 43, 46, 47, 48, 49, 56, 59, 60, 62, 63, 67, 70, 72, 77, 78, 79, 80, 82, 83, 85, 88, 89, 90, 91, 95, 96, 97, 99],
   [0, 1, 2, 6, 7, 8, 9, 14, 15, 16, 20, 21, 23, 29, 30, 31, 32, 33, 34, 35, 36, 37, 42, 48, 50, 51, 53, 55, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 78, 79, 83, 84, 85, 86, 87, 89, 95, 96, 99],
   [0, 3, 4, 9, 10, 11, 12, 13, 15, 20, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 39, 40, 42, 44, 47, 52, 53, 54, 55, 56, 61, 62, 63, 64, 68, 69, 71, 72, 73, 77, 79, 81, 84, 86, 88, 91, 92, 95, 96, 98, 99],
   [0, 2, 5, 7, 8, 10, 14, 17, 20, 22, 25, 26, 30, 31, 32, 33, 37, 38, 39, 41, 42, 44, 45, 47, 48, 49, 51, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 70, 71, 73, 75, 76, 78, 81, 82, 89, 90, 91, 93, 95, 96, 98],
   [1, 3, 5, 7, 8, 9, 12, 15, 18, 21, 23, 25, 30, 33, 34, 36, 37, 40, 41, 42, 44, 45, 51, 53, 54, 55, 56, 57, 60, 62, 63, 65, 69, 70, 71, 72, 73, 75, 76, 77, 80, 81, 86, 88, 89, 90, 91, 92, 93, 94, 97],
   [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 19, 22, 24, 25, 27, 30, 32, 34, 35, 36, 39, 42, 44, 45, 48, 49, 50, 51, 53, 55, 57, 59, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 83, 86, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99],
   [0, 1, 2, 3, 4, 9, 10, 11, 12, 14, 16, 21, 22, 23, 26, 29, 30, 32, 33, 34, 35, 36, 37, 41, 42, 43, 45, 47, 48, 49, 51, 55, 58, 62, 63, 64, 65, 66, 67, 70, 77, 78, 80, 81, 82, 83, 84, 85, 86, 90, 98, 99],
   [0, 3, 6, 8, 10, 11, 12, 15, 16, 20, 21, 23, 24, 25, 27, 28, 29, 32, 33, 35, 36, 37, 38, 40, 41, 43, 44, 47, 49, 54, 55, 59, 60, 62, 67, 69, 72, 73, 76, 78, 81, 84, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99],
   [0, 2, 8, 9, 20, 24, 25, 27, 30, 33, 40, 41, 43, 45, 47, 48, 49, 50, 51, 53, 56, 58, 59, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 87, 89, 92, 93, 94, 95, 96],
   [1, 3, 9, 10, 21, 25, 26, 28, 31, 34, 41, 42, 44, 46, 48, 49, 50, 51, 52, 54, 57, 59, 60, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 88, 90, 93, 94, 95, 96, 97],
   [2, 4, 10, 11, 22, 26, 27, 29, 32, 35, 42, 43, 45, 47, 49, 50, 51, 52, 53, 55, 58, 60, 61, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 89, 91, 94, 95, 96, 97, 98],
   [3, 6, 7, 23, 25, 26, 28, 31, 32, 33, 37, 38, 39, 41, 49, 58, 62, 63, 64, 65, 66, 67, 70, 71, 76, 78, 81, 84, 85, 86, 88, 89, 90, 92, 93, 95, 97, 98],
   [4, 5, 6, 8, 11, 12, 24, 25, 29, 30, 31, 33, 34, 36, 37, 40, 41, 42, 43, 44, 46, 48, 49, 51, 52, 53, 54, 56, 58, 61, 65, 66, 69, 71, 72, 73, 74, 75, 77, 80, 81, 83, 85, 87, 88, 90, 91, 94, 98],
   [9, 11, 13, 27, 34, 35, 36, 39, 42, 45, 46, 47, 48, 51, 55, 56, 57, 58, 61, 62, 63, 64, 66, 68, 69, 70, 72, 76, 78, 79, 80, 83, 84, 91, 92, 93, 95, 96],
   [10, 12, 14, 28, 35, 36, 37, 40, 43, 46, 47, 48, 49, 52, 56, 57, 58, 59, 62, 63, 64, 65, 67, 69, 70, 71, 73, 77, 79, 80, 81, 84, 85, 92, 93, 94, 96, 97],
   [11, 13, 15, 29, 36, 37, 38, 41, 44, 47, 48, 49, 50, 53, 57, 58, 59, 60, 63, 64, 65, 66, 68, 70, 71, 72, 74, 78, 80, 81, 82, 85, 86, 93, 94, 95, 97, 98],
   [5, 6, 7, 11, 14, 16, 25, 26, 27, 31, 32, 36, 41, 42, 43, 44, 45, 46, 52, 53, 56, 60, 63, 65, 66, 68, 71, 72, 74, 80, 87, 88, 89, 93, 94, 95, 98],
   [5, 8, 11, 15, 17, 25, 28, 30, 31, 33, 36, 38, 39, 41, 42, 45, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 63, 66, 68, 72, 74, 79, 80, 82, 83, 86, 90, 93, 94, 95],
   [6, 9, 12, 16, 18, 26, 29, 31, 32, 34, 37, 39, 40, 42, 43, 46, 48, 49, 50, 51, 52, 53, 57, 58, 59, 60, 64, 67, 69, 73, 75, 80, 81, 83, 84, 87, 91, 94, 95, 96],
   [7, 10, 13, 17, 19, 27, 30, 32, 33, 35, 38, 40, 41, 43, 44, 47, 49, 50, 51, 52, 53, 54, 58, 59, 60, 61, 65, 68, 70, 74, 76, 81, 82, 84, 85, 88, 92, 95, 96, 97],
   [5, 6, 7, 8, 12, 14, 18, 20, 25, 26, 27, 28, 30, 32, 33, 34, 37, 38, 42, 43, 45, 46, 49, 55, 56, 58, 60, 62, 63, 64, 66, 67, 68, 71, 73, 74, 77, 79, 80, 81, 85, 88, 97, 98, 99],
   [0, 1, 2, 4, 5, 7, 9, 15, 16, 17, 19, 20, 22, 25, 26, 27, 30, 32, 33, 35, 38, 39, 40, 41, 42, 43, 44, 48, 52, 54, 55, 57, 59, 60, 61, 62, 66, 67, 71, 73, 74, 75, 76, 78, 79, 80, 81, 83, 85, 87, 88, 90, 91, 92, 93, 95, 96, 97, 99],
   [0, 3, 4, 10, 13, 18, 22, 23, 25, 26, 27, 29, 30, 32, 33, 36, 39, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 58, 61, 64, 65, 66, 67, 69, 71, 73, 74, 75, 77, 80, 81, 83, 84, 85, 87, 90, 94, 95],
   [1, 4, 5, 11, 14, 19, 23, 24, 26, 27, 28, 30, 31, 33, 34, 37, 40, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 59, 62, 65, 66, 67, 68, 70, 72, 74, 75, 76, 78, 81, 82, 84, 85, 86, 88, 91, 95, 96],
   [2, 5, 6, 12, 15, 20, 24, 25, 27, 28, 29, 31, 32, 34, 35, 38, 41, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 60, 63, 66, 67, 68, 69, 71, 73, 75, 76, 77, 79, 82, 83, 85, 86, 87, 89, 92, 96, 97],
   [3, 5, 11, 12, 13, 16, 21, 27, 28, 29, 31, 33, 35, 37, 38, 41, 42, 43, 44, 47, 54, 55, 57, 58, 59, 63, 70, 72, 73, 75, 76, 77, 78, 79, 81, 82, 84, 87, 89, 90, 96, 97, 98, 99],
   [0, 1, 2, 5, 8, 12, 14, 16, 20, 21, 25, 31, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 50, 52, 54, 58, 59, 62, 63, 65, 66, 68, 69, 72, 74, 77, 78, 80, 86, 87, 89, 92, 93, 95, 96, 99],
   [0, 3, 4, 6, 7, 8, 9, 11, 12, 15, 16, 20, 27, 28, 29, 32, 34, 36, 38, 41, 43, 45, 46, 48, 49, 58, 61, 62, 63, 64, 65, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 85, 88, 91, 92, 93, 94, 95, 96, 98, 99],
   [0, 2, 5, 9, 10, 11, 20, 22, 26, 27, 30, 33, 34, 35, 36, 38, 40, 43, 46, 50, 51, 53, 55, 58, 60, 61, 63, 64, 67, 70, 73, 76, 77, 79, 85, 86, 87, 89, 90, 91, 93, 94, 96, 98],
   [1, 3, 5, 7, 10, 21, 23, 25, 26, 28, 30, 32, 34, 35, 38, 43, 46, 47, 48, 49, 50, 53, 58, 62, 63, 65, 67, 69, 71, 73, 75, 77, 78, 79, 81, 82, 83, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97],
   [2, 4, 6, 8, 11, 22, 24, 26, 27, 29, 31, 33, 35, 36, 39, 44, 47, 48, 49, 50, 51, 54, 59, 63, 64, 66, 68, 70, 72, 74, 76, 78, 79, 80, 82, 83, 84, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98],
   [3, 6, 9, 11, 23, 26, 28, 31, 34, 38, 39, 40, 41, 43, 44, 45, 46, 53, 54, 55, 56, 58, 59, 60, 61, 63, 65, 68, 71, 74, 77, 82, 84, 85, 86, 88, 91, 92, 94, 95, 97, 98],
   [4, 5, 6, 10, 11, 24, 25, 26, 29, 30, 31, 35, 36, 37, 38, 40, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 60, 62, 63, 66, 67, 68, 72, 73, 74, 78, 79, 80, 81, 82, 85, 87, 88, 92, 95, 98],
   [1, 3, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 24, 25, 27, 30, 35, 36, 37, 38, 41, 42, 44, 45, 47, 53, 55, 56, 58, 59, 62, 63, 64, 65, 70, 73, 75, 76, 78, 80, 82, 84, 85, 86, 88, 89, 90, 91, 93, 94, 97, 99],
   [0, 3, 5, 9, 14, 16, 18, 19, 23, 24, 25, 26, 27, 29, 32, 34, 35, 39, 40, 42, 43, 44, 50, 52, 53, 56, 57, 58, 63, 64, 65, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 89, 90, 91, 96, 99],
   [0, 2, 5, 8, 10, 13, 15, 16, 19, 21, 22, 24, 26, 27, 29, 31, 32, 33, 34, 35, 36, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 68, 70, 72, 75, 77, 78, 81, 83, 88, 89, 93, 95, 96, 98],
   [7, 10, 12, 15, 17, 18, 23, 24, 28, 32, 33, 34, 38, 41, 42, 43, 46, 48, 49, 51, 52, 54, 55, 57, 60, 61, 62, 65, 69, 70, 71, 75, 79, 80, 85, 86, 88, 91, 93, 96],
   [8, 11, 13, 16, 18, 19, 24, 25, 29, 33, 34, 35, 39, 42, 43, 44, 47, 49, 50, 52, 53, 55, 56, 58, 61, 62, 63, 66, 70, 71, 72, 76, 80, 81, 86, 87, 89, 92, 94, 97],
   [1, 3, 6, 7, 10, 11, 15, 16, 17, 18, 19, 22, 24, 26, 27, 34, 37, 38, 40, 41, 42, 43, 47, 48, 50, 51, 54, 55, 57, 58, 65, 67, 70, 71, 72, 75, 76, 77, 78, 80, 81, 84, 85, 86, 87, 89, 91, 94, 95, 97, 98, 99],
   [0, 3, 5, 9, 10, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25, 29, 31, 32, 34, 36, 37, 39, 40, 41, 42, 43, 45, 46, 49, 50, 51, 53, 54, 55, 56, 60, 69, 70, 73, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 88, 90, 94],
   [1, 4, 6, 10, 11, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 30, 32, 33, 35, 37, 38, 40, 41, 42, 43, 44, 46, 47, 50, 51, 52, 54, 55, 56, 57, 61, 70, 71, 74, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 89, 91, 95],
   [1, 2, 3, 5, 6, 9, 10, 14, 17, 20, 21, 23, 24, 26, 30, 31, 33, 34, 35, 37, 39, 43, 48, 51, 52, 57, 59, 63, 64, 65, 70, 71, 72, 73, 76, 77, 79, 80, 83, 87, 89, 91, 92, 93, 94, 96, 97, 99],
   [0, 1, 3, 5, 7, 8, 10, 11, 13, 15, 16, 17, 18, 20, 24, 27, 28, 29, 30, 35, 36, 38, 41, 42, 44, 46, 47, 48, 49, 50, 53, 54, 55, 56, 58, 62, 63, 68, 69, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 94, 96],
   [2, 3, 4, 7, 8, 10, 15, 17, 19, 20, 21, 22, 24, 27, 28, 29, 31, 35, 38, 39, 41, 43, 44, 48, 49, 50, 51, 53, 54, 57, 58, 62, 65, 69, 73, 76, 77, 79, 81, 83, 87, 89, 91, 92, 93, 94, 95, 99],
   [0, 1, 2, 3, 6, 9, 11, 13, 17, 18, 23, 31, 34, 36, 39, 41, 44, 45, 46, 47, 48, 49, 51, 56, 58, 59, 60, 62, 64, 65, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 89, 91, 94, 97, 98],
   [2, 4, 6, 9, 11, 15, 16, 19, 20, 22, 25, 27, 30, 32, 36, 38, 40, 41, 44, 46, 48, 49, 50, 52, 53, 55, 56, 57, 58, 60, 61, 62, 64, 66, 69, 71, 72, 74, 76, 77, 79, 81, 82, 87, 89, 91, 92, 93, 94, 95, 97, 98],
   [3, 5, 7, 10, 12, 16, 17, 20, 21, 23, 26, 28, 31, 33, 37, 39, 41, 42, 45, 47, 49, 50, 51, 53, 54, 56, 57, 58, 59, 61, 62, 63, 65, 67, 70, 72, 73, 75, 77, 78, 80, 82, 83, 88, 90, 92, 93, 94, 95, 96, 98, 99],
   [0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 22, 28, 31, 35, 36, 37, 42, 43, 44, 45, 51, 53, 55, 57, 62, 63, 64, 69, 70, 72, 73, 74, 75, 76, 80, 81, 87, 89, 91, 92, 93, 97, 98],
   [1, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16, 23, 29, 32, 36, 37, 38, 43, 44, 45, 46, 52, 54, 56, 58, 63, 64, 65, 70, 71, 73, 74, 75, 76, 77, 81, 82, 88, 90, 92, 93, 94, 98, 99],
   [0, 1, 6, 7, 9, 11, 12, 13, 14, 20, 21, 22, 24, 25, 28, 29, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 44, 45, 48, 50, 52, 53, 54, 56, 57, 59, 60, 62, 63, 68, 69, 73, 74, 75, 77, 78, 79, 85, 86, 87, 88, 90, 92, 94, 96, 97, 98, 99],
   [0, 1, 3, 4, 5, 9, 11, 17, 18, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 36, 37, 39, 41, 42, 43, 44, 48, 49, 50, 51, 52, 55, 57, 59, 61, 63, 64, 66, 68, 71, 72, 74, 76, 83, 84, 86, 88, 89, 91, 92, 93, 94, 96, 97],
   [1, 2, 4, 5, 6, 10, 12, 18, 19, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 37, 38, 40, 42, 43, 44, 45, 49, 50, 51, 52, 53, 56, 58, 60, 62, 64, 65, 67, 69, 72, 73, 75, 77, 84, 85, 87, 89, 90, 92, 93, 94, 95, 97, 98],
   [2, 3, 5, 6, 7, 11, 13, 19, 20, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 38, 39, 41, 43, 44, 45, 46, 50, 51, 52, 53, 54, 57, 59, 61, 63, 65, 66, 68, 70, 73, 74, 76, 78, 85, 86, 88, 90, 91, 93, 94, 95, 96, 98, 99],
   [0, 1, 2, 3, 5, 7, 12, 13, 14, 16, 17, 22, 26, 27, 32, 33, 36, 39, 41, 44, 45, 48, 50, 51, 53, 56, 58, 63, 65, 67, 68, 72, 73, 74, 75, 76, 77, 82, 83, 85, 88, 90, 93, 94, 98, 99],
   [0, 1, 5, 6, 7, 9, 10, 11, 12, 21, 23, 24, 29, 31, 32, 33, 35, 36, 38, 42, 44, 48, 49, 50, 51, 53, 57, 58, 60, 64, 70, 71, 72, 73, 74, 76, 77, 79, 80, 86, 87, 89, 91, 92, 96, 98],
   [2, 3, 8, 9, 13, 14, 15, 16, 18, 20, 27, 32, 33, 34, 35, 38, 39, 41, 42, 43, 44, 47, 49, 50, 51, 52, 53, 54, 55, 56, 61, 62, 63, 64, 70, 71, 72, 74, 76, 77, 81, 82, 84, 85, 86, 87, 89, 91, 92, 94],
   [1, 4, 6, 7, 11, 12, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 33, 34, 37, 38, 39, 40, 41, 43, 47, 48, 50, 51, 52, 54, 57, 58, 59, 70, 71, 72, 76, 77, 80, 83, 84, 87, 89, 91, 92, 94, 95, 97, 99],
   [0, 1, 4, 6, 7, 12, 16, 17, 18, 19, 23, 26, 30, 32, 35, 38, 39, 44, 46, 47, 49, 50, 51, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 68, 69, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 89, 91, 97],
   [1, 2, 5, 7, 8, 13, 17, 18, 19, 20, 24, 27, 31, 33, 36, 39, 40, 45, 47, 48, 50, 51, 52, 54, 55, 57, 59, 60, 63, 64, 65, 66, 67, 69, 70, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 90, 92, 98],
   [2, 3, 6, 8, 9, 14, 18, 19, 20, 21, 25, 28, 32, 34, 37, 40, 41, 46, 48, 49, 51, 52, 53, 55, 56, 58, 60, 61, 64, 65, 66, 67, 68, 70, 71, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 91, 93, 99],
   [0, 2, 5, 8, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 26, 27, 28, 31, 32, 33, 34, 36, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 56, 57, 58, 60, 61, 62, 65, 67, 70, 75, 78, 81, 82, 83, 85, 86, 89, 90, 95, 96, 98, 99],
   [0, 2, 3, 4, 5, 8, 9, 12, 14, 15, 16, 17, 18, 19, 22, 23, 27, 30, 31, 33, 35, 37, 38, 40, 43, 45, 49, 52, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 69, 72, 73, 84, 85, 88, 89, 92, 93, 95, 98, 99],
   [0, 1, 2, 6, 7, 8, 11, 12, 14, 16, 19, 20, 21, 23, 27, 29, 35, 37, 39, 40, 41, 45, 48, 52, 54, 55, 56, 57, 61, 62, 65, 68, 69, 71, 72, 73, 74, 75, 78, 79, 80, 83, 84, 85, 86, 87, 89, 90, 92, 93, 95, 98],
   [2, 6, 8, 10, 11, 13, 14, 16, 17, 18, 21, 25, 27, 28, 35, 37, 40, 44, 45, 46, 47, 49, 57, 59, 64, 65, 66, 69, 72, 74, 78, 79, 81, 82, 87, 89, 96, 97],
   [3, 7, 9, 11, 12, 14, 15, 17, 18, 19, 22, 26, 28, 29, 36, 38, 41, 45, 46, 47, 48, 50, 58, 60, 65, 66, 67, 70, 73, 75, 79, 80, 82, 83, 88, 90, 97, 98],
   [1, 3, 4, 6, 7, 8, 9, 11, 13, 14, 19, 22, 23, 24, 25, 29, 35, 36, 38, 39, 41, 44, 45, 46, 48, 49, 51, 53, 55, 56, 58, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 78, 81, 82, 83, 85, 86, 88, 90, 93, 94, 97, 98],
   [1, 2, 3, 4, 5, 6, 8, 11, 16, 18, 22, 23, 26, 27, 35, 38, 39, 40, 41, 44, 46, 49, 50, 52, 53, 54, 55, 57, 58, 66, 67, 68, 69, 70, 71, 72, 73, 74, 78, 79, 80, 83, 85, 87, 88, 90, 93, 95, 97, 98],
   [2, 3, 4, 5, 6, 7, 9, 12, 17, 19, 23, 24, 27, 28, 36, 39, 40, 41, 42, 45, 47, 50, 51, 53, 54, 55, 56, 58, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 84, 86, 88, 89, 91, 94, 96, 98, 99],
   [0, 2, 6, 9, 11, 12, 14, 15, 17, 20, 21, 25, 27, 31, 32, 34, 35, 36, 38, 41, 42, 43, 44, 45, 50, 51, 53, 55, 56, 57, 58, 66, 73, 74, 76, 78, 79, 81, 82, 83, 84, 85, 89, 90, 94, 96, 97, 98],
   [1, 3, 7, 10, 12, 13, 15, 16, 18, 21, 22, 26, 28, 32, 33, 35, 36, 37, 39, 42, 43, 44, 45, 46, 51, 52, 54, 56, 57, 58, 59, 67, 74, 75, 77, 79, 80, 82, 83, 84, 85, 86, 90, 91, 95, 97, 98, 99],
   [0, 3, 5, 7, 9, 10, 12, 15, 16, 18, 19, 21, 22, 23, 24, 28, 31, 32, 33, 35, 43, 47, 48, 50, 54, 55, 57, 66, 69, 70, 71, 72, 76, 79, 81, 85, 86, 91, 94, 95],
   [1, 4, 6, 8, 10, 11, 13, 16, 17, 19, 20, 22, 23, 24, 25, 29, 32, 33, 34, 36, 44, 48, 49, 51, 55, 56, 58, 67, 70, 71, 72, 73, 77, 80, 82, 86, 87, 92, 95, 96],
   [2, 5, 7, 9, 11, 12, 14, 17, 18, 20, 21, 23, 24, 25, 26, 30, 33, 34, 35, 37, 45, 49, 50, 52, 56, 57, 59, 68, 71, 72, 73, 74, 78, 81, 83, 87, 88, 93, 96, 97],
   [1, 7, 8, 9, 11, 13, 14, 16, 19, 20, 21, 26, 30, 31, 34, 37, 41, 42, 44, 45, 46, 47, 50, 51, 55, 56, 57, 59, 60, 62, 63, 64, 65, 69, 70, 72, 74, 76, 78, 79, 80, 85, 86, 90, 91, 93, 98, 99],
   [0, 3, 4, 5, 7, 11, 13, 18, 20, 22, 24, 28, 29, 34, 36, 37, 40, 42, 43, 44, 47, 50, 51, 53, 54, 56, 57, 59, 61, 63, 64, 65, 68, 69, 72, 73, 77, 78, 81, 83, 84, 86, 91, 95, 96, 98],
   [3, 4, 5, 7, 8, 9, 10, 11, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 29, 36, 42, 43, 47, 48, 51, 52, 53, 54, 56, 57, 59, 60, 63, 66, 69, 74, 75, 76, 79, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96],
   [1, 3, 4, 5, 7, 8, 14, 15, 17, 18, 19, 21, 23, 27, 28, 35, 36, 38, 41, 42, 43, 45, 47, 48, 49, 52, 54, 56, 57, 59, 60, 61, 62, 63, 65, 67, 73, 77, 78, 81, 82, 84, 85, 86, 87, 92, 95, 99],
   [0, 1, 9, 13, 15, 17, 18, 19, 21, 24, 25, 30, 31, 32, 34, 36, 37, 39, 40, 41, 43, 44, 47, 49, 52, 53, 54, 56, 57, 58, 61, 65, 69, 71, 72, 73, 74, 76, 78, 89, 90, 91, 92, 95, 97, 98],
   [2, 3, 6, 7, 9, 11, 12, 15, 19, 24, 26, 27, 30, 31, 32, 33, 36, 40, 47, 48, 50, 54, 56, 57, 63, 64, 65, 66, 72, 74, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 92, 94, 96, 97, 98],
   [3, 4, 7, 8, 10, 12, 13, 16, 20, 25, 27, 28, 31, 32, 33, 34, 37, 41, 48, 49, 51, 55, 57, 58, 64, 65, 66, 67, 73, 75, 77, 78, 79, 80, 81, 83, 85, 86, 87, 89, 90, 93, 95, 97, 98, 99],
   [0, 1, 2, 6, 9, 11, 14, 16, 20, 22, 25, 26, 30, 31, 33, 35, 38, 40, 41, 46, 47, 48, 49, 54, 55, 58, 59, 60, 62, 63, 64, 67, 69, 71, 72, 73, 74, 78, 80, 81, 83, 84, 85, 89, 92, 93, 94, 95, 97, 99],
   [0, 1, 4, 5, 8, 9, 11, 13, 14, 18, 23, 24, 26, 28, 29, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 52, 53, 54, 55, 56, 58, 61, 63, 64, 65, 66, 69, 71, 73, 74, 78, 80, 81, 82, 83, 85, 86, 87, 90, 92, 93, 99],
   [0, 1, 3, 4, 6, 7, 8, 11, 13, 17, 18, 19, 21, 25, 28, 30, 31, 32, 34, 35, 37, 39, 41, 42, 43, 44, 47, 52, 55, 56, 57, 58, 60, 62, 64, 65, 67, 68, 69, 71, 74, 78, 80, 81, 82, 86, 88, 91, 92, 93, 95, 96, 98, 99],
   [0, 6, 7, 9, 12, 13, 14, 16, 17, 18, 19, 21, 25, 26, 28, 30, 33, 34, 35, 36, 38, 41, 43, 44, 45, 46, 47, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 70, 71, 73, 75, 76, 81, 85, 86, 88, 90, 91, 94, 95, 98, 99],
   [0, 2, 4, 5, 6, 7, 10, 14, 15, 16, 18, 19, 21, 25, 26, 27, 28, 30, 32, 35, 36, 37, 39, 40, 41, 44, 45, 50, 51, 52, 53, 58, 59, 61, 64, 66, 68, 69, 73, 74, 77, 79, 83, 85, 88, 90, 93, 97, 98, 99],
   [0, 1, 2, 4, 6, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 26, 32, 33, 34, 35, 41, 42, 44, 48, 50, 51, 58, 62, 65, 66, 67, 68, 71, 72, 74, 79, 83, 86, 87, 89, 91, 92, 95, 96],
   [1, 2, 3, 5, 7, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 27, 33, 34, 35, 36, 42, 43, 45, 49, 51, 52, 59, 63, 66, 67, 68, 69, 72, 73, 75, 80, 84, 87, 88, 90, 92, 93, 96, 97],
   [1, 2, 4, 7, 8, 9, 10, 21, 23, 25, 26, 27, 28, 30, 34, 38, 41, 42, 43, 45, 46, 47, 50, 52, 55, 56, 58, 59, 60, 62, 63, 65, 67, 68, 69, 74, 75, 78, 80, 81, 82, 84, 86, 90, 98, 99],
   [0, 4, 7, 12, 13, 14, 15, 17, 18, 21, 22, 26, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 47, 50, 51, 52, 54, 56, 57, 58, 61, 63, 64, 71, 72, 76, 78, 80, 81, 82, 84, 85, 91, 92, 94, 95, 96, 98],
   [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 23, 24, 25, 30, 33, 36, 39, 40, 42, 43, 45, 46, 47, 48, 51, 52, 56, 57, 63, 70, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 88, 89, 90, 91, 92, 94, 95, 96],
   [1, 3, 4, 8, 13, 15, 16, 18, 21, 22, 26, 27, 30, 31, 34, 35, 36, 38, 40, 42, 43, 45, 46, 48, 49, 52, 55, 56, 57, 59, 62, 63, 65, 70, 71, 75, 77, 79, 81, 86, 88, 92, 94, 95, 96, 99],
   [0, 1, 6, 8, 9, 13, 14, 19, 20, 21, 23, 25, 27, 29, 30, 34, 35, 36, 37, 39, 40, 42, 43, 44, 48, 49, 52, 53, 54, 55, 57, 58, 62, 65, 68, 69, 73, 78, 79, 80, 83, 85, 86, 88, 90, 91, 92, 98],
   [2, 3, 6, 11, 12, 16, 18, 21, 25, 26, 27, 28, 31, 40, 42, 43, 47, 49, 50, 54, 62, 64, 65, 66, 69, 73, 74, 75, 76, 78, 79, 81, 82, 85, 87, 88, 90, 92, 94, 97],
   [3, 4, 7, 12, 13, 17, 19, 22, 26, 27, 28, 29, 32, 41, 43, 44, 48, 50, 51, 55, 63, 65, 66, 67, 70, 74, 75, 76, 77, 79, 80, 82, 83, 86, 88, 89, 91, 93, 95, 98],
   [4, 5, 8, 13, 14, 18, 20, 23, 27, 28, 29, 30, 33, 42, 44, 45, 49, 51, 52, 56, 64, 66, 67, 68, 71, 75, 76, 77, 78, 80, 81, 83, 84, 87, 89, 90, 92, 94, 96, 99],
   [0, 1, 2, 4, 8, 9, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 32, 40, 41, 42, 43, 45, 47, 48, 53, 54, 55, 56, 57, 60, 62, 63, 64, 66, 67, 71, 73, 77, 78, 81, 83, 84, 86, 87, 89, 92, 96, 98],
   [1, 2, 3, 5, 9, 10, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 33, 41, 42, 43, 44, 46, 48, 49, 54, 55, 56, 57, 58, 61, 63, 64, 65, 67, 68, 72, 74, 78, 79, 82, 84, 85, 87, 88, 90, 93, 97, 99],
   [0, 1, 3, 5, 8, 10, 11, 13, 15, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 40, 41, 43, 44, 45, 46, 48, 49, 52, 54, 57, 58, 59, 60, 63, 71, 72, 75, 76, 80, 82, 87, 90, 92, 93, 94, 95, 96, 97],
   [1, 2, 4, 6, 9, 11, 12, 14, 16, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 41, 42, 44, 45, 46, 47, 49, 50, 53, 55, 58, 59, 60, 61, 64, 72, 73, 76, 77, 81, 83, 88, 91, 93, 94, 95, 96, 97, 98],
   [1, 2, 5, 6, 9, 11, 13, 14, 16, 17, 18, 21, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 41, 43, 44, 46, 48, 50, 51, 53, 54, 55, 58, 60, 61, 63, 64, 70, 74, 75, 76, 77, 80, 85, 86, 88, 90, 91, 92, 93, 95, 96, 98],
   [1, 2, 9, 11, 16, 17, 19, 20, 24, 26, 29, 32, 33, 34, 39, 41, 49, 51, 52, 53, 54, 58, 61, 63, 70, 71, 73, 77, 80, 81, 82, 84, 85, 87, 88, 90, 92, 96],
   [2, 3, 10, 12, 17, 18, 20, 21, 25, 27, 30, 33, 34, 35, 40, 42, 50, 52, 53, 54, 55, 59, 62, 64, 71, 72, 74, 78, 81, 82, 83, 85, 86, 88, 89, 91, 93, 97],
   [1, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 34, 37, 38, 42, 43, 44, 45, 47, 51, 54, 58, 59, 60, 62, 64, 70, 72, 76, 78, 79, 80, 83, 85, 87, 88, 91, 92, 93, 97, 98, 99],
   [0, 1, 4, 6, 7, 10, 11, 14, 15, 26, 27, 30, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 47, 50, 54, 56, 59, 61, 62, 64, 66, 68, 69, 72, 76, 77, 80, 81, 82, 83, 84, 85, 87, 90, 91, 94, 95, 96, 97, 99],
   [0, 1, 3, 4, 9, 10, 13, 14, 16, 17, 18, 21, 24, 29, 32, 34, 37, 38, 39, 41, 42, 43, 50, 51, 52, 53, 54, 55, 57, 58, 59, 62, 63, 65, 66, 67, 68, 71, 72, 73, 75, 77, 79, 80, 81, 82, 85, 86, 87, 88, 91, 94, 97, 99],
   [0, 6, 8, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 28, 29, 31, 32, 33, 34, 35, 38, 39, 41, 43, 44, 46, 47, 48, 50, 51, 53, 58, 59, 62, 65, 67, 71, 74, 78, 79, 80, 81, 85, 90, 91, 93, 96, 97],
   [1, 7, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 29, 30, 32, 33, 34, 35, 36, 39, 40, 42, 44, 45, 47, 48, 49, 51, 52, 54, 59, 60, 63, 66, 68, 72, 75, 79, 80, 81, 82, 86, 91, 92, 94, 97, 98],
   [2, 8, 10, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 30, 31, 33, 34, 35, 36, 37, 40, 41, 43, 45, 46, 48, 49, 50, 52, 53, 55, 60, 61, 64, 67, 69, 73, 76, 80, 81, 82, 83, 87, 92, 93, 95, 98, 99],
   [0, 2, 4, 5, 7, 8, 10, 12, 15, 16, 19, 22, 23, 27, 28, 29, 40, 41, 42, 45, 47, 48, 49, 51, 52, 56, 58, 59, 60, 61, 62, 65, 66, 69, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 87, 88, 92, 93, 95, 98],
   [5, 7, 8, 10, 12, 13, 14, 15, 17, 18, 22, 23, 25, 27, 28, 29, 35, 36, 37, 38, 43, 44, 45, 46, 47, 48, 49, 50, 52, 55, 56, 57, 58, 60, 61, 64, 65, 66, 67, 72, 79, 81, 83, 84, 85, 86, 90, 91, 96, 97],
   [1, 3, 7, 8, 10, 12, 13, 19, 20, 22, 23, 25, 26, 27, 28, 29, 35, 39, 41, 42, 46, 48, 49, 50, 51, 55, 57, 61, 63, 64, 66, 67, 68, 70, 75, 76, 78, 87, 88, 89, 90, 92, 93, 94, 98, 99],
   [0, 1, 5, 6, 9, 11, 14, 16, 17, 22, 23, 24, 25, 26, 27, 31, 32, 34, 36, 41, 43, 46, 48, 49, 51, 54, 55, 58, 60, 63, 66, 67, 72, 73, 77, 82, 83, 85, 86, 87, 92, 94, 96, 97, 98, 99],
   [0, 1, 3, 4, 5, 6, 8, 9, 11, 13, 14, 21, 23, 25, 26, 29, 31, 33, 34, 36, 38, 40, 42, 45, 46, 47, 48, 49, 53, 54, 55, 56, 58, 60, 61, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 79, 80, 86, 88, 92, 93, 94, 96, 97],
   [1, 2, 4, 5, 6, 7, 9, 10, 12, 14, 15, 22, 24, 26, 27, 30, 32, 34, 35, 37, 39, 41, 43, 46, 47, 48, 49, 50, 54, 55, 56, 57, 59, 61, 62, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 80, 81, 87, 89, 93, 94, 95, 97, 98],
   [2, 3, 5, 6, 7, 8, 10, 11, 13, 15, 16, 23, 25, 27, 28, 31, 33, 35, 36, 38, 40, 42, 44, 47, 48, 49, 50, 51, 55, 56, 57, 58, 60, 62, 63, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 81, 82, 88, 90, 94, 95, 96, 98, 99],
   [0, 1, 2, 3, 5, 7, 9, 11, 12, 13, 14, 20, 21, 22, 24, 25, 26, 30, 31, 36, 37, 39, 40, 42, 43, 45, 46, 47, 49, 51, 54, 55, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 70, 71, 74, 75, 77, 78, 79, 85, 86, 87, 88, 90, 92, 93, 98, 99],
   [0, 1, 5, 6, 7, 9, 11, 17, 18, 22, 23, 24, 25, 26, 28, 29, 34, 35, 36, 41, 43, 45, 47, 53, 54, 55, 56, 61, 62, 63, 67, 70, 76, 83, 84, 86, 88, 89, 91, 92, 93, 95, 96, 98],
   [1, 2, 6, 7, 8, 10, 12, 18, 19, 23, 24, 25, 26, 27, 29, 30, 35, 36, 37, 42, 44, 46, 48, 54, 55, 56, 57, 62, 63, 64, 68, 71, 77, 84, 85, 87, 89, 90, 92, 93, 94, 96, 97, 99],
   [0, 1, 3, 4, 5, 6, 7, 9, 11, 16, 17, 19, 21, 22, 24, 26, 27, 29, 32, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 48, 49, 50, 52, 54, 57, 58, 60, 62, 66, 68, 71, 73, 76, 78, 79, 82, 83, 87, 89, 92, 94, 96],
   [1, 2, 4, 5, 6, 7, 8, 10, 12, 17, 18, 20, 22, 23, 25, 27, 28, 30, 33, 35, 37, 38, 39, 41, 42, 43, 44, 46, 47, 49, 50, 51, 53, 55, 58, 59, 61, 63, 67, 69, 72, 74, 77, 79, 80, 83, 84, 88, 90, 93, 95, 97],
   [1, 2, 5, 8, 10, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 39, 40, 41, 43, 48, 50, 51, 52, 53, 54, 55, 58, 60, 63, 65, 68, 76, 81, 82, 86, 88, 90, 93, 96, 97, 98, 99],
   [0, 4, 5, 6, 7, 8, 10, 12, 16, 18, 20, 22, 23, 26, 30, 34, 37, 41, 42, 45, 46, 48, 49, 50, 51, 55, 56, 58, 60, 61, 64, 68, 70, 71, 72, 75, 77, 78, 79, 80, 82, 84, 89, 91, 92, 95, 96, 97],
   [3, 5, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 30, 31, 36, 37, 41, 43, 44, 45, 46, 49, 50, 51, 52, 53, 55, 57, 58, 61, 63, 64, 69, 70, 71, 72, 75, 79, 81, 82, 83, 84, 86, 88, 89, 91, 92, 94, 96, 98, 99],
   [0, 2, 3, 5, 6, 7, 8, 10, 12, 16, 19, 20, 22, 23, 26, 27, 28, 29, 34, 35, 36, 40, 42, 47, 48, 51, 56, 60, 62, 64, 65, 66, 68, 69, 73, 75, 76, 78, 79, 82, 85, 89, 90, 93, 94, 96, 97, 98],
   [4, 8, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 28, 29, 38, 42, 43, 44, 45, 47, 48, 49, 52, 53, 55, 56, 57, 58, 59, 61, 62, 64, 66, 67, 69, 73, 74, 75, 77, 78, 79, 82, 83, 84, 85, 88, 89, 93, 95, 98],
   [5, 9, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 29, 30, 39, 43, 44, 45, 46, 48, 49, 50, 53, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68, 70, 74, 75, 76, 78, 79, 80, 83, 84, 85, 86, 89, 90, 94, 96, 99],
   [0, 1, 2, 4, 5, 8, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 27, 28, 29, 32, 34, 41, 42, 44, 45, 48, 49, 51, 52, 56, 57, 58, 59, 61, 62, 65, 72, 73, 75, 77, 80, 81, 82, 83, 84, 88, 89, 92, 93, 96, 98],
   [2, 5, 7, 10, 12, 13, 18, 19, 23, 27, 28, 29, 33, 36, 37, 38, 41, 43, 44, 46, 47, 49, 50, 52, 55, 56, 57, 60, 64, 65, 66, 70, 74, 75, 80, 81, 83, 86, 88, 91],
   [3, 6, 8, 11, 13, 14, 19, 20, 24, 28, 29, 30, 34, 37, 38, 39, 42, 44, 45, 47, 48, 50, 51, 53, 56, 57, 58, 61, 65, 66, 67, 71, 75, 76, 81, 82, 84, 87, 89, 92],
   [1, 3, 4, 6, 10, 11, 16, 18, 21, 22, 24, 27, 29, 31, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 63, 64, 65, 66, 67, 68, 70, 72, 73, 75, 77, 78, 80, 83, 84, 86, 89, 91, 94, 97, 99],
   [0, 3, 8, 9, 10, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 27, 29, 30, 31, 34, 35, 36, 41, 42, 43, 46, 47, 49, 55, 56, 57, 59, 60, 64, 65, 67, 70, 72, 73, 74, 75, 76, 80, 81, 83, 85, 90, 94, 96, 99],
   [0, 2, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 19, 21, 23, 24, 26, 29, 34, 35, 36, 37, 40, 41, 43, 44, 46, 52, 54, 55, 57, 58, 61, 62, 63, 64, 69, 72, 74, 75, 77, 79, 81, 83, 84, 85, 87, 88, 89, 90, 92, 93, 96, 98],
   [0, 1, 3, 5, 6, 8, 10, 12, 14, 17, 21, 22, 23, 27, 29, 30, 32, 33, 35, 37, 40, 41, 42, 43, 45, 48, 49, 52, 54, 55, 56, 57, 59, 66, 67, 69, 71, 75, 76, 77, 79, 83, 87, 88, 89, 90, 91, 94, 96, 97, 99]]

theorem gens199_eq : gens199 = (List.range 100).map (qrShift 199) := by decide +kernel

set_option maxRecDepth 100000 in
theorem w199 : ∀ g ∈ gens199, wt (199 + 1) g % 4 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem o199 : pairsEven (199 + 1) gens199 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sc199 : ∀ j ∈ List.range (199 - 100), (∀ i ∈ shiftCert199.getD j [], i < 100) ∧
    qrShift 199 (100 + j) = xorOf gens199 (shiftCert199.getD j []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem sw199 : ∀ i ∈ List.range 100, (∀ t ∈ swapCert199.getD i [], t < 100) ∧
    permMask (swapP 199) (199 + 1) (gens199.getD i 0) = xorOf gens199 (swapCert199.getD i []) := by decide +kernel

set_option maxRecDepth 100000 in
theorem inv199 : ∀ x ∈ List.range (199 + 1), swapP 199 x < 199 + 1 ∧ swapP 199 (swapP 199 x) = x := by decide +kernel

/-- `swapP 199` is `x ↦ −1/x` on `𝔽_199ˣ`: `x · swapP 199 x ≡ −1 (mod 199)` for `0 < x < 199`. On the sheet route: names the
swap. -/
theorem swap199_neg_inv : ∀ x ∈ List.range 199, 0 < x → x * swapP 199 x % 199 = 198 := by decide +kernel

/-- At `p = 199`: the extended quadratic-residue code (the span of the 199 shifts, `100` generators) is doubly even,
any two words meet evenly, and the swap `x ↦ −1/x` maps it into itself. On the sheet route: the code `TwoSheets` needs
at `D = 200`. -/
theorem code199 : QRFacts 199 gens199 := qr_facts gens199_eq (by norm_num) w199 o199 sc199 sw199 inv199

set_option maxRecDepth 100000 in
theorem cov199 : ∀ i ∈ List.range (199 + 1), infoS199.testBit i = true ∨ infoT199.testBit i = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dual199 : ∀ i ∈ List.range (199 + 1), (∀ t ∈ dualCert199.getD i [], t < 100) ∧
    xorOf gens199 (dualCert199.getD i []) &&& (if infoS199.testBit i then infoS199 else infoT199) = 1 <<< i := by
  decide +kernel

/-- At `p = 199`: the extended quadratic-residue code is self-dual: a word lies in it exactly when it meets every word of
the code evenly. On the sheet route: the code `TwoSheets` needs at `D = 200` is doubly even and self-dual. -/
theorem selfDual199 : SelfDual (spanCode (199 + 1) gens199) :=
  selfDual_of_masks (by rw [gens199_eq, List.length_map, List.length_range]) code199.2.2.1 cov199 dual199
-- END GENERATED

/-! ## 6. The sheets -/

/-- At `p = 167` (`D = 168 = 8·21`): the odd sheet of the code is even and has no vector of norm 2, and the rung
multiplier at `m = 21` is negative on the whole line. On the sheet route: the Leech-type swap at the golden level
`167`. -/
theorem sheets167 :
    (∀ x ∈ sheetB (spanCode (8 * 21) gens167), (∑ i, x i ^ 2) % 16 = 0 ∧ (∑ i, x i ^ 2) ≠ 16) ∧
    (∀ t : ℝ, RH.AttackCurves.eisMult 21 t < 0) := by
  obtain ⟨-, hde, -, h0, -⟩ := code167
  exact ⟨fun x hx => ⟨(sheetB_even_iff (m := 21) (by norm_num) hde h0).mpr ⟨10, rfl⟩ x hx,
    sheetB_rootless (by norm_num) hx⟩, (rung_negative_iff (by norm_num)).mpr ⟨10, rfl⟩⟩

/-- At `p = 199` (`D = 200 = 8·25`): the odd sheet of the code is even and has no vector of norm 2, and the rung
multiplier at `m = 25` is negative on the whole line. On the sheet route: the Leech-type swap at the golden level
`199`. -/
theorem sheets199 :
    (∀ x ∈ sheetB (spanCode (8 * 25) gens199), (∑ i, x i ^ 2) % 16 = 0 ∧ (∑ i, x i ^ 2) ≠ 16) ∧
    (∀ t : ℝ, RH.AttackCurves.eisMult 25 t < 0) := by
  obtain ⟨-, hde, -, h0, -⟩ := code199
  exact ⟨fun x hx => ⟨(sheetB_even_iff (m := 25) (by norm_num) hde h0).mpr ⟨12, rfl⟩ x hx,
    sheetB_rootless (by norm_num) hx⟩, (rung_negative_iff (by norm_num)).mpr ⟨12, rfl⟩⟩

/-- At `p = 191` (`D = 192 = 8·24`): the odd sheet of the code is not even, and the rung multiplier at `m = 24` is not
negative on the whole line. On the sheet route: the golden level where the swap does not keep the lattice even. -/
theorem sheets191 :
    ¬ (∀ x ∈ sheetB (spanCode (8 * 24) gens191), (∑ i, x i ^ 2) % 16 = 0) ∧
    ¬ (∀ t : ℝ, RH.AttackCurves.eisMult 24 t < 0) := by
  obtain ⟨-, hde, -, h0, -⟩ := code191
  have hodd : ¬ Odd 24 := by decide
  exact ⟨fun h => hodd ((sheetB_even_iff (m := 24) (by norm_num) hde h0).mp h),
    fun h => hodd ((rung_negative_iff (by norm_num)).mp h)⟩

end RH.GoldenCodes
