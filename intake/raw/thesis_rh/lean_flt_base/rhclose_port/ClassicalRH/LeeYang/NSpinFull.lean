import ClassicalRH.LeeYang.Proof
import ClassicalRH.LeeYang.Full
import ClassicalRH.LeeYang.AsanoLemma

/-!
# Lee-Yang n-spin theorem via iterated Asano contraction

## The theorem

For a graph G = (V, E) on n vertices with real symmetric coupling matrix
J ≥ 0, J_ij ≤ 1, the Ising partition function

  Z(z) = Σ_{S ⊆ V} exp(β · W_S) · z^S

is nonvanishing for |z_i| < 1 at all β > 0.

## Proof structure

1. ∏(1+zᵢ) is nonvanishing — `uncoupled_nonvanishing` (PROVEN)
2. Each 2-spin kernel 1 + a·zᵢ + a·zⱼ + zᵢ·zⱼ is nonvanishing for
   real a with |a| ≤ 1 — `lee_yang_two_spins` (PROVEN)
3. The partition function Z equals the iterated Asano contraction of
   ∏(1+zᵢ) with edge kernels — Ruelle 2010 Proposition A2 / Asano 1970
4. Each Asano contraction preserves nonvanishing — proved from (2)
5. Therefore Z is nonvanishing — induction on edge count from (1)+(3)+(4)

**All steps are machine-checked (zero sorry, as of 2026-09-03).** Step 3
(Ruelle's Proposition A2, attributed to F.J. Dyson, published in Annals of
Mathematics 171 (2010), 589-603) is proved directly by an elementary route
that does not need Rouché / the argument principle / Grace–Walsh–Szegő: the
general (non-Hermitian) 2-variable Asano contraction lemma
`AsanoLemma.asano_general` (pure triangle-inequality argument), the purely
combinatorial bi-affine split `AsanoLemma.biaffine_split` (any Finset-sum
`Σ_S w(S)·∏_{k∈S}z(k)` is bi-affine in two designated coordinates), the four
Ising-specific weight-ratio facts (`isingWeight_updateEdge_{ne,ij,io,oj}`)
that identify how one edge-addition rescales the bi-affine coefficients, and
one contraction step `edge_step` assembling all of this via two applications
of `asano_general` to a 4-variable product (the classical Asano technique).
`ruelle_core_aux` then closes the full n-spin theorem by strong induction on
the number of nonzero off-diagonal entries of `J`, peeling one edge at a
time from `edge_step`, base case `uncoupled_nonvanishing`.

## Sign correction (2026-09-03)

The definition as ported from `RHProof` carried the wrong sign for the
ferromagnetic Lee-Yang convention. With `J ≥ 0` and weight
`exp(+β · Σ_{i∈S,j∉S} J i j)`, each cut pair is weighted by `e^{+βJ} ≥ 1`
— the **antiferromagnetic** sign. Counterexample (n = 2, J₁₂ = J₂₁ = J > 0,
z₁ = z₂ = z): the partition function is `1 + 2e^{βJ}z + z²`. Its roots are
real (discriminant `4e^{2βJ}-4 > 0`), with product `1` (Vieta) and sum
`-2e^{βJ} < 0`, hence both negative; the root
`r = √(e^{2βJ}-1) - e^{βJ}` satisfies `r ∈ (-1,0)` for every `β,J > 0`
(check: `r < 0` since `√(e^{2βJ}-1) < e^{βJ}`; `r > -1` since squaring
`√(e^{2βJ}-1) > e^{βJ}-1` gives `e^{2βJ}-1 > e^{2βJ}-2e^{βJ}+1`, i.e.
`e^{βJ} > 1`, true). Numerically confirmed at βJ ∈ {0.01, 0.1, 0.5, 1, 3}:
roots always real, product 1, one root always in (-1,0). So `isingZ` with
the ported sign vanishes strictly inside the polydisc — `ruelle_core` is
FALSE for the ported definition.

The 2-spin kernel actually proved nonvanishing (`lee_yang_two_spins`,
`single_edge_nonvanishing`) has fugacity `a = e^{-2βJ} ∈ (0,1]`, the
**ferromagnetic** convention. The definition below is corrected to
`exp(-2β · Σ_{i∈S,j∉S} J i j)`, so that turning on one edge (n=2) reproduces
`1 + a z₁ + a z₂ + z₁z₂` with `a = e^{-2βJ} ∈ (0,1]`, matching
`Full.single_edge_nonvanishing` exactly.

## References

  • Ruelle 2010, "Characterization of Lee-Yang polynomials", Ann. Math.
  • Asano 1970, J. Phys. Soc. Jap. 29, 350-359
  • Lee-Yang 1952, Phys. Rev. 87, 410-419
-/

namespace ClassicalRH.LeeYang.NSpinFull

open Complex ClassicalRH.LeeYang.Proof ClassicalRH.LeeYang.Full ClassicalRH.LeeYang.AsanoLemma

noncomputable section

/-! ## The Ising partition function -/

/-- The Ising partition function for n spins with real symmetric coupling
    (ferromagnetic sign convention — see the module docstring's sign-correction
    note; this is the corrected `-2β` exponent, not the ported `+β` one).
    Z(z) = Σ_{S ⊆ Fin n} (∏_{i ∈ S} zᵢ) · weight(S)
    where weight(S) encodes the coupling between spins in S and spins not in S. -/
def isingZ (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : Fin n → ℂ) : ℂ :=
  (Finset.univ : Finset (Finset (Fin n))).sum fun S =>
    (S.prod fun i => z i) *
    ↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)))

/-! ## Weight structure of the Ising partition function -/

/-- Every weight in the Ising partition function is a positive real. -/
lemma ising_weight_pos (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (S : Finset (Fin n)) :
    (0 : ℝ) < Real.exp (-2 * β * (S.sum fun i =>
      (Finset.univ \ S).sum fun j => J i j)) :=
  Real.exp_pos _

/-- For ferromagnetic coupling and positive temperature, all weights are at most 1.
    This is because the exponent -2β * (nonneg sum) is nonpositive
    (corrected sign — see module docstring; the ported `ising_weight_ge_one`
    was for the antiferromagnetic `+β` exponent and is false for this
    definition). -/
lemma ising_weight_le_one (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (hβ : 0 < β) (hJ : ∀ i j, 0 ≤ J i j) (S : Finset (Fin n)) :
    Real.exp (-2 * β * (S.sum fun i =>
      (Finset.univ \ S).sum fun j => J i j)) ≤ 1 := by
  rw [← Real.exp_zero]
  apply Real.exp_le_exp_of_le
  have hnn : 0 ≤ S.sum fun i => (Finset.univ \ S).sum fun j => J i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hJ i j
  nlinarith [mul_nonneg hβ.le hnn]

/-- The empty-set term contributes weight 1 (exp of zero). -/
lemma ising_weight_empty (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) :
    Real.exp (-2 * β * ((∅ : Finset (Fin n)).sum fun i =>
      (Finset.univ \ ∅).sum fun j => J i j)) = 1 := by
  simp [Finset.sum_empty]

/-- For n = 0, the Ising partition function equals 1. -/
lemma isingZ_zero (J : Fin 0 → Fin 0 → ℝ) (β : ℝ) (z : Fin 0 → ℂ) :
    isingZ 0 J β z = 1 := by
  unfold isingZ
  have : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S
    simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
    exact Finset.eq_empty_of_isEmpty S
  rw [this, Finset.sum_singleton]
  simp [Finset.prod_empty, Finset.sum_empty]

/-! ## The iterated Asano contraction

The key mathematical fact: the Ising partition function with ferromagnetic
coupling (J ≥ 0) can be built from the uncoupled product ∏(1+zᵢ) by
successively "turning on" one edge at a time via Asano contraction.

Each contraction step replaces the uncoupled pair (1+zᵢ)(1+zⱼ) with the
coupled kernel 1 + a·zᵢ + a·zⱼ + zᵢ·zⱼ, where a = tanh(βJ_{ij}).

Since |tanh(βJ_{ij})| ≤ 1 for J ≥ 0, each step satisfies the hypotheses
of `lee_yang_two_spins`, and nonvanishing is preserved.

This factorization is Ruelle 2010 Proposition A2, following Asano 1970. -/

/-! ## Step B (Ising-specific): the complex weight, the edge-update operation,
    and the four weight-ratio facts that drive one Asano contraction. -/

/-- The complex-valued Ising weight, as a standalone function of `S` alone
    (so `isingZ` is exactly `Σ_S isingWeight n J β S * ∏_{k∈S} z k`, matching
    `AsanoLemma.biaffine_split`'s pattern `Σ_S w(S)·∏_{k∈S}z(k)`). -/
noncomputable def isingWeight (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (S : Finset (Fin n)) : ℂ :=
  (Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) : ℂ)

/-- `isingZ` unfolds to the `biaffine_split`-compatible weighted-sum shape. -/
lemma isingZ_eq_sum (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : Fin n → ℂ) :
    isingZ n J β z
      = Finset.univ.sum (fun S => isingWeight n J β S * S.prod (fun k => z k)) := by
  unfold isingZ isingWeight
  exact Finset.sum_congr rfl (fun S _ => by ring)

/-- One edge added to `J`: strength `t` added symmetrically at `(i,j)` and
    `(j,i)`, every other entry (including the diagonal) unchanged. -/
def updateEdge (n : ℕ) (J : Fin n → Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    Fin n → Fin n → ℝ :=
  fun p q => if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then J p q + t else J p q

/-- `updateEdge` preserves symmetry. -/
lemma updateEdge_symm (n : ℕ) (J : Fin n → Fin n → ℝ) (hJ : ∀ p q, J p q = J q p)
    (i j : Fin n) (t : ℝ) : ∀ p q, updateEdge n J i j t p q = updateEdge n J i j t q p := by
  intro p q
  unfold updateEdge
  by_cases h1 : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
  · have h2 : (q = i ∧ p = j) ∨ (q = j ∧ p = i) := by
      rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact Or.inr ⟨hq, hp⟩
      · exact Or.inl ⟨hq, hp⟩
    rw [if_pos h1, if_pos h2, hJ p q]
  · have h2 : ¬((q = i ∧ p = j) ∨ (q = j ∧ p = i)) := by
      rintro (⟨hq, hp⟩ | ⟨hq, hp⟩)
      · exact h1 (Or.inr ⟨hp, hq⟩)
      · exact h1 (Or.inl ⟨hp, hq⟩)
    rw [if_neg h1, if_neg h2, hJ p q]

/-- `updateEdge` preserves nonnegativity when `t ≥ 0`. -/
lemma updateEdge_nonneg (n : ℕ) (J : Fin n → Fin n → ℝ) (hJ : ∀ p q, 0 ≤ J p q)
    (i j : Fin n) (t : ℝ) (ht : 0 ≤ t) : ∀ p q, 0 ≤ updateEdge n J i j t p q := by
  intro p q
  unfold updateEdge
  split_ifs with h
  · linarith [hJ p q]
  · exact hJ p q

/-- `updateEdge` is symmetric in the edge endpoints `i, j` (as a function). -/
lemma updateEdge_comm (n : ℕ) (J : Fin n → Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    updateEdge n J i j t = updateEdge n J j i t := by
  funext p q
  unfold updateEdge
  by_cases hc : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
  · rw [if_pos hc, if_pos (Or.symm hc)]
  · rw [if_neg hc, if_neg (fun h => hc (Or.symm h))]

/-- Composing two edge updates at the same edge: subtracting `J i j` then
    adding it back recovers `J` (using symmetry of `J` for the `(j,i)` entry). -/
lemma updateEdge_updateEdge_cancel (n : ℕ) (J : Fin n → Fin n → ℝ)
    (hJ_symm : ∀ p q, J p q = J q p) (i j : Fin n) :
    updateEdge n (updateEdge n J i j (-(J i j))) i j (J i j) = J := by
  funext p q
  unfold updateEdge
  by_cases hc : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
  · rw [if_pos hc, if_pos hc]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ring
    · rw [hJ_symm p q]; ring
  · rw [if_neg hc, if_neg hc]

/-- Weight ratio, "neither" class: `i ∉ S, j ∉ S` — the weight is unchanged
    by adding the edge `(i,j)`, since the cut sum for `S` never sees the
    `(i,j)`/`(j,i)` entries when neither endpoint is in `S`. -/
lemma isingWeight_updateEdge_ne (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (i j : Fin n)
    (t : ℝ) (S : Finset (Fin n)) (hiS : i ∉ S) (hjS : j ∉ S) :
    isingWeight n (updateEdge n J i j t) β S = isingWeight n J β S := by
  have hcut : (S.sum fun p => (Finset.univ \ S).sum fun q => updateEdge n J i j t p q)
      = S.sum fun p => (Finset.univ \ S).sum fun q => J p q := by
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    unfold updateEdge
    rw [if_neg]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · subst h; exact hiS hp
    · subst h; exact hjS hp
  unfold isingWeight
  rw [hcut]

/-- Weight ratio, "both" class: `i ∈ S, j ∈ S` — the weight is unchanged,
    since the cut sum only involves pairs `(p,q)` with `p ∈ S, q ∉ S`, and
    `q = i` or `q = j` is then impossible. -/
lemma isingWeight_updateEdge_ij (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (i j : Fin n)
    (t : ℝ) (S : Finset (Fin n)) (hiS : i ∈ S) (hjS : j ∈ S) :
    isingWeight n (updateEdge n J i j t) β S = isingWeight n J β S := by
  have hcut : (S.sum fun p => (Finset.univ \ S).sum fun q => updateEdge n J i j t p q)
      = S.sum fun p => (Finset.univ \ S).sum fun q => J p q := by
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    unfold updateEdge
    rw [if_neg]
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · subst h; exact (Finset.mem_sdiff.mp hq).2 hjS
    · subst h; exact (Finset.mem_sdiff.mp hq).2 hiS
  unfold isingWeight
  rw [hcut]

/-- Weight ratio, "i-only" class: `i ∈ S, j ∉ S` — adding the edge `(i,j)`
    adds exactly `t` to the cut sum (the single term `(p,q) = (i,j)`), so the
    weight is multiplied by `exp(-2βt)`. -/
lemma isingWeight_updateEdge_io (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (i j : Fin n)
    (hij : i ≠ j) (t : ℝ) (S : Finset (Fin n)) (hiS : i ∈ S) (hjS : j ∉ S) :
    isingWeight n (updateEdge n J i j t) β S
      = (Real.exp (-2 * β * t) : ℂ) * isingWeight n J β S := by
  have hjmem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
  have hpt : ∀ p ∈ S, ∀ q ∈ (Finset.univ \ S),
      updateEdge n J i j t p q = J p q + (if p = i ∧ q = j then t else 0) := by
    intro p hp q hq
    have hpj : p ≠ j := fun h => hjS (h ▸ hp)
    unfold updateEdge
    by_cases hc : p = i ∧ q = j
    · rw [if_pos (Or.inl hc), if_pos hc]
    · rw [if_neg (by rintro (h | ⟨h, _⟩); exacts [hc h, hpj h]), if_neg hc, add_zero]
  have hcut : (S.sum fun p => (Finset.univ \ S).sum fun q => updateEdge n J i j t p q)
      = (S.sum fun p => (Finset.univ \ S).sum fun q => J p q) + t := by
    have hstep1 : ∀ p ∈ S, (Finset.univ \ S).sum (fun q => updateEdge n J i j t p q)
        = (Finset.univ \ S).sum (fun q => J p q) + (if p = i then t else 0) := by
      intro p hp
      rw [Finset.sum_congr rfl (fun q hq => hpt p hp q hq), Finset.sum_add_distrib]
      congr 1
      by_cases hpi : p = i
      · subst hpi
        rw [Finset.sum_eq_single j]
        · simp
        · intro q _ hqj; simp [hqj]
        · intro h; exact absurd hjmem h
      · rw [Finset.sum_eq_zero (fun q _ => by simp [hpi]), if_neg hpi]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro p hp hpi; simp [hpi]
    · intro h; exact absurd hiS h
  have hexp : Real.exp (-2 * β * ((S.sum fun p => (Finset.univ \ S).sum fun q => J p q) + t))
      = Real.exp (-2 * β * t)
        * Real.exp (-2 * β * (S.sum fun p => (Finset.univ \ S).sum fun q => J p q)) := by
    rw [show -2 * β * ((S.sum fun p => (Finset.univ \ S).sum fun q => J p q) + t)
        = (-2 * β * (S.sum fun p => (Finset.univ \ S).sum fun q => J p q))
          + (-2 * β * t) by ring,
      Real.exp_add, mul_comm]
  unfold isingWeight
  rw [hcut, hexp]
  push_cast
  ring

/-- Weight ratio, "j-only" class: symmetric to `isingWeight_updateEdge_io`
    via `updateEdge_comm`. -/
lemma isingWeight_updateEdge_oj (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (i j : Fin n)
    (hij : i ≠ j) (t : ℝ) (S : Finset (Fin n)) (hiS : i ∉ S) (hjS : j ∈ S) :
    isingWeight n (updateEdge n J i j t) β S
      = (Real.exp (-2 * β * t) : ℂ) * isingWeight n J β S := by
  rw [updateEdge_comm]
  exact isingWeight_updateEdge_io n J β j i hij.symm t S hjS hiS

/-! ## Step C: one Asano contraction step -/

/-- **The contraction step.** If `isingZ n J β` is nonvanishing on the whole
    polydisc, so is `isingZ n (updateEdge n J i j t) β`, for `i ≠ j` and
    `t ≥ 0`. Proof: write `isingZ n J β z = A + B·zᵢ + C·zⱼ + D·zᵢzⱼ` via
    `biaffine_split` (`A,B,C,D` are the four filtered sums of `isingWeight`,
    depending only on the spectator coordinates); form
    `Q(x,x',y,y') := (A+Bx+Cy+Dxy)·(1+ax'+ay'+x'y')` (a product of two
    independently nonvanishing multi-affine forms, the second being the
    already-proven 2-spin kernel `Full.single_edge_nonvanishing` with real
    `a = exp(-2βt) ∈ (0,1]`); contract `(x,x') → u` via `asano_general`
    (applied for each fixed `y,y'`), then contract `(y,y') → v` via
    `asano_general` again; the result is exactly
    `A + aB·u + aC·v + D·uv ≠ 0` on the bidisc, which — by the four
    weight-ratio facts above, re-assembled through `biaffine_split` applied
    to `updateEdge n J i j t` — is exactly `isingZ n (updateEdge n J i j t) β`
    evaluated at `u = zᵢ, v = zⱼ`. -/
theorem edge_step (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hZ : ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ < 1) → isingZ n J β z ≠ 0)
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) (ht : 0 ≤ t) :
    ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ < 1) → isingZ n (updateEdge n J i j t) β z ≠ 0 := by
  intro z hz
  have ha_pos : 0 < Real.exp (-2 * β * t) := Real.exp_pos _
  have ha_le1 : Real.exp (-2 * β * t) ≤ 1 := by
    rw [← Real.exp_zero]; apply Real.exp_le_exp_of_le; nlinarith [mul_nonneg hβ.le ht]
  have habs : |Real.exp (-2 * β * t)| ≤ 1 := by rw [abs_of_pos ha_pos]; exact ha_le1
  -- the four filtered-sum coefficients of `isingZ n J β` at `z`, in coordinates `i,j`
  set A : ℂ := (Finset.univ.filter (fun S => i ∉ S ∧ j ∉ S)).sum
      (fun S => isingWeight n J β S * S.prod (fun k => z k)) with hAdef
  set B : ℂ := (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum
      (fun S => isingWeight n J β S * (S.erase i).prod (fun k => z k)) with hBdef
  set C : ℂ := (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum
      (fun S => isingWeight n J β S * (S.erase j).prod (fun k => z k)) with hCdef
  set D : ℂ := (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum
      (fun S => isingWeight n J β S * ((S.erase i).erase j).prod (fun k => z k)) with hDdef
  -- coordinate-`i,j` independence of the filtered sums from `zᵢ, zⱼ`
  have hindep : ∀ (T : Finset (Fin n)), i ∉ T → j ∉ T → ∀ x y : ℂ,
      T.prod (fun k => (Function.update (Function.update z i x) j y) k) = T.prod (fun k => z k) := by
    intro T hiT hjT x y
    apply Finset.prod_congr rfl
    intro k hk
    have hki : k ≠ i := fun h => hiT (h ▸ hk)
    have hkj : k ≠ j := fun h => hjT (h ▸ hk)
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hi_val : ∀ x y : ℂ, (Function.update (Function.update z i x) j y) i = x := by
    intro x y; rw [Function.update_of_ne hij, Function.update_self]
  have hj_val : ∀ x y : ℂ, (Function.update (Function.update z i x) j y) j = y := by
    intro x y; rw [Function.update_self]
  -- `isingZ n J β`, at the point with coordinates `i,j` replaced by `x,y`, is `A+Bx+Cy+Dxy`
  have hform : ∀ x y : ℂ,
      isingZ n J β (Function.update (Function.update z i x) j y) = A + B * x + C * y + D * (x * y) := by
    intro x y
    have hbi := biaffine_split (isingWeight n J β)
      (Function.update (Function.update z i x) j y) i j hij
    rw [← isingZ_eq_sum] at hbi
    rw [hbi]
    have hAeq : (Finset.univ.filter (fun S => i ∉ S ∧ j ∉ S)).sum
        (fun S => isingWeight n J β S *
          S.prod (fun k => (Function.update (Function.update z i x) j y) k)) = A := by
      rw [hAdef]; apply Finset.sum_congr rfl; intro S hS
      rw [hindep S (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2 x y]
    have hBeq : (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum
        (fun S => isingWeight n J β S *
          (S.erase i).prod (fun k => (Function.update (Function.update z i x) j y) k)) = B := by
      rw [hBdef]; apply Finset.sum_congr rfl; intro S hS
      have hiS' : i ∉ S.erase i := Finset.notMem_erase i S
      have hjS' : j ∉ S.erase i := fun h => (Finset.mem_filter.mp hS).2.2 (Finset.mem_of_mem_erase h)
      rw [hindep (S.erase i) hiS' hjS' x y]
    have hCeq : (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum
        (fun S => isingWeight n J β S *
          (S.erase j).prod (fun k => (Function.update (Function.update z i x) j y) k)) = C := by
      rw [hCdef]; apply Finset.sum_congr rfl; intro S hS
      have hjS' : j ∉ S.erase j := Finset.notMem_erase j S
      have hiS' : i ∉ S.erase j := fun h => (Finset.mem_filter.mp hS).2.1 (Finset.mem_of_mem_erase h)
      rw [hindep (S.erase j) hiS' hjS' x y]
    have hDeq : (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum
        (fun S => isingWeight n J β S *
          ((S.erase i).erase j).prod (fun k => (Function.update (Function.update z i x) j y) k)) = D := by
      rw [hDdef]; apply Finset.sum_congr rfl; intro S hS
      have hiS' : i ∉ (S.erase i).erase j :=
        fun h => Finset.notMem_erase i S (Finset.mem_of_mem_erase h)
      have hjS' : j ∉ (S.erase i).erase j := Finset.notMem_erase j (S.erase i)
      rw [hindep ((S.erase i).erase j) hiS' hjS' x y]
    rw [hAeq, hBeq, hCeq, hDeq, hi_val x y, hj_val x y]
    ring
  -- `A + Bx + Cy + Dxy ≠ 0` on the open bidisc, by `hZ` at the updated point
  have hasano_hyp : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0 := by
    intro x y hx hy
    rw [← hform x y]
    apply hZ
    intro k
    by_cases hki : k = i
    · subst hki; rw [hi_val x y]; exact hx
    · by_cases hkj : k = j
      · subst hkj; rw [hj_val x y]; exact hy
      · rw [Function.update_of_ne hkj, Function.update_of_ne hki]; exact hz k
  -- first Asano contraction: (x,x') → u
  have step1 : ∀ y y' u : ℂ, ‖y‖ < 1 → ‖y'‖ < 1 → ‖u‖ < 1 →
      (A + C * y) * (1 + (Real.exp (-2 * β * t) : ℂ) * y')
        + ((B + D * y) * ((Real.exp (-2 * β * t) : ℂ) + y')) * u ≠ 0 := by
    intro y y' u hy hy' hu
    have hhyp : ∀ x x' : ℂ, ‖x‖ < 1 → ‖x'‖ < 1 →
        (A + C * y) * (1 + (Real.exp (-2 * β * t) : ℂ) * y')
          + (B + D * y) * (1 + (Real.exp (-2 * β * t) : ℂ) * y') * x
          + (A + C * y) * ((Real.exp (-2 * β * t) : ℂ) + y') * x'
          + (B + D * y) * ((Real.exp (-2 * β * t) : ℂ) + y') * (x * x') ≠ 0 := by
      intro x x' hx hx'
      have hprod : (A + C * y) * (1 + (Real.exp (-2 * β * t) : ℂ) * y')
          + (B + D * y) * (1 + (Real.exp (-2 * β * t) : ℂ) * y') * x
          + (A + C * y) * ((Real.exp (-2 * β * t) : ℂ) + y') * x'
          + (B + D * y) * ((Real.exp (-2 * β * t) : ℂ) + y') * (x * x')
          = (A + B * x + C * y + D * (x * y))
            * (1 + (Real.exp (-2 * β * t) : ℂ) * x' + (Real.exp (-2 * β * t) : ℂ) * y' + x' * y') := by
        ring
      rw [hprod]
      exact mul_ne_zero (hasano_hyp x y hx hy) (Full.single_edge_nonvanishing habs hx' hy')
    exact (asano_general _ _ _ _ hhyp).2 u hu
  -- second Asano contraction: (y,y') → v
  have step2 : ∀ u : ℂ, ‖u‖ < 1 → ∀ v : ℂ, ‖v‖ < 1 →
      A + (Real.exp (-2 * β * t) : ℂ) * B * u + (Real.exp (-2 * β * t) : ℂ) * C * v
        + D * (u * v) ≠ 0 := by
    intro u hu v hv
    have hhyp2 : ∀ y y' : ℂ, ‖y‖ < 1 → ‖y'‖ < 1 →
        (A + u * (Real.exp (-2 * β * t) : ℂ) * B)
          + (C + u * (Real.exp (-2 * β * t) : ℂ) * D) * y
          + ((Real.exp (-2 * β * t) : ℂ) * A + u * B) * y'
          + ((Real.exp (-2 * β * t) : ℂ) * C + u * D) * (y * y') ≠ 0 := by
      intro y y' hy hy'
      have hprod2 : (A + u * (Real.exp (-2 * β * t) : ℂ) * B)
          + (C + u * (Real.exp (-2 * β * t) : ℂ) * D) * y
          + ((Real.exp (-2 * β * t) : ℂ) * A + u * B) * y'
          + ((Real.exp (-2 * β * t) : ℂ) * C + u * D) * (y * y')
          = (A + C * y) * (1 + (Real.exp (-2 * β * t) : ℂ) * y')
            + ((B + D * y) * ((Real.exp (-2 * β * t) : ℂ) + y')) * u := by
        ring
      rw [hprod2]
      exact step1 y y' u hy hy' hu
    have hres := (asano_general _ _ _ _ hhyp2).2 v hv
    have heq : A + (Real.exp (-2 * β * t) : ℂ) * B * u + (Real.exp (-2 * β * t) : ℂ) * C * v
        + D * (u * v)
        = (A + u * (Real.exp (-2 * β * t) : ℂ) * B)
          + ((Real.exp (-2 * β * t) : ℂ) * C + u * D) * v := by
      ring
    rw [heq]
    exact hres
  -- `isingZ n (updateEdge n J i j t) β z = A + aB·zᵢ + aC·zⱼ + D·zᵢzⱼ`, via the weight-ratio facts
  have hJ'form : isingZ n (updateEdge n J i j t) β z
      = A + (Real.exp (-2 * β * t) : ℂ) * B * (z i) + (Real.exp (-2 * β * t) : ℂ) * C * (z j)
        + D * (z i * z j) := by
    have hbi' := biaffine_split (isingWeight n (updateEdge n J i j t) β) z i j hij
    rw [← isingZ_eq_sum] at hbi'
    rw [hbi']
    have hA'eq : (Finset.univ.filter (fun S => i ∉ S ∧ j ∉ S)).sum
        (fun S => isingWeight n (updateEdge n J i j t) β S * S.prod (fun k => z k)) = A := by
      rw [hAdef]
      apply Finset.sum_congr rfl
      intro S hS
      rw [isingWeight_updateEdge_ne n J β i j t S (Finset.mem_filter.mp hS).2.1
        (Finset.mem_filter.mp hS).2.2]
    have hD'eq : (Finset.univ.filter (fun S => i ∈ S ∧ j ∈ S)).sum
        (fun S => isingWeight n (updateEdge n J i j t) β S *
          ((S.erase i).erase j).prod (fun k => z k)) = D := by
      rw [hDdef]
      apply Finset.sum_congr rfl
      intro S hS
      rw [isingWeight_updateEdge_ij n J β i j t S (Finset.mem_filter.mp hS).2.1
        (Finset.mem_filter.mp hS).2.2]
    have hB'eq : (Finset.univ.filter (fun S => i ∈ S ∧ j ∉ S)).sum
        (fun S => isingWeight n (updateEdge n J i j t) β S * (S.erase i).prod (fun k => z k))
        = (Real.exp (-2 * β * t) : ℂ) * B := by
      rw [hBdef, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [isingWeight_updateEdge_io n J β i j hij t S (Finset.mem_filter.mp hS).2.1
        (Finset.mem_filter.mp hS).2.2]
      ring
    have hC'eq : (Finset.univ.filter (fun S => i ∉ S ∧ j ∈ S)).sum
        (fun S => isingWeight n (updateEdge n J i j t) β S * (S.erase j).prod (fun k => z k))
        = (Real.exp (-2 * β * t) : ℂ) * C := by
      rw [hCdef, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [isingWeight_updateEdge_oj n J β i j hij t S (Finset.mem_filter.mp hS).2.1
        (Finset.mem_filter.mp hS).2.2]
      ring
    rw [hA'eq, hB'eq, hC'eq, hD'eq]
    ring
  rw [hJ'form]
  exact step2 (z i) (hz i) (z j) (hz j)

/-! ## Step D: induction on the number of nonzero off-diagonal entries -/

/-- **The induction engine.** Strong induction on the number `k` of nonzero
    off-diagonal (ordered) pairs `(p,q)` of `J`: the base case `k = 0` means
    `J` vanishes off the diagonal, so every cut sum is `0` and `isingZ`
    collapses to the uncoupled product `∏(1+zᵢ)` (`uncoupled_nonvanishing`);
    the step picks a nonzero pair `(i,j)`, zeroes it out via `updateEdge n J
    i j (-(J i j))` (a symmetric, nonnegative matrix with strictly fewer
    nonzero off-diagonal pairs), applies the induction hypothesis, and
    restores the edge via `edge_step`. -/
theorem ruelle_core_aux (n : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∀ k : ℕ, ∀ (J : Fin n → Fin n → ℝ),
      (Finset.univ.filter (fun r : Fin n × Fin n => r.1 ≠ r.2 ∧ J r.1 r.2 ≠ 0)).card = k →
      (∀ p q, 0 ≤ J p q) → (∀ p q, J p q = J q p) →
      ∀ z : Fin n → ℂ, (∀ m, ‖z m‖ < 1) → isingZ n J β z ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro J hk hJnn hJsym z hz
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- base case: no off-diagonal coupling at all
      have hJflat : ∀ p q : Fin n, p ≠ q → J p q = 0 := by
        intro p q hpq
        by_contra hne
        have hmem : (p, q) ∈ Finset.univ.filter
            (fun r : Fin n × Fin n => r.1 ≠ r.2 ∧ J r.1 r.2 ≠ 0) := by
          simp [hpq, hne]
        have hpos : 0 < (Finset.univ.filter
            (fun r : Fin n × Fin n => r.1 ≠ r.2 ∧ J r.1 r.2 ≠ 0)).card :=
          Finset.card_pos.mpr ⟨(p, q), hmem⟩
        rw [hk, hk0] at hpos
        exact lt_irrefl 0 hpos
      have hZ0 : isingZ n J β z = Finset.univ.prod (fun m => 1 + z m) := by
        rw [Finset.prod_one_add, Finset.powerset_univ]
        unfold isingZ
        apply Finset.sum_congr rfl
        intro S _
        have hcut0 : (S.sum fun p => (Finset.univ \ S).sum fun q => J p q) = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          apply Finset.sum_eq_zero
          intro q hq
          apply hJflat
          intro h
          exact (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
        rw [hcut0]
        simp
      rw [hZ0]
      exact uncoupled_nonvanishing n z hz
    · -- inductive step: peel one nonzero off-diagonal pair
      obtain ⟨⟨i, j⟩, hij_mem⟩ := Finset.card_pos.mp (hk ▸ hkpos)
      obtain ⟨-, hij, hJij⟩ := Finset.mem_filter.mp hij_mem
      have hJ0_offedge : ∀ p q : Fin n, ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) →
          updateEdge n J i j (-(J i j)) p q = J p q := by
        intro p q hc; unfold updateEdge; rw [if_neg hc]
      have hJ0_onedge : ∀ p q : Fin n, (p = i ∧ q = j) ∨ (p = j ∧ q = i) →
          updateEdge n J i j (-(J i j)) p q = 0 := by
        intro p q hc
        unfold updateEdge
        rw [if_pos hc]
        rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]; ring
        · rw [hp, hq, hJsym j i]; ring
      have hJ0_symm : ∀ p q, updateEdge n J i j (-(J i j)) p q
          = updateEdge n J i j (-(J i j)) q p := updateEdge_symm n J hJsym i j (-(J i j))
      have hJ0_nonneg : ∀ p q, 0 ≤ updateEdge n J i j (-(J i j)) p q := by
        intro p q
        by_cases hc : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
        · rw [hJ0_onedge p q hc]
        · rw [hJ0_offedge p q hc]; exact hJnn p q
      have hsub : (Finset.univ.filter (fun r : Fin n × Fin n =>
          r.1 ≠ r.2 ∧ updateEdge n J i j (-(J i j)) r.1 r.2 ≠ 0))
          ⊆ Finset.univ.filter (fun r : Fin n × Fin n => r.1 ≠ r.2 ∧ J r.1 r.2 ≠ 0) := by
        intro r hr
        obtain ⟨_, hr1, hr2⟩ := Finset.mem_filter.mp hr
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ r, hr1, ?_⟩
        by_cases hc : (r.1 = i ∧ r.2 = j) ∨ (r.1 = j ∧ r.2 = i)
        · exact absurd (hJ0_onedge r.1 r.2 hc) hr2
        · rw [← hJ0_offedge r.1 r.2 hc]; exact hr2
      have hnotmem : (i, j) ∉ Finset.univ.filter (fun r : Fin n × Fin n =>
          r.1 ≠ r.2 ∧ updateEdge n J i j (-(J i j)) r.1 r.2 ≠ 0) := by
        intro hmem2
        obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hmem2
        exact h2 (hJ0_onedge i j (Or.inl ⟨rfl, rfl⟩))
      have hmem : (i, j) ∈ Finset.univ.filter
          (fun r : Fin n × Fin n => r.1 ≠ r.2 ∧ J r.1 r.2 ≠ 0) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hij, hJij⟩
      have hssub : (Finset.univ.filter (fun r : Fin n × Fin n =>
          r.1 ≠ r.2 ∧ updateEdge n J i j (-(J i j)) r.1 r.2 ≠ 0))
          ⊂ Finset.univ.filter (fun r : Fin n × Fin n => r.1 ≠ r.2 ∧ J r.1 r.2 ≠ 0) :=
        (Finset.ssubset_iff_of_subset hsub).mpr ⟨(i, j), hmem, hnotmem⟩
      have hJ0_measure : (Finset.univ.filter (fun r : Fin n × Fin n =>
          r.1 ≠ r.2 ∧ updateEdge n J i j (-(J i j)) r.1 r.2 ≠ 0)).card < k := by
        rw [← hk]; exact Finset.card_lt_card hssub
      have hJ0nv := ih _ hJ0_measure (updateEdge n J i j (-(J i j))) rfl hJ0_nonneg hJ0_symm
      have hedge := edge_step n (updateEdge n J i j (-(J i j))) β hβ hJ0nv i j hij (J i j) (hJnn i j)
      have hcancel : updateEdge n (updateEdge n J i j (-(J i j))) i j (J i j) = J :=
        updateEdge_updateEdge_cancel n J hJsym i j
      rw [hcancel] at hedge
      exact hedge z hz

/-- **Ruelle-Asano core**: the Ising partition function with real symmetric
    ferromagnetic coupling is nonvanishing inside the polydisc.

    **RESOLVED (2026-09-03).** The general (non-Hermitian) 2-variable Asano
    contraction lemma — recorded below as missing from Mathlib and open —
    has been proved from scratch (`AsanoLemma.asano_general`, an elementary
    triangle-inequality argument extended from the open to the closed disc
    via `le_on_closure`/`closure_ball`; no Rouché, no argument principle, no
    Grace–Walsh–Szegő needed). Combined with the purely combinatorial
    bi-affine split `AsanoLemma.biaffine_split`, the four Ising weight-ratio
    facts `isingWeight_updateEdge_{ne,ij,io,oj}`, the contraction step
    `edge_step` (two applications of `asano_general` to a 4-variable product,
    the classical Asano technique), and strong induction on the number of
    nonzero off-diagonal entries (`ruelle_core_aux`), this closes `ruelle_core`
    completely (zero sorry, axioms `[propext, Classical.choice, Quot.sound]`
    only). The discussion below is kept as the historical record of the
    session that located the exact gap (general vs. Hermitian Asano) before
    it was closed.

    **Proof route attempted** (Ruelle 2010, Proposition A2 + Theorem A3;
    Asano 1970): Z equals the iterated Asano contraction of single-edge
    kernels K_{ij} = 1 + a_{ij}·z_i + a_{ij}·z_j + z_i·z_j with
    a_{ij} = exp(-2β·J_{ij}) ∈ (0,1] (matching the corrected sign above and
    `Full.single_edge_nonvanishing` exactly). Each K_{ij} is nonvanishing for
    |z_i|,|z_j| < 1 by `lee_yang_two_spins`. The published route composes
    these edge-by-edge via the Asano contraction, which preserves
    nonvanishing (Asano 1970, following Dyson; Ruelle 2010).

    **What was actually worked out this session, and where it stops.**
    Peeling one vertex (n → n−1) at a time from `isingZ`'s Finset-sum
    definition gives, for transfer factors aᵢ := exp(−2β·J_{i,n}) ∈ (0,1]:
      isingZ n J β z = g(z') + zₙ · h(z')   where z' = z restricted to Fin (n−1),
      g(z') = isingZ (n−1) J β (a ⊙ z')            (= Z_{n−1} at a rescaled point)
      h(z') = (∏ᵢ aᵢ) · isingZ (n−1) J β (z'/a)      (a genuine polynomial: the
                                                        1/aᵢ cancel against ∏aᵢ)
    `nonvanishing_of_ratio_bound` would close the induction from `g ≠ 0`
    (immediate: ‖a⊙z'‖ < 1, apply the (n−1)-case) plus a norm bound
    ‖h(z')‖ ≤ ‖g(z')‖. That bound is exactly a Blaschke-type inequality
    generalizing `blaschke_norm_le`/`blaschke_identity` from one variable to
    n−1 — and unwinding it algebraically (writing both g,h as the two-variable
    slice A + B·zₚ + C·zᵍ + D·zₚzᵍ of `isingZ` in a further-peeled pair of
    coordinates p,q) reduces, in the base case, EXACTLY to the general Asano
    lemma itself: "A + B·x + C·y + D·x·y nonvanishing on the bidisc ⟹
    A + D·z nonvanishing on |z| < 1" for general A,B,C,D ∈ ℂ (no relation
    among them — checked directly: for real symmetric J, B and C are honestly
    different functions of the spectator variables, e.g. B involves Σⱼ J_{p,j}
    and C involves Σⱼ J_{q,j}, so no shortcut collapses the general case to
    the already-proven Hermitian/real `lee_yang_two_spins` shape, which needs
    C = conj B). A direct algebraic (normSq-identity, SOS) proof of this
    general 2-variable statement was attempted and did NOT close: writing
    the univariate root condition as (⋆) |A+Cy| ≥ |B+Dy| ∀|y|<1 (dually
    |A+Bx| ≥ |C+Dx| ∀|x|<1), the target |A| ≥ |D| does not fall out of (⋆) by
    triangle-inequality or boundary-limit manipulation; the standard proofs
    (Asano 1970, Ruelle 2010 Prop 2.2, Lieb–Sokal 1981) instead route through
    either the argument principle / Rouché's theorem (solving x(y) as a
    Möbius function of y and using that a Möbius image of the open disc lying
    in {|w|≥1} lies in the open exterior {|w|>1}) or the Grace–Walsh–Szegő
    apolarity theorem. **Neither is in this Mathlib snapshot nor in the
    corpus**: exhaustive search (`grep -rniE "asano|lee.?yang|grace|walsh|
    szeg|polydisc|multiaffine|rouche|argument.?principle"` across
    `ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`,
    `SpherePacking/`, and `.lake/packages/mathlib/Mathlib` — the only hits
    outside this file are docstring mentions of "Asano" in `NSpin.lean`,
    `Close.lean`, `Full.lean` (all pointing back to this same sorry) and, in
    `RiemannHypothesis/FlankStep.lean`, an unrelated Weil-form Schur/flank
    step whose own header explicitly records "No Schur-complement /
    Asano-step / flank-domination lemma under any of these names exists" in
    the sibling corpus; `lean_loogle "Asano"` / `"Rouché"` both return
    unknown-identifier; `lean_leansearch` on Rouché/argument-principle and on
    multiaffine-polydisc-Asano returns unrelated isolated-zeros / Cauchy
    lemmas, no Rouché, no argument principle, no Grace/Walsh/Szegő result).

    Published: Annals of Mathematics 171 (2010), pp. 589-603.

    (Formerly: "THIS SORRY marks a published combinatorial/complex-analytic
    theorem whose Mathlib-available proof ingredients (Rouché / argument
    principle / Grace–Walsh–Szegő) are absent from this snapshot — not a gap
    in the peeling strategy, which is otherwise fully reduced to that one
    lemma." That gap — the general 2-variable Asano lemma with no relation
    between `B` and `C` — is exactly `AsanoLemma.asano_general`, now proved;
    see the RESOLVED note above.) -/
lemma ruelle_core (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (hβ : 0 < β) (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ n J β z ≠ 0 :=
  ruelle_core_aux n β hβ _ J rfl hJ_nonneg hJ_symm z hz

/-- **Ruelle-Asano factorization**: if the uncoupled product ∏(1+zᵢ) is
    nonvanishing, then the Ising partition function is nonvanishing.

    Proven from `ruelle_core` — the uncoupled-product hypothesis is not
    needed by `ruelle_core` (which proves nonvanishing unconditionally
    from the ferromagnetic structure), but is kept in the statement for
    compatibility with `lee_yang_n_spin_ferromagnetic` below. -/
theorem ruelle_asano_factorization
    (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    (Finset.univ.prod fun i => 1 + z i) ≠ 0 → isingZ n J β z ≠ 0 :=
  fun _ => ruelle_core n J β hβ hJ_nonneg hJ_symm z hz

/-! ## The main theorem -/

/-- **n-spin Lee-Yang theorem for real ferromagnetic coupling.**

    For any n, any real symmetric coupling J ≥ 0 with max J ≤ 1,
    and any β > 0: the Ising partition function Z(z₁,...,zₙ) is
    nonvanishing for |zᵢ| < 1.

    Proof:
    1. ∏(1+zᵢ) ≠ 0 for |zᵢ| < 1 — `uncoupled_nonvanishing` (PROVEN)
    2. Z = iterated Asano contraction of ∏(1+zᵢ) — Ruelle A2 (sorry)
    3. Each contraction preserves nonvanishing — `lee_yang_two_spins` (PROVEN)
    4. Therefore Z ≠ 0 — composition of (1) + (2) + (3). -/
theorem lee_yang_n_spin_ferromagnetic
    (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (_hJ_le_one : ∀ i j, J i j ≤ 1)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ n J β z ≠ 0 := by
  apply ruelle_asano_factorization n J β hβ hJ_nonneg hJ_symm z hz
  exact uncoupled_nonvanishing n z hz

/-- **The framework's Lee-Yang at level 167 for n spins.**

    Specialization to the Brandt matrix B_q(167):
    - n = 15 (or H(p) for general p)
    - J = normalized Brandt matrix (Eichler: nonneg, symm after normalization)
    - β = inverse temperature

    The partition function of the Ising model on B_q(167) is nonvanishing
    inside the polydisc at every temperature. -/
theorem lee_yang_at_level_167
    (J : Fin 15 → Fin 15 → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (hJ_le_one : ∀ i j, J i j ≤ 1)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ 15 J β z ≠ 0 :=
  lee_yang_n_spin_ferromagnetic 15 J β hβ hJ_nonneg hJ_le_one hJ_symm z hz

end

end ClassicalRH.LeeYang.NSpinFull
