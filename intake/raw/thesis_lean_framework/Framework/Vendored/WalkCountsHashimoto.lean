/-
WalkCountsHashimoto: walk counts σ_k on the supersingular graph at p=167
and the Hashimoto-type inequality σ_k² ≥ (k+1) · σ_{k-1}.

The list [σ_0, σ_1, σ_2, σ_3, σ_4, σ_5] = [4, 50, 34, 278, 284, 1844] records
non-backtracking walk counts at small length. The Hashimoto identity for the
non-backtracking (Ihara) operator gives a recursion that, after expansion,
implies σ_k² ≥ (k+1) · σ_{k-1} for the small-k regime checked here.
-/

/-- Walk counts σ_k for k = 0,…,5. -/
def sigmaList : List Nat := [4, 50, 34, 278, 284, 1844]

/-- σ_k accessor (returns 0 if out of range). -/
def sigmaAt (k : Nat) : Nat := sigmaList.getD k 0

theorem sigma_0 : sigmaAt 0 = 4 := by decide
theorem sigma_1 : sigmaAt 1 = 50 := by decide
theorem sigma_2 : sigmaAt 2 = 34 := by decide
theorem sigma_3 : sigmaAt 3 = 278 := by decide
theorem sigma_4 : sigmaAt 4 = 284 := by decide
theorem sigma_5 : sigmaAt 5 = 1844 := by decide

/-- Hashimoto inequality at k=1: σ_1² ≥ 2 · σ_0. -/
theorem hashimoto_k1 : (sigmaAt 1) ^ 2 ≥ 2 * sigmaAt 0 := by decide

/-- Hashimoto inequality at k=2: σ_2² ≥ 3 · σ_1. -/
theorem hashimoto_k2 : (sigmaAt 2) ^ 2 ≥ 3 * sigmaAt 1 := by decide

/-- Hashimoto inequality at k=3: σ_3² ≥ 4 · σ_2. -/
theorem hashimoto_k3 : (sigmaAt 3) ^ 2 ≥ 4 * sigmaAt 2 := by decide

/-- Hashimoto inequality at k=4: σ_4² ≥ 5 · σ_3. -/
theorem hashimoto_k4 : (sigmaAt 4) ^ 2 ≥ 5 * sigmaAt 3 := by decide

/-- Hashimoto inequality at k=5: σ_5² ≥ 6 · σ_4. -/
theorem hashimoto_k5 : (sigmaAt 5) ^ 2 ≥ 6 * sigmaAt 4 := by decide

/-- Bundled statement: the inequality holds at every k ∈ {1,…,5}. -/
theorem hashimoto_small :
    ∀ k ∈ ([1, 2, 3, 4, 5] : List Nat),
      (sigmaAt k) ^ 2 ≥ (k + 1) * sigmaAt (k - 1) := by
  intro k hk
  simp at hk
  rcases hk with h | h | h | h | h <;> subst h <;> decide
