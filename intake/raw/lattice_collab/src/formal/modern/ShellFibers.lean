import NonscalarCollision
import RepresentedFiber
import PhysicalShell
import ShellProfile

namespace DesertOctavian.V163

/-- Strict Gram follows from a genuine collision and nonpreservation by the
outer, for arbitrary real unit factors and every outer-coordinate stratum. -/
theorem unit_collision_gram_pos (b u₀ v₀ : VecR)
    (hu₀ : normSq u₀ = 1) (hv₀ : normSq v₀ = 1)
    (hmatch : ∀ x : VecR,
      fieldNormPoly (star v₀ (star u₀ (V151.normalizedOuterLinear b x))) =
        fieldNormPoly x)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x) :
    0 < V133.gram2 v₀ (octConj u₀) :=
  unit_pair_gram_pos u₀ v₀ hu₀ hv₀
    (unit_collision_pair_not_scalar b u₀ v₀ hu₀ hv₀ hmatch houter)

/-- Complete represented-factor fiber. The plane depends on the base pair;
no arbitrary admitted multiplier is assumed to have factors. -/
theorem unit_collision_fiber_iff (b u₀ v₀ : VecR)
    (hu₀ : normSq u₀ = 1) (hv₀ : normSq v₀ = 1)
    (hmatch : ∀ x : VecR,
      fieldNormPoly (star v₀ (star u₀ (V151.normalizedOuterLinear b x))) =
        fieldNormPoly x)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x)
    (u v : VecR) (hu : normSq u = 1) :
    (∀ x : VecR, star v (star u x) = star v₀ (star u₀ x)) ↔
      v = star v₀ (star u₀ (octConj u)) ∧
        ∃ l k : ℝ, u = l • octConj v₀ + k • u₀ :=
  represented_unit_pair_iff u₀ v₀ hu₀ hv₀
    (unit_collision_pair_not_scalar b u₀ v₀ hu₀ hv₀ hmatch houter) u v hu

/-- Actual positive-shell collisions with nonpreserving outers exclude every
scalar normalized pair, in the original physical k/12 coordinates. -/
theorem shell_collision_pair_not_scalar (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j)
    (houter : ¬ V159.preservingProfile m hm b) (c : ℝ) :
    ¬ (∀ x : VecR,
      V151.normalizedPairLinear (physicalVec i.1) (physicalVec j.1) x = c • x) := by
  apply collision_pair_not_scalar (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)
  · rw [physicalVec_norm_shell i.2]
    exact_mod_cast (show 0 < n by omega)
  · rw [physicalVec_norm_shell i.2, physicalVec_norm_shell j.2]
  · exact (V162.outerProfileMatch_iff_pb n hn m hm b i j).mp hmatch
  · exact fun h => houter ((V162.preservingProfile_iff_pb m hm b).mpr h)

theorem shell_collision_unit_pair_not_scalar (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j)
    (houter : ¬ V159.preservingProfile m hm b) (c : ℝ) :
    ¬ (∀ x : VecR,
      star (V162.shellUnitVec n j) (star (V162.shellUnitVec n i) x) = c • x) := by
  simpa only [V162.normalizedPair_eq_shellUnitVec] using
    shell_collision_pair_not_scalar n hn m hm b i j hmatch houter c

theorem shell_collision_gram_pos (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j)
    (houter : ¬ V159.preservingProfile m hm b) :
    0 < V133.gram2 (V162.shellUnitVec n j) (octConj (V162.shellUnitVec n i)) :=
  unit_pair_gram_pos _ _ (V162.shellUnitVec_norm n hn i) (V162.shellUnitVec_norm n hn j)
    (shell_collision_unit_pair_not_scalar n hn m hm b i j hmatch houter)

/-- Every real competing unit input is included; the output is forced. -/
theorem shell_collision_fiber_iff (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j)
    (houter : ¬ V159.preservingProfile m hm b) (u v : VecR) (hu : normSq u = 1) :
    (∀ x : VecR, star v (star u x) =
      star (V162.shellUnitVec n j) (star (V162.shellUnitVec n i) x)) ↔
      v = star (V162.shellUnitVec n j) (star (V162.shellUnitVec n i) (octConj u)) ∧
        ∃ l k : ℝ, u = l • octConj (V162.shellUnitVec n j) + k • V162.shellUnitVec n i :=
  represented_unit_pair_iff _ _ (V162.shellUnitVec_norm n hn i)
    (V162.shellUnitVec_norm n hn j)
    (shell_collision_unit_pair_not_scalar n hn m hm b i j hmatch houter) u v hu

/-- The exact same fiber criterion applies to every competing pair in any
positive shell; no relation between the two shell indices is imposed. -/
theorem shell_collision_competing_shell_iff (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j)
    (houter : ¬ V159.preservingProfile m hm b)
    (s : ℕ) (hs : 1 ≤ s) (i' j' : ShellIndex s) :
    (∀ x : VecR,
      V151.normalizedPairLinear (physicalVec i'.1) (physicalVec j'.1) x =
        V151.normalizedPairLinear (physicalVec i.1) (physicalVec j.1) x) ↔
      V162.shellUnitVec s j' = star (V162.shellUnitVec n j)
        (star (V162.shellUnitVec n i) (octConj (V162.shellUnitVec s i'))) ∧
      ∃ l k : ℝ, V162.shellUnitVec s i' =
        l • octConj (V162.shellUnitVec n j) + k • V162.shellUnitVec n i := by
  simpa only [V162.normalizedPair_eq_shellUnitVec] using
    shell_collision_fiber_iff n hn m hm b i j hmatch houter
      (V162.shellUnitVec s i') (V162.shellUnitVec s j') (V162.shellUnitVec_norm s hs i')

end DesertOctavian.V163
