import OuterCorrelation
import ProfileBaseline

/-! Transport from the physical shell-one unit and preserving outer maps to
original ordered pair integrals. All maps act on the unchanged probability
sphere; the total clock includes its profile zeros. -/
noncomputable section
namespace DesertOctavian.V200
open MeasureTheory

/-- The actual lattice unit, with physical coordinates obtained by dividing by 12. -/
def bI : ShellIndex 1 := ⟨unitI12, unitI12_mem_shell⟩

/-- Equality uses physical normalization, not definitional equality of rotations. -/
theorem shellMap_bI : V158.shellMap 1 (by omega) bI = unitISphere := by
  apply Homeomorph.ext
  intro y
  apply Subtype.ext
  apply coordinateEquiv.symm.injective
  change unweigh (V158.shellMap 1 (by omega) bI y) = unweigh (unitISphere y)
  rw [V158.shellMap_physical, unweigh_unitISphere]
  change leftRotate (physicalVec unitI12) (unweigh y) = star unitI (unweigh y)
  rw [unitI_physical, leftRotate_unitI]

/-- Conjugating H by this same H leaves H, rather than the identity. -/
theorem outerMap_bI : V158.outerMap 1 (by omega) bI = unitISphere := by
  apply Homeomorph.ext
  intro y
  simp only [V158.outerMap_apply, shellMap_bI, Homeomorph.apply_symm_apply]

theorem preservingProfile_bI : V159.preservingProfile 1 (by omega) bI := by
  intro y
  rw [outerMap_bI]
  exact unitISphere_fieldNorm y

/-- Literal composition of the original sphere rotations preserves sphereMeasure. -/
theorem outerMap_measurePreserving (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) :
    MeasurePreserving (V158.outerMap m hm b) sphereMeasure sphereMeasure := by
  have hinv : MeasurePreserving (V158.shellMap m hm b).symm
      sphereMeasure sphereMeasure := by
    rw [← V158.shellMap_inverse]
    exact V177.shellMap_measurePreserving m hm (shellConjEquiv m b)
  have hunit : MeasurePreserving unitISphere sphereMeasure sphereMeasure :=
    sphereRotation_measurePreserving _
  have hfun : (V158.outerMap m hm b : ClockSphere → ClockSphere) =
      (V158.shellMap m hm b) ∘ unitISphere ∘ (V158.shellMap m hm b).symm :=
    funext (fun y => V158.outerMap_apply m hm b y)
  rw [hfun]
  exact (V177.shellMap_measurePreserving m hm b).comp (hunit.comp hinv)

/-- Profile preservation implies total clock preservation even at profile zeros. -/
theorem preservingProfile_clock (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (hb : V159.preservingProfile m hm b) (t : ℝ) (y : ClockSphere) :
    sphereClock t (V158.outerMap m hm b y) = sphereClock t y := by
  simp only [sphereClock, phaseClock, hb y]

/-- Two exact measure-preserving substitutions identify the original ordered
pair, with conjugation on the first return index. No octavian reassociation. -/
theorem outerCorrelation_eq_pairOverlap (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (hb : V159.preservingProfile m hm b) (i j : ShellIndex n) (t : ℝ) :
    V177.outerCorrelation n hn m hm b i j t =
      pairOverlap n hn t (shellConjEquiv n i) j := by
  have houter := (outerMap_measurePreserving m hm b).integral_comp
    (V158.outerMap m hm b).measurableEmbedding
    (fun y => (starRingEnd ℂ) (sphereClock t y) *
      sphereClock t (V158.returnMap n hn i j y))
  have hremove : V177.outerCorrelation n hn m hm b i j t =
      ∫ y, (starRingEnd ℂ) (sphereClock t y) *
        sphereClock t (V158.returnMap n hn i j y) ∂sphereMeasure := by
    simpa only [V177.outerCorrelation, preservingProfile_clock m hm b hb] using houter
  rw [hremove]
  have hpair := rotation_correlation_change (shellRotation n hn i) (sphereClock t)
    (fun y => sphereClock t (sphereRotation (shellRotation n hn j) y))
  simpa only [pairOverlap, V158.returnMap_apply, V158.shellMap,
    shellRotation_inverse] using hpair

theorem shellConjEquiv_involutive (n : ℕ) (i : ShellIndex n) :
    shellConjEquiv n (shellConjEquiv n i) = i :=
  (shellConjEquiv n).left_inv i

/-- The exact predicate bridge, specialized in the orientation needed for an
arbitrary original noncolliding ordered pair. -/
theorem unit_outerProfile_nonmatch (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n)
    (hij : ¬ clockCollision i.1 j.1) :
    ¬ V158.outerProfileMatch n hn 1 (by omega) bI (shellConjEquiv n i) j := by
  rw [V159.outerProfileMatch_iff_collision n hn 1 (by omega) bI
    preservingProfile_bI, shellConjEquiv_involutive]
  exact fun h => hij h.symm

end DesertOctavian.V200
