import FrameImage
import ProfileCongruence
import SignedCoefficient

/-! Exact counting coordinates for the original octavian shell, together with
an injective complete eight-square family. No shell-growth formula is assumed. -/
noncomputable section
namespace DesertOctavian.V171
open Classical
open scoped BigOperators

/-- The original integral lattice basis loses no coefficient information. -/
theorem latticeVec_injective : Function.Injective latticeVec := by
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp [latticeVec, Fin.sum_univ_eight, Generations.octB] at h0 h1 h2 h3 h4 h5 h6 h7
  funext i
  fin_cases i <;> simp_all

def CoefficientShell (n : ℕ) := {c : VecZ // latticeN c = (n : ℤ)}

/-- The whole original shell, with no quotient or primitive restriction. -/
def coefficientShellEquiv (n : ℕ) : CoefficientShell n ≃ ShellIndex n :=
  Equiv.ofBijective
    (fun c => ⟨latticeVec c.val, (latticeVec_mem_shell_iff c.val n).mpr c.property⟩)
    (by
      constructor
      · intro c d h
        exact Subtype.ext (latticeVec_injective (congrArg Subtype.val h))
      · intro k
        obtain ⟨c, hc⟩ := ((mem_shell n k.val).mp k.property).1
        have hm : latticeVec c ∈ shell n := by rw [hc]; exact k.property
        exact ⟨⟨c, (latticeVec_mem_shell_iff c n).mp hm⟩, Subtype.ext hc⟩)

/-- Exact reconstruction divisibilities and the unchanged frame norm level. -/
def FrameShell (n : ℕ) :=
  {D : VecZ // FrameAdmissible D ∧ ∑ i : Fin 8, D i ^ 2 = 8 * (n : ℤ)}

def coefficientFrameEquiv (n : ℕ) : CoefficientShell n ≃ FrameShell n where
  toFun c := ⟨integerFrame c.val, frameAdmissible_integerFrame c.val, by
    rw [integerFrame_sum_sq, c.property]⟩
  invFun D := ⟨frameInverse D.val, by
    have h := integerFrame_sum_sq (frameInverse D.val)
    rw [integerFrame_frameInverse D.property.1, D.property.2] at h
    omega⟩
  left_inv c := Subtype.ext (frameInverse_integerFrame c.val)
  right_inv D := Subtype.ext (integerFrame_frameInverse D.property.1)

/-- A bijection on every complete actual shell, including the zero shell. -/
def shellFrameEquiv (n : ℕ) : ShellIndex n ≃ FrameShell n :=
  (coefficientShellEquiv n).symm.trans (coefficientFrameEquiv n)

instance frameShellFintype (n : ℕ) : Fintype (FrameShell n) :=
  Fintype.ofEquiv (ShellIndex n) (shellFrameEquiv n)

theorem frameShell_card (n : ℕ) :
    Fintype.card (FrameShell n) = Fintype.card (ShellIndex n) :=
  Fintype.card_congr (shellFrameEquiv n).symm

/-- Every ordered signed integer eight-square representation at the even level. -/
def EightSquareShell (n : ℕ) := {v : VecZ // ∑ i : Fin 8, v i ^ 2 = 2 * (n : ℤ)}

private theorem square_mod_two (z : ℤ) : z ^ 2 % 2 = z % 2 := by
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [pow_two, Int.mul_emod, h]

/-- The needed reconstruction parity follows from the norm equation itself. -/
theorem even_sum_of_eight_square_norm (n : ℕ) (v : EightSquareShell n) :
    (2 : ℤ) ∣ ∑ i : Fin 8, v.val i := by
  have h0 := square_mod_two (v.val 0)
  have h1 := square_mod_two (v.val 1)
  have h2 := square_mod_two (v.val 2)
  have h3 := square_mod_two (v.val 3)
  have h4 := square_mod_two (v.val 4)
  have h5 := square_mod_two (v.val 5)
  have h6 := square_mod_two (v.val 6)
  have h7 := square_mod_two (v.val 7)
  have hn := v.property
  simp only [Fin.sum_univ_eight] at hn ⊢
  omega

/-- Doubled coordinates satisfy all actual reconstruction divisibilities. -/
def eightSquareFrameEmbedding (n : ℕ) : EightSquareShell n ↪ FrameShell n where
  toFun v := ⟨fun i => 2 * v.val i,
    frameAdmissible_double v.val (even_sum_of_eight_square_norm n v), by
      calc
        (∑ i : Fin 8, (2 * v.val i) ^ 2) = 4 * ∑ i : Fin 8, v.val i ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 8 * (n : ℤ) := by rw [v.property]; ring⟩
  inj' := by
    intro v w h
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val h) i
    change 2 * v.val i = 2 * w.val i at hi
    omega

/-- All those representations occur distinctly in the original physical shell. -/
def eightSquareEmbedding (n : ℕ) : EightSquareShell n ↪ ShellIndex n :=
  (eightSquareFrameEmbedding n).trans (shellFrameEquiv n).symm.toEmbedding

instance eightSquareShellFintype (n : ℕ) : Fintype (EightSquareShell n) :=
  Fintype.ofInjective (eightSquareEmbedding n) (eightSquareEmbedding n).injective

def eightSquareCount (n : ℕ) : ℕ := Fintype.card (EightSquareShell n)

/-- A universal actual-shell lower-count interface, with every sign, order,
zero coordinate and nonnegative norm level retained. No growth exponent is used. -/
theorem eightSquareCount_le_shellCard (n : ℕ) :
    (eightSquareCount n : ℝ) ≤ V158.shellCard n := by
  have h := Fintype.card_le_of_injective (eightSquareEmbedding n)
    (eightSquareEmbedding n).injective
  change (Fintype.card (EightSquareShell n) : ℝ) ≤
    (Fintype.card (ShellIndex n) : ℝ)
  exact_mod_cast h

end DesertOctavian.V171
