import RHClose.GlobalPeterssonLift
import RHClose.BrandtEichlerTrace
import RHClose.verification.September21DiagonalMassBound

/-!
The Petersson Gram with unit weights IS the Brandt trace product.

`GlobalPeterssonLift.peterssonGram w c m n = Σ_ψ w ψ · c ψ m · c ψ n`.

If the `c ψ n` are the Hecke eigenvalues on a common orthonormal eigenbasis
— which `JacquetLanglandsAdelicLift.canonicalHeckeEnd_jointEigenspaces_span`
supplies — then with unit weights this sum is `Tr(T_m T_n)`, i.e.
`CompleteWaveTraceStitch.waveTraceProduct`.

That matters because `BrandtEichlerTrace.waveTraceProduct_eq_mass_add_class`
already gives that trace in `δ + error` form:

    Tr(T_m T_n) = Σ_{d | gcd m n} d · (massTerm p (mn/d²) + classTerm p (mn/d²))

with `massTerm = (p−1)/12` exactly on squares. So the Petersson expansion the
weld needs is not an external input — it is the Eichler–Selberg trace formula
the tree already carries, with the Kloosterman error playing the role of the
class-number terms.

The eigenbasis identity is carried as a hypothesis here; nothing about the
size of the class terms is claimed.
-/

namespace RHClose.Verification.PeterssonIsEichler

open Finset RHClose.GlobalPeterssonLift RHClose.BrandtEichlerTrace
open RHClose.InvoluteQToP RHClose.CompleteWaveTraceStitch

variable {H p : ℕ} {Form : Type*} [Fintype Form]

/-- **Unit-weight Petersson Gram = Brandt trace product**, given that the
coefficients diagonalise the Hecke operators simultaneously. -/
theorem peterssonGram_eq_waveTraceProduct
    (S : InvolutedHeckeTower H p) (χ : Form → ℕ → ℝ) (m n : ℕ)
    (hdiag : ∑ f, χ f m * χ f n = waveTraceProduct S m n) :
    peterssonGram (fun _ : Form => (1 : ℝ)) χ m n = waveTraceProduct S m n := by
  unfold peterssonGram
  simpa using hdiag

/-- **The Eichler form of that Gram.** Coprimality to the level is the same
hypothesis the trace formula carries. -/
theorem peterssonGram_eq_mass_add_class
    (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    (χ : Form → ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p)
    (hdiag : ∑ f, χ f m * χ f n = waveTraceProduct S m n) :
    peterssonGram (fun _ : Form => (1 : ℝ)) χ m n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℝ) * (massTerm p (m * n / d ^ 2) + classTerm p (m * n / d ^ 2)) := by
  rw [peterssonGram_eq_waveTraceProduct S χ m n hdiag,
    waveTraceProduct_eq_mass_add_class S hE hm hn hmp hnp]

/-- **The diagonal of the Petersson Gram carries the full Eichler mass.** -/
theorem peterssonGram_diagonal_ge
    (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    (χ : Form → ℕ → ℝ) {m : ℕ} (hm : 0 < m)
    (hmp : Nat.Coprime m p) (hp : 1 ≤ p)
    (hdiag : ∑ f, χ f m * χ f m = waveTraceProduct S m m) :
    (m : ℝ) * (((p : ℝ) - 1) / 12) ≤
      peterssonGram (fun _ : Form => (1 : ℝ)) χ m m := by
  rw [peterssonGram_eq_waveTraceProduct S χ m m hdiag]
  exact RHClose.Verification.DiagonalMassBound.diagonal_waveTraceProduct_ge S hE hm hmp hp

end RHClose.Verification.PeterssonIsEichler

#print axioms RHClose.Verification.PeterssonIsEichler.peterssonGram_eq_waveTraceProduct
#print axioms RHClose.Verification.PeterssonIsEichler.peterssonGram_eq_mass_add_class
#print axioms RHClose.Verification.PeterssonIsEichler.peterssonGram_diagonal_ge
