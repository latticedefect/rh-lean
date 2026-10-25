import PrimeNumberTheoremAnd.Consequences

/-!
# ArithmeticOctantPrimeShells -- cubic, hexagonal, and golden prime octants

Away from the ramified primes `2,3,5`, three quadratic signs distinguish the
shell geometries proposed in the substrate:

* `(2/p)`, the conductor-eight `sqrt(2)` sign of the cubic/FCC sector;
* the nontrivial mod-three sign of the hexagonal/Eisenstein sector;
* `(5/p)`, the conductor-five sign of the pentagonal/golden sector.

Their common modulus is `120`.  The three binary signs partition the thirty-two
units modulo `120` into eight four-residue arithmetic octants.  The prime number
theorem in arithmetic progressions then gives each octant one eighth of the
logarithmic prime mass.

This is an arithmetic shell partition.  It does not assert that every prime in
a mod-five class has a discriminant-five Hecke factor; spectral resonance is a
separate condition.
-/

namespace RHClose.ArithmeticOctantPrimeShells

open Nat Finset Filter Real Asymptotics
open scoped Chebyshev

noncomputable section

/-- Four primitive residues modulo `120` in each sign octant.  The sign order
is `(sqrt(2) cubic, mod-3 hexagonal, sqrt(5) golden)`. -/
def octantResidues : Fin 8 → Finset ℕ
  | 0 => {1, 31, 49, 79}
  | 1 => {7, 73, 97, 103}
  | 2 => {41, 71, 89, 119}
  | 3 => {17, 23, 47, 113}
  | 4 => {19, 61, 91, 109}
  | 5 => {13, 37, 43, 67}
  | 6 => {11, 29, 59, 101}
  | 7 => {53, 77, 83, 107}

def octantSigns : Fin 8 → Fin 3 → ℤ
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, -1]
  | 2 => ![1, -1, 1]
  | 3 => ![1, -1, -1]
  | 4 => ![-1, 1, 1]
  | 5 => ![-1, 1, -1]
  | 6 => ![-1, -1, 1]
  | 7 => ![-1, -1, -1]

/-- The Kronecker sign `(2/p)` on odd residues. -/
def cubicSqrtTwoSign (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

/-- The nontrivial quadratic character modulo `3`. -/
def hexagonalModThreeSign (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else -1

/-- The Kronecker sign `(5/p)` away from `5`. -/
def goldenSqrtFiveSign (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

/-- One binary character projector. -/
def binaryProjector (eps chi : ℝ) : ℝ := (1 + eps * chi) / 2

/-- The product of the cubic, hexagonal, and golden projectors expands into
the untwisted moment plus the seven nontrivial character twists. -/
theorem threeCharacterProjector_expansion
    (e2 e3 e5 c2 c3 c5 : ℝ) :
    binaryProjector e2 c2 * binaryProjector e3 c3 *
        binaryProjector e5 c5 =
      (1 / 8 : ℝ) *
        (1 + e2 * c2 + e3 * c3 + e5 * c5 +
          (e2 * e3) * (c2 * c3) +
          (e2 * e5) * (c2 * c5) +
          (e3 * e5) * (c3 * c5) +
          (e2 * e3 * e5) * (c2 * c3 * c5)) := by
  unfold binaryProjector
  ring

theorem octantResidues_card (o : Fin 8) : (octantResidues o).card = 4 := by
  fin_cases o <;> decide

theorem octantResidues_coprime (o : Fin 8) (a : ℕ)
    (ha : a ∈ octantResidues o) : a.Coprime 120 := by
  fin_cases o <;> simp [octantResidues] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num

theorem octantResidues_lt_oneTwenty (o : Fin 8) (a : ℕ)
    (ha : a ∈ octantResidues o) : a < 120 := by
  fin_cases o <;> simp [octantResidues] at ha <;> omega

theorem octantResidues_signs (o : Fin 8) (a : ℕ)
    (ha : a ∈ octantResidues o) :
    ![cubicSqrtTwoSign a, hexagonalModThreeSign a,
      goldenSqrtFiveSign a] = octantSigns o := by
  fin_cases o <;> simp [octantResidues] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- Logarithmic prime mass in one residue class modulo `120`. -/
def residuePrimeLog (a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % 120 = a then log p else 0

def octantPrimeLog : Fin 8 → ℝ → ℝ
  | 0 => fun x => residuePrimeLog 1 x + residuePrimeLog 31 x +
      residuePrimeLog 49 x + residuePrimeLog 79 x
  | 1 => fun x => residuePrimeLog 7 x + residuePrimeLog 73 x +
      residuePrimeLog 97 x + residuePrimeLog 103 x
  | 2 => fun x => residuePrimeLog 41 x + residuePrimeLog 71 x +
      residuePrimeLog 89 x + residuePrimeLog 119 x
  | 3 => fun x => residuePrimeLog 17 x + residuePrimeLog 23 x +
      residuePrimeLog 47 x + residuePrimeLog 113 x
  | 4 => fun x => residuePrimeLog 19 x + residuePrimeLog 61 x +
      residuePrimeLog 91 x + residuePrimeLog 109 x
  | 5 => fun x => residuePrimeLog 13 x + residuePrimeLog 37 x +
      residuePrimeLog 43 x + residuePrimeLog 67 x
  | 6 => fun x => residuePrimeLog 11 x + residuePrimeLog 29 x +
      residuePrimeLog 59 x + residuePrimeLog 101 x
  | 7 => fun x => residuePrimeLog 53 x + residuePrimeLog 77 x +
      residuePrimeLog 83 x + residuePrimeLog 107 x

/-- Four primitive residue classes modulo `120` carry one eighth of the
logarithmic prime mass. -/
theorem quartet_residuePrimeLog_asymptotic
    {a b c d : ℕ}
    (ha : a.Coprime 120) (ha120 : a < 120)
    (hb : b.Coprime 120) (hb120 : b < 120)
    (hc : c.Coprime 120) (hc120 : c < 120)
    (hd : d.Coprime 120) (hd120 : d < 120) :
    (fun x => residuePrimeLog a x + residuePrimeLog b x +
      residuePrimeLog c x + residuePrimeLog d x) ~[atTop]
      fun x => x / 8 := by
  have hA := chebyshev_asymptotic_pnt (q := 120) (a := a)
    (by norm_num) ha ha120
  have hB := chebyshev_asymptotic_pnt (q := 120) (a := b)
    (by norm_num) hb hb120
  have hC := chebyshev_asymptotic_pnt (q := 120) (a := c)
    (by norm_num) hc hc120
  have hD := chebyshev_asymptotic_pnt (q := 120) (a := d)
    (by norm_num) hd hd120
  let g : ℝ → ℝ := fun x => max x 0 / 32
  have heventual : (fun x : ℝ => x / (Nat.totient 120 : ℝ)) =ᶠ[atTop] g := by
    have htot : Nat.totient 120 = 32 := by decide
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [htot]
    simp [g, max_eq_left hx]
  have hA' : residuePrimeLog a ~[atTop] g := by
    simpa [residuePrimeLog] using hA.congr_right heventual
  have hB' : residuePrimeLog b ~[atTop] g := by
    simpa [residuePrimeLog] using hB.congr_right heventual
  have hC' : residuePrimeLog c ~[atTop] g := by
    simpa [residuePrimeLog] using hC.congr_right heventual
  have hD' : residuePrimeLog d ~[atTop] g := by
    simpa [residuePrimeLog] using hD.congr_right heventual
  have hAB := Asymptotics.IsEquivalent.add_add_of_nonneg
    (fun x => by positivity) (fun x => by positivity) hA' hB'
  have hCD := Asymptotics.IsEquivalent.add_add_of_nonneg
    (fun x => by positivity) (fun x => by positivity) hC' hD'
  have hsum := Asymptotics.IsEquivalent.add_add_of_nonneg
    (u := residuePrimeLog a + residuePrimeLog b) (v := g + g)
    (t := residuePrimeLog c + residuePrimeLog d) (w := g + g)
    (show 0 ≤ g + g from fun x =>
      add_nonneg (by positivity) (by positivity))
    (show 0 ≤ g + g from fun x =>
      add_nonneg (by positivity) (by positivity)) hAB hCD
  have htarget : (g + g + (g + g)) =ᶠ[atTop] fun x : ℝ => x / 8 := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp [g, max_eq_left hx]
    ring
  simpa only [Pi.add_apply, add_assoc] using hsum.congr_right htarget

/-- **Every cubic/hexagonal/golden arithmetic octant has density `1/8`** in
logarithmic prime mass. -/
theorem octantPrimeLog_asymptotic (o : Fin 8) :
    octantPrimeLog o ~[atTop] fun x => x / 8 := by
  fin_cases o
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartet_residuePrimeLog_asymptotic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms octantResidues_card
#print axioms threeCharacterProjector_expansion
#print axioms octantResidues_coprime
#print axioms octantResidues_lt_oneTwenty
#print axioms octantResidues_signs
#print axioms quartet_residuePrimeLog_asymptotic
#print axioms octantPrimeLog_asymptotic

end
end RHClose.ArithmeticOctantPrimeShells
