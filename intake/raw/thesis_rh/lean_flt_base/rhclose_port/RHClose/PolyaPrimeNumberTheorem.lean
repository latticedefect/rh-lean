import RiemannHypothesis.PNTCite

/-!
# Audited prime-number-theorem inputs for moving Pólya tails

These are explicit statement checks of existing project theorems, not new
proofs of PNT. The underlying module contains historical pending-import prose;
acceptance here is based on the elaborated statements and complete axiom
reports, rather than that prose or a search for `sorry` in imported files.

The quantitative estimate is derived by the existing `PNTCite` proof from
`PrimeNumberTheoremAnd.MediumPNT`. Neither statement supplies a uniform Pólya
spectral gap, nor does this module yet apply PNT to a moving weighted sum.
-/

namespace RHClose.PolyaPrimeNumberTheorem

open Filter Asymptotics

/-- The existing weak PNT, with the exact real Chebyshev-psi statement
checked in this module. -/
theorem psi_div_self_tendsto_one :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) :=
  RiemannHypothesis.PNTCite.psi_div_self_tendsto_one

/-- The existing unconditional quantitative PNT estimate used to control
summation errors; no RH assumption occurs. -/
theorem psi_sub_id_isBigO :
    (Chebyshev.psi - id) =O[atTop] fun x : ℝ => x / Real.log x ^ 2 :=
  RiemannHypothesis.PNTCite.psi_sub_id_isBigO

#print axioms psi_div_self_tendsto_one
#print axioms psi_sub_id_isBigO

end RHClose.PolyaPrimeNumberTheorem
