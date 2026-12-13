import Vendor.Whole.Dec13.AlpogeStatements.Compare
import Vendor.Whole.Nov20.KerrOfRH.KerrOfRH

/-!
# Alpöge's ERH and the Kerr picture

`kerrPicture_of_alpoge`: Alpöge's `ExtendedRiemannHypothesis.Statement` gives the record's `KerrPicture`, through
`riemannHypothesis_of_alpoge` and `RH.KerrOfRH.kerrPicture_of_rh`.
-/

set_option autoImplicit false

namespace RH.AlpogeStatements

/-- Alpöge's ERH gives the Kerr picture of the record. -/
theorem kerrPicture_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) : RH.KerrOfRH.KerrPicture :=
  RH.KerrOfRH.kerrPicture_of_rh (riemannHypothesis_of_alpoge h)

end RH.AlpogeStatements
