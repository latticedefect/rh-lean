import Lib.GaloisRep.Main.SphericalAllRanks

/-! The axioms of grh-compact's theorems that attach Galois representations, from the tree's build of the GrhCompact
library (`lake env lean`; output `axioms_port.out`). A file of its own: the tree's `Vendor` modules reach OpenAI's port, whose
`OAI.PortShim` and grh-compact's `Lib.General.LinearAlgebra.Base` both declare `ite_eq_left`, so the two ports do not import
into one environment. -/

#print axioms sphericalCompat_std
#print axioms sphericalCompat_of_split
#print axioms sphericalCompat_of_odd
#print axioms avatarCompatAt_of_stablyUnram
