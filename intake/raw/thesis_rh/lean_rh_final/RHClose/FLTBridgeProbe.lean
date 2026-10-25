import FLTPort.Thm_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime

/-!
# FLTBridgeProbe -- the FLT quaternion/Hecke layer is importable from RHClose

Confirms that the ported FLT modules are usable from this namespace, not merely
buildable alongside it.  Nothing here is mathematics; it is an import receipt.
-/

namespace RHClose.FLTBridgeProbe

#check @QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime
#check @CerednikDrinfeld.ClassSetHeckeLaws
#check @QuaternionAlgebra.ClassSet
#check @QuaternionAlgebra.IsEichlerOrder

#print axioms QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime

end RHClose.FLTBridgeProbe
