import RHClose.DependencyMap
import RHClose.GroundEnergySequence
import RHClose.LevyFloor
import RHClose.ArchDominance
import RHClose.CombCeiling

#rhclose_deps 4 RHClose.GroundEnergySequence.rh_iff_gseq_nonneg
  RHClose.GroundEnergySequence.rh_of_exp_lower_bound
  RHClose.LevyFloor.groundEnergy_ge_levyFloor
  RHClose.ArchDominance.rh_iff_archDominatesComb
  RHClose.CombCeiling.abs_primeComb_le

#print axioms RHClose.GroundEnergySequence.rh_iff_gseq_nonneg
#print axioms RHClose.GroundEnergySequence.rh_of_exp_lower_bound
#print axioms RHClose.LevyFloor.groundEnergy_ge_levyFloor
#print axioms RHClose.ArchDominance.rh_iff_archDominatesComb
