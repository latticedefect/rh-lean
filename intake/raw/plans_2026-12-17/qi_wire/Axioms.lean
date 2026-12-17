import Theorems.Thm_RH_QiWire_pfLevelK_five
import Theorems.Thm_RH_QiWire_qk5_nonneg
import Theorems.Thm_RH_QiWire_riemannHypothesis_of_pfLevelK_ge_six

/-! Axiom and type check for unit 68's statements (`RH.QiWire`). Expected on every line:
`[propext, Classical.choice, Quot.sound]`; each `#p2m_type_eq` silent (statement and solution have one type). -/

#print axioms RH.QiWire.pfLevelK_five
#print axioms RH.QiWire.qk5_nonneg
#print axioms RH.QiWire.riemannHypothesis_of_pfLevelK_ge_six
#p2m_type_eq RH.QiWire.pfLevelK_five P2MW.S_RH_QiWire_pfLevelK_five.solution
#p2m_type_eq RH.QiWire.qk5_nonneg P2MW.S_RH_QiWire_qk5_nonneg.solution
#p2m_type_eq RH.QiWire.riemannHypothesis_of_pfLevelK_ge_six P2MW.S_RH_QiWire_riemannHypothesis_of_pfLevelK_ge_six.solution
