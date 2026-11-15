import WilsonPencil
import TraceDoubling
import TraceConcentration

/-! The axioms of every theorem of the three Mathlib-only files of this folder, at the pin. Compile the three modules
with `test.sh` first, then `sh intake/raw/plans_2026-11-15/ym_krein_pencil/test.sh AxiomsCheck` (output in
`AxiomsCheck.out`). -/

#print axioms YangMills.WilsonPencil.transfer_metric
#print axioms YangMills.WilsonPencil.det_metric
#print axioms YangMills.WilsonPencil.det_metric_nonneg_iff
#print axioms YangMills.WilsonPencil.vacuum_metric
#print axioms YangMills.WilsonPencil.vacuum_metric_neg
#print axioms YangMills.WilsonPencil.metric_nonneg_iff_contract
#print axioms YangMills.WilsonPencil.second_difference_eq

#print axioms YangMills.TraceDoubling.delta_eq_p
#print axioms YangMills.TraceDoubling.delta_eq_q
#print axioms YangMills.TraceDoubling.q_double
#print axioms YangMills.TraceDoubling.delta_add_area
#print axioms YangMills.TraceDoubling.delta_nonneg
#print axioms YangMills.TraceDoubling.delta_double
#print axioms YangMills.TraceDoubling.delta_iterate
#print axioms YangMills.TraceDoubling.gap_of_delta

#print axioms YangMills.TraceConcentration.sum_sq_le_sq_sum
#print axioms YangMills.TraceConcentration.exp_sub_one_le
#print axioms YangMills.TraceConcentration.exp_half_le_two
#print axioms YangMills.TraceConcentration.Spectrum.top_pow_le_Z
#print axioms YangMills.TraceConcentration.Spectrum.Z_pos
#print axioms YangMills.TraceConcentration.Spectrum.Z_two_mul
#print axioms YangMills.TraceConcentration.Spectrum.Z_two_mul_le_sq
#print axioms YangMills.TraceConcentration.Spectrum.Z_two_mul_le_top
#print axioms YangMills.TraceConcentration.Spectrum.exp_p
#print axioms YangMills.TraceConcentration.Spectrum.p_nonneg
#print axioms YangMills.TraceConcentration.Spectrum.s_nonneg
#print axioms YangMills.TraceConcentration.Spectrum.one_add_s_le_exp
#print axioms YangMills.TraceConcentration.Spectrum.s_le
#print axioms YangMills.TraceConcentration.Spectrum.mul_exp_le_two_mul
#print axioms YangMills.TraceConcentration.Spectrum.Z_eq
#print axioms YangMills.TraceConcentration.Spectrum.ratio_pow_le
#print axioms YangMills.TraceConcentration.Spectrum.s_two_mul_le
#print axioms YangMills.TraceConcentration.Spectrum.p_double_le
#print axioms YangMills.TraceConcentration.Spectrum.Z_sq_sub_Z_two_mul
#print axioms YangMills.TraceConcentration.Spectrum.Z_sq_sub_Z_two_mul_nonneg
#print axioms YangMills.TraceConcentration.Spectrum.exp_p_sub_one
