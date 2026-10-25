import re, sys
src = open('/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/Bridge/DescentBGlobalTest.lean').read()

def grab(name, kinds='theorem|lemma|structure'):
    m = re.search(r'(?ms)^(?:' + kinds + r') ' + re.escape(name) + r"(?![\w']).*?(?=^\S|\Z)", src)
    assert m, name
    return m.group(0).rstrip('\n')

def conv(t):
    t = t.replace('hS.old.tail', 'hS.tail').replace('.old', '')
    t = re.sub(r"(?<![\w'])(\w+)_T(?![\w'])", r'\1_descB', t)
    return t

# (module, test name, target name in the copy)
M = [
 ('Detector/GlobalCorrection', 'CorrectionTail_T', 'CorrectionTail_descB'),
 ('Detector/GlobalCorrection', 'globalClosedCorrection_bound_T', 'globalClosedCorrection_bound_descB'),
 ('Detector/GlobalCorrection', 'globalClosedCorrection_hasProd_T', 'globalClosedCorrection_multipliable_descB'),
 ('Detector/GlobalCorrection', 'globalClosedCorrection_analytic_x_T', 'globalClosedCorrection_analytic_x_descB'),
 ('Detector/GlobalCorrection', 'globalClosedCorrection_analytic_w_T', 'globalClosedCorrection_analytic_w_descB'),
 ('Detector/GlobalCorrection', 'globalClosedCorrection_analytic_z_T', 'globalClosedCorrection_analytic_z_descB'),
 ('Detector/GlobalCorrection', 'exists_uniform_global_cutoff_T', 'exists_uniform_global_cutoff_descB'),
 ('Detector/HighLFactorization', 'principalHigh_L_factorization_T', 'principalHigh_L_factorization_descB'),
 ('PrincipalSlotEstimate', 'principal_correction_defect_T', 'principal_correction_defect_descB'),
 ('PrincipalSlotEstimate', 'region_correction_defect_T', 'region_correction_defect_descB'),
 ('Detector/FiniteProductBounds', 'correction_lower_bound_T', 'correction_lower_bound_descB'),
 ('Detector/FiniteProductBounds', 'global_norm_bound_T', 'global_norm_bound_descB'),
 ('Detector/FiniteProductBounds', 'combined_slot_bound_T', 'combined_slot_bound_descB'),
 ('Detector/FiniteProductBounds', 'source_w_boundary_T', 'source_w_boundary_descB'),
 ('Detector/FiniteProductBounds', 'combined_slot_bound_sharp_T', 'combined_slot_bound_sharp_descB'),
 ('Detector/PrincipalContours', 'arithmetic_onLines_bound_of_gaps_T', 'arithmetic_onLines_bound_of_gaps_descB'),
 ('Detector/PrincipalContours', 'arithmetic_onLines_bound_T', 'arithmetic_onLines_bound_descB'),
 ('Detector/PrincipalContours', 'continued_source_joint_integrable_T', 'continued_source_joint_integrable_descB'),
 ('Detector/PrincipalContours', 'continued_source_slices_T', 'continued_source_slices_descB'),
 ('Detector/PrincipalContours', 'source_z_boundary_any_T', 'source_z_boundary_any_descB'),
 ('Detector/PrincipalContours', 'residue_arithmetic_bound_T', 'residue_arithmetic_bound_descB'),
 ('Detector/PrincipalContours', 'continued_residue_pair_integrable_T', 'continued_residue_pair_integrable_descB'),
 ('Detector/PrincipalTransport', 'principal_box_majorant_T', 'principal_box_majorant_descB'),
 ('Detector/PrincipalTransport', 'continued_x_shift_T', 'continued_x_shift_descB'),
 ('Detector/PrincipalRemainderBounds', 'window_sharp_bound_T', 'window_sharp_bound_descB'),
 ('Detector/PrincipalRemainderBounds', 'continued_source_sharp_pointwise_T', 'continued_source_sharp_pointwise_descB'),
 ('Detector/PrincipalRemainderBounds', 'full_sharp_pointwise_T', 'full_sharp_pointwise_descB'),
 ('Detector/PrincipalRemainderBounds', 'residue_sharp_pointwise_T', 'residue_sharp_pointwise_descB'),
 ('Detector/PrincipalRemainderBounds', 'full_scale_bound_T', 'full_scale_bound_descB'),
 ('Detector/PrincipalRemainderBounds', 'residue_scale_bound_T', 'residue_scale_bound_descB'),
 ('Hecke/SignalShift', 'quotient_polynomial_bound_T', 'quotient_polynomial_bound_descB'),
 ('Hecke/SignalShift', 'contour_shift_left_T', 'contour_shift_left_descB'),
 ('Hecke/SignalBounds', 'contour_shift_left_T', 'contour_shift_left_descB'),
 ('PrincipalSignalComparison', 'kernel_norm_bound_T', 'kernel_norm_bound_descB'),
 ('PrincipalSignalComparison', 'kernel_integrable_T', 'kernel_integrable_descB'),
 ('PrincipalSignalComparison', 'slotResidue_bound_of_reciprocal_bound_T', 'slotResidue_bound_of_reciprocal_bound_descB'),
 ('PrincipalSignalComparison', 'exists_slotResidue_bound_T', 'exists_slotResidue_bound_descB'),
 ('PrincipalSignalComparison', 'exists_normalized_actual_source_bound_T', 'exists_normalized_actual_source_bound_descB'),
]
# contour_shift_left_T appears twice (SignalShift, SignalBounds): grab by namespace block
def grab_in_ns(ns, name):
    blk = re.search(r'(?ms)^namespace ' + re.escape(ns) + r'\n.*?^end ' + re.escape(ns), src).group(0)
    m = re.search(r'(?ms)^(?:theorem|lemma) ' + re.escape(name) + r"(?![\w']).*?(?=^\S|\Z)", blk)
    return m.group(0).rstrip('\n')

out = []
for mod, tname, target in M:
    if tname == 'contour_shift_left_T':
        ns = 'SevenEighths.HeckeSignalShift' if mod == 'Hecke/SignalShift' else 'SevenEighths.HeckeSignalBounds'
        t = grab_in_ns(ns, tname)
    else:
        t = grab(tname)
    t = conv(t)
    if tname == 'globalClosedCorrection_hasProd_T':
        t = t.replace('globalClosedCorrection_hasProd_descB', 'globalClosedCorrection_hasProd_descB')
    if tname == 'source_w_boundary_T':
        old = '''  · exact ((globalClosedCorrection_analytic_w_descB η S hS.tail s z hs (by linarith)).mul
      (slot_analytic_w_descB η S hS.tail J T b hT s z hs (by linarith))).continuousOn.mono'''
        assert old in t, 'w bullet'
        t = t.replace(old, '''  · exact (combined_slot_analytic_w_descB η S hS.tail J T b hT s z hs (by linarith)).continuousOn.mono''')
    assert "'''" not in t and '\\' not in t, tname
    out.append((mod, target, t))

with open(sys.argv[1], 'w') as f:
    f.write('_NEW_DECLS = [\n')
    for mod, target, t in out:
        f.write(f"    ({mod!r}, {target!r}, r'''\n{t}\n'''),\n")
    f.write(']\n')
print(len(out), 'declarations')
