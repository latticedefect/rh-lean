import re, os
D = "/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/NumberTheory/DirichletL/Detector/"
out = "/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/Bridge/LowPhotonChain.lean"
def block(fname, header):
    lines = open(D+fname).read().split("\n")
    start = next(i for i,l in enumerate(lines) if l.startswith(header))
    end = start+1
    while end < len(lines) and not re.match(r"^(theorem |lemma |def |end |/--|@\[|private |section|namespace)", lines[end]):
        end += 1
    while lines[end-1].strip()=="": end -= 1
    return "\n".join(lines[start:end])
ren = [
 ("original_normalized_compensatedPhysicalProbe_low","original_normalized_compensatedPhysicalProbe_low_photon"),
 ("original_ray_compensatedPhysicalProbe_low_loss","original_ray_compensatedPhysicalProbe_low_loss_photon"),
 ("original_ray_compensatedPhysicalProbe_low","original_ray_compensatedPhysicalProbe_low_photon"),
 ("compensatedPhysicalProbe_low","compensatedPhysicalProbe_low_photon"),
 ("low_central_compensated_tuple","low_central_compensated_tuple_photon"),
 ("low_central_gaussian_dyads","low_central_gaussian_dyads_photon"),
 ("low_central_gaussian_dyad","low_central_gaussian_dyad_photon"),
 ("low_all_gaussian_dyads","low_all_gaussian_dyads_photon"),
 ("compensation_tuple_actual_gram","compensation_tuple_photon"),
 ("eventually_original_slot_scales","eventually_original_slot_scales_photon"),
 ("eventually_compensated_source_scales","eventually_compensated_source_scales_photon"),
 ("lowGramFactor_source_bound","photonGramFactor_source_bound"),
 ("normalizedProbe_low","normalizedProbe_low_photon"),
 ("SourceData.probe_low","probe_low_photon"),
 ("lowGramFactor","photonGramFactor"),
]
def transform(txt):
    for a,b in ren:
        txt = re.sub(r"(?<![\w.'])"+re.escape(a)+r"(?![\w'])", b, txt)
    txt = txt.replace("8999/48000","8500/48000").replace("8999/24000","8500/24000")
    return txt
parts = []
for fname, header in [
    ("LowSourceScales.lean","lemma eventually_compensated_source_scales"),
    ("LowSlotScales.lean","theorem eventually_original_slot_scales"),
    ("LowCentralTuple.lean","theorem low_central_compensated_tuple"),
    ("LowGaussianDyad.lean","theorem low_central_gaussian_dyad"),
    ("LowGaussianCentral.lean","theorem low_central_gaussian_dyads"),
    ("LowGaussianSum.lean","theorem low_all_gaussian_dyads"),
    ("LowCommonBound.lean","theorem compensatedPhysicalProbe_low"),
    ("LowCommonBound.lean","theorem original_ray_compensatedPhysicalProbe_low"),
    ("LowWindowBound.lean","theorem original_ray_compensatedPhysicalProbe_low_loss"),
    ("LowNormalized.lean","theorem original_normalized_compensatedPhysicalProbe_low"),
    ("FinalAssemblySource.lean","theorem normalizedProbe_low"),
    ("FinalAssemblyData.lean","theorem SourceData.probe_low"),
]:
    parts.append("-- copied from OpenAI's `Detector/"+fname+"`, photon factor, exponent 8500/48000\n"+transform(block(fname, header)))
open("/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics-openai-math-lean/dd43365a-ee0c-4157-9d40-87b0e14e2d9e/scratchpad/chain_body.lean","w").write("\n\n".join(parts)+"\n")
print("ok", sum(p.count("\n") for p in parts), "lines")
