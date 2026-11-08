"""Slice the thesis band reduction to the declarations its two theorems use (2026-11-08).
Reads closure/band_decl_graph.jsonl (the thesis build's declaration graph), keeps each needed declaration's source span and the
structural lines (namespace/open/section/variable/end/set_option outside comments and outside declarations), and sets the imports
to Mathlib plus the needed RiemannHypothesis modules. Run from the repository root: /usr/bin/python3 <this file>."""
import json, re, collections
SRC = 'intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis'
DST = 'intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis'
rows = [json.loads(l) for l in open('intake/raw/plans_2026-11-08/level_three/closure/band_decl_graph.jsonl') if l.strip()]
by = {r['name']: r for r in rows}
roots = [n for n in by if n.endswith('FiniteCertificate.stability_band_of_finite') or n.endswith('MatrixBlock.stability_band_of_matrix')]
seen, st = set(), list(roots)
while st:
    u = st.pop()
    if u in seen or u not in by: continue
    seen.add(u); st.extend(by[u]['typeDeps']); st.extend(by[u]['valueDeps'])
mods = sorted({by[n]['module'] for n in seen})
spans, allspans, deps = collections.defaultdict(list), collections.defaultdict(list), collections.defaultdict(set)
for r in rows:
    if r['startLine'] > 0 and r['module'] in mods: allspans[r['module']].append((r['startLine'], r['endLine']))
for n in seen:
    r = by[n]
    if r['startLine'] > 0: spans[r['module']].append((r['startLine'], r['endLine']))
    for d in r['typeDeps'] + r['valueDeps']:
        if d in by and by[d]['module'] != r['module']: deps[r['module']].add(by[d]['module'])

# Mathlib drift between the thesis pin (v4.28) and this one: proofs only, each marked `-- PORT` in the output.
PORTS = {
 'ArchKernel': [
  ("      rw [hF]; convert h2 using 1; rw [neg_div, div_eq_mul_inv, one_mul]; ring",
   "      rw [hF]; exact h2.congr_deriv (by ring)  -- PORT: `convert … using 1` leaves instance goals at the pin"),
  ("      simpa [one_div, neg_div] using\n        (((hasDerivAt_id w).div_const ((n : ℂ) + 1)).neg)",
   "      exact ((hasDerivAt_neg w).div_const ((n : ℂ) + 1)).congr_deriv (by rw [neg_div, one_div])  -- PORT"),
  ("    have := ((hofReal.div_const 2).mul_const I).const_add (1 / 4 : ℂ)\n    convert this using 1; ring",
   "    have := ((hofReal.div_const 2).mul_const I).const_add (1 / 4 : ℂ)\n    exact this.congr_deriv (by ring)  -- PORT"),
  ("    convert h using 1\n    rw [Complex.reCLM_apply, smul_eq_mul",
   "    refine h.congr_deriv ?_  -- PORT\n    rw [Complex.reCLM_apply, smul_eq_mul"),
 ],
 'ArchIntegrability': [
  ("    convert h using 1\n    field_simp", "    refine h.congr_deriv ?_  -- PORT\n    field_simp"),
  ("(fun w => (hdiff w).hasDerivAt) hv1 hint1 hint1'",
   "(fun w _ => (hdiff w).hasDerivAt) (fun w _ => hv1 w) hint1 hint1'  -- PORT: hypotheses on supports at the pin"),
  ("(fun w => (hdiff' w).hasDerivAt) hv2 hint2 hint2'",
   "(fun w _ => (hdiff' w).hasDerivAt) (fun w _ => hv2 w) hint2 hint2'  -- PORT"),
  ("      convert this using 1; ring", "      exact this.congr_deriv (by ring)  -- PORT"),
  ("      convert h using 1\n      rw [Complex.reCLM_apply, smul_eq_mul,",
   "      refine h.congr_deriv ?_  -- PORT\n      rw [Complex.reCLM_apply, smul_eq_mul,"),
 ],
 'Collapse': [
  ("Real.fourier_mul_convolution_eq hGi hGi hGc hGc]",
   "Real.fourier_mul_convolution_eq hGi hGi ξ]  -- PORT: the continuity hypotheses are gone at the pin"),
 ],
 'ExplicitFormulaWindows': [
  ("          simp only at key\n", "          -- PORT: `simp only at key` dropped, the lemma is beta-reduced at the pin\n"),
  ("  simp only at h\n  rw [← h]", "  -- PORT: `simp only at h` dropped (beta-reduced at the pin)\n  rw [← h]"),
  ("    simp only at h\n    have heq", "    -- PORT: `simp only at h` dropped (beta-reduced at the pin)\n    have heq"),
 ],
 'WindowL2': [
  ("import Mathlib.MeasureTheory.Function.L2Space\n",
   "import Mathlib.MeasureTheory.Function.L2Space\nimport Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp  -- PORT: reached through dropped modules before\n"),
 ],
}
struct = re.compile(r'^\s*(open\b|namespace\b|end\b|section\b|noncomputable section\b|variable\b|set_option\b|universe\b)')
for m in mods:
    short = m.split('.')[-1]
    lines = open(f'{SRC}/{short}.lean', encoding='utf-8').read().split('\n')
    keep = set()
    for a, b in spans[m]:
        s = a
        while s - 2 >= 0 and lines[s - 2].strip().startswith('@['): s -= 1
        keep.update(range(s, b + 1))
    inside = set()
    for a, b in allspans[m]: inside.update(range(a, b + 1))
    out = [f"-- PORT (2026-11-08): the declarations of {m} that the band theorems use (closure/band_closure.txt),",
           f"-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/{short}.lean by band_port/slice.py."]
    out += [l for l in lines if l.startswith('import Mathlib')] + [f"import {d}" for d in sorted(deps[m])]
    # the thesis lakefile's leanOptions, so an unknown name is an error, never an auto-bound variable
    out += ["set_option autoImplicit false", "set_option relaxedAutoImplicit false"]
    depth = 0
    for i, l in enumerate(lines, start=1):
        if l.startswith('import '): continue
        if i in keep: out.append(l); continue
        if i in inside: continue
        stripped = l.strip()
        if depth == 0 and struct.match(l) and not stripped.startswith('--'):
            # `open X in` / `set_option … in` prefix the next declaration: keep only with it
            if not stripped.endswith(' in') or (i + 1) in keep:
                if stripped.startswith('open'):
                    # drop namespaces of thesis modules that are not ported (they do not exist here)
                    toks = l.split()
                    toks = [t for t in toks if not (t.startswith('RiemannHypothesis.') and
                            ('RiemannHypothesis.' + t.split('.')[1]) not in mods)]
                    if len([t for t in toks if t not in ('open', 'scoped', 'in')]) == 0: continue
                    l = ' '.join(toks)
                out.append(l)
        depth += l.count('/-') - l.count('-/')
        depth = max(depth, 0)
    text = '\n'.join(out) + '\n'
    for a, b in PORTS.get(short, []):
        assert a in text, (short, a[:60])
        text = text.replace(a, b)
    open(f'{DST}/{short}.lean', 'w', encoding='utf-8').write(text)
    print(f"{short}: {len(keep)} lines kept")
