"""Applies the port's repairs to src/ in place, each marked `-- PORT:`. Idempotent: a repair already applied is skipped.
1. A Mathlib import that does not exist at this repository's pin is renamed by RENAME, or Mathlib.Basic.X -> Mathlib.Data.X
   when that file exists.
2. A file that uses a name of SHIM_NAMES gets `public import OAI.PortShim` after its last import line.
3. EDITS: (file under src/, their text, ours), each new text carrying a `-- PORT:` comment.
4. A structured `induction ... with` whose alternatives are `tmul` and `add` and no `zero` (tensor-product induction:
   our principle has a zero case, theirs does not) gets `| zero => simp`.
Usage: python3 -I intake/raw/plans_2026-12-12/openai_erh/port/port_edits.py
Prints the Mathlib imports it could not resolve.
"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, 'src')
ML = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..', '.lake', 'packages', 'mathlib'))
RENAME = {}
SHIM_NAMES = [r'\bite_eq_left\b', r'\bite_eq_right\b', r'\bdite_eq_left\b', r'\bdite_eq_right\b', r'\bFinset\.prod_le_prod₀\b', r'(?<![\w.])prod_le_prod₀\b', r'\bfinprod_le_finprod₀\b', r'\blogDeriv_fun_mul\b', r'\blogDeriv_fun_prod\b']
EDITS = [
    ('OAI/NumberTheory/Transcendence/Arith/Galois.lean',
     "@[expose] public section\nnoncomputable section\n",
     "@[expose] public section\nnoncomputable section\n\n-- PORT: the `Algebra ℚ` diamond on intermediate fields of `ℂ` (`qbar.algebra'` against\n-- `DivisionRing.toRatAlgebra`) unifies on their pin, not at instance transparency on ours.\nset_option backward.isDefEq.respectTransparency false\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Galois.lean',
     "theorem qPart_bot : qPart ⊥ = ⊥ := by\n  simpa using qPart_map ⊥\n",
     "theorem qPart_bot : qPart ⊥ = ⊥ := by\n  have h := qPart_map (⊥ : IntermediateField ℚ qbar)  -- PORT: their `simpa using qPart_map ⊥`\n  rwa [IntermediateField.map_bot] at h\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "    rfl\n  · exact h.measurable.aemeasurable\n",
     "    rfl  -- PORT: their next bullet `· exact h.measurable.aemeasurable`; our `conv` leaves no such goal\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "  · rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm hi,",
     "  · rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,  -- PORT: our lemma takes no argument"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "  have hf : MemLp f 1 μ := h.trans_lt ENNReal.ofReal_lt_top\n",
     "  have hf : MemLp f 1 μ := ⟨hm.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩  -- PORT: our `MemLp` is a pair\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "    (fun n => (hfm n).aestronglyMeasurable) hm.aestronglyMeasurable (Eventually.of_forall htend)\n",
     "    (fun n => (hfm n).aestronglyMeasurable) (Eventually.of_forall htend)  -- PORT: our lemma takes no measurability of the limit\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Relative.lean',
     "@[expose] public section\n",
     "@[expose] public section\n\n-- PORT: the `Algebra ℚ` diamond on intermediate fields of `ℂ`, as in `Arith/Galois.lean`.\nset_option backward.isDefEq.respectTransparency false\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Local/Adic.lean',
     "  ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mp\n",
     "  ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp  -- PORT: their `.out 1 2`; our list starts with the class\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Local/FiniteLevel.lean',
     "@[expose] public section\n",
     "@[expose] public section\n\n-- PORT: the `Algebra ℚ` diamond on intermediate fields of `ℂ`, as in `Arith/Galois.lean`.\nset_option backward.isDefEq.respectTransparency false\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "    induction x with\n    | add x y ih ih' =>\n      rw [map_add, LinearMap.add_comp",
     "    induction x with\n    | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n    | add x y ih ih' =>\n      rw [map_add, LinearMap.add_comp"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "  induction x with\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c f =>",
     "  induction x with\n  | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c f =>"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "  induction x with\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c v =>",
     "  induction x with\n  | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c v =>"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "  induction v with\n  | add v w ih ih' =>",
     "  induction v with\n  | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n  | add v w ih ih' =>"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/EulerMultiplicity.lean',
     "    simp [sub_eq_add_neg, reverse_X]\n    exact neg_mul _ _\n",
     "    simp [sub_eq_add_neg, reverse_X]  -- PORT: their next line `exact neg_mul _ _`; our `simp` closes the goal\n"),
]
IMP = re.compile(r'^((?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?)(\S+)(.*)$')
def exists(mod):
    return os.path.exists(os.path.join(ML, *mod.split('.')) + '.lean')
unresolved = set()
changed = 0
for d, _, fs in os.walk(SRC):
    for f in fs:
        if not f.endswith('.lean') or f == 'PortShim.lean' and d.endswith('OAI'): continue
        p = os.path.join(d, f); rel = os.path.relpath(p, SRC)
        t = open(p, encoding='utf-8').read(); t0 = t
        lines = t.split('\n'); last_imp = -1
        for i, l in enumerate(lines):
            m = IMP.match(l)
            if m:
                last_imp = i
                mod = m.group(2)
                if mod.startswith('Mathlib.') and not exists(mod) and '-- PORT' not in l:
                    new = RENAME.get(mod)
                    if new is None and mod.startswith('Mathlib.Basic.') and exists('Mathlib.Data.' + mod[len('Mathlib.Basic.'):]):
                        new = 'Mathlib.Data.' + mod[len('Mathlib.Basic.'):]
                    if new: lines[i] = f"{m.group(1)}{new}{m.group(3)}  -- PORT: their {mod}"
                    else: unresolved.add(mod)
            elif l.strip() and not l.startswith('module') and not l.startswith('--') and last_imp >= 0 and not l.startswith('/-'):
                break
        t = '\n'.join(lines)
        body = re.sub(r'/-.*?-/', '', t, flags=re.S)
        if 'import OAI.PortShim' not in t and any(re.search(s, body) for s in SHIM_NAMES) and last_imp >= 0:
            lines = t.split('\n')
            lines.insert(last_imp + 1, 'public import OAI.PortShim  -- PORT: names of their pin missing at ours')
            t = '\n'.join(lines)
        L = t.split('\n'); out = []; i = 0
        while i < len(L):
            out.append(L[i])
            m = re.match(r'^(\s*).*\binduction\b.*\bwith\s*$', L[i])
            if m:
                j = i + 1; alts = []; ind = None
                while j < len(L) and L[j].lstrip().startswith('|'):
                    k = len(L[j]) - len(L[j].lstrip())
                    if ind is None: ind = k
                    if k == ind:
                        mm = re.match(r'^\s*\|\s*(\w+)', L[j]); alts.append(mm.group(1) if mm else '')
                    j += 1
                    while j < len(L) and L[j].strip() and (len(L[j]) - len(L[j].lstrip())) > (ind or 0):
                        j += 1
                if 'tmul' in alts and 'add' in alts and 'zero' not in alts:
                    out.append(' ' * ind + '| zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case')
            i += 1
        t = '\n'.join(out)
        for (ef, a, b) in EDITS:
            if ef == rel and b not in t:
                assert t.count(a) == 1, (ef, a)
                t = t.replace(a, b)
        if t != t0:
            open(p, 'w', encoding='utf-8').write(t); changed += 1
print("files changed:", changed)
print("unresolved Mathlib imports:", sorted(unresolved))
