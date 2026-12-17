import re, os, sys
SRC = "/Users/tomblackburn/Developer/rh-lean/intake/raw/thesis_rh/lean_rh_final"
DST = "/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Dec14/LeechLattice/SP"
PREFIX = "Vendor.Whole.Dec14.LeechLattice.SP"
mods = sys.argv[1:]
KW = r"(def|theorem|lemma|instance|noncomputable|structure|abbrev|inductive|class|opaque|section|import|meta|private|protected|partial|unsafe|nonrec)"
for mod in mods:
    rel = mod[len("SpherePacking."):].replace('.', '/') + '.lean'
    src = os.path.join(SRC, mod.replace('.', '/') + '.lean')
    lines = open(src).read().split('\n')
    out = []
    head = [f"-- PORT: from the math.inc Sphere-Packing-Lean corpus, thesis copy `intake/raw/thesis_rh/lean_rh_final/{mod.replace('.', '/')}.lean`",
            "-- (Lean v4.28.0 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-14: \"copy it from sphere packing\".",
            "-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs."]
    out += head
    last_import = -1
    for i, l in enumerate(lines):
        orig = l
        changes = []
        if l.strip() == 'module':
            out.append("-- PORT: `module` dropped (the tree's Vendor files are not on the module system)")
            continue
        m = re.match(r'^(public\s+)?(meta\s+)?import\s+(\S+)(.*)$', l)
        if m:
            target = m.group(3)
            newt = target
            if target.startswith('SpherePacking.'):
                newt = PREFIX + target[len('SpherePacking'):]
            l = f"import {newt}{m.group(4)}"
            if l != orig:
                l += f"  -- PORT: was `{orig.strip()}`"
            out.append(l)
            last_import = len(out) - 1
            continue
        # attributes: drop expose
        def fix_attr(mm):
            inner = mm.group(1)
            parts = [p.strip() for p in inner.split(',')]
            parts2 = [p for p in parts if p != 'expose']
            if not parts2:
                return ''
            return '@[' + ', '.join(parts2) + '] '
        l2 = re.sub(r'@\[([^\]]*)\]\s*', lambda mm: fix_attr(mm) if 'expose' in [p.strip() for p in mm.group(1).split(',')] else mm.group(0), l)
        l2 = re.sub(r'\bpublic\s+(?=' + KW + r'\b)', '', l2)
        if l2 != l:
            # record what was removed
            removed = []
            if 'expose' in l and 'expose' not in l2: removed.append('@[expose]')
            if re.search(r'\bpublic\b', l) and not re.search(r'\bpublic\b', l2): removed.append('public')
            l2 = l2.rstrip() + f"  -- PORT: dropped {' '.join('`'+r+'`' for r in removed)} (module visibility)"
            if l2.strip().startswith('-- PORT: dropped'):
                l2 = "-- PORT: dropped " + ' '.join('`'+r+'`' for r in removed) + " (module visibility): `" + l.strip() + "`"
        out.append(l2)
    # insert namespace after last import
    ns = ["", "namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with Mathlib or the tree)"]
    out = out[:last_import+1] + ns + out[last_import+1:]
    while out and out[-1].strip() == '':
        out.pop()
    out += ["", "end SPPort  -- PORT: see the namespace line", ""]
    dst = os.path.join(DST, rel)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    open(dst, 'w').write('\n'.join(out))
    print("wrote", dst)
