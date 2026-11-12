#!/usr/bin/python3
"""scripts/inventory.py — the inventory of every Lean declaration in intake/, with its place relative to the DAG.

Tom 2026-11-12: "why is there not an inventory of everything and not listed in the dag even if not sealed".
Generated; never edit the outputs by hand. Read-only over intake/ (the .lean files git tracks or would add), Theorems/, Definitions/, Vendor/; writes
  dag/INVENTORY.md   one row per source folder (counts, where the notes are, compile records)
  dag/inventory/<source>.tsv  one row per declaration (theorem, lemma, def, abbrev, structure, class, inductive, axiom, opaque)
  dag/inventory/copies.tsv    intake Lean files byte-identical to an earlier one (their declarations are not repeated)
Status of a declaration, read off the generated headers (not docstrings):
  SEALED    a DAG node: a Theorems/ or Definitions/ file names this intake file and this declaration
  VENDORED  compiled in `lake build` inside a Vendor/ module made from this file, not a node
  INTAKE    only in intake/
`sorry` counts the word in the declaration's span (comments stripped); `record` is the compile record of the file: a
sibling `<stem>.out` (Lean's output saved by the folder's test script) read as `ok`, `error` or `sorryAx`, else `-`.
Third-party libraries get counts only (no per-declaration rows): AxiomMath Stacks and Weil, the Prove2me fetch.
Run from the repository root: /usr/bin/python3 scripts/inventory.py
"""
import hashlib, os, re, collections, datetime, subprocess

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INTAKE = os.path.join(REPO, 'intake')
COUNTS_ONLY = ('raw/axiommath_stacks', 'raw/axiommath_weil', 'raw/prove2me_fetch')
KINDS = ('theorem', 'lemma', 'def', 'abbrev', 'structure', 'class', 'inductive', 'axiom', 'opaque')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|meta|noncomputable|partial|unsafe|nonrec)\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|class|inductive|axiom|opaque)\s+([^\s:({\[]+)')
OWN = re.compile(r'^raw/(plans_\d{4}-\d\d-\d\d|scratch_\d{4}-\d\d-\d\d)$|^processed$')


def strip_comments(s):
    """Remove line and (nested) block comments, keeping newlines so line numbers stay."""
    out, i, depth, n = [], 0, 0, len(s)
    while i < n:
        if depth == 0 and s.startswith('--', i):
            j = s.find('\n', i)
            i = n if j < 0 else j
            continue
        if s.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth > 0 and s.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth > 0:
            if s[i] == '\n':
                out.append('\n')
            i += 1; continue
        if s[i] == '"':  # skip string literals
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            out.append(s[i:j + 1]); i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)


def decls(text):
    """(kind, full name, line, sorry count in its span) for every declaration, with namespaces tracked."""
    lines = strip_comments(text).split('\n')
    stack, found = [], []
    for ln, l in enumerate(lines, 1):
        t = l.strip()
        m = re.match(r'^namespace\s+(\S+)', t)
        if m:
            stack.append(('ns', m.group(1))); continue
        if re.match(r'^(?:@\[[^\]]*\]\s*)?((public|private)\s+)?(noncomputable\s+)?section\b', t) or t == 'mutual':
            stack.append(('sec', '')); continue
        if re.match(r'^end\b', t):
            if stack:
                stack.pop()
            continue
        m = DECL.match(t)
        if m:
            name = m.group(2)
            ns = '.'.join(x for k, x in stack if k == 'ns')
            full = name[len('_root_.'):] if name.startswith('_root_.') else (f'{ns}.{name}' if ns else name)
            found.append([m.group(1), full, ln, 0])
    for i, d in enumerate(found):
        a = d[2] - 1
        z = found[i + 1][2] - 1 if i + 1 < len(found) else len(lines)
        d[3] = sum(len(re.findall(r'\bsorry\b', x)) for x in lines[a:z])
    return found


def short(name):
    return name.split('.')[-1].removesuffix('_vendored')


def dag_index():
    """sealed[(intake path, short name)] and vendored[(intake path, short name)] from the generated headers."""
    sealed, vendored, unknown, new_nodes = set(), set(), [], 0
    for sub in ('Theorems', 'Definitions'):
        for f in sorted(os.listdir(os.path.join(REPO, sub))):
            if not f.endswith('.lean'):
                continue
            head = open(os.path.join(REPO, sub, f), encoding='utf-8').read().split('\n')[:3]
            h = '\n'.join(head)
            if re.match(r'-- NEW (statement|definition)', head[0]) or not head[0].startswith('-- GENERATED'):
                new_nodes += 1  # a DAG composition or a statement written for the DAG: no intake source
                continue
            m = re.search(r'intake copy (\S+?)[;,)]', h) or re.search(r'GENERATED (?:statement|definitions) from (intake/\S+?)@', h)
            path = m.group(1) if m else None
            if path is None:
                m = re.search(r'verbatim from (intake/raw/prove2me_fetch)@\w+(/\S+?\.lean)', h)
                path = m.group(1) + m.group(2) if m else None
            if path is None:
                m = re.search(r'GENERATED from new-physics/brandt_bridge/(\S+?)\s*@', h)
                path = f'intake/raw/brandt_bridge/{m.group(1)}' if m else None
            names = []
            m = re.search(r' :: (.+)$', head[0])
            if m:
                names = [x.strip() for x in m.group(1).split(',')]
            m = re.search(r'statement stub of (\S+) as', h)
            if m:
                names.append(m.group(1))
            m = re.search(r'Def bundle \S+: ([^.]+)\.', h)
            if m:
                names += [x.strip() for x in m.group(1).split(',')]
            if path is None or not names:
                unknown.append(f'{sub}/{f}')
                continue
            for x in names:
                sealed.add((path, short(x)))
    vdir = os.path.join(REPO, 'Vendor')
    for d, _, fs in os.walk(vdir):
        for f in fs:
            if not f.endswith('.lean'):
                continue
            s = open(os.path.join(d, f), encoding='utf-8').read()
            m = re.search(r'^-- VENDORED from (intake/\S+?)@', s, re.M)
            if not m:
                continue
            for k, full, ln, so in decls(s):
                vendored.add((m.group(1), short(full)))
    return sealed, vendored, unknown, new_nodes


def record(path):
    out = os.path.splitext(path)[0] + '.out'
    if not os.path.exists(out):
        return '-'
    s = open(out, encoding='utf-8', errors='replace').read()
    if re.search(r':\d+:\d+: error', s) or re.search(r'^error', s, re.M):
        return 'error'
    return 'sorryAx' if 'sorryAx' in s else 'ok'


def groups_of(rels):
    """Folder of each file: raw/<source>/<first subfolder>; a folder of more than 1000 files is split into its subfolders."""
    dirs = {r: r.split('/')[:-1] for r in rels}
    depth = {r: 3 if dirs[r][:1] == ['raw'] else 1 for r in rels}
    while True:
        g = {r: '/'.join(dirs[r][:depth[r]]) for r in rels}
        size = collections.Counter(g.values())
        grow = [r for r in rels if size[g[r]] > 1000 and len(dirs[r]) > depth[r]]
        if not grow:
            return g
        for r in grow:
            depth[r] += 1


def source_of(rel):
    p = rel.split('/')
    return '/'.join(p[:2]) if p[0] == 'raw' else p[0]


def main():
    sealed, vendored, unknown, new_nodes = dag_index()
    # the files git sees: tracked, plus new files not ignored (so a gitignored library on this disk is not listed)
    ls = subprocess.run(['git', 'ls-files', '--cached', '--others', '--exclude-standard', '-z', '--', 'intake/*.lean'],
                        cwd=REPO, capture_output=True, check=True).stdout.decode('utf-8').split('\0')
    files = sorted(os.path.relpath(x, 'intake') for x in ls if x and os.path.exists(os.path.join(REPO, x)))
    group = groups_of(files)
    first, copies = {}, []
    rows = collections.defaultdict(list)
    per_top = collections.defaultdict(collections.Counter)
    per_sub = collections.defaultdict(collections.Counter)
    for rel in files:
        ipath = 'intake/' + rel
        top, sub = source_of(rel), group[rel]
        data = open(os.path.join(INTAKE, rel), 'rb').read()
        h = hashlib.md5(data).hexdigest()
        orig = first.setdefault(h, ipath)
        is_copy = orig != ipath
        if is_copy:
            copies.append((ipath, orig))
        ds = decls(data.decode('utf-8', errors='replace'))
        rec = record(os.path.join(INTAKE, rel))
        c = collections.Counter(files=1, unique=0 if is_copy else 1)
        fsorry = fax = False
        for kind, full, ln, so in ds:
            key = (ipath, short(full))
            st = 'SEALED' if key in sealed else ('VENDORED' if key in vendored else 'INTAKE')
            c['decls'] += 1
            c[st] += 1
            if kind == 'axiom':
                fax = True
            if so:
                fsorry = True
            if not top.startswith(COUNTS_ONLY) and not is_copy:
                rows[top].append((st, kind, full, rel[len(top) + 1:], ln, so, rec))
        c['sorry_files'] += fsorry
        c['axiom_files'] += fax
        c['rec_' + rec] += 1
        per_top[top].update(c)
        per_sub[sub].update(c)
    odir = os.path.join(REPO, 'dag', 'inventory')
    os.makedirs(odir, exist_ok=True)
    for f in os.listdir(odir):
        if f.endswith('.tsv'):
            os.remove(os.path.join(odir, f))
    nrows = 0
    for top, rs in rows.items():
        rs.sort(key=lambda r: (r[3], r[4]))
        nrows += len(rs)
        with open(os.path.join(odir, top.split('/')[-1] + '.tsv'), 'w', encoding='utf-8') as f:
            f.write(f'# generated by scripts/inventory.py; do not edit. One row per declaration in intake/{top}/ (file relative '
                    'to that folder; files identical to an earlier file are listed in copies.tsv instead).\n')
            f.write('status\tkind\tname\tfile\tline\tsorry\trecord\n')
            for r in rs:
                f.write('\t'.join(str(x) for x in r) + '\n')
    with open(os.path.join(odir, 'copies.tsv'), 'w', encoding='utf-8') as f:
        f.write('# generated by scripts/inventory.py; do not edit. Intake Lean files byte-identical to an earlier file.\n')
        f.write('copy\toriginal\n')
        for a, b in copies:
            f.write(f'{a}\t{b}\n')
    tot = collections.Counter()
    for c in per_top.values():
        tot.update(c)
    today = datetime.date.today().isoformat()

    def line(name, c, notes=''):
        rec = f"{c['rec_ok']}/{c['rec_error']}/{c['rec_sorryAx']}" if (c['rec_ok'] + c['rec_error'] + c['rec_sorryAx']) else '-'
        return (f"| {name} | {c['files']} | {c['unique']} | {c['decls']} | {c['SEALED']} | {c['VENDORED']} | {c['INTAKE']} | "
                f"{c['sorry_files']} | {c['axiom_files']} | {rec} | {notes} |\n")

    hdr = ('| folder | files | unique | declarations | sealed | vendored | intake only | files with `sorry` | files with `axiom` | '
           'records ok/error/sorryAx | notes |\n|---|---|---|---|---|---|---|---|---|---|---|\n')
    with open(os.path.join(REPO, 'dag', 'INVENTORY.md'), 'w', encoding='utf-8') as f:
        f.write(f'# INVENTORY — every Lean declaration in `intake/` and its place relative to the DAG ({today})\n\n')
        f.write('Generated by `scripts/inventory.py`; do not edit. Counts are read off the Lean sources and the generated headers of '
                '`Theorems/`, `Definitions/`, `Vendor/` (not docstrings or notes). **sealed**: a DAG node made from that file; '
                '**vendored**: compiled in `lake build` inside a `Vendor/` module, not a node; **intake only**: not in the build. '
                'A record is a sibling `<stem>.out` (Lean output saved by the folder\'s test script). `unique` counts files whose '
                'content is not an earlier file\'s. Per-declaration rows (name, file, line, `sorry`, record, copy of): '
                '`dag/inventory/<source>.tsv` (`grep -r` it by name or folder); identical copies in `dag/inventory/copies.tsv`. '
                'A folder of more than 1000 files is split into its subfolders.\n\n')
        f.write(f"Totals: {tot['files']} files ({tot['unique']} unique), {tot['decls']} declarations: {tot['SEALED']} sealed, "
                f"{tot['VENDORED']} vendored, {tot['INTAKE']} intake only; {tot['sorry_files']} files with `sorry`, "
                f"{tot['axiom_files']} with `axiom`. DAG nodes written for the DAG (compositions, no intake source): {new_nodes}; DAG headers not matched to an intake file: "
                f"{len(unknown)}.\n\n")
        f.write('## 1. By source\n\n' + hdr)
        for top in sorted(per_top):
            note = 'third-party library: counts only' if top.startswith(COUNTS_ONLY) else ''
            f.write(line(f'`{top}`', per_top[top], note))
        f.write('\n## 2. rh-lean\'s own work (dated plan and scratch folders), by folder\n\n' + hdr)
        for sub in sorted(per_sub):
            top = source_of(sub + '/x')
            if not OWN.match(top):
                continue
            nd = os.path.join(INTAKE, sub)
            notes = ', '.join(f'`intake/{sub}/{x}`' for x in sorted(os.listdir(nd)) if x.endswith('.md')) if os.path.isdir(nd) else ''
            f.write(line(f'`{sub}`', per_sub[sub], notes))
        f.write('\n## 3. The thesis, OpenAI, the collaborations and the libraries, by subfolder\n\n' + hdr)
        for sub in sorted(per_sub):
            top = source_of(sub + '/x')
            if OWN.match(top):
                continue
            note = 'third-party library: counts only' if top.startswith(COUNTS_ONLY) else ''
            f.write(line(f'`{sub}`', per_sub[sub], note))
    print(f"{tot['files']} files, {tot['decls']} declarations ({tot['SEALED']} sealed, {tot['VENDORED']} vendored, "
          f"{tot['INTAKE']} intake only), {nrows} rows, {len(copies)} copies; DAG-written nodes {new_nodes}, unmatched DAG headers {len(unknown)}")


if __name__ == '__main__':
    main()
