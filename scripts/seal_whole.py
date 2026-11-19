#!/usr/bin/python3
"""scripts/seal_whole.py — seal an intake file as it is (Tom 2026-11-15: "why can't we change the way we seal things",
"Yes, switch").

The file goes into the build unchanged as one module, Vendor/Whole/<MonDD>/<Stem>.lean: no statement is cut out, no theorem
renamed, no definition lifted. Only its import lines change, each mapped to the build's module for the same file:
  * an intake file sealed whole            -> import Vendor.Whole.<MonDD>.<Stem>
  * an intake file sealed by a unit        -> its definition bundles, its vendored module and the frozen statements of its nodes
  * a frozen statement, Mathlib            -> kept
Comment lines that spell a word the forbidden scan reads are dropped; such a word anywhere else stops the file.
Only the modules of this run are built and checked (Tom 2026-11-18: "I can't take 2 hours to seal a fucking lean", "I don't
need to do full rebuild ever seal anymore"): `lake build <their modules>` compiles them and what they import, and
.lake/seal_axioms.lean (written here) imports just them and checks every theorem they declare for the standard axioms. The
root Vendor.lean is regenerated, not built; `lake build Vendor` and scripts/whole_axioms.lean (every whole-file module
together, which also catches a name declared twice) run on request, with `lake build FinalCheck`.
scripts/lock-update.sh hashes Vendor/Whole/ with Theorems/ in statements.lock; scripts/routes.lean reads their doors.

  /usr/bin/python3 scripts/seal_whole.py seal <Stem> [<Stem> ...]   write the modules (module-list order), build, and take
                                                                   out a module that does not compile with what imports it
  /usr/bin/python3 scripts/seal_whole.py record                    ledger rows (dag/transfer.yaml) and backlog status for
                                                                   every module under Vendor/Whole/ that has none
"""
import glob, hashlib, json, os, re, subprocess, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.chdir(REPO)
MON = {'10': 'Oct', '11': 'Nov', '12': 'Dec'}
FORBID = re.compile(r'\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC|\bsorry\b')
KEEP = ('Mathlib', 'Lean', 'Batteries', 'Std', 'Init', 'Aesop', 'Qq')
BUILT = ('Theorems.', 'Definitions.', 'Vendor.', 'Solutions.', 'Certificates.', 'ForMathlib.', 'P2M', 'Architect')

def modules():
    M = {}
    for l in open('scripts/intake_modules.tsv', encoding='utf-8'):
        if not l.strip() or l.startswith('#'): continue
        r = l.rstrip('\n').split('\t') + [''] * 7
        if r[0] == 'module': continue
        M[r[0]] = dict(src=r[1], aliases=[a for a in r[4].split(',') if a], imports=[a for a in r[5].split(',') if a], spans=r[6])
    return M
M = modules(); ORDER = list(M); ALIAS = {a: m for m, v in M.items() for a in v['aliases']}
def whole_module(m):
    mm = re.match(r'intake/raw/plans_2026-(\d\d)-(\d\d)', M[m]['src'])
    return f"Vendor.Whole.{MON[mm.group(1)]}{mm.group(2)}.{m}" if mm else f"Vendor.Whole.Other.{m}"
def path(mod): return mod.replace('.', '/') + '.lean'
def units():   # intake source -> the imports that stand for it, for a file sealed by a unit of the pipeline
    out = {}
    for p in sorted(glob.glob('scripts/pipeline/units/unit*.json')):
        if p.endswith('.spec.json'): continue
        c = json.load(open(p, encoding='utf-8'))
        for m in c.get('modules', []):
            if not m.get('plan', '').startswith('intake/raw/') or not m['module'].startswith('Plans.'): continue
            imps = ['Definitions.' + b for b, v in c.get('external_bundles', {}).items() if any(d[0] == m['module'] for d in v.get('decls', []))]
            imps.append('Vendor.' + m['module'][len('Plans.'):])
            imps += ['Theorems.Thm_' + n.get('id', n['rh'].replace('.', '_')) for n in c.get('nodes', []) if n['module'] == m['module']]
            if all(os.path.exists(path(i)) for i in imps): out[m['plan']] = imps
    return out
UNITS = units()
def sealed_whole():   # intake source -> module, for the modules already under Vendor/Whole/
    out = {}
    for p in glob.glob('Vendor/Whole/**/*.lean', recursive=True):
        m = re.match(r'-- VENDORED from (intake/\S+?)@', open(p, encoding='utf-8').readline())
        if m: out[m.group(1)] = p[:-5].replace('/', '.')
    return out
def graph_ids():   # a statement that was never frozen, by the id its file would have: the intake file that declares it
    out = {}
    for l in open('dag/intake_graph.jsonl', encoding='utf-8'):
        t = json.loads(l); out.setdefault(t['name'].replace('.', '_').lower(), set()).add(t['module'])
    return out

def intake_imports(m, ids):   # the intake files a file imports directly
    out = [x for x in M[m]['imports'] if x in M]   # a module of the build named there is not an intake file
    for i in re.findall(r'^import (\S+)\s*$', open(M[m]['src'], encoding='utf-8').read(), re.M):
        x = None
        if i in M: x = i
        elif i.startswith('Plans.') and i.split('.')[-1] in ALIAS: x = ALIAS[i.split('.')[-1]]
        elif i.startswith('Plans.') and i.split('.')[-1] in M: x = i.split('.')[-1]
        elif i.startswith('Theorems.Thm_') and not os.path.exists(path(i)):
            c = ids.get(i[len('Theorems.Thm_'):].lower(), set())
            if len(c) == 1: x = next(iter(c))
        if x and x not in out: out.append(x)
    return out
IDS = {}
def closure(m):   # every intake file reached from `m` through imports, `m` excluded
    seen = []; todo = intake_imports(m, IDS)
    while todo:
        y = todo.pop()
        if y in seen or y == m: continue
        seen.append(y); todo += intake_imports(y, IDS)
    return seen

def regions(line, depth):
    """One line cut into (text, kind) pieces, kind in code / line (a -- comment) / open / close / comment (inside /- -/),
    given the block-comment depth at its start; returns (pieces, depth at its end)."""
    out = []; i = 0; n = len(line); buf = ''
    def flush(k):
        nonlocal buf
        if buf: out.append((buf, k)); buf = ''
    while i < n:
        two = line[i:i + 2]
        if depth == 0:
            if two == '--':
                flush('code'); out.append((line[i:], 'line')); break
            if two == '/-':
                flush('code'); j = i + 2
                if j < n and line[j] in '-!': j += 1
                out.append((line[i:j], 'open')); i = j; depth = 1; continue
            if line[i] == '"':
                j = i + 1
                while j < n and line[j] != '"': j += 2 if line[j] == '\\' else 1
                buf += line[i:j + 1]; i = j + 1; continue
            buf += line[i]; i += 1
        else:
            if two == '/-': depth += 1; buf += two; i += 2; continue
            if two == '-/':
                depth -= 1; i += 2
                if depth == 0: flush('comment'); out.append((two, 'close'))
                else: buf += two
                continue
            buf += line[i]; i += 1
    flush('comment' if depth else 'code')
    return out, depth

def lay_out(m, whole, ids):
    """The module text for intake module `m`, or (None, why)."""
    src = M[m]['src']; t = open(src, encoding='utf-8').read()
    if M[m]['spans']:
        L = t.split('\n'); t = '\n'.join('\n'.join(L[int(a) - 1:int(b)]) for a, b in (x.split('-') for x in M[m]['spans'].split(','))) + '\n'
    def stand_in(x):
        if M[x]['src'] in whole: return [whole[M[x]['src']]]
        if M[x]['src'] not in UNITS: return None
        # a file sealed by a unit keeps its public names in its statement files, which its vendored module does not import:
        # the files it imports (and theirs) are named here too, so that everything the intake file reached is reached
        out = list(UNITS[M[x]['src']])
        for y in closure(x):
            r = [whole[M[y]['src']]] if M[y]['src'] in whole else UNITS.get(M[y]['src'])
            if r is None: return None
            out += [i for i in r if i not in out]
        return out
    def resolve(i):
        if i == 'Mathlib' or i.split('.')[0] in KEEP: return [i]
        if i.startswith(BUILT) and os.path.exists(path(i)): return [i]
        x = None
        if i in M: x = i
        elif i.startswith('Plans.') and i.split('.')[-1] in ALIAS: x = ALIAS[i.split('.')[-1]]
        elif i.startswith('Plans.') and i.split('.')[-1] in M: x = i.split('.')[-1]
        elif i.startswith('Theorems.Thm_'):
            c = ids.get(i[len('Theorems.Thm_'):].lower(), set())
            if len(c) == 1: x = next(iter(c))
        return stand_in(x) if x else None
    seen = []; out = []; first = True
    for x in M[m]['imports']:
        r = [x] if x not in M and x.startswith(BUILT) and os.path.exists(path(x)) else stand_in(x)
        if r is None: return None, f'the file it is laid out after, {x}, is not in the build'
        seen += [i for i in r if i not in seen]
    for ln in t.split('\n'):
        mm = re.match(r'^import (\S+)\s*$', ln)
        if not mm: out.append(ln); continue
        r = resolve(mm.group(1))
        if r is None: return None, f'import {mm.group(1)} is not in the build'
        new = [i for i in r if i not in seen]; seen += new
        if first: new = [i for i in seen]; first = False   # the layout's imports go with the first import line
        out += ['import ' + i for i in new]
    body = []; depth = 0; cut = 0
    for ln in out:
        ps, d2 = regions(ln, depth)
        if FORBID.search(ln):
            # the scan reads comments too: comment text holding such a word is taken out (its delimiters stay); in the Lean it holds the file
            if any(k == 'code' and FORBID.search(s) for s, k in ps) or not any(FORBID.search(s) for s, k in ps):
                return None, 'a word the forbidden scan reads, in the Lean: ' + ln.strip()[:80]
            new = ''.join(s for s, k in ps if k in ('code', 'open', 'close')).rstrip(); cut += 1
            if new.strip(): body.append(new)
        else: body.append(ln)
        depth = d2
    commit = subprocess.run(['git', 'log', '-1', '--format=%h', '--', src], capture_output=True, text=True).stdout.strip()
    sha = hashlib.sha256(open(src, 'rb').read()).hexdigest()
    head = (f"-- VENDORED from {src}@{commit} (whole file, sealed as it is; source sha256 {sha}): only the import lines are mapped to the\n"
            f"-- build's modules" + (f"; lines {M[m]['spans']} kept (the others are another sealed file's declarations)" if M[m]['spans'] else '')
            + (f"; the comment text of {cut} line(s) is taken out (it holds a word scripts/forbidden-scan.sh reads)" if cut else '') + ".\n"
            "-- Generator: scripts/seal_whole.py. Do not edit; regenerate.\n")
    return head + '\n'.join(body), None

AXIOMS = '''open Lean Meta
def selfWritten (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    s == "eq_def" || s == "eq_unfold" || s == "congr_simp" || s == "injEq" || s == "sizeOf_spec"
      || (s == "inj" && env.contains (.str p "injEq"))
      || (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let want : List Name := [WANT]
  let mut bad : Array String := #[]
  let mut n : Nat := 0
  let mut gen : Nat := 0
  let mut files : NameSet := {}
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    let some i := env.getModuleIdxFor? c | continue
    let some m := mods[i.toNat]? | continue
    unless want.contains m do continue
    if let .thmInfo _ := ci then
      if selfWritten env c then gen := gen + 1 else n := n + 1
      files := files.insert m
      let ax ← collectAxioms c
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          bad := bad.push s!"{c} depends on {a}"
  logInfo s!"whole-file modules: {files.size} modules, {n} theorems (and {gen} lemmas Lean wrote for their definitions), {bad.size} outside [propext, Classical.choice, Quot.sound]"
  for b in bad do logInfo b
  if bad.size > 0 then throwError "a whole-file theorem depends on a non-standard axiom"
'''

def build():
    subprocess.run(['sh', 'scripts/mk_roots.sh'], check=True, capture_output=True)
    targets = sorted(m for m in NEW if os.path.exists(path(m)))
    if not targets: return 0, {}, 'whole-file modules: 0 modules, 0 theorems'
    r = subprocess.run(['lake', 'build'] + targets, capture_output=True, text=True); out = r.stdout + r.stderr
    failed = {}
    for mm in re.finditer(r'^✖ \[\d+/\d+\] (?:Building|Running) (Vendor\.Whole\.\S+)', out, re.M):
        e = re.search(r'^error: ' + re.escape(path(mm.group(1))) + r':\d+:\d+: (.*)$', out, re.M)
        failed[mm.group(1)] = e.group(1)[:160] if e else 'did not compile'
    for mm in re.finditer(r"import (Vendor\.Whole\.\S+) failed, environment already contains '([^']+)' from (\S+)", out):
        failed[mm.group(1)] = f"declares {mm.group(2)}, which the build already has ({mm.group(3)})"
    if r.returncode == 0:   # the modules of this run in one environment, and the axioms of every theorem they declare
        chk = ''.join(f'import {m}\n' for m in targets) + AXIOMS.replace('[WANT]', '[' + ', '.join('`' + m for m in targets) + ']')
        os.makedirs('.lake', exist_ok=True); open('.lake/seal_axioms.lean', 'w', encoding='utf-8').write(chk)
        r = subprocess.run(['lake', 'env', 'lean', '.lake/seal_axioms.lean'], capture_output=True, text=True); out = r.stdout + r.stderr
        if r.returncode != 0:
            mm = re.search(r"environment already contains '([^']+)' from (\S+)", out)
            if mm:   # a name declared twice: the whole-file module that declares it comes out
                last = mm.group(1).split('.')[-1]
                for p in glob.glob('Vendor/Whole/**/*.lean', recursive=True):
                    if p[:-5].replace('/', '.') in NEW and re.search(r'(theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+(\S*\.)?' + re.escape(last) + r'\b', open(p, encoding='utf-8').read()):
                        failed[p[:-5].replace('/', '.')] = f"declares {mm.group(1)}, which the build already has ({mm.group(2)})"
            for mm in re.finditer(r'^(\S+) depends on (\S+)$', out, re.M):   # a non-standard axiom
                c = mm.group(1)
                for p in glob.glob('Vendor/Whole/**/*.lean', recursive=True):
                    if p[:-5].replace('/', '.') in NEW and c.split('.')[-1] in open(p, encoding='utf-8').read(): failed[p[:-5].replace('/', '.')] = f'{c} depends on {mm.group(2)}'
    return r.returncode, failed, out
NEW = set()   # the modules written by this run

if sys.argv[1] == 'seal':
    want = [m for m in ORDER if m in sys.argv[2:]]; missing = [x for x in sys.argv[2:] if x not in M]
    assert not missing, ('not on scripts/intake_modules.tsv', missing)
    whole = sealed_whole(); ids = graph_ids(); IDS.update(ids); written = {}; held = {}
    for m in want:
        if M[m]['src'] in whole or M[m]['src'] in UNITS: held[m] = 'already in the build'; continue
        mod = whole_module(m)
        if os.path.exists(path(mod)): held[m] = 'a module of this name exists'; continue
        text, why = lay_out(m, whole, ids)
        if text is None: held[m] = why; continue
        os.makedirs(os.path.dirname(path(mod)), exist_ok=True); open(path(mod), 'w', encoding='utf-8').write(text)
        whole[M[m]['src']] = mod; written[m] = mod; NEW.add(mod)
    print(f'{len(written)} modules written; not written: {held}', flush=True)
    for it in range(60):
        rc, failed, out = build()
        if rc == 0: print('lake build (the modules of this run): passes; ' + [l for l in out.split('\n') if 'whole-file modules:' in l][-1]); break
        if not failed: print('the build or the all-together check failed outside the modules of this run:'); print(out[-1500:]); break
        bad = set(failed)
        ch = True
        while ch:   # what imports a module that did not compile goes with it
            ch = False
            for m, mod in written.items():
                if mod in bad or not os.path.exists(path(mod)): continue
                if any(re.search(r'^import ' + re.escape(b) + r'$', open(path(mod), encoding='utf-8').read(), re.M) for b in bad): bad.add(mod); ch = True
        for m, mod in list(written.items()):
            if mod in bad:
                os.remove(path(mod)); held[m] = failed.get(mod, 'imports a module that did not compile'); del written[m]
        print(f'pass {it + 1}: taken out {sorted(bad)}', flush=True)
    json.dump({'sealed': written, 'held': held}, open('.lake/seal_whole_last.json', 'w'), indent=1, ensure_ascii=False)
    print('sealed whole:', sorted(written)); print('held:', json.dumps(held, ensure_ascii=False, indent=1))
    if written and rc == 0:   # one command: only after the build and the axioms pass are the hashes locked and the rows written
        subprocess.run(['sh', 'scripts/lock-update.sh'], check=True); subprocess.run([sys.executable, 'scripts/seal_whole.py', 'record'], check=True)
elif sys.argv[1] == 'record':
    led = open('dag/transfer.yaml', encoding='utf-8').read(); rows = []; srcs = {}
    for p in sorted(glob.glob('Vendor/Whole/**/*.lean', recursive=True)):
        h = open(p, encoding='utf-8').readline(); m = re.match(r'-- VENDORED from (intake/\S+?)@(\w+) \(whole file, sealed as it is; source sha256 (\w+)\)', h)
        mod = p[:-5].replace('/', '.'); srcs[m.group(1)] = mod
        if f'node: whole:{mod}\n' in led: continue
        rows.append(f"  - source: \"{m.group(1)}@{m.group(2)} (whole file)\"\n    node: whole:{mod}\n    stage: verified\n"
                    f"    note: \"sealed as it is by scripts/seal_whole.py (Tom 2026-11-15: 'Yes, switch'): compiled once in module {mod} by lake build {mod}, hashed in statements.lock; no statement file per theorem\"\n")
    open('dag/transfer.yaml', 'a', encoding='utf-8').write(''.join(rows))
    bl = open('dag/backlog.tsv', encoding='utf-8').read().split('\n'); n = 0
    for i, l in enumerate(bl):
        r = l.split('\t')
        if len(r) == 4 and r[3] in srcs and not r[0].startswith('SEALED'): r[0] = 'SEALED(whole file)'; bl[i] = '\t'.join(r); n += 1
    open('dag/backlog.tsv', 'w', encoding='utf-8').write('\n'.join(bl))
    print(f'{len(rows)} ledger rows, {n} backlog rows')
