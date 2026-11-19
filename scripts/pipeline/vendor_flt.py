#!/usr/bin/env python3
# scripts/pipeline/vendor_flt.py — vendor Anthropic FLT's Frobenius<->Hecke closure as library code (2026-11-01).
#
#   /usr/bin/python3 -I scripts/pipeline/vendor_flt.py <mod-dir> [--manifest <manifest.txt>] [--extra <dir>] [--record]
#
# <mod-dir> holds the closure of FLT's Theorems/Thm_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_
# of_forall_toValuationSubring_eq_comap_moduliPlace.lean laid out byte-identical to anthropics/fermats-last-theorem @
# 6e837e753555 (Apache-2.0): Definitions/Def_*.lean, Theorems/Thm_*.lean, P2M/Sol/S_*.lean and P2M/Util.lean. The folder is
# read as data only (nothing in it is run). Each file is written to Vendor/FLT/<same relative path>, so module
# `Definitions.Def_X` becomes `Vendor.FLT.Definitions.Def_X` (likewise Theorems., P2M.Sol.). Only the header import lines
# change:
#   import Definitions.<X>  -> import Vendor.FLT.Definitions.<X>, except the five FLT files already frozen in this
#                              repository as unit-17 bundles (DUP): those are not vendored, and their importers keep
#                              `import Definitions.<X>`, i.e. point at our bundle;
#   import Theorems.<X>     -> import Vendor.FLT.Theorems.<X>;
#   import P2M.Sol.<X>      -> import Vendor.FLT.P2M.Sol.<X>;
#   import P2M.Util / Mathlib / Lean: unchanged (P2M/Util.lean is asserted byte-identical to ours).
# Every other byte is kept, except two recorded kinds of fix, each marked `-- PORT:`:
#   * rule INST: Lean names an anonymous instance after its module root, so FLT's `inst..._definitions` are
#     `inst..._vendor` here; the `attribute [-instance]` lines that name them are respelled (comment appended);
#   * scripts/pipeline/vendor_flt_ports.json: {relative path: [[old, new], ...]}, minimal hand fixes for the Mathlib drift
#     (FLT pins Mathlib db584cd, we pin 0df444a), each `old` occurring exactly once in the rewritten text, each `new`
#     carrying a `-- PORT:` comment. `--record` rebuilds that file from the hand-edited tree (diff against the rewrite).
# --extra <dir>: files fetched later from the same upstream commit (raw.githubusercontent.com; the GitHub contents API
# returns no content above 1 MB, so three P2M/Sol files came empty, and their imports were missing from the closure). A path
# in both folders must be empty in <mod-dir>. Vendor/FLT/ is rewritten from scratch on each run (except with --record).
# 2026-11-19: <mod-dir> rebuilt from the upstream files of the 1217 (plus the five DUP bundles and P2M/Util.lean), and
# --extra holds the 20 files that state brandt_ramanujan's FLT inputs (Tom: "Statements only (20 files)"); the run
# reproduces the 1217 byte for byte (intake/raw/plans_2026-11-16/brandt_ramanujan/NOTES.md). One of the 20,
# Def_AlgebraicCurve_Repartitions, is P2MDUP (below): 19 are written, 1236 files in all.
import os, re, shutil, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import json, difflib
SRC = os.path.abspath(sys.argv[1])
def opt(k, d=None): return sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
MANIFEST = opt('--manifest', os.path.join(os.path.dirname(SRC), 'manifest.txt'))
EXTRA = os.path.abspath(opt('--extra')) if opt('--extra') else None
RECORD = '--record' in sys.argv
PORTS_JSON = os.path.join(REPO, 'scripts/pipeline/vendor_flt_ports.json')

# FLT Definitions files whose declarations are frozen here as unit-17 bundles of the same name (checked 2026-11-01: the 115
# constants of the five modules agree in name, kind, type, universe parameters and module; every definition value is
# hash-identical; one theorem's proof term differs (QuaternionAlgebra.ClassSet.mk_mul_of_mem), its statement identical).
DUP = {'Def_QuaternionAlgebra_ReducedNorm', 'Def_QuaternionAlgebra_Order', 'Def_QuaternionAlgebra_ClassSetHecke',
       'Def_Submodule_FiniteAdeleBox', 'Def_FLTPrelim_GaloisRep'}
# FLT Definitions files Vendor/P2M already carries (unit 31, 063da8fd3; the same upstream file up to P2M's three set_option
# lines): not vendored here, their importers point at the Vendor/P2M copy, so Vendor.lean does not declare them twice
# (2026-11-19: Vendor/FLT's copy, from --extra, clashed on AlgebraicCurve.riemannRochSpace).
P2MDUP = {'Def_AlgebraicCurve_Repartitions'}

PORTED = json.load(open(PORTS_JSON, encoding='utf-8')) if os.path.exists(PORTS_JSON) else {}
INST = re.compile(rb"((?<![\w'])inst[\w']*)_definitions\b")
INST_NOTE = b' -- PORT: anonymous instance names follow the module root (Definitions -> Vendor)'

def walk(root):
    out = []
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith('.lean'): out.append(os.path.relpath(os.path.join(d, f), root))
    return out
files = sorted(walk(SRC)); where = {p: SRC for p in files}
extra = sorted(walk(EXTRA)) if EXTRA else []
for p in extra:
    if p in where: assert os.path.getsize(os.path.join(SRC, p)) == 0, ('extra file shadows a non-empty one', p)
    where[p] = EXTRA
assert all(os.path.getsize(os.path.join(where[p], p)) > 0 for p in where), [p for p in where if os.path.getsize(os.path.join(where[p], p)) == 0]
assert all(p.startswith(('Definitions/Def_', 'Theorems/Thm_', 'P2M/Sol/S_')) or p == 'P2M/Util.lean' for p in files), \
    [p for p in files if not p.startswith(('Definitions/', 'Theorems/', 'P2M/'))]
assert open(os.path.join(SRC, 'P2M/Util.lean'), 'rb').read() == open(os.path.join(REPO, 'P2M/Util.lean'), 'rb').read(), \
    'P2M/Util.lean differs from ours'
if os.path.exists(MANIFEST):   # "<line count> <relative path>" per file
    man = dict((p, int(n)) for n, p in (l.split() for l in open(MANIFEST, encoding='utf-8') if l.strip()))
    assert set(man) == set(files), ('manifest and folder differ', set(man) ^ set(files))
    for p in files:
        assert open(os.path.join(SRC, p), 'rb').read().count(b'\n') == man[p], ('line count differs from manifest', p)
files = sorted(where)
for p in files:   # every import of the closure resolves inside it (or is Mathlib / Lean / P2M.Util)
    for m in re.findall(rb'^import (\S+)', open(os.path.join(where[p], p), 'rb').read(), flags=re.M):
        m = m.decode()
        if m.startswith(('Mathlib', 'Lean')) or m == 'P2M.Util': continue
        assert m.replace('.', '/') + '.lean' in where, ('import outside the closure', p, m)
for b in DUP:
    assert os.path.exists(os.path.join(REPO, 'Definitions', b + '.lean')), ('bundle missing', b)
for b in P2MDUP:
    assert os.path.exists(os.path.join(REPO, 'Vendor', 'P2M', 'Definitions', b + '.lean')), ('Vendor/P2M copy missing', b)

IMP = re.compile(rb'^import (Definitions|Theorems|P2M\.Sol)\.(\S+)(.*)$')
def rewrite(t):
    out = []; header = True; depth = 0; n = 0
    for ln in t.splitlines(keepends=True):
        s = ln.strip()
        if header:
            if depth or s.startswith(b'/-'):
                depth += s.count(b'/-') - s.count(b'-/'); depth = max(depth, 0)
            elif s == b'' or s.startswith(b'--'): pass
            elif s.startswith(b'import '):
                m = IMP.match(ln.rstrip(b'\r\n'))
                if m:
                    kind, rest, tail = m.group(1), m.group(2), m.group(3)
                    if kind == b'Definitions' and rest.decode() in P2MDUP:
                        ln = b'import Vendor.P2M.Definitions.' + rest + tail + ln[len(ln.rstrip(b'\r\n')):]; n += 1
                    elif not (kind == b'Definitions' and rest.decode() in DUP):
                        ln = b'import Vendor.FLT.' + kind + b'.' + rest + tail + ln[len(ln.rstrip(b'\r\n')):]; n += 1
            else: header = False
        out.append(ln)
    return b''.join(out), n

def inst_rule(t):
    out = []; k = 0
    for ln in t.splitlines(keepends=True):
        if INST.search(ln):
            assert ln.startswith(b'attribute [-instance] '), ln[:80]
            body = ln.rstrip(b'\r\n'); ln = INST.sub(rb'\1_vendor', body) + INST_NOTE + ln[len(body):]; k += 1
        out.append(ln)
    return b''.join(out), k

def generate(p):
    t, n = rewrite(open(os.path.join(where[p], p), 'rb').read())
    t, k = inst_rule(t)
    return t, n, k

dst = os.path.join(REPO, 'Vendor', 'FLT')
todo = [p for p in files if p != 'P2M/Util.lean' and not (p.startswith('Definitions/') and p[len('Definitions/'):-5] in DUP | P2MDUP)]
skipped = [p for p in files if p.startswith('Definitions/') and p[len('Definitions/'):-5] in DUP | P2MDUP]

def hunks(a, b):   # minimal [old, new] pairs turning a into b, each old block unique in a (context lines added until it is)
    A = a.splitlines(keepends=True); B = b.splitlines(keepends=True); out = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, A, B, autojunk=False).get_opcodes():
        if tag == 'equal': continue
        c = 0
        while True:
            lo, hi = max(0, i1 - c), min(len(A), i2 + c)
            old = ''.join(A[lo:hi])
            if old and a.count(old) == 1: break
            c += 1
        out.append([old, ''.join(A[lo:i1]) + ''.join(B[j1:j2]) + ''.join(A[i2:hi])])
    return out

if RECORD:
    rec = {}
    for p in todo:
        q = os.path.join(dst, p); g = generate(p)[0].decode('utf-8'); cur = open(q, encoding='utf-8').read()
        if cur != g:
            assert '-- PORT:' in cur, ('hand fix without a -- PORT: mark', p)
            rec[p] = hunks(g, cur)
    json.dump(rec, open(PORTS_JSON, 'w', encoding='utf-8'), indent=1, ensure_ascii=False); open(PORTS_JSON, 'a').write('\n')
    print(f'recorded hand fixes in {len(rec)} file(s) -> scripts/pipeline/vendor_flt_ports.json'); PORTED = rec

if os.path.exists(dst) and not RECORD: shutil.rmtree(dst)
rewired = insts = fixed = 0
for p in todo:
    t, n, k = generate(p); rewired += n; insts += k
    for old, new in PORTED.get(p, []):
        assert t.count(old.encode()) == 1, ('recorded fix does not apply once', p, old[:120]); t = t.replace(old.encode(), new.encode()); fixed += 1
    q = os.path.join(dst, p)
    if RECORD: assert open(q, 'rb').read() == t, ('recorded fixes do not reproduce the tree', p); continue
    os.makedirs(os.path.dirname(q), exist_ok=True); open(q, 'wb').write(t)
print(f'{len(todo)} files under Vendor/FLT ({len(extra)} from --extra; {rewired} import lines rewritten; rule INST on {insts} line(s); '
      f'{fixed} recorded hand fix(es) in {len(PORTED)} file(s)); not vendored (frozen bundles): {len(skipped)}')
for p in skipped: print('  =', p)
