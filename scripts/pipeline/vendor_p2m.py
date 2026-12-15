#!/usr/bin/env python3
# scripts/pipeline/vendor_p2m.py — vendor platform-verified Prove2me sources as library code (2026-11-02). Sibling of vendor_flt.py.
#
#   /usr/bin/python3 -I scripts/pipeline/vendor_p2m.py <fetch-dir> [--record]
#
# <fetch-dir> is intake/raw/prove2me_fetch (fetched 2026-11-02 from prove2.me at Mathlib 0df444a = our pin): per-namespace
# folders <Ns>/{Theorems/Thm_<key>.lean, Solutions/Sol_<key>.lean, Definitions/Def_<name>.lean}, MANIFEST_DEPS.tsv (ids,
# authors, status, scan flags). The folder is read as data only (nothing in it is run). Layout, in the style of vendor_flt.py:
#   Vendor/P2M/Definitions/Def_<name>.lean   module Vendor.P2M.Definitions.Def_<name>
#   Vendor/P2M/Theorems/Thm_<key>.lean       module Vendor.P2M.Theorems.Thm_<key>   (PROVED: the platform statement, its
#                                            `sorry` replaced by `p2m_exact_reverting @_root_.P2MW.S_<ns>.solution`)
#   Vendor/P2M/Sol/S_<key>.lean              module Vendor.P2M.Sol.S_<key>          (the accepted solution)
#   Vendor/P2M/Util.lean                     the one command of the platform's Def_P2M_Util that P2M/Util.lean lacks
# Names and namespaces are the platform's (ConnesRZ.explicit_formula stays ConnesRZ.explicit_formula); Vendor.FLT and Vendor.P2M
# do not collide as module names. What is selected: every Proved theorem of the namespaces in RESEARCH plus the headline
# theorems in HEAD, and the complete import closure of those (Theorem -> its Solution -> the Theorems/Definitions it imports).
# NOT selected: Open statements (3, DeBruijnNewman; two of them declare `axiom Phi` / `axiom H` in their preamble) and the
# 2255 files of the crawl that no selected theorem imports (AlgebraicGeometry, most of AlgebraicCurve, ...): see the unit plan.
#
# Only these changes are made to a file, each marked or listed here:
#   * import lines: `import Definitions.<X>` -> `import Vendor.P2M.Definitions.<X>`, `import Theorems.<X>` ->
#     `import Vendor.P2M.Theorems.<X>`; `import Definitions.Def_P2M_Util` -> `import Vendor.P2M.Util`; Mathlib/Lean imports kept;
#   * DUP: a file that Anthropic FLT's closure already vendors under Vendor/FLT (24 Definitions, 42 Theorems with their Solutions:
#     the platform copies of the same transplant) is not vendored again; its importers import the Vendor.FLT module. A
#     Definitions file whose content is already frozen in this repository (Def_FLTPrelim_GaloisRep) is redirected to
#     `Definitions.<X>`. Each DUP is checked: Definitions equal after removing the platform's three `set_option` lines and
#     undoing vendor_flt_ports.json; Theorem statements equal as text;
#   * rule THM: the platform statement is closed by its solution: two imports (`P2M.Util`, `Vendor.P2M.Sol.S_<key>`) after the
#     import block and `sorry` -> `p2m_exact_reverting @_root_.P2MW.S_<ns>.solution` (the platform checks the same equality);
#   * rule WRAP (exceptions: the compile-driven list scripts/pipeline/vendor_p2m_wrap.json keeps a few raw solutions unwrapped, only
#     `theorem solution` renamed `_root_.P2MW.S_<key>.solution`): a raw platform solution (no `namespace P2MW.S_`) is laid under `namespace P2MW.S_<key>` right after its imports
#     (its helper lemmas are root-level and several solutions copy the same helper), and a declared `_root_.solution` becomes
#     `_root_.P2MW.S_<key>.solution`. FLT-transplant solutions are already wrapped by the platform and are kept as they are;
#   * rule SCAN: forbidden-scan.sh greps raw text, so the prose words `axiom` and `sorry` inside comments (96 occurrences in the
#     Zeta23 / Mertens / PNT docstrings: "none is a Lean axiom", "the sorry'd ...") are respelled `ax-iom` / `sor-ry`; code and
#     string literals are never touched, and the script asserts that no forbidden construct remains anywhere in the tree;
#   * scripts/pipeline/vendor_p2m_ports.json: {relative path: [[old, new], ...]}, minimal hand fixes, each `old` occurring once
#     in the rewritten text, each `new` carrying a `-- PORT:` comment (`--record` rebuilds the file from the hand-edited tree).
# Vendor/P2M/ is rewritten from scratch on each run (except with --record).
import csv, difflib, json, os, re, shutil, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.abspath(sys.argv[1])
RECORD = '--record' in sys.argv
PORTS_JSON = os.path.join(REPO, 'scripts/pipeline/vendor_p2m_ports.json')
FLT_PORTS = os.path.join(REPO, 'scripts/pipeline/vendor_flt_ports.json')
DST = os.path.join(REPO, 'Vendor', 'P2M')
PORTED = json.load(open(PORTS_JSON, encoding='utf-8')) if os.path.exists(PORTS_JSON) else {}
# raw solutions that are NOT laid under a namespace (rule WRAP exceptions, a compile-driven list in vendor_p2m_wrap.json
# {"nowrap": [keys]}). Every raw solution is laid under `namespace P2MW.S_<key>` (the platform's solutions are separate modules, their
# helpers and even a proof under the statement's own name would clash once a Theorem imports its Solution). A few files work in
# namespaces they share with the imported Definitions: dot notation on a root structure looks a field up in the structure's own
# namespace, which a wrapper hides. Those keep the platform's text and only `theorem solution` is renamed
# `_root_.P2MW.S_<key>.solution`; where such a file's helper clashes with another module the clash is fixed in
# vendor_p2m_ports.json (the copy is marked `private`, or the helper renamed).
NOWRAP = set(json.load(open(os.path.join(REPO, 'scripts/pipeline/vendor_p2m_wrap.json'), encoding='utf-8'))['nowrap']) \
    if os.path.exists(os.path.join(REPO, 'scripts/pipeline/vendor_p2m_wrap.json')) else set()

# namespaces (first component of the platform name) whose Proved theorems are all taken, and their prefix matches
RESEARCH = ('ConnesRZ', 'ConnesGreen', 'Zeta23', 'Bochner', 'DeBruijnNewman', 'ZLattice', 'Real', 'SchwartzMap', 'WeilConjectures',
            'WeilStepanov', 'ComplexNorms', 'SpherePacking', 'riemannZeta', 'riemannHypothesis')
# the headline theorems of unit 31 (their closures are in RESEARCH's closure; kept here so a typo fails loudly)
HEAD = '''ConnesRZ.explicit_formula ConnesRZ.explicit_formula_C2 ConnesRZ.spectral_weil_pair_hasSum ConnesRZ.spectral_star_square
ConnesRZ.weil_positivity_of_RH ConnesRZ.weil_positivity_implies_RH ConnesRZFrontier.weilPositive_iff_mathlib_RH
ConnesGreen.weilPositive_iff_all_full_covariance_bounds ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds
ConnesGreen.weil_re_ge_overlap_shift_energy ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget
ConnesGreen.positiveSupportRadius_positive Zeta23.WeilEF.EF_lit_zeta Zeta23.WeilEF.prime_side_line Zeta23.thmA1 Zeta23.thmA0
Zeta23.StirlingVert.digamma_stirling ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
Real.tsum_comp_add_intCast_eq_tsum_integral_mul_cexp SchwartzMap.latticePoissonSummationFormula Bochner.bochner_theorem
DeBruijnNewman.debruijn_newman_constant_nonneg DeBruijnNewman.H_entire_negative WeilConjectures.weil_conjectures_curves
WeilConjectures.rationality riemannZeta_neg_odd_ne_zero WeilConjectures.hasse_elliptic_curve'''.split()
# rule RENAME (2026-12-14, Tom: "Port it first"; unit 31 had left this closure out). Def_RiemannRoch_WeierstrassDedekind and
# Def_RiemannRoch_WeierstrassGenus (the riemann-roch-function-fields development) declare WeierstrassCurve.Affine.{yCoord,
# algebraMap_polynomial_injective, placeOfPoint, CoordinateRing.isDedekindDomain} with types different from the constants of the same
# names in Vendor/FLT (unit 18's Frobenius-Hecke closure: Def_WeierstrassCurve_FunctionFieldQuadratic, Def_WeierstrassCurve_GenusOnePic0,
# Thm_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain); the roots Vendor.lean and Theorems.lean import everything, so in every
# file that imports one of the two (directly or not: WeilConjectures.hasse_elliptic_curve and its Bridge theorems) these four
# identifiers, as whole identifiers, are respelled with the suffix `RR` (`W.yCoord K` -> `W.yCoordRR K`, `Chart.placeOfPoint` ->
# `Chart.placeOfPointRR`; `integralClosure.isDedekindDomain`, Mathlib's, is kept). Each such file says so in a first-line comment.
RENAME_ROOTS = {('D', 'RiemannRoch_WeierstrassDedekind'), ('D', 'RiemannRoch_WeierstrassGenus')}
RENAMES = [(r"(?<![\w'])yCoord(?![\w'!?])", 'yCoordRR'),
           (r"(?<![\w'])algebraMap_polynomial_injective(?![\w'!?])", 'algebraMap_polynomial_injectiveRR'),
           (r"(?<![\w'])placeOfPoint(?![\w'!?])", 'placeOfPointRR'),
           (r"(?<!integralClosure\.)(?<![\w'])isDedekindDomain(?![\w'!?])", 'isDedekindDomainRR')]
RENAME_NOTE = ('-- rule RENAME (scripts/pipeline/vendor_p2m.py): yCoord, algebraMap_polynomial_injective, placeOfPoint and '
               'CoordinateRing.isDedekindDomain of the riemann-roch-function-fields development carry the suffix RR here\n')
# FLT Definitions frozen in this repository as unit-17 bundles of the same content (see vendor_flt.py DUP)
OURS = {'Def_FLTPrelim_GaloisRep'}
MATHLIBISH = ('Mathlib', 'Lean', 'Batteries', 'Aesop', 'Std', 'Init', 'Qq', 'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient')

def rd(p): return open(p, 'rb').read()
rows = list(csv.DictReader(open(os.path.join(SRC, 'MANIFEST_DEPS.tsv'), encoding='utf-8'), delimiter='\t'))
thm = {r['lean_name']: r for r in rows if r['kind'] == 'theorem'}
for h in HEAD: assert h in thm and thm[h]['status'] == 'Proved', ('headline theorem not fetched / not Proved', h)

mods = {}   # ('T'|'S'|'D', key) -> relative path in SRC
for ns in sorted(os.listdir(SRC)):
    if ns.startswith('_') or not os.path.isdir(os.path.join(SRC, ns)): continue
    for sub, pre, kind in (('Theorems', 'Thm_', 'T'), ('Solutions', 'Sol_', 'S'), ('Definitions', 'Def_', 'D')):
        d = os.path.join(SRC, ns, sub)
        if not os.path.isdir(d): continue
        for f in sorted(os.listdir(d)):
            if f.endswith('.lean') and f.startswith(pre):
                assert (kind, f[len(pre):-5]) not in mods, f; mods[(kind, f[len(pre):-5])] = f'{ns}/{sub}/{f}'

def code_only(b):   # the file without comments and string literals (so that `axiom` in prose is not a declaration)
    t = b.decode('utf-8'); out = []; i = 0; n = len(t)
    while i < n:
        if t[i] == '"':
            i += 1
            while i < n and t[i] != '"': i += 2 if t[i] == '\\' else 1
            i += 1
        elif t.startswith('--', i):
            j = t.find('\n', i); i = n if j == -1 else j
        elif t.startswith('/-', i):
            d = 0
            while i < n:
                if t.startswith('/-', i): d += 1; i += 2
                elif t.startswith('-/', i):
                    d -= 1; i += 2
                    if d == 0: break
                else: i += 1
        else: out.append(t[i]); i += 1
    return ''.join(out)

def imports(rel): return [m.decode() for m in re.findall(rb'^import (\S+)', rd(os.path.join(SRC, rel)), flags=re.M)]
def node_of(m):
    if m.startswith('Theorems.Thm_'): return ('T', m[len('Theorems.Thm_'):])
    if m.startswith('Definitions.Def_'): return ('D', m[len('Definitions.Def_'):])
    return None
G = {}
for n, rel in mods.items():
    ds = []
    for i in imports(rel):
        if i.startswith(MATHLIBISH): continue
        d = node_of(i); assert d is not None, ('unresolvable import', rel, i)
        ds.append(d)
    if n[0] == 'T' and ('S', n[1]) in mods: ds.append(('S', n[1]))
    G[n] = ds
open_keys = {r['lean_name'].replace('.', '_') for r in rows if r['kind'] == 'theorem' and r['status'] != 'Proved'}
open_nodes = {('T', k) for k in open_keys}
seeds = [('T', r['lean_name'].replace('.', '_')) for r in rows if r['kind'] == 'theorem' and r['status'] == 'Proved'
         and r['statement_file'].split('/')[0].startswith(RESEARCH)] + [('T', h.replace('.', '_')) for h in HEAD]
rev = {}
for n_, ds_ in G.items():
    for d_ in ds_: rev.setdefault(d_, []).append(n_)
renamed = set(); st = list(RENAME_ROOTS)   # rule RENAME: the two Definitions and every file that imports them
while st:
    n = st.pop()
    if n in renamed: continue
    renamed.add(n); st.extend(rev.get(n, []))
sel = set(); st = list(seeds)
while st:
    n = st.pop()
    if n in sel: continue
    assert n in G, ('closure reaches a missing module', n)
    assert n not in open_nodes, ('a selected file depends on an Open statement', n)
    sel.add(n); st.extend(G[n])
for n in sel:   # no axiom preamble anywhere in the selection (the two Open DeBruijn preambles are excluded with their statements)
    t = rd(os.path.join(SRC, mods[n]))
    assert not re.search(r'(^|\s)axiom\s', code_only(t)), ('axiom declaration', mods[n])

# ---- DUP with Vendor/FLT and with this repository's frozen Definitions
FLT = os.path.join(REPO, 'Vendor', 'FLT')
flt_def = {f[:-5] for f in os.listdir(FLT + '/Definitions')}
flt_thm = {f[:-5] for f in os.listdir(FLT + '/Theorems')}
flt_sol = {f[:-5] for f in os.listdir(FLT + '/P2M/Sol')}
flt_ports = json.load(open(FLT_PORTS, encoding='utf-8'))
SETOPT = re.compile(rb'^set_option (maxHeartbeats 4000000|synthInstance\.maxHeartbeats 400000|backward\.isDefEq\.respectTransparency\.types false)\n', re.M)
FLTIMP = re.compile(rb'^import Vendor\.FLT\.(Definitions|Theorems|P2M\.Sol)\.', re.M)

def squash(b): return re.sub(rb'\s+', b' ', b).strip()
def undo_flt(name):   # Vendor/FLT file with vendor_flt_ports.json undone (import lines are dropped by the comparison)
    t = rd(f'{FLT}/Definitions/{name}.lean').decode('utf-8')
    for old, new in flt_ports.get(f'Definitions/{name}.lean', []):
        assert t.count(new) == 1; t = t.replace(new, old)
    return t.encode()
def stmt_of(t):
    m = re.search(rb'^(theorem|lemma)\s', t, flags=re.M); j = t.index(b':= by', m.start())
    return squash(t[m.start():j])

dup_def = {}; dup_thm = {}
for (k, key) in sorted(sel):
    if k == 'D':
        nm = 'Def_' + key
        if nm in OURS: dup_def[key] = 'Definitions.' + nm; continue
        if nm in flt_def:
            a = rd(os.path.join(SRC, mods[(k, key)])); b = undo_flt(nm)
            # compare declaration text only: drop import lines, set_option lines and -- PORT comment tails
            strip = lambda x: squash(re.sub(rb' -- PORT:[^\n]*', b'', re.sub(rb'^import [^\n]*\n', b'', SETOPT.sub(b'', x), flags=re.M)))
            assert strip(a) == strip(b), ('Definitions DUP differs from Vendor/FLT beyond set_option / ports', nm)
            dup_def[key] = 'Vendor.FLT.Definitions.' + nm
    if k == 'T' and key.startswith('P2M_Dup_') and 'Thm_' + key[8:] in flt_thm:   # platform copy of an FLT theorem under a P2M.Dup name
        fk = key[8:]
        assert 'S_' + fk in flt_sol, key
        assert stmt_of(rd(os.path.join(SRC, mods[(k, key)]))) == stmt_of(rd(f'{FLT}/Theorems/Thm_{fk}.lean')), ('P2M_Dup statement differs from FLT', key)
        dup_thm[key] = 'Vendor.FLT.Theorems.Thm_' + fk; continue
    if k == 'T' and 'Thm_' + key in flt_thm:
        assert 'S_' + key in flt_sol, key
        assert stmt_of(rd(os.path.join(SRC, mods[(k, key)]))) == stmt_of(rd(f'{FLT}/Theorems/Thm_{key}.lean')), ('statement differs from FLT', key)
        dup_thm[key] = 'Vendor.FLT.Theorems.Thm_' + key
UTIL = ('D', 'P2M_Util')
assert UTIL in sel

# Def_P2M_Util = our P2M/Util.lean + three set_option lines + one command (p2m_attr_erase): asserted, and the command extracted
ut = rd(os.path.join(SRC, mods[UTIL])).decode('utf-8'); our = rd(os.path.join(REPO, 'P2M/Util.lean')).decode('utf-8')
i = ut.index('open Lean Elab Command in\n/-- Tolerant attribute erasure')
cmd = ut[i:]; rest = ut[:i]
rest = re.sub(r'^set_option [^\n]*\n', '', rest, flags=re.M).replace('import Lean\n\n', 'import Lean\n', 1)
assert squash(rest.encode()) == squash(our.encode()), 'platform Def_P2M_Util is not our P2M/Util.lean plus p2m_attr_erase'
UTIL_TEXT = ('-- GENERATED by scripts/pipeline/vendor_p2m.py from Prove2me Definitions/Def_P2M_Util: the one command of the platform\'s copy of\n'
             '-- P2M/Util.lean that ours lacks (the rest of that file is byte-equal modulo three set_option lines, asserted by the script).\n'
             'import P2M.Util\n\n' + cmd.rstrip('\n') + '\n').encode('utf-8')

# ---- rewriting
IMP = re.compile(rb'^import (Definitions|Theorems)\.(\S+)(.*)$')
def new_mod(kind, rest):
    key = rest.decode()
    if kind == b'Definitions':
        if key == 'Def_P2M_Util': return 'Vendor.P2M.Util'
        if key[4:] in dup_def: return dup_def[key[4:]]
        return 'Vendor.P2M.Definitions.' + key
    if key[4:] in dup_thm: return dup_thm[key[4:]]
    return 'Vendor.P2M.Theorems.' + key

def split_header(t):   # (index after the last header import line, [(start,end) of import lines]); header = imports/comments/blank
    pos = 0; last = 0; depth = 0; lines = t.splitlines(keepends=True)
    imps = []
    for ln in lines:
        s = ln.strip()
        if depth or s.startswith(b'/-'):
            depth += s.count(b'/-') - s.count(b'-/'); depth = max(depth, 0)
        elif s == b'' or s.startswith(b'--'): pass
        elif s.startswith(b'import '): imps.append((pos, pos + len(ln))); last = pos + len(ln)
        else: break
        pos += len(ln)
    return last, imps

def rewrite_imports(t):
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
                    ln = b'import ' + new_mod(m.group(1), m.group(2)).encode() + m.group(3) + ln[len(ln.rstrip(b'\r\n')):]; n += 1
            else: header = False
        out.append(ln)
    return b''.join(out), n

def sol_namespace(key, t):
    m = re.search(rb'^namespace P2MW\.S_(\S+)', t, flags=re.M)
    return m.group(1).decode() if m else None

def gen_sol(key, t):
    t, n = rewrite_imports(t)
    ns = sol_namespace(key, t)
    if ns is not None: return t, ns
    last, imps = split_header(t)
    if key in NOWRAP:
        body = t[last:]
        body, k = re.subn(rb'^(\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma))\s+(?:_root_\.)?solution\b',
                          rb'-- rule WRAP (solution only; other lemmas private)\n\1 _root_.P2MW.S_' + key.encode() + b'.solution', body, flags=re.M)
        assert k == 1, ('solution declaration not found exactly once', key, k)
        # rule PRIV: the file's other lemma / theorem / def / abbrev become `private` (module-unique names; dot notation still finds
        # them inside the file), so that helpers copied into several solutions, or a proof under the statement's own name, cannot clash
        def priv(m):
            if re.search(rb'\b(private|protected)\b', m.group(0)) or re.match(rb'\s*(theorem|lemma)\s+_root_\.P2MW\.', m.group(0)[len(m.group(1)):]): return m.group(0)
            return m.group(1) + b'private ' + m.group(0)[len(m.group(1)):]
        body = re.sub(rb'^((?:@\[[^\]]*\]\s*)?)(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+(?!_root_\.P2MW\.)[^\n]*', priv, body, flags=re.M)
        return t[:last] + body, key
    body = t[last:]
    # root namespaces the raw file works in: `namespace N` lines and the prefixes of qualified declaration names. Inside the wrapper
    # these would resolve to P2MW.S_<key>.N, hiding the root declarations of the imported Definitions, so they are opened (absolute).
    nss = set()
    stack = []   # (kind, name): full namespace of every `namespace` line, nesting included
    for ln in body.decode('utf-8').split('\n'):
        m = re.match(r'^\s*namespace\s+(\S+)', ln)
        if m: stack.append(('ns', m.group(1))); nss.add('.'.join(x for k, x in stack if k == 'ns')); continue
        if re.match(r'^\s*(noncomputable\s+)?section\b', ln): stack.append(('sec', None)); continue
        if re.match(r'^\s*end\b', ln) and stack: stack.pop()
    for m in re.finditer(rb'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque)\s+([A-Za-z_][\w\'.]*)', body, flags=re.M):
        parts = m.group(1).decode().split('.')[:-1]
        if parts and parts[0] != '_root_': nss.add('.'.join(parts))
    allns = set()
    for n_ in nss:
        parts = n_.split('.')
        for i in range(1, len(parts) + 1): allns.add('.'.join(parts[:i]))
    allns.discard('P2MW')
    wrap = f'namespace P2MW.S_{key} -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)\n'
    if allns:
        wrap += 'p2m_open "' + ' '.join(sorted(allns)) + '" -- rule WRAP: the root namespaces the file works in stay open\n'
    wrap = wrap.encode()
    if not any(b'import P2M.Util' == x.strip() or b'import Vendor.P2M.Util' == x.strip() for x in [t[a:z] for a, z in imps]):
        t = t[:last] + b'import P2M.Util -- rule WRAP: p2m_open\n' + t[last:]; last += len(b'import P2M.Util -- rule WRAP: p2m_open\n')
    body = t[last:]
    body, k = re.subn(rb'^(\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma))\s+_root_\.solution\b',
                      rb'\1 _root_.P2MW.S_' + key.encode() + b'.solution', body, flags=re.M)
    return t[:last] + b'\n' + wrap + body, key

def gen_thm(key, t, solns):
    t, n = rewrite_imports(t)
    last, _ = split_header(t)
    assert len(re.findall(rb'\bsorry\b', t)) == 1, ('statement without exactly one sorry', key)
    extra = f'import P2M.Util\nimport Vendor.P2M.Sol.S_{key}\n'.encode()
    t = t[:last] + extra + t[last:]
    t = re.sub(rb'\bsorry\b', f'p2m_exact_reverting @_root_.P2MW.S_{solns}.solution'.encode(), t)
    return t

FORBID = re.compile(r'\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC|\bsorry\b')
def comment_ranges(t):   # (start, end) of `--` comments and nested `/- -/` comments; string literals skipped
    out = []; i = 0; n = len(t)
    while i < n:
        if t[i] == '"':
            i += 1
            while i < n and t[i] != '"': i += 2 if t[i] == '\\' else 1
            i += 1
        elif t.startswith('--', i): j = t.find('\n', i); j = n if j == -1 else j; out.append((i, j)); i = j
        elif t.startswith('/-', i):
            d = 0; j = i
            while j < n:
                if t.startswith('/-', j): d += 1; j += 2
                elif t.startswith('-/', j):
                    d -= 1; j += 2
                    if d == 0: break
                else: j += 1
            out.append((i, j)); i = j
        else: i += 1
    return out
def scan_rule(b):
    t = b.decode('utf-8'); out = []; last = 0
    for (a, z) in comment_ranges(t):
        seg = t[a:z]
        seg = re.sub(r'\baxiom\b', 'ax-iom', seg); seg = re.sub(r'\bsorry\b', 'sor-ry', seg)
        out.append(t[last:a]); out.append(seg); last = z
    out.append(t[last:])
    return ''.join(out).encode('utf-8')

def rename_rule(b):   # rule RENAME on code only: comments and string literals are kept as they are
    t = b.decode('utf-8'); out = []; last = 0; hits = 0
    for (a, z) in comment_ranges(t) + [(len(t), len(t))]:
        seg = t[last:a]
        for pat, new in RENAMES:
            seg, k = re.subn(pat, new, seg); hits += k
        out.append(seg); out.append(t[a:z]); last = z
    return ''.join(out).encode('utf-8'), hits

def generate(n):
    t = generate0(n)
    if n not in renamed: return t
    t, hits = rename_rule(t)
    return (RENAME_NOTE.encode('utf-8') + t) if hits else t

def generate0(n):
    k, key = n
    t = rd(os.path.join(SRC, mods[n]))
    if k == 'D': return scan_rule(rewrite_imports(t)[0])
    if k == 'S': return scan_rule(gen_sol(key, t)[0])
    s = gen_sol(key, rd(os.path.join(SRC, mods[('S', key)])))[1]
    return scan_rule(gen_thm(key, t, s))

def path_of(n):
    k, key = n
    return {'D': f'Definitions/Def_{key}.lean', 'T': f'Theorems/Thm_{key}.lean', 'S': f'Sol/S_{key}.lean'}[k]

todo = [n for n in sorted(sel) if n != UTIL and not (n[0] == 'D' and n[1] in dup_def)
        and not (n[0] in 'TS' and n[1] in dup_thm)]
# a Solution is only vendored with its Theorem (and vice versa)
assert all((('S', k) in todo) == (('T', k) in todo) for k in {x for t_, x in todo if t_ in 'TS'}), 'T/S mismatch'

def hunks(a, b):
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
    for n in todo:
        p = path_of(n); g = generate(n).decode('utf-8'); cur = open(f'{DST}/{p}', encoding='utf-8').read()
        if cur != g:
            assert '-- PORT:' in cur, ('hand fix without a -- PORT: mark', p)
            rec[p] = hunks(g, cur)
    json.dump(rec, open(PORTS_JSON, 'w', encoding='utf-8'), indent=1, ensure_ascii=False); open(PORTS_JSON, 'a').write('\n')
    print(f'recorded hand fixes in {len(rec)} file(s) -> scripts/pipeline/vendor_p2m_ports.json'); PORTED = rec

if os.path.exists(DST) and not RECORD: shutil.rmtree(DST)
fixed = 0; per = {}
for n in todo:
    p = path_of(n); t = generate(n)
    for old, new in PORTED.get(p, []):
        assert t.count(old.encode()) == 1, ('recorded fix does not apply once', p, old[:120]); t = t.replace(old.encode(), new.encode()); fixed += 1
    assert not FORBID.search(t.decode('utf-8')), ('forbidden construct after rewriting', p, FORBID.search(t.decode('utf-8')).group(0))
    q = f'{DST}/{p}'
    if RECORD: assert rd(q) == t, ('recorded fixes do not reproduce the tree', p); continue
    os.makedirs(os.path.dirname(q), exist_ok=True); open(q, 'wb').write(t)
    ns = mods[n].split('/')[0]; per.setdefault(ns, [0, 0, 0]); per[ns][{'D': 0, 'T': 1, 'S': 2}[n[0]]] += 1
if not RECORD:
    open(f'{DST}/Util.lean', 'wb').write(UTIL_TEXT)
print(f'{len(todo)} files under Vendor/P2M + Util.lean (selected {len(sel)}; DUP {len(dup_def)} Definitions + {len(dup_thm)} Theorems/Solutions; '
      f'{fixed} recorded hand fix(es) in {len(PORTED)} file(s))')
if not RECORD:
    print('namespace\tDefinitions\tTheorems\tSolutions')
    for ns, (a, b, c) in sorted(per.items()): print(f'{ns}\t{a}\t{b}\t{c}')
    print('DUP Definitions ->', {k: v for k, v in sorted(dup_def.items())})
    print('DUP Theorems (FLT):', len(dup_thm))
