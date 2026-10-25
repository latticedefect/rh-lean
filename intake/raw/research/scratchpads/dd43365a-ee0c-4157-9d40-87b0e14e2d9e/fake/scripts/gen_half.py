#!/usr/bin/env python3
"""Generate OpenAI's chain at the boundary θ = ½ under OAI/Bridge/HalfChain/ (copied from gen_photon_high.py).

Input: the KEEP/ALL listing printed by scripts/GeometryDirty.lean (declarations under `fixed_high_bound` whose
statement carries OpenAI's geometry, the private helpers they use, and every source declaration of those modules).

Each mirrored module keeps the original's commands (namespaces, opens, variables, notation, instances) and only the
listed declarations. Geometry-carrying declarations get a `_photon` suffix (so they sit next to the originals, and every
other name still resolves to OpenAI's declaration); the geometry constants are replaced:
  l_x 17/48 → 137/400, l_y 5747/12000 → 201/400, M 9997/12000 → 169/200, slot sum 1/6 → 31/200 (only where it is
  the slot sum), c −11/16 → −52/75, θ 41999/48000 → 41500/48000, θ + c 8999/48000 → 8220/48000,
  1 − θ 6001/48000 → 6500/48000, l_x/2 17/96 → 137/800.
Usage: gen_photon_high.py <listing> [--dry]
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib
CFG_NAME = os.environ.get('BOUNDARY_CFG', 'half_patches')
cfg = importlib.import_module(CFG_NAME)
PATCHES, SKIP, SORRY = cfg.PATCHES, cfg.SKIP, cfg.SORRY
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC_PREFIX = 'OAI.NumberTheory.DirichletL.'
DST_PREFIX = cfg.DST_PREFIX
SUFFIX = cfg.SUFFIX

# θ = 41999/48000 → 1/2 (OpenAI's lengths, offset c = −11/16 and dmax are kept; dmax uses are restored in
# half_patches.py); OpenAI's Δ range `Δ ≤ 6001/48000` is kept (the descent supplies `β − ½ ≤ 6001/48000`).
LITS = cfg.LITS
SLOT_RULES = []


def mod_path(mod):
    return os.path.join(ROOT, mod.replace('.', '/') + '.lean')


def dst_mod(mod):
    rel = mod[len(SRC_PREFIX):] if mod.startswith(SRC_PREFIX) else mod[len('OAI.'):]
    return DST_PREFIX + rel


def imports_of(mod, cache={}):
    if mod not in cache:
        p = mod_path(mod)
        cache[mod] = [l.split()[1] for l in open(p) if l.startswith('import ')] if os.path.exists(p) else []
    return cache[mod]


def closure(mod):
    seen, stack = set(), [mod]
    while stack:
        m = stack.pop()
        for i in imports_of(m):
            if (i.startswith('OAI.NumberTheory.') or i.startswith('OAI.Bridge.')) and i not in seen:
                seen.add(i); stack.append(i)
    return seen


def doc_start(lines, s):
    """Extend a declaration start (0-based) upward over an attached doc comment / attributes."""
    i = s - 1
    if i >= 0 and lines[i].rstrip().endswith('-/'):
        j = i
        while j >= 0 and '/--' not in lines[j] and '/-!' not in lines[j]:
            j -= 1
        if j >= 0 and '/--' in lines[j]:
            return j
    return s


def sorry_failing(out):
    """Replace the proof of each declaration named in SORRY by `sorry`, with a docstring naming it an open input."""
    lines = out.split('\n')
    for name, why in SORRY.items():
        pat = re.compile(r'^(\s*)(?:private |protected )?(theorem|lemma)\s+' + re.escape(name) + r'(?![\w\'])')
        for i, l in enumerate(lines):
            mo = pat.match(l)
            if not mo:
                continue
            ind = mo.group(1)
            # the declaration ends at the next top-level command
            j = i + 1
            while j < len(lines) and not re.match(r'^(theorem|lemma|def|noncomputable|private|protected|instance|abbrev|structure|namespace|end|section|open|variable|@\[|/--|/-!|#|local|scoped|include|omit|set_option|notation|macro|example)\b', lines[j]):
                j += 1
            # the statement ends at the first line ending with `:= by` or `:=`
            k = i
            while k < j and not re.search(r':=\s*(by)?\s*$', lines[k]):
                k += 1
            if k == j:
                raise SystemExit(f'SORRY: no proof start for {name}')
            lines[k] = re.sub(r':=\s*(by)?\s*$', ':= by', lines[k])
            doc = f'{ind}/-- **Open input at θ = {cfg.THETA}** (proof fails at the boundary {cfg.THETA}): {why} -/'
            if i > 0 and lines[i - 1].rstrip().endswith('-/'):
                doc = None
            lines[k + 1:j] = [ind + '  sorry', '']
            if doc:
                lines.insert(i, doc)
            break
        else:
            pass
    return '\n'.join(lines)


def main():
    listing, dry = sys.argv[1], '--dry' in sys.argv
    keep, allr = defaultdict(list), defaultdict(list)
    for l in open(listing):
        f = l.split()
        if f and f[0] == 'KEEP':
            keep[f[1]].append((f[2], f[3] == 'true', f[4] == 'true', int(f[5]), int(f[6])))
        elif f and f[0] == 'ALL':
            allr[f[1]].append((f[2], int(f[3]), int(f[4])))
    dirty_full = {n for ks in keep.values() for n, d, pr, _, _ in ks if d and not pr}
    full_by_short = defaultdict(list)
    for n in dirty_full:
        ns = n.rsplit('.', 1)[0]
        if ns in dirty_full:      # a method of a renamed structure: dot notation finds it through the structure
            continue
        full_by_short[n.split('.')[-1]].append(n)
    renamed = set(full_by_short)
    rename_re = re.compile(r"(?<![\w'])((?:[\w']+\.)*)(" +
                           '|'.join(sorted(map(re.escape, renamed), key=len, reverse=True)) + r")(?![\w'!?])")

    def rename(mo):
        pre, short = mo.group(1), mo.group(2)
        p = pre[:-1]
        ok = (p == '' or not p[0].isupper() or
              any(f.endswith('.' + p + '.' + short) or f == p + '.' + short for f in full_by_short[short]))
        return pre + short + ('_' + SUFFIX if ok else '')
    lit_res = [(re.compile(r'(?<![\d.])' + a + r'\s*/\s*' + b + r'(?![\d.])'), r) for a, b, r in LITS]
    mods = sorted(keep)
    used = set()
    for m in mods:
        lines = open(mod_path(m)).read().split('\n')
        keepnames = {k[0] for k in keep[m] if k[0] not in SKIP}
        drop = [False] * len(lines)
        for n, s, e in allr[m]:
            if n in keepnames:
                continue
            s0 = s - 1
            if re.match(r'\s*(@\[.*\]\s*)?(private |protected |noncomputable |local |scoped )*instance\b', lines[s0]):
                continue
            if re.match(r'\s*(local |scoped )?(notation|infixl?|infixr|prefix|postfix|macro|syntax|macro_rules|elab)\b',
                        lines[s0]):
                continue
            s0 = doc_start(lines, s0)
            while s0 > 0 and re.match(r'\s*(include|open|set_option|omit)\b.*\bin\s*$', lines[s0 - 1]):
                s0 -= 1
            for i in range(s0, e):
                drop[i] = True
        body = [l for i, l in enumerate(lines) if not drop[i] and not l.startswith('import ')
                and not l.startswith('#print') and not l.startswith('#check') and not l.startswith('#eval')]
        text = '\n'.join(body)
        # anonymous instances get a name (an auto name would clash with the original's)
        k = [0]
        def name_inst(mo):
            k[0] += 1
            return f'{mo.group(1)} {SUFFIX}Inst{m.split(".")[-1]}{k[0]} :'
        text = re.sub(r'((?:local |scoped )?instance)\s*:', name_inst, text)
        # instances with binders and no name get a name too (their auto names clash with other copies')
        def name_inst_binder(mo):
            k[0] += 1
            return f'{mo.group(1)} {SUFFIX}Inst{m.split(".")[-1]}{k[0]} {mo.group(2)}'
        text = re.sub(r'(?m)^((?:local |scoped )?instance)\s+([\{\(\[])', name_inst_binder, text)
        text = rename_re.sub(rename, text)
        for r, rep in lit_res:
            text = r.sub(rep, text)
        for r, rep in SLOT_RULES:
            text = r.sub(rep, text)
        out_rel = dst_mod(m)[len(DST_PREFIX):].replace('.', '/')
        cl = closure(m)
        imps = [m] + sorted(dst_mod(x) for x in cl if x in keep)
        out = '\n'.join(f'import {i}' for i in imps) + '\n\n'
        out += f'/-! Boundary copy of `{m}` at θ = {cfg.THETA} (generated by `scripts/gen_half.py`, config ' \
               f'`{CFG_NAME}`). -/\n\n' + text.lstrip('\n')
        out = sorry_failing(out)
        for pm, old, new in PATCHES:
            if pm is None or pm == out_rel:
                if isinstance(old, re.Pattern):
                    out, n = old.subn(new, out)
                    if n: used.add((pm, old))
                elif old in out:
                    out = out.replace(old, new); used.add((pm, old))
        # `<m`, `≤m`, `<r`, … are Mathlib matroid notations: keep comparisons from lexing into them
        if not os.environ.get('NOSPACE'): out = re.sub(r'([<≤>≥])(?=[A-Za-z])', r'\1 ', out)
        dst = mod_path(dst_mod(m))
        if dry:
            print(dst, len(text.split('\n')))
            continue
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        open(dst, 'w').write(out)
    print(len(mods), 'modules;', len(renamed), 'renamed names')
    for pm, old, new in PATCHES:
        if (pm, old) not in used:
            print('UNUSED PATCH', pm, repr(old.pattern[:60] if isinstance(old, re.Pattern) else old[:60]))
    if dry:
        print(sorted(renamed))


main()
