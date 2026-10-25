#!/usr/bin/env python3
"""
audit_md.py — preflight audit of a write-up markdown before LaTeX conversion.

Reports, with no changes made:
  - inline code-span census, split into maths / path / identifier classes
  - the full non-ASCII character inventory with counts
  - table geometry (columns, widest cell, overflow risk)
  - structural defects: unbalanced backticks / bold, stray artifacts, doubled rules
  - heading inventory with the manual section numbers

Usage: python3 audit_md.py FILE.md
"""

import re
import sys
import unicodedata
from collections import Counter

# A code span is classified as a PATH if it looks like a file/dir reference,
# as CODE if it is a bare code identifier, else as MATHS.
PATH_RE = re.compile(r'(^|/)[\w.\-]+\.(sage|py|gp|lean|md|txt|tex|json)$|/')
CODE_RE = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*\([^)]*\)$|^[a-z_]+\.[a-z_]+')
MATH_HINT = re.compile(r'[=+\-−×·/^_{}<>≤≥≠≈≡∈→↦∼⊂⊕⊗∏∑Σ√∂∫±∓]|[α-ωΑ-Ω]|[ℚℤℝℂℕ𝔽𝕆𝕀ℍℓ]|[⁰-⁹ⁿ⁻ᵀ]|[₀-₉]')


def classify(span: str) -> str:
    s = span.strip()
    if PATH_RE.search(s) and not MATH_HINT.search(s):
        return 'path'
    if MATH_HINT.search(s):
        return 'maths'
    if CODE_RE.match(s):
        return 'code'
    return 'other'


def main(path):
    raw = open(path, encoding='utf-8').read()
    lines = raw.split('\n')
    print(f"FILE {path}")
    print(f"  {len(lines)} lines, {len(raw)} chars\n")

    # ---- code spans ----
    spans = re.findall(r'`([^`\n]+)`', raw)
    cls = Counter(classify(s) for s in spans)
    print(f"== INLINE CODE SPANS: {len(spans)} ==")
    for k, v in cls.most_common():
        print(f"  {k:8s} {v:5d}  ({100*v/len(spans):.1f}%)")
    print("  examples of each class:")
    seen = set()
    for s in spans:
        c = classify(s)
        if c not in seen:
            seen.add(c)
            print(f"    [{c}] `{s[:90]}`")
    print()

    # ---- non-ASCII inventory ----
    nonascii = Counter(ch for ch in raw if ord(ch) > 127)
    print(f"== NON-ASCII CHARACTERS: {len(nonascii)} distinct, {sum(nonascii.values())} total ==")
    for ch, n in sorted(nonascii.items(), key=lambda kv: -kv[1]):
        try:
            name = unicodedata.name(ch)
        except ValueError:
            name = '<unnamed>'
        print(f"  U+{ord(ch):04X} {ch!r:>8s} {n:6d}  {name}")
    print()

    # ---- tables ----
    print("== TABLES ==")
    tbl, cur, start = [], [], 0
    for i, ln in enumerate(lines):
        if ln.startswith('|'):
            if not cur:
                start = i + 1
            cur.append(ln)
        elif cur:
            tbl.append((start, cur))
            cur = []
    if cur:
        tbl.append((start, cur))
    for start, rows in tbl:
        ncol = rows[0].count('|') - 1
        widest = max(len(c.strip()) for r in rows for c in r.split('|')[1:-1])
        total = max(sum(len(c.strip()) for c in r.split('|')[1:-1]) for r in rows)
        risk = 'WIDE' if (ncol >= 7 or total > 150) else 'ok'
        print(f"  line {start:5d}  cols={ncol:2d}  rows={len(rows):3d}  widest cell={widest:4d}  row chars={total:4d}  {risk}")
    print(f"  {len(tbl)} tables total\n")

    # ---- structural defects ----
    print("== STRUCTURAL DEFECTS ==")
    defects = 0
    for i, ln in enumerate(lines, 1):
        if ln.count('`') % 2:
            print(f"  line {i}: ODD number of backticks ({ln.count('`')})")
            defects += 1
        if ln.count('**') % 2:
            print(f"  line {i}: ODD number of ** ({ln.count('**')})")
            defects += 1
        if re.search(r'\\[0-9]', ln):
            print(f"  line {i}: stray backreference artifact: ...{ln[max(0,ln.find(chr(92))-60):ln.find(chr(92))+40]}...")
            defects += 1
    for i in range(len(lines) - 1):
        if lines[i].strip() == '---' and lines[i+1].strip() == '---':
            print(f"  line {i+1}-{i+2}: doubled horizontal rule")
            defects += 1
    print(f"  {defects} defects\n")

    # ---- headings ----
    print("== HEADINGS ==")
    for i, ln in enumerate(lines, 1):
        if re.match(r'^#{1,4} ', ln):
            print(f"  {i:5d}  {ln[:110]}")
    print()

    # ---- tier markers ----
    tiers = Counter(re.findall(r'\*\*\[([TCIopen, ;/]+?)\]\*\*', raw))
    print(f"== TIER MARKERS: {sum(tiers.values())} total, {len(tiers)} distinct forms ==")
    for k, v in tiers.most_common(15):
        print(f"  {v:4d}  **[{k}]**")


if __name__ == '__main__':
    main(sys.argv[1])
