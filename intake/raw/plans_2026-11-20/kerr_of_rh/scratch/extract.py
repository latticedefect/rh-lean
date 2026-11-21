"""Extract a theorem's docstring, binders and conclusion from a Lean source file (text only)."""
import re, sys, json

def find_decl(path, name):
    src = open(path, encoding='utf-8').read()
    m = re.search(r'(?m)^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma) ' + re.escape(name) + r'(?=[\s:({\[])', src)
    if not m:
        raise SystemExit(f'not found: {name} in {path}')
    start = m.start()
    # docstring just before
    before = src[:start].rstrip()
    doc = ''
    if before.endswith('-/'):
        i = before.rfind('/--')
        if i >= 0:
            doc = before[i+3:-2].strip()
    # signature: from after name to ':=' at depth 0
    i = m.end()
    depth = 0
    j = i
    while j < len(src):
        c = src[j]
        if c in '([{⟨': depth += 1
        elif c in ')]}⟩': depth -= 1
        elif depth == 0 and src.startswith(':=', j):
            break
        j += 1
    sig = src[i:j]
    # split binders and conclusion at the first ':' at depth 0
    depth = 0
    k = 0
    while k < len(sig):
        c = sig[k]
        if c in '([{⟨': depth += 1
        elif c in ')]}⟩': depth -= 1
        elif depth == 0 and c == ':' and not sig.startswith(':=', k):
            break
        k += 1
    binders = ' '.join(sig[:k].split())
    concl = sig[k+1:]
    return doc, binders, concl

if __name__ == '__main__':
    path = sys.argv[1]
    for n in sys.argv[2:]:
        d, b, c = find_decl(path, n)
        print(f'### {n}\nDOC: {d}\nBINDERS: {b}\nCONCL: {" ".join(c.split())}\n')
