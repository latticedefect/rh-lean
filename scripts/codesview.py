#!/usr/bin/env python3
"""scripts/codesview.py — write dag/viewer/codes.html: the error-correcting codes of the sister project ym_gap, ported (Tom
2026-11-19: "take their golay hamming codes and stuff they have its very good").

Three sections of ym_gap's scripts/codeview.py (its §3, §4 and §10). The extended Hamming code [8, 4, 4] as the 16 rows named
Hamming of Moxness's appendix B (ym_gap's YMGap/E8Names.lean), the thesis's [7, 4, 3] on its Fano plane, a decoder, the 128
half-integer roots as the code and seven cosets, the 168 relabellings and the supports of ProjectedAreas. The thirty Fano planes
of the paper's eq. (16) and the 480 octonions of the table. The extended binary Golay code [24, 12, 8]: the ladder of the three
codes, the 12 × 12 matrix X from the squares mod 11, the encoder, the weights against ym_gap's scratch_golay/weights.out, the 759
octads by the sixteen chunks of GolayCode.chunk0 … chunk15, and the relabelling sigma from the squares mod 23 (GolayQR.lean).

The data are read, when the script runs, from the copies in intake/raw/plans_2026-11-19/ym_gap_codes/ (never from ym_gap); each
copy's sha256 is checked against the table of that folder's NOTES.md, and the script stops if one differs. ym_gap's Lean names
are in neither dag/routes.jsonl nor dag/intake_graph.jsonl: each is shown with its statement as written in the copied source, a
badge saying it is a ym_gap statement not in rh-lean's DAG, and its line of the copied `#print axioms` output as written (or a
note that the copied files have none). rh-lean's own statements on the same codes carry their status from dag/routes.jsonl or
dag/intake_graph.jsonl through scripts/receiptlib.py. What the browser counts or draws is a picture of the definitions, not a
receipt and not a status. levels.html draws the codes along rh-lean's ladder (RM(1, m), the extended QR codes and their two
lattice sheets, the jitterbug's [I | J − A]); this page links there and does not repeat them.
No library: HTML, CSS and JS inline (scripts/receiptlib.py). Run from the repo root with /usr/bin/python3 (standard library only)."""
import hashlib, html, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as RL  # noqa: E402

P = RL.P
DATA_REL = 'intake/raw/plans_2026-11-19/ym_gap_codes'
DATA = P(*DATA_REL.split('/'))
AXFILES = ['scratch_e8_appendix/axioms.out', 'scratch_golay/axioms.out', 'scratch_golay/axioms_qr.out', 'scratch_golay/axioms_octads.out']
NS_FILES = {'E8Names': ['YMGap/E8Names.lean'], 'ProjectedAreas': ['YMGap/ProjectedAreas.lean'],
            'GolayCode': ['YMGap/GolayCode.lean', 'YMGap/GolayOctads.lean'], 'GolayQR': ['YMGap/GolayQR.lean']}
YBADGE = '<span class="badge b-ym">ym_gap statement · not in rh-lean\'s DAG</span>'
esc = html.escape
USED_Y, USED_R = [], []


def src(rel):
    with open(os.path.join(DATA, *rel.split('/')), encoding='utf-8') as f:
        return f.read()


def check_copies():
    """The ym_gap commit named in NOTES.md, after checking every copied file against the sha256 the table there gives."""
    notes = src('NOTES.md')
    m = re.search(r'ym_gap commit\s+`([0-9a-f]{40})`', notes)
    if not m:
        sys.exit('codesview: no ym_gap commit in NOTES.md')
    rows = re.findall(r'^\| `([^`]+)` \| `[^`]+` \| `[0-9a-f]+` \| `([0-9a-f]{64})` \|$', notes, re.M)
    if len(rows) != 10:
        sys.exit(f'codesview: NOTES.md lists {len(rows)} files, expected 10')
    for rel, want in rows:
        with open(os.path.join(DATA, *rel.split('/')), 'rb') as f:
            got = hashlib.sha256(f.read()).hexdigest()
        if got != want:
            sys.exit(f'codesview: {rel} differs from the copy NOTES.md records ({got[:12]} ≠ {want[:12]})')
    return m.group(1), [r for r, _ in rows]


# ---- data from the copied Lean (ported from ym_gap's codeview.py) ---------------------------------------------------------
def lean_list(text, name):
    """The list literal of `def name … := [ … ]` in a Lean source, as JSON (integers and lists of them)."""
    m = re.search(r'^(?:noncomputable\s+)?def\s+' + re.escape(name) + r'\b[^\n]*?:=', text, re.M)
    if not m:
        sys.exit(f'codesview: no def {name}')
    i, depth = text.index('[', m.end()), 0
    for j in range(i, len(text)):
        if text[j] == '[':
            depth += 1
        elif text[j] == ']':
            depth -= 1
            if depth == 0:
                return json.loads(text[i:j + 1])
    sys.exit(f'codesview: unbalanced def {name}')


def lean_rows(text, names):
    """The generated `rows` of E8Names: [seq, bits, qbits, v, rt, ht, name indices, fpi, mask]."""
    blk = text.split('-- BEGIN GENERATED rows', 1)[1].split('-- END GENERATED rows', 1)[0]
    pat = re.compile(r'⟨(\d+), (\d+), (\d+), \[([^\]]*)\], \[([^\]]*)\], (\d+), \[([^\]]*)\], \[([^\]]*)\], \[([^\]]*)\]⟩')
    ints = lambda s: [int(x) for x in s.split(',') if x.strip()]
    idx = {n: k for k, n in enumerate(names)}
    out = []
    for m in pat.finditer(blk):
        nm = sorted({idx[x.strip()[1:]] for x in m.group(7).split(',') if x.strip()})
        out.append([int(m.group(1)), int(m.group(2)), int(m.group(3)), ints(m.group(4)), ints(m.group(5)),
                    int(m.group(6)), nm, ints(m.group(8)), ints(m.group(9))])
    return out


def lean_set(text, name):
    """The integers of the finset literal of `def name … := { … }` (`(1 : ZMod 11)` read as 1)."""
    m = re.search(r'^def\s+' + re.escape(name) + r'\b[^\n]*?:=\s*\{([^}]*)\}', text, re.M | re.S)
    if not m:
        sys.exit(f'codesview: no finset {name}')
    return [int(x) for x in re.findall(r'\d+', re.sub(r'\((\d+)\s*:\s*ZMod\s+\d+\)', r'\1', m.group(1)))]


def lean_sets(text, name):
    """The finset literals of `def name … := ![{ … }, { … }, …]`, as lists of integers."""
    m = re.search(r'^def\s+' + re.escape(name) + r'\b[^\n]*?:=\s*!\[(.*?)\]\s*$', text, re.M | re.S)
    if not m:
        sys.exit(f'codesview: no list of finsets {name}')
    return [[int(x) for x in re.findall(r'\d+', b)] for b in re.findall(r'\{([^}]*)\}', m.group(1))]


def doc_above(lines, i):
    """The docstring that ends on the line before line i, as written ([] when there is none)."""
    if i > 0 and lines[i - 1].rstrip().endswith('-/'):
        k = i - 1
        while k > 0 and not lines[k].lstrip().startswith('/--'):
            k -= 1
        return lines[k:i]
    return []


def src_def(rel, name):
    """The definition `def name` as written in the copied source `rel`, with its docstring: up to the next blank line."""
    lines = src(rel).split('\n')
    for i, l in enumerate(lines):
        if re.match(r'^(noncomputable\s+)?(def|abbrev)\s+' + re.escape(name) + r'\b', l):
            j = i
            while j < len(lines) and lines[j].strip():
                j += 1
            return '\n'.join(doc_above(lines, i) + lines[i:j])
    sys.exit(f'codesview: no definition {name} in {rel}')


def defbox(rel, names, title):
    body = '\n\n'.join(src_def(rel, n) for n in names)
    return (f'<div class="card lean"><h4>{esc(title)} (definitions, as written in ym_gap\'s <code>{esc(rel)}</code>, copied; '
            f'a definition has no status)</h4><pre class="cc">{esc(body)}</pre></div>')


def sig_end(text):
    """The position of the `:=` that ends a declaration's signature: the first one outside brackets."""
    depth = 0
    for p, ch in enumerate(text):
        if ch in '([{⟨':
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
        elif ch == ':' and depth == 0 and text.startswith(':=', p):
            return p
    return -1


def decl_parts(name):
    """(file, docstring lines, signature): the statement `Namespace.short` as written in the copied source, without its proof."""
    ns, short = name.split('.', 1)
    for rel in NS_FILES[ns]:
        lines = src(rel).split('\n')
        for i, l in enumerate(lines):
            m = re.match(r'^(theorem|lemma|structure)\s+' + re.escape(short) + r'(\s|$)', l)
            if not m:
                continue
            if m.group(1) == 'structure':
                j = i
                while j < len(lines) and lines[j].strip():
                    j += 1
                body = '\n'.join(lines[i:j])
            else:
                rest = '\n'.join(lines[i:])
                body = rest[:sig_end(rest)].rstrip()
            return rel, doc_above(lines, i), body
    sys.exit(f'codesview: no theorem {name} in the copied sources')


def decl(name):
    """(file, text): the statement with its docstring, as written, without its proof."""
    rel, doc, body = decl_parts(name)
    return rel, '\n'.join(doc + [body])


def concl_ints(name):
    """The integers written in the conclusion of a theorem of the copied source (its signature after `name :`), as written."""
    _, _, body = decl_parts(name)
    m = re.match(r'^(?:theorem|lemma)\s+\S+\s*:\s*(.*)$', body, re.S)
    if not m:
        sys.exit(f'codesview: {name} has binders before its colon; its numbers are not read')
    return [int(x) for x in re.findall(r'(?<![\w.])\d+', m.group(1))]


def axiom_lines():
    """ym_gap's `#print axioms` outputs, as written: full name -> [its lines, the file]."""
    out = {}
    for rel in AXFILES:
        cur = None
        for l in src(rel).split('\n'):
            m = re.match(r"^'([^']+)' (depends on axioms|does not depend)", l)
            if m:
                cur = m.group(1)
                out[cur] = [l, rel]
            elif cur and l.strip():
                out[cur][0] += '\n' + l
    return out


AX = {}


def ystmt(name):
    """A ym_gap name, inline: the name and its badge."""
    USED_Y.append(name)
    decl(name)
    return f'<span class="mono">{esc(name)}</span> {YBADGE}'


def ycard(names, title):
    """ym_gap statements: each with its badge, its statement (with its docstring) as written in the copied source and its
    copied axiom line."""
    out = []
    for n in names:
        USED_Y.append(n)
        rel, text = decl(n)
        ax = AX.get('YangMills.' + n)
        line = f'<div class="ctx"><span class="mono">{esc(n)}</span> {YBADGE}'
        line += f'<pre class="cc">{esc(text)}</pre>'
        line += (f'<div class="axl">#print axioms, as written in ym_gap\'s <code>{esc(ax[1])}</code> (copied):<pre class="cc">{esc(ax[0])}</pre></div>'
                 if ax else '<div class="axl">no recorded <code>#print axioms</code> output for this name in the copied files</div>')
        out.append(line + '</div>')
    files = sorted({f for n in names for f in [decl(n)[0]]})
    return (f'<div class="card lean"><h4>{esc(title)}</h4><p class="note" style="margin:0 0 6px">Statements as written in ym_gap\'s '
            f'{", ".join("<code>" + esc(f) + "</code>" for f in files)} (copied to <code>{DATA_REL}/</code>), without their proofs.</p>'
            + ''.join(out) + '</div>')


def rstmt(n):
    USED_R.append(n)
    Ld = RL.lean()
    if n in Ld['R'] or n in Ld['I']:
        return RL.stmt(n)
    return f'<span class="mono">{esc(n)}</span> <span class="badge v-inc">not in the Lean data</span>'


def rcard(names, title, say=None):
    """rh-lean's own statements, each with its status from dag/routes.jsonl or dag/intake_graph.jsonl and its conclusion as Lean prints it."""
    Ld, out = RL.lean(), []
    for n in names:
        r = Ld['R'].get(n) or Ld['I'].get(n)
        line = f'<div class="ctx">{rstmt(n)}'
        if say and n in say:
            line += f'<div class="say">{RL.inline(say[n])}</div>'
        if r is not None:
            hyps = ''.join(h + '\n' for h in r['hyps'])
            line += f'<pre class="cc">{esc(hyps + ("⊢ " if hyps else "") + r["concl"])}</pre>'
        out.append(line + '</div>')
    return f'<div class="card lean"><h4>{esc(title)}</h4>' + ''.join(out) + '</div>'


def module_doc(rel):
    """The module docstring of a copied Lean file cut at its `## ` headings, as written: [{plain, html}]."""
    m = re.search(r'/-!\s*\n(.*?)\n-/', src(rel), re.S)
    if not m:
        return []
    _head, *secs = re.split(r'^## ', m.group(1), flags=re.M)
    out = []
    for s in secs:
        h, _, body = s.partition('\n')
        out.append({'h': RL.inline(h.strip()), 'plain': h.strip(), 'html': RL.block(body)})
    return out


def doc_part(rel, starts, open_=False):
    for d in module_doc(rel):
        if d['plain'].startswith(starts):
            op = ' open' if open_ else ''
            return (f'<details class="wr"{op}><summary>ym_gap\'s <code>{esc(rel)}</code>, as written: {d["h"]}</summary>'
                    f'{d["html"]}</details>')
    sys.exit(f'codesview: no part "{starts}" in the docstring of {rel}')


STYLE = r'''
<style>
:root{--c1:#2a5bd7;--c2:#c2410c;--c3:#2f7d4f;--c4:#7c3aed;--c5:#b7791f;--c6:#0f766e}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){--c1:#7aa2ff;--c2:#ff9b6a;--c3:#6fcf97;--c4:#b794f6;--c5:#f2c35b;--c6:#5eead4}
}
:root[data-theme="dark"]{--c1:#7aa2ff;--c2:#ff9b6a;--c3:#6fcf97;--c4:#b794f6;--c5:#f2c35b;--c6:#5eead4}
h3{font-size:16px;margin:22px 0 6px;font-weight:650}
.chart{margin:0 0 14px} .grid2 .chart{margin:0} .grid2>.card,.grid2>.chart,.grid2>div{min-width:0}
.legend i{background:currentColor}
.src-note{border-left:3px solid var(--line);padding:2px 0 2px 12px;margin:0 0 12px;max-width:920px}
.card.lean h4{margin:0 0 6px;font-size:12px;color:var(--muted);letter-spacing:.03em;text-transform:uppercase}
.card.lean h4 code{text-transform:none;letter-spacing:0}
.say{color:var(--ink);font-size:13.5px;margin:1px 0 2px}
.b-ym{color:var(--muted);border-color:var(--line);border-style:dashed}
.axl{margin:0 0 8px;font-size:11.5px;color:var(--muted)}
.lnk{color:var(--accent);cursor:pointer}
details.wr p{max-width:none}
#selcard th{width:34%}
</style>
'''

SCRIPT = r'''
const C =k => 'var(--c' + k + ')';
const stat = (b, s) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`;
const gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a);
function frame(W, H, x0, x1, y0, y1, pad = 14){ const X = v => pad + (v - x0) / (x1 - x0) * (W - 2 * pad), Y = v => H - pad - (v - y0) / (y1 - y0) * (H - 2 * pad); return {X, Y, W, H}; }
const R = D.rows, NM = D.names;           // R[i] = [seq, bits, qbits, v (doubled), rt, ht, name indices, fpi, mask], from E8Names.rows
const sq = v => v.reduce((s, x) => s + x * x, 0);
const pop = b => { let c = 0; for (; b; b >>>= 1) c += b & 1; return c; };
const bin = (b, n = 8) => b.toString(2).padStart(n, '0');
const hex = m => m.toString(16).toUpperCase().padStart(2, '0');
const minus = s => String(s).replace(/-/g, '−');
const isRoot = r => sq(r[3]) === 8;
const isHalf = r => r[3].every(x => x === 1 || x === -1);
const kindOf = r => !isRoot(r) ? 'ortho' : isHalf(r) ? 'half' : 'd8';
const KIND = {half: ['half-integer root', C(1)], d8: ['root of D₈', C(3)], ortho: ['±eᵢ, not a root (8Ortho)', C(5)]};
const has = (r, k) => r[6].includes(k);
const HAM = NM.indexOf('Hamming'), IDE = NM.indexOf('Idempot');
const BYBITS = []; R.forEach((r, i) => { BYBITS[r[1]] = i; });
const halfS = x => minus(x % 2 === 0 ? String(x / 2) : (x < 0 ? '-' : '') + '½');
const vecS = v => '(' + v.map(halfS).join(', ') + ')';
const listS = v => '(' + v.map(minus).join(', ') + ')';
let SEL = 0, CW = 'Hamming', DEC = 0, FK = 11;

// ---- the selection: one row of appendix B
function setSel(i){ SEL = i; drawAll(); }
document.addEventListener('click', ev => { const el = ev.target.closest && ev.target.closest('[data-row]'); if (el) setSel(+el.getAttribute('data-row')); });
function rowTip(i){ const r = R[i]; return `row ${r[0]} · word ${bin(r[1])} · ${KIND[kindOf(r)][0]}<br>vector ${vecS(r[3])}` + (isRoot(r) ? `<br>root ${listS(r[4])}, height ${r[5]}` : ''); }
function drawSel(){ const r = R[SEL], k = kindOf(r), oct = r[7].map((f, j) => `plane ${f}, mask ${hex(r[8][j])} (${j ? 'not flipped' : 'flipped'})`).join('; ');
  $('selcard').innerHTML = `<h4 style="margin:0 0 6px">Selected: row ${r[0]} of appendix B</h4><div class="tbl" style="margin:0"><table><tbody>
<tr><th>word (Bn8), axes 0 … 7</th><td class="n">${bin(r[1])} &nbsp;(weight ${pop(r[1])})</td></tr>
<tr><th>vector of E₈</th><td class="n">${vecS(r[3])} &nbsp;— ${KIND[k][0]}</td></tr>
<tr><th>root, simple-root coordinates</th><td class="n">${isRoot(r) ? listS(r[4]) + ' &nbsp;height ' + r[5] + (r[4].every(x => x >= 0) ? ', positive' : ', negative') : 'none (not a root)'}</td></tr>
<tr><th>octonions (plane of eq. (16), sign mask)</th><td>${oct || 'none'}</td></tr>
<tr><th>named Hamming, named Idempot</th><td>${has(r, HAM) ? 'yes' : 'no'}, ${has(r, IDE) ? 'yes' : 'no'}</td></tr>
</tbody></table></div>`; }

// ---- 1 · the code (E8Names: thesisFano, rows; the browser's rowSpan, kernel, syndrome, cosets)
const pointWord = t => t.reduce((s, p) => s + (1 << p), 0);
const puncture0 = w => { let x = 0; for (let p = 0; p < 7; p++) if ((w >> (6 - p)) & 1) x |= 1 << p; return x; };
const rowSpan = L => L.map(pointWord).reduce((S, r) => [...new Set([...S, ...S.map(s => s ^ r)])], [0]);
const TCODE = rowSpan(D.thesisFano), TSET = new Set(TCODE);
const KER = [...Array(128).keys()].filter(x => D.thesisFano.every(t => pop(x & pointWord(t)) % 2 === 0));
const KB = []; KER.forEach(k => { const span = rowSpan(KB.map(b => [...Array(7).keys()].filter(p => (b >> p) & 1))); if (k && !span.includes(k)) KB.push(k); });
const COL = [...Array(7).keys()].map(q => KB.map(b => (b >> q) & 1).reduce((s, x, j) => s | (x << j), 0));
const syn = w => { const x = puncture0(w); return KB.map(b => pop(x & b) % 2).reduce((s, x2, j) => s | (x2 << j), 0); };
const codeWords = which => R.map((r, i) => [i, r]).filter(([i, r]) => has(r, which === 'Hamming' ? HAM : IDE));
const HW = codeWords('Hamming').map(([i, r]) => r[1]), HSET = new Set(HW);
function fanoLayout(L){ const STD = [[0, 3, 1], [1, 4, 2], [2, 5, 0], [0, 6, 4], [1, 6, 5], [2, 6, 3], [3, 4, 5]];
  const key = t => t.slice().sort((a, b) => a - b).join(','), LS = new Set(L.map(key)), p = [], used = Array(7).fill(false);
  const ok = () => STD.every(t => t.some(s => p[s] === undefined) || LS.has(key(t.map(s => p[s]))));
  const go = s => { if (s === 7) return true; for (let q = 0; q < 7; q++) if (!used[q]){ used[q] = true; p[s] = q; if (ok() && go(s + 1)) return true; used[q] = false; p[s] = undefined; } return false; };
  go(0); return {p, STD}; }
const STDPOS = [[0, 1], [-0.866, -0.5], [0.866, -0.5], [-0.433, 0.25], [0, -0.5], [0.433, 0.25], [0, 0]];
function drawFano(el, L, lab, on){ const {p, STD} = fanoLayout(L), F2 = frame(360, 330, -1.15, 1.15, -0.75, 1.2, 10); let s = '';
  STD.forEach((t, k) => { const col = C(k % 6 + 1);
    const tipL = 'line {' + t.map(x => lab(p[x])).sort().join(', ') + '}';
    if (k === 6) s += `<circle cx="${F2.X(0)}" cy="${F2.Y(0)}" r="${(F2.X(0.5) - F2.X(0)).toFixed(1)}" fill="none" stroke="${col}" stroke-width="2.2" data-tip="${esc(tipL)}"/>`;
    else { const a = STDPOS[t[0]], b = STDPOS[t[2]]; s += `<line x1="${F2.X(a[0])}" y1="${F2.Y(a[1])}" x2="${F2.X(b[0])}" y2="${F2.Y(b[1])}" stroke="${col}" stroke-width="2.2" data-tip="${esc(tipL)}"/>`; } });
  STDPOS.forEach((xy, sidx) => { const q = p[sidx], f = on && on.has(q);
    s += `<circle cx="${F2.X(xy[0])}" cy="${F2.Y(xy[1])}" r="13" fill="${f ? 'var(--ink)' : 'var(--panel)'}" stroke="var(--ink)" stroke-width="1.5"/><text x="${F2.X(xy[0])}" y="${F2.Y(xy[1]) + 4}" text-anchor="middle" style="fill:${f ? 'var(--bg)' : 'var(--ink)'};font-size:12px;font-weight:600">${esc(lab(q))}</text>`; });
  el.innerHTML = `<svg class="pic" viewBox="0 0 360 330">${s}</svg>`; }
function fanoRead(x){ const w = pop(x), lines = D.thesisFano.map(pointWord);
  if (w === 0) return 'no point'; if (w === 7) return 'every point';
  if (w === 3 && lines.includes(x)) return 'a line'; if (w === 4 && lines.includes(127 ^ x)) return 'the complement of a line';
  return w + ' points, not a line nor the complement of one'; }
function drawCode(){ const list = codeWords(CW), other = new Set(codeWords(CW === 'Hamming' ? 'Idempot' : 'Hamming').map(([i, r]) => r[1]));
  $('h4a').textContent = 'The sixteen words of the rows named ' + CW;
  $('t4').innerHTML = '<div class="tbl"><table><thead><tr><th>row</th><th>axes 0 … 7</th><th>weight</th><th>on the Fano plane</th><th>height</th><th>also ' + (CW === 'Hamming' ? 'Idempot' : 'Hamming') + '</th></tr></thead><tbody>'
    + list.map(([i, r]) => `<tr data-row="${i}" style="cursor:pointer${i === SEL ? ';background:var(--soft)' : ''}"><td class="n">${r[0]}</td><td class="n"><span style="background:var(--soft);padding:0 2px">${bin(r[1])[0]}</span>${bin(r[1]).slice(1)}</td><td class="n">${pop(r[1])}</td><td>${fanoRead(puncture0(r[1]))}</td><td class="n">${r[5]}</td><td>${other.has(r[1]) ? 'yes' : ''}</td></tr>`).join('') + '</tbody></table></div>';
  const x = puncture0(R[SEL][1]), on = new Set([...Array(7).keys()].filter(p => (x >> p) & 1));
  drawFano($('c4'), D.thesisFano, q => String(q), on);
  $('st4').innerHTML = stat(bin(R[SEL][1]), 'the selected word') + stat(fanoRead(x), 'its last seven digits (browser)') + stat(TSET.has(x) ? 'yes' : 'no', 'in the row span of thesisFano (browser)')
    + stat(HSET.has(R[SEL][1]) ? 'yes' : 'no', 'among the rows named Hamming');
  document.querySelectorAll('[data-cw]').forEach(b => b.classList.toggle('on', b.dataset.cw === CW));
}
document.querySelectorAll('[data-cw]').forEach(b => b.addEventListener('click', () => { CW = b.dataset.cw; drawCode(); }));
function drawDecoder(){
  $('dec').innerHTML = [...Array(8).keys()].map(a => { const on = (DEC >> (7 - a)) & 1; return `<button class="btn${on ? ' on' : ''}" data-ax="${a}" title="axis ${a}">axis ${a}: ${on}</button>`; }).join('');
  const ds = HW.map(c => pop(DEC ^ c)), m = Math.min(...ds), near = HW.filter((c, j) => ds[j] === m), s = syn(DEC), par = pop(DEC) % 2;
  bars($('c5'), {w: 560, h: 230, b: 54, y: {max: 8, label: 'digits changed', ticks: [0, 2, 4, 6, 8]}, cats: codeWords('Hamming').map(([i, r], j) => ({label: String(r[0]) + '\n' + bin(r[1]).slice(0, 4) + '…', bars: [{v: ds[j], text: String(ds[j]), color: ds[j] === m ? C(2) : C(1), tip: 'row ' + r[0] + ', word ' + bin(r[1]) + ': ' + ds[j] + ' digits differ'}]}))});
  let verdict;
  if (m === 0) verdict = 'a word of the code';
  else if (m === 1) { const a = 7 - Math.log2(DEC ^ near[0]); verdict = `one digit from exactly one word of the code: corrected to <span class="mono">${bin(near[0])}</span>, the digit of the axis ${a}`; }
  else verdict = `${m} digits from ${near.length} words of the code: seen, not corrected`;
  const pos = par ? (s === 0 ? 'the axis 0 (the parity digit)' : 'the axis ' + (COL.indexOf(s) + 1) + ' (the point ' + COL.indexOf(s) + ')') : null;
  const ri = BYBITS[DEC], rr = R[ri];
  $('decout').innerHTML = `<h4 style="margin:0 0 6px">The word <span class="mono">${bin(DEC)}</span></h4>
<p>${verdict}.</p>
<p>Syndrome against the three checks (a basis of the incidence kernel of <code>thesisFano</code>, on the last seven digits): <span class="mono">${bin(s, 3)}</span>; parity of all eight: <span class="mono">${par}</span>.
${par ? 'Odd parity: one digit changed, at ' + pos + '.' : s ? 'Even parity and a nonzero syndrome: two digits changed (or more).' : 'Even parity and zero syndrome: a word of the code (or four digits changed).'}</p>
<p>As a row of appendix B it is row <span class="lnk" data-row="${ri}">${rr[0]}</span>: ${KIND[kindOf(rr)][0]}${isHalf(rr) ? ', whose sign word it is' : ''}${HSET.has(DEC) ? ', named Hamming' : ''}.</p>
<p class="note">Decoding by nearest word and the syndrome are computed in the browser, a picture of the definitions; ym_gap's Lean states the code (<code>hamming_code</code>) and the incidence kernel (<code>thesisKernel</code>).</p>`;
  const halfs = R.map((r, i) => [i, r]).filter(([i, r]) => isHalf(r)), cos = [...Array(8).keys()].map(t => halfs.filter(([i, r]) => syn(r[1]) === t));
  bars($('c6'), {w: 900, h: 230, b: 54, y: {max: 20, label: 'half-integer roots'}, cats: cos.map((cs, t) => ({label: (t ? 'point ' + COL.indexOf(t) : 'the code') + '\nsyndrome ' + bin(t, 3), bars: [{v: cs.length, text: String(cs.length), color: t === syn(R[SEL][1]) && isHalf(R[SEL]) ? C(2) : C(1), tip: (t ? 'the coset of the point ' + COL.indexOf(t) + ': rows ' : 'the code: rows ') + cs.map(([i, r]) => r[0]).join(', ')}]}))});
}
document.addEventListener('click', ev => { const el = ev.target.closest && ev.target.closest('[data-ax]'); if (el){ DEC ^= 1 << (7 - +el.dataset.ax); drawDecoder(); } });
$('dsel').addEventListener('click', () => { DEC = R[SEL][1]; drawDecoder(); });
let SEED = 7; const rnd = n => { SEED = (SEED * 1103515245 + 12345) % 2147483648; return SEED % n; };
$('dflip').addEventListener('click', () => { DEC ^= 1 << rnd(8); drawDecoder(); });
$('dflip2').addEventListener('click', () => { const a = rnd(8); let b = rnd(7); if (b >= a) b++; DEC ^= (1 << a) | (1 << b); drawDecoder(); });
function perms(n){ const out = [], p = [], u = Array(n).fill(false); (function go(k){ if (k === n){ out.push(p.slice()); return; } for (let q = 0; q < n; q++) if (!u[q]){ u[q] = true; p[k] = q; go(k + 1); u[q] = false; } })(0); return out; }
function drawStatic(){
  const PH = HW.map(puncture0), relabel7 = (s, x) => { let y = 0; for (let p = 0; p < 7; p++) if ((x >> p) & 1) y |= 1 << s[p]; return y; };
  const all = perms(7), good = all.filter(s => { const im = new Set(PH.map(x => relabel7(s, x))); return im.size === 16 && [...im].every(y => TSET.has(y)); });
  const wts = [0, 3, 4, 7].map(k => TCODE.filter(x => pop(x) === k).length);
  $('perm168').innerHTML = `<h4 style="margin:0 0 6px">The thesis's numbers, recounted in the browser</h4><div class="stats">${stat(good.length + ' of ' + all.length, 'orderings of the 7 points carrying the code to the thesis\'s')}
${stat(good.some(s => s.every((q, p) => q === p)) ? 'yes' : 'no', 'the identity among them')}${stat('1 + ' + wts[1] + 'z³ + ' + wts[2] + 'z⁴ + z⁷', 'weights of the row span')}${stat('1 + ' + (KER.length - 1) + 'z⁴', 'weights of the kernel')}</div>
<p class="note">ym_gap's statements are <code>codeLabellings_length</code>, <code>thesisCode_weights</code> and <code>thesisKernel</code> (the card below); these counts are the browser's, from the same definitions: pictures, not receipts.</p>`;
  const swap = [0, 1, 2, 4, 3, 5, 6, 7], sword = s => s.reduce((t, i) => t + (1 << (7 - i)), 0), relabel = w => [...Array(8).keys()].reduce((t, i) => t + (((w >> (7 - i)) & 1) << (7 - swap[i])), 0);
  const sups = [[], ...D.supports, [0, 1, 2, 3, 4, 5, 6, 7]];
  $('t7').innerHTML = '<div class="tbl"><table><thead><tr><th>support (axes)</th><th>word</th><th>axes 3, 4 exchanged</th><th>row named Hamming</th></tr></thead><tbody>'
    + sups.map(s => { const w = sword(s), u = relabel(w), i = BYBITS[u]; return `<tr data-row="${i}" style="cursor:pointer"><td class="n">{${s.join(', ')}}</td><td class="n">${bin(w)}</td><td class="n">${bin(u)}</td><td class="n">${HSET.has(u) ? R[i][0] : '—'}</td></tr>`; }).join('') + '</tbody></table></div>';
}

// ---- 2 · the Fano planes and the octonions (E8Names: fanoTable, the fpi and mask columns of rows)
const SLOTS = []; R.forEach((r, i) => r[7].forEach((f, j) => SLOTS.push({i, f, m: r[8][j], flip: j})));
function drawFanoPlanes(){ const L = D.fano[FK - 1]; $('fkv').textContent = FK; $('fk').value = FK;
  const special = {1: ['the thesis\'s', 'thesisFano_eq'], 7: ['ProjectedAreas.supports through the axis 0', 'fanoTable_seven'], 11: ['the octonion of eq. (15) and Fig. 13, PlaquetteCell\'s', 'fanoTable_eleven, paperFano_eq']};
  $('h8').textContent = 'Plane ' + FK + ' of eq. (16)' + (special[FK] ? ': ' + special[FK][0] : '');
  const mine = SLOTS.filter(s => s.i === SEL && s.f === FK);
  drawFano($('c8'), L, q => String(q + 1), new Set());
  $('n8').innerHTML = 'Lines: ' + L.map(t => '{' + t.map(q => q + 1).join(', ') + '}').join(' ') + (special[FK] ? '<br>' + esc(special[FK][0]) + ' (' + esc(special[FK][1]) + ').' : '') + (mine.length ? '<br>The selected root has an octonion on this plane.' : '');
  const here = SLOTS.filter(s => s.f === FK).sort((a, b) => a.m - b.m);
  $('t8').innerHTML = '<div class="tbl"><table><thead><tr><th>row</th><th>word</th><th>flip</th><th>mask</th><th>kind</th></tr></thead><tbody>' + here.map(s => `<tr data-row="${s.i}" style="cursor:pointer${s.i === SEL ? ';background:var(--soft)' : ''}"><td class="n">${R[s.i][0]}</td><td class="n">${bin(R[s.i][1])}</td><td>${s.flip ? 'not flipped' : 'flipped'}</td><td class="n">${hex(s.m)}</td><td>${KIND[kindOf(R[s.i])][0]}</td></tr>`).join('') + '</tbody></table></div>';
  const cw = 32, ch = 15, W = 60 + 16 * cw, H = 24 + 30 * ch; let g = '';
  for (let k = 1; k <= 30; k++){ const row = SLOTS.filter(s => s.f === k).sort((a, b) => a.m - b.m);
    g += `<text x="52" y="${24 + (k - 1) * ch + 11}" text-anchor="end" style="${k === FK ? 'fill:var(--ink);font-weight:650' : ''}">${k}</text>`;
    row.forEach((s, j) => { const sel = s.i === SEL; g += `<rect x="${60 + j * cw + 1}" y="${24 + (k - 1) * ch + 1}" width="${cw - 2}" height="${ch - 2}" rx="2" fill="${s.flip ? C(6) : C(4)}" fill-opacity="${k === FK || sel ? 1 : 0.55}" stroke="${sel ? 'var(--ink)' : 'none'}" stroke-width="2" data-row="${s.i}" data-tip="${esc('plane ' + k + ', mask ' + hex(s.m) + ', ' + (s.flip ? 'not flipped' : 'flipped') + '<br>' + rowTip(s.i))}" style="cursor:pointer"/>`; }); }
  g += `<text x="${60 + 8 * cw}" y="14" text-anchor="middle">the sixteen sign masks of each plane, in increasing order</text>`;
  $('c9').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${g}</svg>`;
  document.querySelectorAll('[data-fk]').forEach(b => b.classList.toggle('on', +b.dataset.fk === FK));
}
$('fk').addEventListener('input', () => { FK = +$('fk').value; drawFanoPlanes(); });
document.querySelectorAll('[data-fk]').forEach(b => b.addEventListener('click', () => { FK = +b.dataset.fk; drawFanoPlanes(); }));

// ---- 3 · the Golay code: GolayCode's definitions (squareSet, biplaneIncidence, X, parity, encode), GolayQR's (qrSet, qrShift,
// extendFun, sigma, phiFun, basisK) and GolayOctads' msgOfNat, applied in the browser
const GD = D.golay, SQ11 = new Set(GD.squares), QR23 = new Set(GD.qr);
const gmod = (a, n) => ((a % n) + n) % n;
const bip = (i, j) => SQ11.has(gmod(j - i, 11)) ? 1 : 0;
const GX = [...Array(12).keys()].map(i => [...Array(12).keys()].map(j => i === 0 ? (j === 0 ? 0 : 1) : (j === 0 ? 1 : (1 + bip(i - 1, j - 1)) % 2)));
const gEncode = m => { const w = m.slice(0, 12); for (let j = 0; j < 12; j++){ let s = 0; for (let i = 0; i < 12; i++) s += m[i] * GX[i][j]; w.push(s % 2); } return w; };
const msgOfNat = n => [...Array(12).keys()].map(i => Math.floor(n / Math.pow(2, i)) % 2);
const wsum = w => w.reduce((s, x) => s + x, 0);
const GWT = [...Array(4096).keys()].map(n => wsum(gEncode(msgOfNat(n))));
const qrShift = k => [...Array(23).keys()].map(j => QR23.has(gmod(j - k, 23)) ? 1 : 0);
const extendFun = w => [...w, wsum(w) % 2];
const phiFun = w => { const e = extendFun(w); return GD.sigma.map(s => e[s]); };
const sameW = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
const enumOf = ws => { const c = {}; ws.forEach(w => { c[w] = (c[w] || 0) + 1; }); return c; };
const ratS = (k, n) => { const g = gcd(k, n); return (k / g) + '/' + (n / g) + ' = ' + fmt(k / n, 3); };
let GROW = 1, GMSG = msgOfNat(1), GK = 0;
function drawGolayStatic(){
  const rungs = [{n: 7, ws: TCODE.map(pop), col: C(4)}, {n: 8, ws: HW.map(pop), col: C(1)}, {n: 24, ws: GWT, col: C(2)}];
  rungs.forEach((r, j) => { const N = r.ws.length, k = Math.round(Math.log2(N)), d = Math.min(...r.ws.filter(w => w > 0)), en = enumOf(r.ws);
    $('gl' + j + 'n').textContent = r.n; $('gl' + j + 'k').textContent = N + ' = 2^' + k; $('gl' + j + 'd').textContent = d;
    $('gl' + j + 'r').textContent = ratS(k, r.n); $('gl' + j + 'e').textContent = Math.floor((d - 1) / 2);
    $('gl' + j + 'w').textContent = Object.keys(en).map(Number).sort((a, b) => a - b).map(w => w + ': ' + en[w]).join(', '); r.en = en; });
  plot($('c10a'), {w: 1100, h: 300, x: {min: -0.02, max: 1.02, label: 'weight / length'}, y: {min: 0.7, max: 5000, log: true, label: 'words of that weight'},
    series: rungs.map(r => ({pts: Object.keys(r.en).map(Number).map(w => [w / r.n, r.en[w], 'length ' + r.n + ', weight ' + w + ': ' + r.en[w] + ' words']), color: r.col, line: true, r: 4}))});
  const en = rungs[2].en, ks = [...new Set([...Object.keys(en), ...Object.keys(GD.receipt.dist)].map(Number))].sort((a, b) => a - b);
  const lab = v => v === undefined || v === null ? 'none' : String(v);
  bars($('c10c'), {w: 560, h: 270, y: {log: true, min: 0.7, max: 5000, label: 'words'}, cats: ks.map(w => ({label: 'weight ' + w, bars: [
    {v: GD.receipt.dist[w] ?? null, text: lab(GD.receipt.dist[w]), color: C(1), tip: 'weights.out: ' + lab(GD.receipt.dist[w])}, {v: en[w] ?? null, text: lab(en[w]), color: C(3), tip: 'browser: ' + lab(en[w])}]}))});
  const chunkB = [...Array(16).keys()].map(c => { let s = 0; for (let n = 256 * c; n < 256 * c + 256; n++) if (GWT[n] === 8) s++; return s; });
  bars($('c10d'), {w: 560, h: 270, b: 40, y: {max: 140, label: 'words of weight 8', ticks: [0, 40, 80, 120]}, cats: chunkB.map((v, c) => ({label: String(c), bars: [
    {v: GD.chunks[c], color: C(2), text: '', tip: 'chunk' + c + ' (stated in GolayOctads.lean): ' + GD.chunks[c]}, {v, color: C(3), text: '', tip: 'browser: ' + v}]}))});
  const agree = chunkB.every((v, c) => v === GD.chunks[c]), sumL = GD.chunks.reduce((a, b) => a + b, 0);
  $('st10c').innerHTML = stat(GD.w8, 'words of weight 8 (stated: weight8Words_card)') + stat(GD.octads, 'octads (stated: octads_card)') + stat(GD.total + ' = ' + sumL, 'count_total, and the sum of the sixteen stated chunks')
    + stat(agree ? 'all 16 agree' : 'they differ', 'chunks: the statements and the browser') + stat(GD.minWeight, 'minimum nonzero weight (stated: minWeight_eq_eight)')
    + stat(Math.min(...GWT.filter((w, n) => n > 0)) + ' and ' + GD.receipt.minWeight, 'the same, the browser and weights.out') + stat('759 = 3·11·23', 'arithmetic');
  const sys = [...Array(23).keys()].filter(k => { const w = phiFun(qrShift(k)); return sameW(gEncode(w.slice(0, 12)), w); }).length;
  const bas = GD.basisK.filter((K, i) => { const s = [...Array(23)].map(() => 0); K.forEach(k => qrShift(k).forEach((x, j) => { s[j] = (s[j] + x) % 2; }));
    const e = [...Array(12)].map((_, j) => j === i ? 1 : 0); return sameW(phiFun(s), gEncode(e)); }).length;
  const sq23 = new Set([...Array(22).keys()].map(x => (x + 1) * (x + 1) % 23)), sqOk = sq23.size === QR23.size && [...sq23].every(x => QR23.has(x));
  GD.checks = {sys, bas, sqOk};
}
function drawGolayX(){ const r0 = GROW, cs = 26, ox = 30, oy = 22, W = ox + 12 * cs + 10, H = oy + 12 * cs + 44; let s = '';
  for (let j = 0; j < 12; j++) s += `<text x="${ox + j * cs + cs / 2}" y="${oy - 7}" text-anchor="middle">${j}</text>`;
  GX.forEach((row, i) => { s += `<text x="${ox - 8}" y="${oy + i * cs + cs / 2 + 4}" text-anchor="end">${i}</text>`;
    row.forEach((v, j) => { const edge = i === 0 || j === 0;
      s += `<rect x="${ox + j * cs + 1}" y="${oy + i * cs + 1}" width="${cs - 2}" height="${cs - 2}" rx="3" fill="${v ? (edge ? C(5) : C(1)) : 'var(--soft)'}" stroke="${i === r0 ? 'var(--ink)' : 'none'}" stroke-width="1.6" data-tip="X ${i} ${j} = ${v}${i && j ? '; biplaneIncidence ' + (i - 1) + ' ' + (j - 1) + ' = ' + bip(i - 1, j - 1) : ''}"/>`; }); });
  if (r0 > 0) { const blk = [...Array(11).keys()].filter(j => bip(r0 - 1, j)); blk.forEach(j => { s += `<circle cx="${ox + (j + 1) * cs + cs / 2}" cy="${oy + 12 * cs + 12}" r="5" fill="${C(2)}"/>`; });
    s += `<text x="${ox}" y="${oy + 12 * cs + 34}">block ${r0 - 1} of the biplane: {${blk.join(', ')}} = squareSet + ${r0 - 1} (mod 11); in row ${r0} these are the zeros after the leading 1</text>`; }
  else s += `<text x="${ox}" y="${oy + 12 * cs + 34}">row 0: a zero and eleven ones</text>`;
  $('c10b').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('gxv').textContent = r0;
  const rw = GX.map(wsum), blocks = [...Array(11).keys()].map(i => new Set([...Array(11).keys()].filter(j => bip(i, j))));
  const meet = new Set(); for (let a = 0; a < 11; a++) for (let b = a + 1; b < 11; b++) meet.add([...blocks[a]].filter(x => blocks[b].has(x)).length);
  const per = [...Array(11).keys()].map(p => blocks.filter(B => B.has(p)).length), sq11 = new Set([...Array(10).keys()].map(x => (x + 1) * (x + 1) % 11));
  $('st10b').innerHTML = stat('{' + GD.squares.join(', ') + '}', 'squareSet, read from GolayCode.lean') + stat(sq11.size === SQ11.size && [...sq11].every(x => SQ11.has(x)) ? 'yes' : 'no', 'the nonzero squares mod 11 (browser)')
    + stat([...meet].join(', '), 'points shared by two blocks (browser): a biplane') + stat([...new Set(per)].join(', '), 'blocks through each point (browser)')
    + stat(rw.join(' '), 'row weights of X (browser)') + stat(GD.receipt.rowWeights.join(' ') || '—', 'row weights in weights.out');
}
function drawGolayMsg(){ const w = gEncode(GMSG), wt = wsum(w);
  $('gm').innerHTML = GMSG.map((b, i) => `<button class="btn${b ? ' on' : ''}" data-gm="${i}">m${i}: ${b}</button>`).join('');
  const n = GMSG.reduce((s, b, i) => s + b * Math.pow(2, i), 0);
  $('gmo').innerHTML = `<p class="mono" style="font-size:15px;margin:0 0 6px">${w.slice(0, 12).join('')} <span style="color:var(--muted)">|</span> ${w.slice(12).join('')}</p>
<p style="margin:0">The message (left) and its parities (right), computed in the browser from <code>encode</code>: a word of weight <b>${wt}</b>. It is message number ${n} of <code>msgOfNat</code>, in chunk ${Math.floor(n / 256)}.
${wt === 8 ? 'Its support is an octad.' : wt === 0 ? 'The zero word.' : ''} Over all 4095 nonzero messages the browser finds the least weight ${Math.min(...GWT.filter((x, k) => k > 0))}.</p>`;
}
function drawGolayQR(){ const k = GK, e = extendFun(qrShift(k)), w = phiFun(qrShift(k)), W = 1100, H = 190, x0 = 26, dx = (W - 52) / 23, yt = 42, yb = 150; let s = '';
  GD.sigma.forEach((sg, kk) => { s += `<line x1="${x0 + sg * dx}" y1="${yt}" x2="${x0 + kk * dx}" y2="${yb}" stroke="${e[sg] ? C(2) : 'var(--line)'}" stroke-width="${e[sg] ? 1.8 : 1}"/>`; });
  for (let j = 0; j < 24; j++){ s += `<circle cx="${x0 + j * dx}" cy="${yt}" r="7" fill="${e[j] ? C(2) : 'var(--panel)'}" stroke="${j === 23 ? C(5) : C(2)}" stroke-width="1.4" data-tip="letter ${j}${j === 23 ? ' (the parity digit)' : ''} of the extended shift ${k}: ${e[j]}"/><text x="${x0 + j * dx}" y="${yt - 12}" text-anchor="middle">${j}</text>`;
    s += `<circle cx="${x0 + j * dx}" cy="${yb}" r="7" fill="${w[j] ? C(1) : 'var(--panel)'}" stroke="${C(1)}" stroke-width="1.4" data-tip="coordinate ${j} = letter sigma ${j} = ${GD.sigma[j]}: ${w[j]}${j < 12 ? ' (message)' : ' (parity)'}"/><text x="${x0 + j * dx}" y="${yb + 22}" text-anchor="middle">${j}</text>`; }
  s += `<text x="${x0 + 11.5 * dx}" y="${H - 2}" text-anchor="middle">← message | parity →</text><line x1="${x0 + 11.5 * dx}" y1="${yb - 12}" x2="${x0 + 11.5 * dx}" y2="${yb + 12}" stroke="var(--muted)" stroke-dasharray="3 3"/>`;
  $('c10e').innerHTML = `<svg class="pic" viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('gqv').textContent = k;
  const ok = sameW(gEncode(w.slice(0, 12)), w), c = GD.checks;
  $('st10e').innerHTML = stat('{' + GD.qr.join(', ') + '}', 'qrSet, read from GolayQR.lean') + stat(c.sqOk ? 'yes' : 'no', 'the nonzero squares mod 23 (browser)')
    + stat(wsum(w), 'weight of the relabelled shift ' + k + ' (browser)') + stat(ok ? 'yes' : 'no', 'it is encode of its first twelve letters (browser)')
    + stat(c.sys + ' of 23', 'shifts that are Golay words (as shift_mem states; browser)') + stat(c.bas + ' of 12', 'generators that are sums of shifts (as basis_eq states; browser)');
}
$('gx').addEventListener('input', () => { GROW = +$('gx').value; drawGolayX(); });
$('gq').addEventListener('input', () => { GK = +$('gq').value; drawGolayQR(); });
$('gm').addEventListener('click', ev => { const b = ev.target.closest('[data-gm]'); if (!b) return; GMSG[+b.dataset.gm] ^= 1; drawGolayMsg(); });
$('gmr').addEventListener('click', () => { GMSG = msgOfNat(1 + Math.floor(Math.random() * 4095)); drawGolayMsg(); });
$('gm0').addEventListener('click', () => { GMSG = msgOfNat(1); drawGolayMsg(); });
$('gmz').addEventListener('click', () => { GMSG = msgOfNat(0); drawGolayMsg(); });
function drawGolay(){ drawGolayStatic(); drawGolayX(); drawGolayMsg(); drawGolayQR(); }
function drawAll(){ drawSel(); drawCode(); drawDecoder(); drawFanoPlanes(); }
DEC = R[SEL][1] ^ 4; drawStatic(); drawAll(); drawGolay();
'''


def main():
    commit, copied = check_copies()
    AX.update(axiom_lines())
    names_src, golay_src, qr_src = src('YMGap/E8Names.lean'), src('YMGap/GolayCode.lean'), src('YMGap/GolayQR.lean')
    ctor = re.findall(r'\.(\w+)', names_src.split('def allNames', 1)[1].split(']', 1)[0])
    rows = lean_rows(names_src, ctor)
    wtxt = src('scratch_golay/weights.out')
    wdist = re.search(r'weight distribution \{([^}]*)\}', wtxt)
    rweights = re.search(r'row weights \[([^\]]*)\]', wtxt)
    minw = re.search(r'minimum nonzero weight (\d+)', wtxt)
    ncw = re.search(r'codewords (\d+)', wtxt)
    last = lambda n: (concl_ints(n) or [None])[-1]
    blob = {
        'names': ctor, 'rows': rows,
        'fano': lean_list(names_src, 'fanoTable'), 'thesisFano': lean_list(names_src, 'thesisFano'),
        'supports': lean_list(src('YMGap/ProjectedAreas.lean'), 'supports'),
        'golay': {
            'squares': lean_set(golay_src, 'squareSet'), 'qr': lean_set(qr_src, 'qrSet'),
            'sigma': lean_list(qr_src, 'sigma'), 'basisK': lean_sets(qr_src, 'basisK'),
            'receipt': {'dist': {a: int(b) for a, b in re.findall(r'(\d+):\s*(\d+)', wdist.group(1))} if wdist else {},
                        'rowWeights': [int(x) for x in rweights.group(1).split(',')] if rweights else [],
                        'minWeight': int(minw.group(1)) if minw else None, 'words': int(ncw.group(1)) if ncw else None},
            'chunks': [last(f'GolayCode.chunk{k}') for k in range(16)],
            'total': last('GolayCode.count_total'), 'w8': last('GolayCode.weight8Words_card'),
            'octads': last('GolayCode.octads_card'), 'minWeight': last('GolayCode.minWeight_eq_eight'),
        },
    }
    G = blob['golay']
    if not (len(rows) == 256 and len(blob['fano']) == 30 and len(blob['supports']) == 14 and len(blob['thesisFano']) == 7
            and 'Hamming' in ctor and 'Idempot' in ctor):
        sys.exit(f'codesview: E8Names read as {len(rows)} rows, {len(blob["fano"])} planes, {len(blob["supports"])} supports')
    if not (sorted(G['sigma']) == list(range(24)) and len(G['basisK']) == 12 and len(G['squares']) == 5 and len(G['qr']) == 11
            and None not in G['chunks'] and None not in (G['total'], G['w8'], G['octads'], G['minWeight'])):
        sys.exit(f'codesview: the Golay data read wrong: {G}')

    N = 'E8Names.'
    lvl = '<a href="levels.html#code-s">levels.html, "The codes along the ladder"</a>'
    body = STYLE + f'''
<section id="top-s">
<h2>Codes: the Hamming code, thirty Fano planes, the Golay code</h2>
<p class="lede">The code drawings of the sister project ym_gap (its code page, sections 3, 4 and 10), carried into rh-lean. The extended
Hamming code <span class="mono">[8, 4, 4]</span> is the sixteen rows named <code>Hamming</code> in appendix B of J. G. Moxness,
<i>The 3D Visualization of E8 using an H4 Folding Matrix</i> (2014): one row for each of the <span class="mono">2⁸ = 256</span> words of
eight binary digits, with the vector of <span class="mono">E₈</span> it labels, which ym_gap's <code>YMGap/E8Names.lean</code> carries as
the table <code>rows</code>. Delete one digit and it is the thesis's <span class="mono">[7, 4, 3]</span> on its Fano plane. The thirty
Fano planes of the paper's eq. (16) carry the 480 octonions of the table. The extended binary Golay code <span class="mono">[24, 12, 8]</span>
is built from the squares mod 11 and, relabelled, from the squares mod 23.</p>
<p class="src-note">The data are ym_gap's files copied unchanged to <code>{DATA_REL}/</code> from ym_gap commit
<code>{commit[:12]}</code> (its <code>NOTES.md</code> lists each file, its ym_gap path and its sha256, which this page's script checks), read
when the page is written. ym_gap's Lean names are in neither <code>dag/routes.jsonl</code> nor <code>dag/intake_graph.jsonl</code>: each is
shown as {YBADGE} with its statement as written in the copied source and its line of ym_gap's <code>#print axioms</code> output, copied, as
written (or a note that there is none). rh-lean's own statements on the same codes carry their status from <code>dag/routes.jsonl</code>.
Everything the browser counts or draws is a picture computed from the definitions named beside it: a picture, not a receipt and not a status.
The codes along rh-lean's ladder (RM(1, m), the extended QR codes mod 7, 23 and 31 with their two lattice sheets, the jitterbug's
<span class="mono">[I | J − A]</span>) are on {lvl}; this page does not repeat them.</p>
<p class="note">One row of appendix B is selected at a time: click a row of a table or a cell of a picture in sections 1 and 2.</p>
<div class="card" id="selcard"></div>
</section>

<section id="ham-s">
<h2>1 · The Hamming code, and the thesis's</h2>
<p class="lede">ym_gap's <code>hamming_code</code> states that the 16 rows named <code>Hamming</code> are an <span class="mono">[8, 4, 4]</span> code:
sixteen words containing zero, closed under addition, any two at distance at least four (<code>IsCode</code>, below); <code>hamming_half</code>,
that they are exactly the half-integer roots whose sign word is in the code. <code>hamming_puncture</code>: delete the axis
<span class="mono">0</span> and the code is the thesis's <span class="mono">[7, 4, 3]</span> Hamming code (Ch 8 §8.5.3b), the row span of
the incidence matrix of its Fano plane, with no relabelling: the axes <span class="mono">1, …, 7</span>, in order, are the points
<span class="mono">0, …, 6</span>; <code>hamming_extend</code>: the axis <span class="mono">0</span> is a parity digit.
<code>codeLabellings_length</code>: exactly 168 of the 5040 orderings of the seven points carry the one code to the other, the thesis's
<span class="mono">168 = |GL(3, 2)|</span>. <code>support_relabel</code>: the fourteen supports of <code>ProjectedAreas</code>, with the empty
set and the whole, are the same code once the axes 3 and 4 are exchanged. <code>idempot_code</code>, <code>hamming_idempot</code>: the rows
named <code>Idempot</code> are a second <span class="mono">[8, 4, 4]</span> code, with four words in common.</p>
<div class="controls"><button class="btn on" data-cw="Hamming">the rows named Hamming</button><button class="btn" data-cw="Idempot">the rows named Idempot</button></div>
<div class="grid2">
<div class="chart"><h4 id="h4a">The sixteen words</h4><div class="cap">Read from <code>rows</code>. Click a row to select it. The digits are the
axes <span class="mono">0 … 7</span>; the axis 0 is shaded. "On the Fano plane": the other seven digits as a set of points of the thesis's
plane (the browser's reading).</div><div id="t4"></div></div>
<div class="chart"><h4>The thesis's Fano plane, and the selected word on it</h4><div class="cap">The lines of <code>thesisFano</code> (the first
of the paper's thirty, <code>thesisFano_eq</code>); point <span class="mono">p</span> is the axis <span class="mono">p + 1</span>. Filled: the
points of the selected word with the axis 0 deleted. A word of weight 3 there is a line, of weight 4 the complement of a line. Drawn in the
browser on the usual figure by a relabelling it finds.</div><div id="c4"></div><div class="stats" id="st4"></div></div>
</div>
<h3>Decoding</h3>
<p class="lede">Set any word of eight digits. The browser finds the nearest words of the code. Since any two words of the code differ in at
least four digits (<code>hamming_code</code>), a word with one digit changed has exactly one nearest word of the code and a word with two
changed has none at distance one: one change is corrected, two are seen. That consequence, the syndrome and the cosets below are computed
in the browser; they are not statements of ym_gap's Lean.</p>
<div class="controls" id="dec"></div>
<div class="controls"><button class="btn" id="dsel">take the selected word</button><button class="btn" id="dflip">change one digit at random</button><button class="btn" id="dflip2">change two digits at random</button></div>
<div class="grid2">
<div class="chart"><h4>Distance to each word of the code</h4><div class="cap">The sixteen words of the rows named Hamming, in the order of
<code>rows</code>; counted in the browser.</div><div id="c5"></div></div>
<div class="card" id="decout"></div>
</div>
<div class="chart"><h4>The 128 half-integer roots as eight cosets of the code</h4><div class="cap">A word of even weight is the sign word of
exactly one half-integer root. The 128 split into the code and seven cosets of sixteen, one for each point of the Fano plane (its syndrome is
that point's column). Counted in the browser from <code>rows</code> and <code>thesisFano</code>: a picture, not a statement of ym_gap's Lean.
</div><div id="c6"></div></div>
<div class="grid2">
<div class="card" id="perm168"></div>
<div class="chart"><h4>The supports of ProjectedAreas are the code</h4><div class="cap">Each support of <code>ProjectedAreas.supports</code> (a
set of four axes; with the empty set and the whole), its word, and the word with the axes 3 and 4 exchanged (<code>swap34</code>), which is a
row named Hamming (as <code>support_relabel</code> states; the table is the browser's).</div><div id="t7"></div></div>
</div>
{defbox('YMGap/E8Names.lean', ['IsCode', 'puncture0', 'extendParity'], 'The code and the parity digit')}
{ycard([N + 'hamming_code', N + 'hamming_half', N + 'idempot_code', N + 'hamming_idempot', N + 'support_code', N + 'support_relabel',
        N + 'thesisFano_eq', N + 'thesisCode_weights', N + 'thesisKernel', N + 'hamming_puncture', N + 'hamming_extend',
        N + 'mem_codeLabellings', N + 'codeLabellings_nodup', N + 'codeLabellings_length'],
       "ym_gap's Lean: the two codes and the thesis's (E8Names)")}
<p class="note">rh-lean has its own Lean on the same code and on the number 168, written separately from ym_gap's; this page draws ym_gap's and
does not compare the two in Lean. The QR code mod 7 and its lattice sheets are drawn on {lvl}.</p>
{rcard(['RH.TwoSheets.qr7_enumerator', 'RH.TwoSheets.qr7_doublyEven', 'RH.TwoSheets.qr7_eq_cube', 'RH.Connect.Octavians.fano_aut_card',
        'RH.RHCurves.card_PSL2_7'], "rh-lean's Lean on the [8, 4, 4] and on 168",
       {'RH.TwoSheets.qr7_enumerator': 'The sixteen words `qr7Words`: weight 0 once, weight 4 fourteen times, weight 8 once.',
        'RH.TwoSheets.qr7_eq_cube': 'Relabelled by `perm7`, they are exactly the words `cubeWord a` and their complements `255 ^^^ cubeWord a`.',
        'RH.Connect.Octavians.fano_aut_card': '168 permutations of the seven points keep the lines `lineSets`.',
        'RH.RHCurves.card_PSL2_7': '`PSL₂(7)` has 168 elements.'})}
</section>

<section id="fano-s">
<h2>2 · Thirty Fano planes and 480 octonions</h2>
<p class="lede">Eq. (16) of the paper lists thirty Fano planes on the points <span class="mono">1, …, 7</span>, ym_gap's <code>fanoTable</code>;
<code>fanoTable_fano</code> and <code>fanoTable_nodup</code> state that each is a Fano plane and that they are different. The eleventh is the
octonion of eq. (15) and Fig. 13, the Fano plane of ym_gap's <code>PlaquetteCell</code> (<code>fanoTable_eleven</code>,
<code>paperFano_eq</code>); the seventh is <code>ProjectedAreas.supports</code> through the axis 0 (<code>fanoTable_seven</code>); the first is
the thesis's (<code>thesisFano_eq</code>). Each root of the table carries two octonions, a Fano plane and a sign mask for each value of the
flip bit: <code>slots_nodup</code>, <code>slots_per_plane</code> and <code>no_octonion_iff</code> state that the 480 pairs are all different,
sixteen to each plane, and that the 16 words left out have none; <code>nine_bits</code>: with the flip bit as a ninth digit,
<span class="mono">2⁹ = 512 = 480 + 32</span>.</p>
<div class="controls"><div class="ctl"><label>Fano plane of eq. (16): <b id="fkv"></b></label><input type="range" id="fk" min="1" max="30" step="1" value="11"></div>
<button class="btn" data-fk="1">1 · the thesis's</button><button class="btn" data-fk="7">7 · ProjectedAreas</button><button class="btn" data-fk="11">11 · eq. (15), PlaquetteCell</button></div>
<div class="grid2">
<div class="chart"><h4 id="h8">The plane</h4><div class="cap">Read from <code>fanoTable</code>; drawn on the usual figure by a relabelling the
browser finds. The labels are the paper's points 1 … 7.</div><div id="c8"></div><div class="note" id="n8"></div></div>
<div class="chart"><h4>The sixteen octonions on this plane</h4><div class="cap">Read from the octonion columns of <code>rows</code>: root, its
word, the flip bit, and the sign mask (in hexadecimal, as in eq. (17)). Click to select.</div><div id="t8"></div></div>
</div>
<div class="chart"><h4>All 480: thirty planes, sixteen octonions each</h4><div class="cap">Row: the plane; column: its sixteen sign masks in
increasing order (sorted in the browser). Colour: the flip bit. The two of the selected root are ringed.</div><div id="c9"></div>
<div class="legend"><span style="color:var(--c4)"><i></i>flipped (the first of the row's two)</span><span style="color:var(--c6)"><i></i>not flipped (the second)</span></div></div>
{ycard([N + 'paperFano_eq', N + 'paperFano_code', N + 'fanoTable_fano', N + 'fanoTable_nodup', N + 'fanoTable_eleven',
        N + 'fanoTable_seven', N + 'slots_length', N + 'slots_nodup', N + 'slots_per_plane', N + 'no_octonion_iff', N + 'nine_bits'],
       "ym_gap's Lean: the Fano planes and the octonion columns (E8Names)")}
{rcard(['RH.Connect.Octavians.fano_pairs', 'RH.Connect.Octavians.product_on_lines', 'RH.Connect.Octavians.Omega_length'],
       "rh-lean's Lean on a Fano plane and the octavians",
       {'RH.Connect.Octavians.fano_pairs': 'Any two distinct points lie on exactly one line of `fanoLines`.',
        'RH.Connect.Octavians.product_on_lines': 'For distinct points `i`, `j` with `thirdPoint i j = some k`: `eI i · eI j = ± eI k`.',
        'RH.Connect.Octavians.Omega_length': 'The list `Omega` has 240 entries.'})}
</section>

<section id="golay-s">
<h2>3 · The next rung: the Golay code</h2>
<p class="lede">The extended binary Golay code <span class="mono">[24, 12, 8]</span> has the rate of the <span class="mono">[8, 4, 4]</span>
(half the letters carry the message) at three times the length, and minimum distance <span class="mono">8</span> against
<span class="mono">4</span>: it corrects three errors where the <span class="mono">[8, 4, 4]</span> corrects one. In the ladder
<span class="mono">[7, 4, 3]</span>, <span class="mono">[8, 4, 4]</span> (<span class="mono">E₈</span>), <span class="mono">[24, 12, 8]</span>
(Leech) it is the next rung. Three ym_gap modules carry it. <code>GolayCode.lean</code> is the sphere-packing project's construction (from
rh-lean's <code>intake/raw/thesis_rh/lean_rh_final/SpherePacking/</code>, its docstring says): the systematic encoder
<span class="mono">m ↦ (m | m X)</span>, with <span class="mono">X</span> the <span class="mono">12 × 12</span> matrix of the Paley biplane
<span class="mono">2-(11, 5, 2)</span> on <span class="mono">ℤ/11</span>, whose blocks are the translates of the nonzero squares mod 11.
<code>GolayQR.lean</code> states that the code built from the squares mod 23, extended by a parity digit and relabelled by
<code>sigma</code>, is the same code. <code>GolayOctads.lean</code> states the 759 words of weight 8, counted chunk by chunk. Their docstrings
say what they do not join (at the end of the page).</p>
<h3>The ladder</h3>
<p class="lede">Each rung's length, number of words, minimum distance and weights are counted in the browser from the words: the
<span class="mono">[7, 4, 3]</span> from the row span of <code>thesisFano</code> (section 1), the <span class="mono">[8, 4, 4]</span> from the
rows named <code>Hamming</code>, the <span class="mono">[24, 12, 8]</span> from the matrix <span class="mono">X</span> below. ym_gap's Lean
states each code; rh-lean's own Lean states the weights of its QR codes mod 7 and 23 (last column). The rate
<span class="mono">k/n</span> and the number of errors corrected, <span class="mono">⌊(d − 1)/2⌋</span>, are arithmetic on those numbers.</p>
<div class="tbl"><table><thead><tr><th>rung</th><th>length n</th><th>words 2^k</th><th>minimum distance d</th><th>rate k/n</th>
<th>errors corrected</th><th>weights (browser)</th><th>ym_gap's Lean</th><th>rh-lean's Lean</th></tr></thead><tbody>
<tr><td>the thesis's Hamming code (Ch 8 §8.5.3b)</td><td class="n" id="gl0n"></td><td class="n" id="gl0k"></td><td class="n" id="gl0d"></td><td class="n" id="gl0r"></td><td class="n" id="gl0e"></td><td class="n" id="gl0w"></td><td>{ystmt(N + 'thesisCode_weights')}</td><td>—</td></tr>
<tr><td>the code of <span class="mono">E₈</span> (the rows named Hamming)</td><td class="n" id="gl1n"></td><td class="n" id="gl1k"></td><td class="n" id="gl1d"></td><td class="n" id="gl1r"></td><td class="n" id="gl1e"></td><td class="n" id="gl1w"></td><td>{ystmt(N + 'hamming_code')}<br>{ystmt(N + 'hamming_extend')}</td><td>{rstmt('RH.TwoSheets.qr7_enumerator')}</td></tr>
<tr><td>the extended binary Golay code (Leech)</td><td class="n" id="gl2n"></td><td class="n" id="gl2k"></td><td class="n" id="gl2d"></td><td class="n" id="gl2r"></td><td class="n" id="gl2e"></td><td class="n" id="gl2w"></td><td>{ystmt('GolayCode.isExtendedBinaryGolayCode_extendedBinaryGolayConcrete')}</td><td>{rstmt('RH.TwoSheets.golay_enumerator')}</td></tr>
</tbody></table></div>
<div class="chart"><h4>The weight enumerators of the three rungs</h4><div class="cap">The number of words of each weight, against the weight as
a share of the length. Counted in the browser from the words: a picture, not a statement. Each enumerator is symmetric: the all-ones word is
in each code.</div><div id="c10a"></div>
<div class="legend"><span style="color:var(--c4)"><i></i>[7, 4, 3]</span><span style="color:var(--c1)"><i></i>[8, 4, 4]</span><span style="color:var(--c2)"><i></i>[24, 12, 8]</span></div></div>
<h3>The matrix X, from the squares mod 11</h3>
<p class="lede"><code>squareSet</code> is <span class="mono">{{{', '.join(str(x) for x in G['squares'])}}}</span> in <code>ZMod 11</code>, read from
<code>GolayCode.lean</code>; <code>squareSet_eq_squares</code> states that it is the set of nonzero squares mod 11. The block
<span class="mono">i</span> of the biplane is <span class="mono">squareSet + i</span> (<code>biplaneIncidence</code>), and
<span class="mono">X = (0 1ᵀ ; 1 (J − B))</span>: a zero and eleven ones on top, and below a leading one and the complement of the block. The
browser computes <span class="mono">X</span> from those definitions; select a row to see its block.</p>
<div class="controls"><div class="ctl"><label>row of <span class="mono">X</span>: <b id="gxv"></b></label><input type="range" id="gx" min="0" max="11" step="1" value="1"></div></div>
<div class="grid2">
<div class="chart"><h4>X (12 × 12, over 𝔽₂)</h4><div class="cap">Computed in the browser from the definitions. Filled: 1. The first row and
column are the border <span class="mono">(0 1ᵀ ; 1 ·)</span>; the selected row is ringed and its block of the biplane (the zeros of its last
eleven letters) marked below it.</div><div id="c10b"></div></div>
<div><div class="stats" id="st10b"></div>
{defbox('YMGap/GolayCode.lean', ['squareSet', 'biplaneIncidence', 'X', 'parity', 'encode'], 'The biplane, X and the encoder')}</div>
</div>
<h3>The encoder</h3>
<p class="lede">Set the twelve letters of a message; the browser applies <code>encode</code>: the message, then its twelve parities
<span class="mono">Σᵢ mᵢ X i j</span>. That every nonzero message gives a word of weight at least 8 is what <code>minWeight_eq_eight</code>
states (with <code>minDist_eq_minWeight</code>); here it is only recounted.</p>
<div class="controls" id="gm"></div>
<div class="controls"><button class="btn" id="gmr">a random message</button><button class="btn" id="gm0">the unit message e₀</button><button class="btn" id="gmz">clear</button></div>
<div class="card" id="gmo"></div>
<h3>The weights and the 759 octads</h3>
<div class="grid2">
<div class="chart"><h4>The weight distribution</h4><div class="cap">ym_gap's script output <code>scratch_golay/weights.out</code> (copied; not
an rh-lean receipt) and the browser's count of the 4096 encoded messages. ym_gap's Lean states the 759 of weight 8
(<code>weight8Words_card</code>, <code>octads_card</code>) and the minimum 8; the weights 12, 16 and 24 are the script's and the browser's
only.</div><div id="c10c"></div>
<div class="legend"><span style="color:var(--c1)"><i></i>scratch_golay/weights.out</span><span style="color:var(--c3)"><i></i>the browser</span></div></div>
<div class="chart"><h4>The sixteen chunks of the 759</h4><div class="cap">The messages numbered by <span class="mono">ℕ</span> (bit
<span class="mono">i</span> of <span class="mono">n</span> is letter <span class="mono">i</span>, <code>msgOfNat</code>), in chunks of 256: the
counts the theorems <code>chunk0</code> … <code>chunk15</code> state, read from their statements as written in the copied
<code>GolayOctads.lean</code>, and the browser's recount.</div><div id="c10d"></div>
<div class="legend"><span style="color:var(--c2)"><i></i>stated (chunk0 … chunk15)</span><span style="color:var(--c3)"><i></i>the browser</span></div></div>
</div>
<div class="stats" id="st10c"></div>
<h3>From the prime 23: the quadratic-residue code and the relabelling</h3>
<p class="lede"><code>qrSet</code>, read from <code>GolayQR.lean</code>, is the set of nonzero squares mod 23 (as <code>qrSet_eq_squares</code>
states). <code>qrShift k</code> is the indicator of <span class="mono">qrSet + k</span>; the twenty-three shifts span the quadratic-residue code
of length 23. <code>extendL</code> adds the parity digit at index 23, and <code>sigma</code>, a bijection of the 24 coordinates found by Sage
(its docstring says), relabels them: <code>phiFun w k = extendFun w (sigma k)</code>. <code>shift_mem</code> states that each relabelled shift
is <code>encode</code> of its own first twelve letters, so it is a Golay word; <code>basis_eq</code>, that each Golay generator is the
relabelled sum of the shifts in <code>basisK i</code>. The browser repeats both on the definitions read from the source. So the prime 23
gives the code of length <span class="mono">23 + 1</span> directly. rh-lean builds its own extended QR code mod 23 and its two lattice sheets
on {lvl}.</p>
<div class="controls"><div class="ctl"><label>the shift <span class="mono">k</span> = <b id="gqv"></b></label><input type="range" id="gq" min="0" max="22" step="1" value="0"></div></div>
<div class="chart"><h4>sigma, read from the Lean source</h4><div class="cap">Top: the 24 letters of the extended shift (index 23 the parity
digit). Bottom: the 24 coordinates of the Golay code. A line joins the letter <span class="mono">sigma k</span> above to the coordinate
<span class="mono">k</span> below. Filled: the letters equal to 1 of the selected shift, before and after the relabelling; the bottom twelve on
the left are the message. Computed in the browser.</div><div id="c10e"></div></div>
<div class="stats" id="st10e"></div>
{ycard(['GolayCode.squareSet_eq_squares', 'GolayCode.extendedBinaryGolayConcrete_linear', 'GolayCode.extendedBinaryGolayConcrete_card',
        'GolayCode.minWeight_eq_eight', 'GolayCode.minDist_eq_minWeight', 'GolayCode.isExtendedBinaryGolayCode_extendedBinaryGolayConcrete',
        'GolayQR.qrSet_eq_squares', 'GolayQR.sigma_bijective', 'GolayQR.shift_mem', 'GolayQR.basis_eq', 'GolayQR.extQRCode_eq_golay',
        'GolayQR.golay_eq_extendedQR', 'GolayQR.isExtendedBinaryGolayCode_extQR', 'GolayCode.chunk0', 'GolayCode.chunk15',
        'GolayCode.count_total', 'GolayCode.weight8Words_card', 'GolayCode.support_injective', 'GolayCode.octads_card',
        'GolayCode.IsExtendedBinaryGolayCode'],
       "ym_gap's Lean: the Golay code (GolayCode, GolayQR, GolayOctads)")}
{rcard(['RH.TwoSheets.golay_enumerator', 'RH.TwoSheets.golay_doublyEven', 'RH.TwoSheets.golay_swap_invariant', 'RH.TwoSheets.golay_theta_eq_leech'],
       "rh-lean's Lean on its Golay code (TwoSheets)",
       {'RH.TwoSheets.golay_enumerator': 'The words `golayWords`: 4096, of weights 0, 8, 12, 16, 24 in numbers 1, 759, 2576, 759, 1.',
        'RH.TwoSheets.golay_swap_invariant': '`permMask swap23` carries each generator in `golayGens` into `golayWords`.',
        'RH.TwoSheets.golay_theta_eq_leech': 'A modular form of weight 12 whose q-coefficients are `golayShell n` is `ThetaLeech`; its `ModularForm.L` is `ZLeech`; and `golayShell n = 65520/691 · (σ₁₁(n) − τ(n))` for `n ≠ 0`.'})}
</section>

<section id="not-s">
<h2>What the ym_gap modules say they do not settle</h2>
<p class="lede">The parts of the module docstrings of the copied files on what they settle and what they do not, as written there. They
speak of ym_gap's own routes and modules.</p>
{doc_part('YMGap/E8Names.lean', 'What this settles', True)}
{doc_part('YMGap/GolayCode.lean', 'What is not here', True)}
{doc_part('YMGap/GolayQR.lean', 'What is not here', True)}
{doc_part('YMGap/GolayOctads.lean', 'What is not here', True)}
</section>
'''
    ny = sorted(set(USED_Y))
    withax = [n for n in ny if 'YangMills.' + n in AX]
    Ld = RL.lean()
    nr = sorted(set(USED_R))
    r_sealed = [n for n in nr if n in Ld['R']]
    r_intake = [n for n in nr if n in Ld['I']]
    r_missing = [n for n in nr if n not in Ld['R'] and n not in Ld['I']]
    footer = (f'Generated by <span class="mono">scripts/codesview.py</span>, a port of sections 3, 4 and 10 of ym_gap\'s '
              f'<span class="mono">scripts/codeview.py</span>. Data: ym_gap\'s files copied to <span class="mono">{DATA_REL}/</span> '
              f'(ym_gap commit <span class="mono">{commit[:12]}</span>; {len(copied)} files, each checked against the sha256 in its '
              f'<span class="mono">NOTES.md</span>). ym_gap\'s {len(ny)} Lean names here are not in rh-lean\'s DAG; {len(withax)} have a line in the '
              f'copied <span class="mono">#print axioms</span> outputs, shown as written. rh-lean\'s {len(nr)} names carry their status from '
              f'<span class="mono">dag/routes.jsonl</span> (sealed) or <span class="mono">dag/intake_graph.jsonl</span> (intake). The decoder, the '
              f'cosets, the 168, the Fano drawings, the matrix X, the encoder, the enumerators, the chunk recount and the relabelling are computed '
              f'in the browser from the definitions: pictures, not receipts, not statuses.')
    out = RL.page('codes.html', 'Codes: Hamming, Fano, Golay',
                  [('top-s', 'Codes'), ('ham-s', 'Hamming'), ('fano-s', 'Fano planes'), ('golay-s', 'Golay'), ('not-s', 'Not here')],
                  body, footer, blob, SCRIPT)
    path = P('dag', 'viewer', 'codes.html')
    with open(path, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'codes.html ({os.path.getsize(path) // 1024} KB): {len(copied)} copied files match NOTES.md (ym_gap {commit[:12]}); '
          f'{len(rows)} rows, {len(ctor)} names, {len(blob["fano"])} Fano planes, {len(blob["supports"])} supports; '
          f'Golay chunks {G["chunks"]} (sum {sum(G["chunks"])}), count_total {G["total"]}, weight8Words_card {G["w8"]}, '
          f'octads_card {G["octads"]}, minWeight {G["minWeight"]}; weights.out {G["receipt"]["dist"]}')
    print(f'ym_gap names: {len(ny)} ({len(withax)} with an axiom line, {len(ny) - len(withax)} without: {", ".join(n for n in ny if n not in withax)})')
    print(f'rh-lean names: {len(nr)} ({len(r_sealed)} in routes.jsonl, {len(r_intake)} in intake_graph.jsonl, missing: {", ".join(r_missing) or "none"})')


if __name__ == '__main__':
    main()
