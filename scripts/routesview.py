#!/usr/bin/env python3
"""scripts/routesview.py — write dag/viewer/routes.html: every route to RH in the record, with its doors read off Lean.

The routes are the rows of dag/STATE.md §4 (route, door, what is proved on it, open input, where); the kinds of open input
are the table of §10; the intake not on a route is the table of §5. That text is kept by hand in STATE.md and is shown as
written. Every name in those rows is looked up in Lean's own output: dag/routes.jsonl (sealed statements: open / door / ⟺ /
live, hypotheses, conclusion, the open statements each rests on), dag/graph.jsonl (what each sealed statement uses) and
dag/intake_graph.jsonl (intake theorems: hypotheses, conclusion, the axioms Lean prints, the source file). A name is matched
by its full name or by a unique suffix; a name found in neither file is shown as plain text. Which sealed door a route goes
through is read off Lean: a sealed door named in the route's door cell, or a sealed door or equivalence that one of its
intake doors uses (its `deps`, through its intake dependencies). Receipts and their verdicts are the rows of
compute/INDEX.md; intake folders are counted from the `source` of each intake theorem. Nothing on the page is a status
written by hand: an open input is a hypothesis of a door, as Lean prints it.
No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3 (standard library only)."""
import collections, fnmatch, html, json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
ROOT_NAME = 'RH.riemann_hypothesis'
NAME_RE = re.compile(r"^[A-Za-z_][\w.'′]*$")
DATE_RE = re.compile(r'(\d{4}-\d\d-\d\d)')


def load_jsonl(*p):
    with open(P(*p), encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def split_row(line):
    """The cells of one markdown table row; a `|` inside a code span does not split."""
    cells, cur, code = [], [], False
    for ch in line.strip():
        if ch == '`':
            code = not code
        if ch == '|' and not code:
            cells.append(''.join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    cells.append(''.join(cur).strip())
    return cells[1:-1] if len(cells) >= 2 else cells


def section(lines, start):
    """The lines of the `## <start>` section of STATE.md, heading excluded."""
    i0 = next(i for i, l in enumerate(lines) if l.startswith('## ' + start))
    i1 = next((i for i in range(i0 + 1, len(lines)) if lines[i].startswith('## ')), len(lines))
    return lines[i0 + 1:i1]


def first_table(sec):
    """(lines before the table, header cells, rows) of the first markdown table of a section."""
    i0 = next(i for i, l in enumerate(sec) if l.startswith('|'))
    i1 = next((i for i in range(i0, len(sec)) if not sec[i].startswith('|')), len(sec))
    rows = [split_row(l) for l in sec[i0:i1]]
    return sec[:i0], rows[0], rows[2:]


def main():
    R = {r['name']: r for r in load_jsonl('dag', 'routes.jsonl')}
    G = {r['name']: r for r in load_jsonl('dag', 'graph.jsonl')}
    I = {}
    for r in load_jsonl('dag', 'intake_graph.jsonl'):
        I.setdefault(r['name'], r)
    ALL = list(R) + [n for n in I if n not in R]
    SUF = collections.defaultdict(list)
    for n in ALL:
        parts = n.split('.')
        for k in range(len(parts)):
            SUF['.'.join(parts[k:])].append(n)

    # ---- receipts: the rows of compute/INDEX.md ----
    RC, RC_NAME, bad_rows = {}, collections.defaultdict(list), 0
    row_re = re.compile(r'^\| (\d{4}-\d\d-\d\d) \| ([^|]+?) \| (.*) \| \*\*([^*]+)\*\* \| (.*) \| \[([^\]]+)\]\(receipts/[^)]+\) \|$')
    with open(P('compute', 'INDEX.md'), encoding='utf-8') as f:
        for l in f:
            if not l.startswith('| 20'):
                continue
            m = row_re.match(l.rstrip('\n'))
            if not m:
                bad_rows += 1
                continue
            date, name, q, v, _nodes, rid = m.groups()
            RC[rid] = {'id': rid, 'date': date, 'name': name.strip(), 'v': v.strip(), 'q': q.strip(), 'routes': []}
            RC_NAME[name.strip()].append(rid)

    # ---- intake folders, with the theorems Lean reports under each ----
    FD = {}
    raw = P('intake', 'raw')
    for top in sorted(os.listdir(raw)):
        if not os.path.isdir(os.path.join(raw, top)):
            continue
        m = DATE_RE.search(top)
        FD[top] = {'k': top, 'date': m.group(1) if m else '', 'n': 0, 'doors': 0, 'equivs': 0, 'sorry': 0, 'routes': [], 'off': False}
        for sub in sorted(os.listdir(os.path.join(raw, top))):
            if os.path.isdir(os.path.join(raw, top, sub)):
                FD[top + '/' + sub] = {'k': top + '/' + sub, 'date': m.group(1) if m else '', 'n': 0, 'doors': 0, 'equivs': 0,
                                       'sorry': 0, 'routes': [], 'off': False}
    for r in I.values():
        parts = r['source'].split('/')
        keys = [parts[2]] + (['/'.join(parts[2:4])] if len(parts) >= 5 else [])
        for k in keys:
            if k in FD:
                FD[k]['n'] += 1
                FD[k]['doors'] += bool(r['door'])
                FD[k]['equivs'] += bool(r['equiv'])
                FD[k]['sorry'] += 'sorryAx' in r['axioms']
    FD_SHORT = collections.defaultdict(list)
    for k in FD:
        if '/' in k:
            FD_SHORT[k.split('/')[1]].append(k)

    def resolve_st(tok):
        if '*' in tok:
            m = [n for n in ALL if fnmatch.fnmatchcase(n, tok) or fnmatch.fnmatchcase(n, '*.' + tok)]
            return m if 0 < len(m) <= 12 else []
        if len(tok) < 5 or not NAME_RE.match(tok):
            return []
        m = SUF.get(tok, [])
        return m if 0 < len(m) <= 3 else []

    def resolve_rc(tok):
        if tok in RC:
            return [tok]
        return sorted(RC_NAME.get(tok, []))

    def resolve_fd(tok, ctx):
        t = tok.rstrip('/')
        if t.startswith('intake/raw/'):
            t = t[len('intake/raw/'):]
        if t in FD and ('/' in t or tok.endswith('/')):
            ctx['top'] = t.split('/')[0]
            return t
        c = FD_SHORT.get(t, [])
        if not c or not (tok.endswith('/') or '_' in t):
            return None
        same = [k for k in c if k.split('/')[0] == ctx.get('top')]
        return (same or sorted(c, key=lambda k: FD[k]['date']))[-1]

    def md(s, ctx):
        """Inline markdown of STATE.md to HTML: code spans (looked up), **bold**; everything else escaped."""
        def text(t):
            return re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', html.escape(t, quote=False))
        out, pos = [], 0
        for m in re.finditer(r'`([^`]+)`', s):
            out.append(text(s[pos:m.start()]))
            tok, pos = m.group(1), m.end()
            e = html.escape(tok, quote=False)
            st = resolve_st(tok)
            if st:
                for n in st:
                    if n not in ctx['st']:
                        ctx['st'].append(n)
                out.append(f'<a class="st" data-n="{html.escape(" ".join(st))}">{e}</a>')
                continue
            rc = resolve_rc(tok)
            if rc:
                for x in rc:
                    if x not in ctx['rc']:
                        ctx['rc'].append(x)
                out.append(f'<a class="rc" data-r="{html.escape(rc[-1])}">{e}</a>')
                continue
            fd = resolve_fd(tok, ctx)
            if fd:
                if fd not in ctx['fd']:
                    ctx['fd'].append(fd)
                out.append(f'<code class="fd" data-f="{html.escape(fd)}">{e}</code>')
                continue
            out.append(f'<code>{e}</code>')
        out.append(text(s[pos:]))
        return ''.join(out)

    new_ctx = lambda: {'st': [], 'rc': [], 'fd': []}
    is_door = lambda n: (R[n]['door'] or R[n]['equiv']) if n in R else (I[n]['door'] or I[n]['equiv'])
    # The root's own proof, from Lean: the door it applies last, and what it applies that door to.
    root_deps = G[ROOT_NAME]['deps']
    final = [d for d in root_deps if R[d]['door'] or R[d]['equiv']]

    def lands(n):
        """The sealed doors and equivalences a door goes through, read off Lean."""
        if n in R:
            return [n]
        seen, todo, sealed = {n}, [n], []
        while todo:
            x = I[todo.pop()]
            sealed += [d for d in x['deps'] if d in R and d not in sealed]
            for y in x['intake_deps']:
                if y in I and y not in R and y not in seen:
                    seen.add(y)
                    todo.append(y)
        direct = [d for d in I[n]['deps'] if d in R and (R[d]['door'] or R[d]['equiv'])]
        return direct or [d for d in sealed if R[d]['door'] or R[d]['equiv']]

    with open(P('dag', 'STATE.md'), encoding='utf-8') as f:
        lines = f.read().split('\n')
    title = lines[0].lstrip('# ').strip()

    # ---- §4: the routes ----
    pre, head, rows = first_table(section(lines, '4.'))
    assert [h.split(' ')[0] for h in head] == ['route', 'door', 'proved', 'open', 'where'], head
    used, routes, mids, short_rows = [], [], [], 0
    lede4 = md(' '.join(l for l in pre if l.strip()), new_ctx())
    for i, cells in enumerate(rows):
        if len(cells) != 5:
            short_rows += 1
            cells = (cells + [''] * 5)[:5]
        ctx = new_ctx()
        t = md(cells[0], ctx)
        door_ctx = new_ctx()
        door_ctx.update(top=None)
        door = md(cells[1], door_ctx)
        for k in ('st', 'rc', 'fd'):
            ctx[k] += [x for x in door_ctx[k] if x not in ctx[k]]
        proved, opn, where = md(cells[2], ctx), md(cells[3], ctx), md(cells[4], ctx)
        doors = [n for n in door_ctx['st'] if is_door(n)]
        land, via = [], {}
        for n in doors:
            ls = lands(n)
            via[n] = ls
            for d in ls:
                if d not in land:
                    land.append(d)
        named_sealed = [n for n in doors if n in R]
        for d in land:
            if d not in mids:
                mids.append(d)
        for x in ctx['rc']:
            RC[x]['routes'].append(i)
        for x in ctx['fd']:
            FD[x]['routes'].append(i)
        dates = [RC[x]['date'] for x in ctx['rc']] + [FD[x]['date'] for x in ctx['fd'] if FD[x]['date']]
        routes.append({'t': t, 'door': door, 'proved': proved, 'open': opn, 'where': where, 'doors': doors,
                       'also': [n for n in door_ctx['st'] if not is_door(n)], 'via': via, 'land': land,
                       'named': named_sealed, 'rc': ctx['rc'], 'fd': ctx['fd'], 'latest': max(dates) if dates else '',
                       # on the live path: names a sealed door under the root's proof, other than the root's last step
                       'live': any(n in R and R[n]['live'] and n not in final and n != ROOT_NAME for n in doors),
                       'sorry': [n for n in doors if n in I and n not in R and 'sorryAx' in I[n]['axioms']]})
        used += ctx['st'] + land

    # ---- §10: the kinds of open input; §5: intake not on a route ----
    ctx = new_ctx()
    pre10, head10, rows10 = first_table(section(lines, '10.'))
    kinds = {'head': [md(h, ctx) for h in head10], 'rows': [[md(c, ctx) for c in r] for r in rows10],
             'lede': md(' '.join(l for l in pre10 if l.strip() and not l.startswith('Read:') and not l.startswith('`dag/')
                                 and not l.startswith('`forbidden')), ctx)}
    used += ctx['st']
    ctx = new_ctx()
    ctx.update(top=None)
    _pre5, head5, rows5 = first_table(section(lines, '5.'))
    other = {'head': [md(h, ctx) for h in head5], 'rows': [[md(c, ctx) for c in r] for r in rows5]}
    used += ctx['st']
    for x in ctx['fd']:
        FD[x]['off'] = True

    nodes = {}
    for n in dict.fromkeys(used + [ROOT_NAME] + root_deps + R[ROOT_NAME]['reaches_open']):
        if n in R:
            r = R[n]
            nodes[n] = {'k': 's', 'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': r['live'], 'h': r['hyps'],
                        'c': r['concl'], 'ro': r['reaches_open'], 'ub': len(r['used_by_doors'])}
        else:
            r = I[n]
            nodes[n] = {'k': 'i', 'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': False, 'h': r['hyps'],
                        'c': r['concl'], 'ax': r['axioms'], 'src': r['source'][len('intake/raw/'):]}
    ctx = new_ctx()
    for x in RC.values():   # the question of each run, with its code spans looked up like the rest
        x['qh'] = md(x['q'], ctx)
    for n in ctx['st']:
        if n not in nodes:
            r = R.get(n) or I[n]
            nodes[n] = ({'k': 's', 'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': r['live'], 'h': r['hyps'], 'c': r['concl'],
                         'ro': r['reaches_open'], 'ub': len(r['used_by_doors'])} if n in R else
                        {'k': 'i', 'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': False, 'h': r['hyps'], 'c': r['concl'],
                         'ax': r['axioms'], 'src': r['source'][len('intake/raw/'):]})
    sorry = [n for n, r in I.items() if n not in R and 'sorryAx' in r['axioms']]
    data = {
        'title': title, 'lede4': lede4, 'root': ROOT_NAME, 'final': final, 'rootdeps': root_deps, 'routes': routes, 'mids': mids,
        'kinds': kinds, 'other': other,
        'nodes': nodes, 'rc': sorted(RC.values(), key=lambda x: (x['date'], x['id']), reverse=True),
        'fd': sorted((x for x in FD.values() if x['date'] and (x['n'] or x['routes'] or x['off']) and '/' in x['k']),
                     key=lambda x: (x['date'], x['k']), reverse=True),
        'counts': {'sealed': len(R), 's_doors': sum(r['door'] for r in R.values()), 's_equiv': sum(r['equiv'] for r in R.values()),
                   's_open': sum(r['open'] for r in R.values()), 's_live': sum(r['live'] for r in R.values()),
                   'intake': len([n for n in I if n not in R]), 'i_doors': sum(r['door'] for n, r in I.items() if n not in R),
                   'i_equiv': sum(r['equiv'] for n, r in I.items() if n not in R), 'i_sorry': len(sorry),
                   'i_sorry_doors': sum(1 for n in sorry if I[n]['door'] or I[n]['equiv'])},
    }
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'routes.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    nodoor = [re.sub(r'<[^>]+>', '', r['t']) for r in routes if not r['doors']]
    print(f'routesview: {len(routes)} routes from STATE.md §4 ({short_rows} malformed rows), {sum(len(r["doors"]) for r in routes)} doors '
          f'found in Lean ({sum(1 for r in routes for n in r["doors"] if n in R)} sealed), {len(mids)} sealed doors gone through; '
          f'routes with no door in the Lean data: {nodoor or "none"}; {len(rows10)} kinds, {len(rows5)} off-route rows; '
          f'{len(RC)} receipts ({bad_rows} INDEX.md rows not parsed), {len(data["fd"])} dated intake folders; '
          f'wrote dag/viewer/routes.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Routes to RH</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --door-bg:#eaf0ff; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua",Georgia,serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.55 var(--sans)}

a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:5px 12px;
  display:flex;flex-wrap:nowrap;gap:10px;align-items:center}
header h1{font-size:14px;margin:0;font-weight:650;white-space:nowrap}
header nav{display:flex;gap:2px}
header nav.sec{flex:1;min-width:0;overflow-x:auto;white-space:nowrap;scrollbar-width:thin;
  -webkit-mask-image:linear-gradient(90deg,#000 94%,transparent);mask-image:linear-gradient(90deg,#000 94%,transparent)}
header nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header nav a:hover{background:var(--soft);text-decoration:none}
header details{position:relative;flex:none}
header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header summary::-webkit-details-marker{display:none}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);border:1px solid var(--line);
  border-radius:10px;padding:6px;box-shadow:0 6px 24px rgba(0,0,0,.16);min-width:200px}
@media (max-width:600px){header h1{display:none}}
html{scroll-padding-top:calc(var(--hdr,38px) + 10px)}
.spacer{flex:1}

main{max-width:1180px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 44px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
.lede{color:var(--muted);margin:0 0 14px;max-width:880px}
.mono,code,pre{font-family:var(--mono);font-size:12.5px}
code{overflow-wrap:anywhere}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-intake{color:var(--door);background:var(--door-bg)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-date{color:var(--muted);border-color:var(--line)}
.b-sorry{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.v-pos{color:var(--sealed);background:var(--sealed-bg)} .v-neg{color:var(--open);background:var(--open-bg)}
.v-mixed{color:var(--live);background:var(--live-bg)} .v-inc,.v-other{color:var(--muted);border-color:var(--line)}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.stats{display:flex;flex-wrap:wrap;gap:10px;margin:0 0 14px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:132px}
.stat b{display:block;font-size:20px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:6px 18px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.legend svg{vertical-align:-3px;margin-right:5px}
a.st{font-family:var(--mono);font-size:12.5px;overflow-wrap:anywhere}
a.st.k-s{color:var(--sealed)} a.st.k-i{color:var(--door)} a.st.o{color:var(--open)}
a.st.dr{text-decoration:underline;text-decoration-style:dotted;text-underline-offset:3px}
a.rc{font-family:var(--mono);font-size:12.5px;border-bottom:1px dashed currentColor}
a.rc.v-pos,a.rc.v-neg,a.rc.v-mixed,a.rc.v-inc,a.rc.v-other{background:none}
code.fd{color:var(--muted)}
#mapwrap{overflow-x:auto}
#map{display:block;min-width:900px;width:100%}
#map text{font-family:var(--sans);font-size:12.5px;fill:var(--ink)}
#map .colh{fill:var(--muted);font-size:11.5px}
#map .mid text{font-family:var(--mono);font-size:11px}
#map .mid rect{fill:var(--sealed-bg);stroke:var(--sealed);stroke-width:1}
#map .mid.live rect{fill:var(--live-bg);stroke:var(--live)}
#map .mid.eq rect{fill:var(--equiv-bg);stroke:var(--equiv)}
#map .rootn rect{fill:var(--panel);stroke:var(--ink);stroke-width:1.5}
#map .rootn text{font-family:var(--mono);font-size:12px;font-weight:650}
#map .e{fill:none;stroke:var(--muted);stroke-width:1.2;opacity:.55}
#map .e.applied{stroke-dasharray:4 3;stroke:var(--door)}
#map .e.named{stroke:var(--sealed)}
#map .e.live{stroke:var(--live);stroke-width:2;opacity:.95}
#map .rt{cursor:pointer} #map .mid{cursor:default}
#map .rt circle{fill:var(--panel);stroke:var(--muted);stroke-width:1.3}
#map .rt.live circle{fill:var(--live);stroke:var(--live)}
#map .rt.nolean circle{stroke-dasharray:2 2}
#map .rt.new text{font-weight:650}
#map.hl .e:not(.on){opacity:.07} #map.hl .rt:not(.on),#map.hl .mid:not(.on){opacity:.3}
#map.hl .e.on{opacity:1;stroke-width:2}
.controls{display:flex;flex-wrap:wrap;gap:8px 12px;align-items:center;margin:0 0 14px}
.controls input[type=search],.controls select{font:inherit;font-size:13.5px;padding:5px 10px;border:1px solid var(--line);
  background:var(--panel);color:var(--ink);border-radius:8px}
.controls input[type=search]{min-width:240px;flex:1;max-width:380px}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden;background:var(--panel);flex-wrap:wrap}
.seg button{font:inherit;font-size:13px;padding:5px 11px;border:0;background:none;color:var(--muted);cursor:pointer}
.seg button.on{background:var(--ink);color:var(--bg)}
.count{color:var(--muted);font-size:13px}
.route{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px;margin:0 0 12px}
.route.is-live{border-color:var(--live)}
.route:target{box-shadow:0 0 0 2px var(--accent)}
.rhead{display:flex;flex-wrap:wrap;gap:6px 10px;align-items:baseline;margin:0 0 10px}
.rhead h3{font-size:16.5px;margin:0;font-weight:650}
.rhead .num{color:var(--muted);font-family:var(--mono);font-size:12px}
.steps{display:grid;grid-template-columns:1fr 1fr 1fr;gap:10px}
@media (max-width:860px){.steps{grid-template-columns:1fr}}
.step{border:1px solid var(--line);border-top:3px solid var(--muted);border-radius:8px;padding:8px 10px;min-width:0;font-size:13.5px;line-height:1.5}
.step h5{margin:0 0 4px;font-size:11.5px;font-weight:650;letter-spacing:.04em;text-transform:uppercase;color:var(--muted)}
.s-proved{border-top-color:var(--sealed)} .s-open{border-top-color:var(--open);background:var(--open-bg)} .s-door{border-top-color:var(--door)}
.tx{max-height:10.6em;overflow:hidden;position:relative}
.tx.clip::after{content:"";position:absolute;left:0;right:0;bottom:0;height:2.2em;background:linear-gradient(transparent,var(--panel))}
.s-open .tx.clip::after{background:linear-gradient(transparent,var(--open-bg))}
.route.all .tx{max-height:none} .route.all .tx.clip::after{display:none}
.rfoot{display:flex;flex-wrap:wrap;gap:6px 14px;align-items:baseline;margin:10px 0 0;font-size:13px;color:var(--muted)}
.rfoot .where{flex:1;min-width:260px}
.btn{font:inherit;font-size:12.5px;padding:3px 10px;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:7px;cursor:pointer}
.btn:hover{background:var(--soft)}
details.lean{margin:10px 0 0;border-top:1px solid var(--line);padding-top:8px}
details.lean summary{cursor:pointer;font-size:13px;color:var(--muted)}
.ld{margin:10px 0 0;padding:8px 10px;border:1px solid var(--line);border-radius:8px;min-width:0}
.ld .nm{font-family:var(--mono);font-size:12.5px;overflow-wrap:anywhere;font-weight:650}
.ld pre{margin:4px 0 0;white-space:pre-wrap;overflow-wrap:anywhere;background:var(--soft);border-radius:6px;padding:6px 8px;font-size:12px;line-height:1.45}
.ld .k{font-size:11.5px;color:var(--muted);margin:8px 0 0;letter-spacing:.03em;text-transform:uppercase}
.ld .ax{font-size:12.5px;color:var(--muted);margin:6px 0 0}
.ld .ax b{color:var(--open)}
.tbl{overflow-x:auto;background:var(--panel);border:1px solid var(--line);border-radius:12px}
table{border-collapse:collapse;width:100%;font-size:13.5px}
th,td{text-align:left;vertical-align:top;padding:8px 12px;border-bottom:1px solid var(--line)}
th{font-size:11.5px;font-weight:650;letter-spacing:.04em;text-transform:uppercase;color:var(--muted);white-space:nowrap}
tr:last-child td{border-bottom:0}
td.n{font-family:var(--mono);font-variant-numeric:tabular-nums;white-space:nowrap}
td.q{color:var(--muted);font-size:13px;min-width:280px}
tr:target td{background:var(--live-bg)}
.rl{white-space:nowrap}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:420px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none;overflow-wrap:anywhere}
#tip .mono{font-size:12px}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>Routes to RH</h1>
  <nav class="sec"><a href="#map-s">Map</a><a href="#routes-s">Routes</a><a href="#kinds-s">Open inputs</a><a href="#new-s">Latest</a><a href="#other-s">Off the routes</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="zeros.html">Zeros</a><a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="map-s">
  <h2>Every route, and the sealed door it goes through</h2>
  <p class="lede">A route is a theorem "hypothesis ⇒ RH" (a door) with whatever is proved towards its hypothesis. On the left are
  the routes of <span class="mono">dag/STATE.md</span> §4. In the middle are the sealed doors and equivalences they reach RH
  through, read off Lean: a sealed door the route names, or one that an intake door of the route uses. The root theorem
  <span class="mono" id="rootname"></span> is itself a door; what it rests on is shown beside it. No line here is a proof: each
  door still has its hypothesis.</p>
  <div class="stats" id="stats"></div>
  <div class="chart">
    <h4>Routes → sealed doors → RH</h4><div class="cap">hover a route or a door to trace it; click a route to open it below</div>
    <div id="mapwrap"><svg id="map"></svg></div>
    <div class="legend">
      <span><svg width="26" height="8"><line x1="0" y1="4" x2="26" y2="4" stroke="var(--live)" stroke-width="2"/></svg>under the root's proof (live)</span>
      <span><svg width="26" height="8"><line x1="0" y1="4" x2="26" y2="4" stroke="var(--sealed)" stroke-width="1.4"/></svg>sealed door named by the route</span>
      <span><svg width="26" height="8"><line x1="0" y1="4" x2="26" y2="4" stroke="var(--door)" stroke-width="1.4" stroke-dasharray="4 3"/></svg>sealed door used by an intake door of the route</span>
      <span><span class="badge b-equiv">⟺</span>an equivalence with RH</span>
      <span><b>bold</b> route: intake or a receipt dated on or after <span id="newdate"></span></span>
    </div>
  </div>
  <p class="note" id="map-note"></p>
</section>

<section id="routes-s">
  <h2>The routes, one by one</h2>
  <p class="lede" id="lede4"></p>
  <div class="controls">
    <input id="q" type="search" placeholder="Search routes, statements, folders…" aria-label="Search routes">
    <span class="seg" id="seg"><button data-f="all" class="on">All</button><button data-f="live">Live</button><button data-f="sealed">Has a sealed door</button><button data-f="intake">Has an intake door</button><button data-f="new">New</button></span>
    <label class="count">order <select id="sort"><option value="state">as in STATE.md</option><option value="latest">latest work first</option></select></label>
    <span class="count" id="rcount"></span>
  </div>
  <div id="routes"></div>
</section>

<section id="kinds-s">
  <h2>What the open inputs are</h2>
  <p class="lede" id="kinds-lede"></p>
  <div class="tbl"><table id="kinds"></table></div>
</section>

<section id="new-s">
  <h2>Latest intake and runs</h2>
  <p class="lede">Intake folders (by the date in their name) with the theorems Lean reports under each, and the runs of
  <span class="mono">compute/INDEX.md</span> with their recorded verdicts, each against the routes of §4 that name it. A
  folder or a run that §4 does not name is marked so; it may be named elsewhere in <span class="mono">dag/STATE.md</span>.</p>
  <div class="controls"><label class="count">dated on or after <select id="since"></select></label><span class="count" id="ncount"></span></div>
  <div class="tbl" style="margin-bottom:14px"><table id="fds"></table></div>
  <div class="tbl"><table id="rcs"></table></div>
</section>

<section id="other-s">
  <h2>Intake not on a route</h2>
  <p class="lede">The table of <span class="mono">dag/STATE.md</span> §5, as written.</p>
  <div class="tbl"><table id="other"></table></div>
</section>

<footer>Generated by <span class="mono">scripts/routesview.py</span>. Route text, the kinds and the off-route table are
<span class="mono">dag/STATE.md</span> §4, §10, §5 as written there (<span id="ftitle"></span>). Every status, hypothesis,
conclusion and axiom list is Lean's: <span class="mono">dag/routes.jsonl</span> and <span class="mono">dag/graph.jsonl</span>
for sealed statements, <span class="mono">dag/intake_graph.jsonl</span> for intake. Verdicts are the rows of
<span class="mono">compute/INDEX.md</span>. A name the page could not find in the Lean data is left as plain text.</footer>
</main>
<div id="tip"></div>
<script>
const D = /*__DATA__*/;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.split('.').slice(-1)[0];
const NODE = n => D.nodes[n] || null;
const RC = {}; D.rc.forEach(r => RC[r.id] = r);
const FD = {}; D.fd.forEach(f => FD[f.k] = f);
const plain = h => { const d = document.createElement('div'); d.innerHTML = h; return d.textContent; };
const vlink = n => { const x = NODE(n); if (!x) return 'index.html#/search/' + encodeURIComponent(short(n));
  if (x.d || x.e) return 'index.html#/door/' + encodeURIComponent(n);
  return x.k === 's' ? 'index.html#/node/' + encodeURIComponent(n) : 'index.html#/search/' + encodeURIComponent(short(n)); };
const vclass = v => { const u = v.toUpperCase(); return u.startsWith('POS') ? 'v-pos' : u.startsWith('NEG') ? 'v-neg' : (u === 'MIXED' || u === 'PARTIAL') ? 'v-mixed' : u === 'INCONCLUSIVE' ? 'v-inc' : 'v-other'; };
function badges(n){ const x = NODE(n); if (!x) return '';
  let s = x.k === 's' ? (x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>') : '<span class="badge b-intake">intake</span>';
  if (x.k === 's' && !x.o && x.ro.length) s += `<span class="badge b-rests">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>';
  if (x.ax && x.ax.includes('sorryAx')) s += '<span class="badge b-sorry">sorryAx</span>';
  return s; }
function stTip(names){ return names.map(n => { const x = NODE(n); if (!x) return esc(n);
  const c = x.c.length > 220 ? x.c.slice(0, 220) + '…' : x.c;
  return `<div class="mono">${esc(n)}</div><div style="margin:3px 0">${badges(n)}</div><div class="mono" style="color:var(--muted)">${x.h.length} hypothes${x.h.length === 1 ? 'is' : 'es'} ⊢ ${esc(c)}</div>`; }).join('<hr style="border:0;border-top:1px solid var(--line);margin:6px 0">'); }
const rlinks = idx => idx.length ? idx.map(i => `<a class="rl" href="#r-${i}">${esc(plain(D.routes[i].t))}</a>`).join(', ') : '<span style="color:var(--muted)">not named in §4</span>';

// every looked-up name in the STATE.md text: link, colour, tooltip
function decorate(root){
  root.querySelectorAll('a.st').forEach(a => { const names = a.dataset.n.split(' '), x = NODE(names[0]); a.href = vlink(names[0]); a.target = '_blank';
    if (x){ a.classList.add(x.k === 's' ? 'k-s' : 'k-i'); if (x.o) a.classList.add('o'); if (x.d || x.e) a.classList.add('dr'); }
    a.dataset.tip = stTip(names) + (names.length > 1 ? `<div style="color:var(--muted);margin-top:4px">${names.length} statements match this name</div>` : ''); });
  root.querySelectorAll('a.rc').forEach(a => { const r = RC[a.dataset.r]; if (!r) return; a.href = '#rc-' + r.id; a.classList.add(vclass(r.v));
    a.dataset.tip = `<div class="mono">${esc(r.id)}</div><div style="margin:3px 0"><span class="badge ${vclass(r.v)}">${esc(r.v)}</span></div><div style="color:var(--muted)">${esc(r.q.length > 260 ? r.q.slice(0, 260) + '…' : r.q)}</div>`; });
  root.querySelectorAll('code.fd').forEach(c => { const f = FD[c.dataset.f]; if (!f) { c.dataset.tip = `<div class="mono">intake/raw/${esc(c.dataset.f)}</div>`; return; }
    c.dataset.tip = `<div class="mono">intake/raw/${esc(f.k)}</div><div style="color:var(--muted)">${f.n} theorems in the Lean data · ${f.doors} doors · ${f.equivs} ⟺${f.sorry ? ' · ' + f.sorry + ' with sorryAx' : ''}</div>`; });
}

// ---------- dates: what counts as new ----------
const DATES = [...new Set(D.fd.map(f => f.date).concat(D.rc.map(r => r.date)))].sort().reverse();
const NEWDATE = DATES[Math.min(2, DATES.length - 1)];
const isNew = r => r.latest && r.latest >= NEWDATE;

// ---------- stats ----------
(function(){ const c = D.counts, root = NODE(D.root);
  $('rootname').textContent = D.root;
  $('stats').innerHTML = [[D.routes.length, 'routes in STATE.md §4'], [c.s_doors, 'sealed doors'], [c.s_equiv, 'sealed equivalences with RH'],
    [c.s_open, 'open sealed statements'], [c.i_doors, 'intake doors'], [c.i_equiv, 'intake equivalences'], [c.i_sorry_doors, 'intake doors carrying sorryAx']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  const st = n => `<a class="st" data-n="${esc(n)}">${esc(n)}</a>`;
  $('map-note').innerHTML = `The root ${st(D.root)} applies ${D.rootdeps.map(st).join(' to ')} and rests on ${root.ro.length} open statement${root.ro.length === 1 ? '' : 's'}: `
    + root.ro.map(st).join(', ') + `. A route is drawn on the live path when it names a sealed door under the root's proof other than that last step. `
    + `${c.sealed} sealed statements, ${c.s_live} of them under the root; ${c.intake} intake theorems.`;
  $('newdate').textContent = NEWDATE; $('ftitle').textContent = D.title; $('lede4').innerHTML = D.lede4;
})();

// ---------- the map ----------
function drawMap(){
  const R = D.routes, M = D.mids, W = 1120, top = 34, rowH = 27, midH = 22;
  const bodyH = Math.max(R.length * rowH, M.length * midH), H = top + bodyH + 16;
  const xL = 318, xM = 560, mw = 318, xR = 1010, rw = 104;
  const ry = i => top + (i + .5) * bodyH / R.length, my = j => top + (j + .5) * bodyH / M.length, rooty = top + bodyH / 2;
  const midIdx = {}; M.forEach((n, j) => midIdx[n] = j);
  // label of a sealed door: its shortest suffix that no other door in the column shares
  const midLab = n => { const p = n.split('.'); for (let k = 1; k <= p.length; k++){ const s = p.slice(-k).join('.');
    if (M.filter(m => m === s || m.endsWith('.' + s)).length === 1) return s; } return n; };
  let s = `<text class="colh" x="${xL}" y="14" text-anchor="end">route (STATE.md §4)</text><text class="colh" x="${xM}" y="14">sealed door or equivalence it goes through (Lean)</text><text class="colh" x="${xR}" y="14">root</text>`;
  R.forEach((r, i) => r.land.forEach(n => { const j = midIdx[n], y0 = ry(i), y1 = my(j), named = r.named.includes(n), live = r.live && NODE(n).l && !D.final.includes(n);
    s += `<path class="e ${named ? 'named' : 'applied'}${live ? ' live' : ''}" data-r="${i}" data-m="${j}" d="M${xL + 7},${y0} C${xL + 110},${y0} ${xM - 110},${y1} ${xM},${y1}"/>`; }));
  M.forEach((n, j) => { const y = my(j), x = NODE(n); s += `<path class="e named${x.l ? ' live' : ''}" data-m="${j}" d="M${xM + mw},${y} C${xM + mw + 60},${y} ${xR - 60},${rooty} ${xR},${rooty}"/>`; });
  R.forEach((r, i) => { const y = ry(i), t = plain(r.t);
    s += `<g class="rt${r.live ? ' live' : ''}${r.doors.length ? '' : ' nolean'}${isNew(r) ? ' new' : ''}" data-r="${i}" data-tip="${esc(`<b>${esc(t)}</b><div style="color:var(--muted)">${r.doors.length} door${r.doors.length === 1 ? '' : 's'} found in Lean (${r.doors.filter(n => NODE(n).k === 's').length} sealed)${r.latest ? ' · latest work ' + r.latest : ''}</div>`)}">
      <rect x="0" y="${y - rowH / 2}" width="${xL + 8}" height="${rowH}" fill="transparent"/><text x="${xL - 10}" y="${y + 4}" text-anchor="end">${esc(t.length > 44 ? t.slice(0, 43) + '…' : t)}</text><circle cx="${xL}" cy="${y}" r="4.5"/></g>`; });
  M.forEach((n, j) => { const y = my(j), x = NODE(n), lab = midLab(n);
    s += `<g class="mid${x.l ? ' live' : ''}${x.e && !x.d ? ' eq' : ''}" data-m="${j}" data-tip="${esc(stTip([n]))}"><a href="${vlink(n)}" target="_blank"><rect x="${xM}" y="${y - 9}" width="${mw}" height="18" rx="4"/><text x="${xM + 8}" y="${y + 3.5}">${esc(lab.length > 44 ? lab.slice(0, 43) + '…' : lab)}</text></a></g>`; });
  s += `<g class="rootn" data-tip="${esc(stTip([D.root]))}"><rect x="${xR}" y="${rooty - 17}" width="${rw}" height="34" rx="6"/><text x="${xR + rw / 2}" y="${rooty - 1}" text-anchor="middle">Riemann</text><text x="${xR + rw / 2}" y="${rooty + 12}" text-anchor="middle">Hypothesis</text></g>`;
  const svg = $('map'); svg.setAttribute('viewBox', `0 0 ${W} ${H}`); svg.innerHTML = s;
  const hl = (sel) => { svg.classList.add('hl'); svg.querySelectorAll(sel).forEach(e => e.classList.add('on')); };
  const clear = () => { svg.classList.remove('hl'); svg.querySelectorAll('.on').forEach(e => e.classList.remove('on')); };
  svg.querySelectorAll('.rt').forEach(g => { const i = g.dataset.r;
    g.addEventListener('pointerenter', () => { clear(); hl(`.rt[data-r="${i}"], .e[data-r="${i}"]`);
      D.routes[i].land.forEach(n => hl(`.mid[data-m="${midIdx[n]}"], .e[data-m="${midIdx[n]}"]:not([data-r])`)); });
    g.addEventListener('pointerleave', clear);
    g.addEventListener('click', () => { showAll(); const el = $('r-' + i); if (el){ location.hash = 'r-' + i; el.scrollIntoView({block: 'start'}); } }); });
  svg.querySelectorAll('.mid').forEach(g => { const j = g.dataset.m;
    g.addEventListener('pointerenter', () => { clear(); hl(`.mid[data-m="${j}"], .e[data-m="${j}"]`);
      svg.querySelectorAll(`.e[data-m="${j}"][data-r]`).forEach(e => hl(`.rt[data-r="${e.dataset.r}"]`)); });
    g.addEventListener('pointerleave', clear); });
}

// ---------- the routes ----------
function leanBlock(n, r){ const x = NODE(n); if (!x) return '';
  const via = (r.via[n] || []).filter(d => d !== n);
  return `<div class="ld"><div><a class="nm" href="${vlink(n)}" target="_blank">${esc(n)}</a></div><div style="margin:4px 0 0">${badges(n)}</div>
    <div class="k">${x.h.length ? 'hypotheses, as Lean prints them' : 'no hypotheses'}</div>${x.h.map(h => `<pre>${esc(h)}</pre>`).join('')}
    <div class="k">conclusion</div><pre>${esc(x.c)}</pre>
    ${x.k === 's' && x.ro.length ? `<div class="ax">rests on open: ${x.ro.map(o => `<a class="st" data-n="${esc(o)}">${esc(o)}</a>`).join(', ')}</div>` : ''}
    ${via.length ? `<div class="ax">goes through sealed: ${via.map(o => `<a class="st" data-n="${esc(o)}">${esc(short(o))}</a>`).join(', ')}</div>` : ''}
    ${x.k === 'i' ? `<div class="ax">axioms: ${x.ax.map(a => a === 'sorryAx' ? '<b>sorryAx</b>' : esc(a)).join(', ') || 'none'} · <span class="mono">intake/raw/${esc(x.src)}</span></div>` : ''}</div>`; }
function routeCard(r, i){
  const ns = r.doors.filter(n => NODE(n).k === 's').length, ni = r.doors.length - ns;
  let b = '';
  if (r.live) b += '<span class="badge b-live">live</span>';
  if (ns) b += `<span class="badge b-sealed">${ns} sealed door${ns === 1 ? '' : 's'}</span>`;
  if (ni) b += `<span class="badge b-intake">${ni} intake door${ni === 1 ? '' : 's'}</span>`;
  if (!r.doors.length) b += '<span class="badge b-date">no door found in the Lean data</span>';
  if (r.sorry.length) b += `<span class="badge b-sorry">${r.sorry.length} with sorryAx</span>`;
  if (r.latest) b += `<span class="badge b-date">latest work ${r.latest}</span>`;
  const rcs = r.rc.map(id => `<a class="rc" data-r="${esc(id)}">${esc(RC[id].name)}</a> <span class="badge ${vclass(RC[id].v)}">${esc(RC[id].v)}</span>`).join(' ');
  return `<article class="route${r.live ? ' is-live' : ''}" id="r-${i}">
    <div class="rhead"><span class="num">${i + 1}</span><h3>${r.t}</h3><span>${b}</span></div>
    <div class="steps">
      <div class="step s-proved"><h5>Proved on the route</h5><div class="tx">${r.proved || '—'}</div></div>
      <div class="step s-open"><h5>Open input: the attack point</h5><div class="tx">${r.open || '—'}</div></div>
      <div class="step s-door"><h5>Door ⇒ RH</h5><div class="tx">${r.door || '—'}</div></div>
    </div>
    <div class="rfoot"><span class="where"><b>Where</b> ${r.where || '—'}</span>${rcs ? `<span><b>Runs</b> ${rcs}</span>` : ''}<button class="btn more" hidden>Show all</button></div>
    ${r.doors.length ? `<details class="lean"><summary>Read from Lean: ${r.doors.length} door${r.doors.length === 1 ? '' : 's'}${r.also.length ? ', ' + r.also.length + ' other statement' + (r.also.length === 1 ? '' : 's') + ' named in the door cell' : ''}</summary>
      ${r.doors.map(n => leanBlock(n, r)).join('')}
      ${r.also.length ? `<div class="ax" style="margin-top:10px;font-size:12.5px;color:var(--muted)">also named, not doors: ${r.also.map(o => `<a class="st" data-n="${esc(o)}">${esc(short(o))}</a>`).join(', ')}</div>` : ''}</details>` : ''}
  </article>`; }
let FILT = 'all';
const HAY = D.routes.map(r => (plain(r.t + ' ' + r.door + ' ' + r.proved + ' ' + r.open + ' ' + r.where) + ' ' + r.doors.join(' ') + ' ' + r.fd.join(' ') + ' ' + r.rc.join(' ')).toLowerCase());
function drawRoutes(){
  const q = $('q').value.trim().toLowerCase(), order = D.routes.map((_, i) => i);
  if ($('sort').value === 'latest') order.sort((a, b) => (D.routes[b].latest || '').localeCompare(D.routes[a].latest || '') || a - b);
  const keep = order.filter(i => { const r = D.routes[i];
    if (FILT === 'live' && !r.live) return false;
    if (FILT === 'sealed' && !r.doors.some(n => NODE(n).k === 's')) return false;
    if (FILT === 'intake' && !r.doors.some(n => NODE(n).k === 'i')) return false;
    if (FILT === 'new' && !isNew(r)) return false;
    return !q || q.split(/\s+/).every(w => HAY[i].includes(w)); });
  const box = $('routes'); box.innerHTML = keep.map(i => routeCard(D.routes[i], i)).join('') || '<p class="note">No route matches.</p>';
  $('rcount').textContent = `${keep.length} of ${D.routes.length} routes` + (FILT === 'new' ? ` with intake or a run dated on or after ${NEWDATE}` : '');
  decorate(box);
  box.querySelectorAll('.route').forEach(a => { let clipped = false;
    a.querySelectorAll('.tx').forEach(t => { if (t.scrollHeight > t.clientHeight + 2){ t.classList.add('clip'); clipped = true; } });
    const btn = a.querySelector('.more'); if (clipped){ btn.hidden = false;
      btn.addEventListener('click', () => { const on = a.classList.toggle('all'); btn.textContent = on ? 'Show less' : 'Show all'; }); } });
}
function showAll(){ if (FILT !== 'all' || $('q').value){ FILT = 'all'; $('q').value = ''; document.querySelectorAll('#seg button').forEach(b => b.classList.toggle('on', b.dataset.f === 'all')); drawRoutes(); } }
$('q').addEventListener('input', drawRoutes); $('sort').addEventListener('change', drawRoutes);
document.querySelectorAll('#seg button').forEach(b => b.addEventListener('click', () => { FILT = b.dataset.f;
  document.querySelectorAll('#seg button').forEach(x => x.classList.toggle('on', x === b)); drawRoutes(); }));

// ---------- tables ----------
function table(el, t){ el.innerHTML = `<thead><tr>${t.head.map(h => `<th>${h}</th>`).join('')}</tr></thead><tbody>${t.rows.map(r => `<tr>${r.map(c => `<td>${c}</td>`).join('')}</tr>`).join('')}</tbody>`; decorate(el); }
table($('kinds'), D.kinds); $('kinds-lede').innerHTML = D.kinds.lede; decorate($('kinds-lede'));
table($('other'), D.other);
function drawNew(){
  const since = $('since').value, fds = D.fd.filter(f => f.date >= since), rcs = D.rc.filter(r => r.date >= since);
  $('fds').innerHTML = `<thead><tr><th>date</th><th>intake folder</th><th>theorems</th><th>doors</th><th>equivalences</th><th>sorryAx</th><th>named on route</th></tr></thead><tbody>`
    + (fds.map(f => `<tr><td class="n">${f.date}</td><td class="mono">${esc(f.k)}</td><td class="n">${f.n}</td><td class="n">${f.doors}</td><td class="n">${f.equivs}</td><td class="n">${f.sorry || ''}</td><td>${f.routes.length ? rlinks(f.routes) : f.off ? '<span style="color:var(--muted)">§5, not on a route</span>' : rlinks([])}</td></tr>`).join('')
       || '<tr><td colspan="7" style="color:var(--muted)">No dated intake folder in this range.</td></tr>') + '</tbody>';
  $('rcs').innerHTML = `<thead><tr><th>date</th><th>run</th><th>verdict</th><th>question</th><th>named on route</th></tr></thead><tbody>`
    + (rcs.map(r => `<tr id="rc-${esc(r.id)}"><td class="n">${r.date}</td><td class="mono">${esc(r.name)}</td><td><span class="badge ${vclass(r.v)}">${esc(r.v)}</span></td><td class="q">${r.qh || 'registered; no question recorded in the index'}</td><td>${rlinks(r.routes)}</td></tr>`).join('')
       || '<tr><td colspan="5" style="color:var(--muted)">No run in this range.</td></tr>') + '</tbody>';
  $('ncount').textContent = `${fds.length} folders, ${rcs.length} runs`;
  decorate($('rcs'));
}
$('since').innerHTML = DATES.map(d => `<option value="${d}"${d === NEWDATE ? ' selected' : ''}>${d}</option>`).join('');
$('since').addEventListener('change', drawNew);
// a link to a run outside the shown range widens the range first
document.addEventListener('click', ev => { const a = ev.target.closest && ev.target.closest('a.rc'); if (!a) return; const r = RC[a.dataset.r];
  if (r && r.date < $('since').value){ $('since').value = r.date; drawNew(); } });

// ---------- tooltip ----------
const tip = $('tip');
function showTip(h, ev){ tip.innerHTML = h; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else tip.style.display = 'none'; });

drawMap(); drawRoutes(); drawNew(); decorate(document.querySelector('#map-s')); decorate($('lede4'));
if (location.hash.startsWith('#r-') || location.hash.startsWith('#rc-')){ const el = document.getElementById(location.hash.slice(1)); if (el) el.scrollIntoView(); }

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
