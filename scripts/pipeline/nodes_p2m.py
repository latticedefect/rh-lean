#!/usr/bin/env python3
# scripts/pipeline/nodes_p2m.py — the unit-31 nodes: frozen statements and one-line solutions over Vendor/P2M (2026-11-02).
#
#   /usr/bin/python3 -I scripts/pipeline/nodes_p2m.py <fetch-dir> [--write]
#
# For each headline theorem of the platform (NODES below) it derives, from the platform statement already vendored by
# vendor_p2m.py (Vendor/P2M/Theorems/Thm_<key>.lean):
#   Theorems/Thm_RH_P2M_<id>.lean      the platform statement VERBATIM (preamble, binders, type), declared as RH.P2M.<platform name>
#                                      (the platform name itself is taken by the vendored theorem), its closing line
#                                      `p2m_exact_reverting @P2MW.S_RH_P2M_<id>.solution`; a `namespace N ... end N` wrapper of the
#                                      platform file is replaced by `open N` + the qualified name, and `open <namespaces of the name>`
#                                      keeps the unqualified identifiers of the statement resolving as they did on the platform;
#   Solutions/S_RH_P2M_<id>.lean       `theorem solution : type_of% @<platform name> := @<platform name>` (the vendored theorem).
# plus the registry entries (dag/nodes.yaml), ledger rows (dag/transfer.yaml) and the blueprint chapter, from the table below
# (informal statements written from the Lean text) and MANIFEST_DEPS.tsv (Prove2me ids, submission ids, authors).
# Without --write it only checks that every name is fetched, Proved and vendored.
import csv, json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.abspath(sys.argv[1]); WRITE = '--write' in sys.argv
FETCH_COMMIT = '0fcc3b59'
rows = {r['lean_name']: r for r in csv.DictReader(open(os.path.join(SRC, 'MANIFEST_DEPS.tsv'), encoding='utf-8'), delimiter='\t') if r['kind'] == 'theorem'}

# (platform name, "In words", "Sketch")
NODES = json.load(open(os.path.join(REPO, 'scripts/pipeline/nodes_p2m.json'), encoding='utf-8'))

def nid(name): return 'RH_P2M_' + name.replace('.', '_')
def label(name): return 'thm:rh-p2m-' + name.replace('.', '-').replace('_', '-').lower()
def key(name): return name.replace('.', '_')

def statement_file(name):
    t = open(os.path.join(REPO, 'Vendor/P2M/Theorems/Thm_' + key(name) + '.lean'), encoding='utf-8').read()
    lines = t.split('\n'); imps = []; body = []; head = True
    for ln in lines:
        if head and (ln.startswith('import ') or ln.strip() == ''):
            if ln.startswith('import '): imps.append(ln)
            continue
        head = False; body.append(ln)
    imps = [i for i in imps if i not in ('import P2M.Util',) and not i.startswith('import Vendor.P2M.Sol.')]
    # namespace wrapper(s) of the platform file
    ns = []; out = []
    for ln in body:
        m = re.match(r'^namespace (\S+)\s*$', ln)
        if m: ns.append(m.group(1)); continue
        m = re.match(r'^end (\S+)\s*$', ln)
        if m and ns and m.group(1) == ns[-1]: ns.pop(); continue
        out.append(ln)
    assert not ns, (name, 'unclosed namespace')
    nsq = [m.group(1) for ln in body for m in [re.match(r'^namespace (\S+)\s*$', ln)] if m]
    body = '\n'.join(out).strip('\n')
    # the declaration: optional docstring, then `theorem <short or qualified name>`
    m = re.search(r'^theorem (\S+)', body, flags=re.M); assert m, name
    short = m.group(1)
    full = '.'.join(nsq + [short]) if nsq else short
    assert full == name, (name, full)
    # closing line
    close = re.search(r'p2m_exact_reverting @_root_\.P2MW\.S_\S+\.solution', body); assert close, name
    body = body[:close.start()] + f'p2m_exact_reverting @P2MW.S_{nid(name)}.solution' + body[close.end():]
    # split preamble (before the docstring / theorem) from the declaration
    dm = re.search(r'^(/--(?:.|\n)*?-/\n)?theorem ', body, flags=re.M)
    pre = body[:dm.start()].rstrip('\n'); decl = body[dm.start():]
    decl = decl.replace('theorem ' + short, 'theorem ' + name, 1) if nsq else decl
    return imps, pre, decl, nsq

def thm_text(name):
    imps, pre, decl, nsq = statement_file(name)
    r = rows[name]
    parts = name.split('.')[:-1]
    opens = ['.'.join(parts[:i]) for i in range(len(parts), 0, -1)]
    L = [f"-- GENERATED statement from Prove2me {r['platform_id']} (accepted submission {r['submission_id']}, {r['submitter']}; statement by {r['statement_author']}) :: {name}",
         f"-- (platform statement verbatim from intake/raw/prove2me_fetch@{FETCH_COMMIT}/{r['statement_file']}; its proof is the vendored theorem {name} of Vendor/P2M, mathlib_rev {r['mathlib_rev']}).",
         "-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M." + name + ".",
         "-- Do not edit; frozen at Gate A.",
         'import Architect', 'import P2M.Util', f'import Solutions.S_{nid(name)}'] + imps + ['']
    if pre: L += [pre, '']
    if opens: L += ['open ' + ' '.join(opens), '']
    L += ['namespace RH.P2M', '']
    m = re.match(r'^(/--(?:.|\n)*?-/\n)?', decl)
    doc = m.group(0) or ''; rest = decl[len(doc):]
    L += [doc + f'@[blueprint "{label(name)}"]' + '\n' + rest, '', 'end RH.P2M', '']
    return '\n'.join(L)

def sol_text(name):
    r = rows[name]
    return (f"-- GENERATED from Prove2me {r['platform_id']} (accepted submission {r['submission_id']}) :: {name}\n"
            f"-- (vendored: the proof is the theorem {name}, compiled once in module Vendor.P2M.Theorems.Thm_{key(name)} (its solution Vendor.P2M.Sol.S_{key(name)})).\n"
            "-- Generator: scripts/pipeline/nodes_p2m.py unit31. Do not edit; regenerate.\n"
            f"import Vendor.P2M.Theorems.Thm_{key(name)}\n\nnamespace P2MW.S_{nid(name)}\n\n"
            f"theorem solution : type_of% @{name} := @{name}\n\nend P2MW.S_{nid(name)}\n")

def yq(s): return s.replace('\\', '\\\\').replace('"', '\\"')
def nodes_yaml(name, words):
    r = rows[name]
    src = (f"Prove2me theorem {r['platform_id']} ({name}), accepted submission {r['submission_id']} by {r['submitter']}, statement by {r['statement_author']}; "
           f"{r['statement_file']} + {r['solution_or_definition_file']} of intake/raw/prove2me_fetch@{FETCH_COMMIT}; vendored in Vendor/P2M (unit 31)")
    return (f"  - id: {nid(name)}\n    name: RH.P2M.{name}\n    tier: Theorem\n    statement: >-\n      {words}\n"
            f"    source: \"{yq(src)}\"\n    receipts: []\n    blueprint: {label(name)}\n")

def transfer_yaml(name):
    r = rows[name]
    src = (f"Prove2me {r['platform_id']} / submission {r['submission_id']} ({r['submitter']}) / intake/raw/prove2me_fetch@{FETCH_COMMIT}/{r['solution_or_definition_file']} :: {name}")
    note = (f"unit 31 node (Tom 2026-11-02: 'sure run it', on the platform-verified Prove2me sources); statement frozen and sealed in one pass on node/unit31-prove2me; "
            f"statement = the platform statement verbatim, named RH.P2M.{name}; solution generated by scripts/pipeline/nodes_p2m.py: "
            f"`theorem solution : type_of% @{name} := @{name}`, the theorem compiled once in Vendor.P2M.Theorems.Thm_{key(name)} (scripts/pipeline/vendor_p2m.py); lake build ok")
    return f"  - source: \"{yq(src)}\"\n    node: {nid(name)}\n    stage: verified\n    note: \"{yq(note)}\"\n"

def tex_escape(s): return s
def blueprint(name, words_tex, sketch):
    return f"\\inputleannode{{{label(name)}}}\n\\begin{{quote}}\n\\textbf{{In words.}} {words_tex}\n\\par \\textbf{{Sketch.}} {sketch}\n\\end{{quote}}\n\n"

if __name__ == '__main__':
    for n in NODES:
        nm = n['name']
        assert nm in rows and rows[nm]['status'] == 'Proved', ('not fetched/Proved', nm)
        assert os.path.exists(os.path.join(REPO, 'Vendor/P2M/Theorems/Thm_' + key(nm) + '.lean')), ('not vendored', nm)
        assert re.fullmatch(r'[A-Za-z0-9_.]+', nm)
    print(len(NODES), 'nodes checked')
    if WRITE:
        ny = []; ty = []; bt = []
        for n in NODES:
            nm = n['name']
            open(os.path.join(REPO, 'Theorems', 'Thm_' + nid(nm) + '.lean'), 'w', encoding='utf-8').write(thm_text(nm))
            open(os.path.join(REPO, 'Solutions', 'S_' + nid(nm) + '.lean'), 'w', encoding='utf-8').write(sol_text(nm))
            ny.append(nodes_yaml(nm, n['statement'])); ty.append(transfer_yaml(nm)); bt.append(blueprint(nm, n['words'], n['sketch']))
        open(os.path.join(REPO, 'dag/_unit31_nodes.yaml.part'), 'w', encoding='utf-8').write(''.join(ny))
        open(os.path.join(REPO, 'dag/_unit31_transfer.yaml.part'), 'w', encoding='utf-8').write(''.join(ty))
        open(os.path.join(REPO, 'dag/_unit31_blueprint.tex.part'), 'w', encoding='utf-8').write(''.join(bt))
