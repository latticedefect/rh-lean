# Quick pass (Tom 2026-11-21: "go over the dag and what we have please don't take anything sealed and look for a solution"):
# every door (frozen, from dag/routes.jsonl) and every intake theorem concluding RH or zeta != 0 (dag/intake_graph.jsonl),
# hypothesis by hypothesis, against every proved statement in both graphs (frozen: not open and reaching no open statement;
# intake: axioms within propext, Classical.choice, Quot.sound). A hypothesis is discharged when some proved statement with no
# hypotheses of its own has exactly that conclusion (whitespace-normalised). Prints doors with every hypothesis discharged
# (a proof), doors with one hypothesis left, and the most common hypotheses left.
# Usage (repo root): python3 -I intake/raw/plans_2026-11-21/dag_pass/scratch/match.py
import json, re, collections, sys
def norm(s): return re.sub(r'\s+', ' ', s).strip()
def hyp_type(h):
    h = h.strip()
    if h.startswith(('(', '{', '[', '⦃')): h = h[1:-1]
    if ':' in h and not h.startswith('∀'):
        names, _, t = h.partition(' : ')
        if t: return norm(t), names.split()
    return norm(h), []
STD = {'propext', 'Classical.choice', 'Quot.sound'}
frozen = [json.loads(l) for l in open('dag/routes.jsonl')]
intake = [json.loads(l) for l in open('dag/intake_graph.jsonl')]
proved = collections.defaultdict(list)   # conclusion -> names, for closed proved statements
for r in frozen:
    if not r['open'] and not r['reaches_open'] and not r['hyps']: proved[norm(r['concl'])].append(r['name'])
for r in intake:
    if not r.get('open') and set(r.get('axioms') or []) <= STD and r.get('axioms') is not None and not r['hyps']:
        proved[norm(r['concl'])].append(r['name'])
RHC = re.compile(r'(^|\W)(_root_\.)?RiemannHypothesis$|riemannZeta s ≠ 0|RH\.Thesis\.RHThesis|EveryCharacter')
doors = [('frozen', r) for r in frozen if r['door']]
doors += [('intake', r) for r in intake if RHC.search(norm(r['concl'])) and set(r.get('axioms') or []) <= STD and r.get('axioms') is not None]
DATA = re.compile(r'^(ℕ|ℝ|ℂ|ℤ|ℚ|Type|Sort|.*→ ℝ$|.*→ ℂ$|.*→ ℕ$|Fin .*|Finset .*|Set .*|Matrix .*)$')
# A hypothesis that mentions a variable bound by an earlier hypothesis of the door is a parameter condition (the statement's
# own `1/2 < s.re`, `Nat.Prime q`), not an input of the route.
TOK = re.compile(r"[A-Za-z_\u0370-\u03ff][A-Za-z0-9_'\u0370-\u03ff₀-₉]*")
def inputs(hyps, concl):
    # a variable is a parameter of the door only when the conclusion mentions it (s in `riemannZeta s ≠ 0`); a hypothesis is
    # a parameter condition only when it mentions a parameter; everything else (named inputs, conditions on witnesses such as
    # x0 in `... ⊢ RiemannHypothesis`) is an input of the route
    ctoks = set(TOK.findall(norm(concl)))
    params, out = set(), []
    for h in hyps:
        t, names = hyp_type(h)
        params |= {n for n in names if n in ctoks}
    for h in hyps:
        t, names = hyp_type(h)
        if DATA.match(t): continue
        binds = re.search(r'∀|∃|fun |Tendsto|→', t)   # a hypothesis that binds its own variables is an input, never a parameter condition
        if not binds and set(TOK.findall(t)) & params: continue
        out.append(t)
    return out
EQ = re.compile(r'^(.*) ↔ (_root_\.)?RiemannHypothesis$|^(_root_\.)?RiemannHypothesis ↔ (.*)$')
equiv = set()
for r in frozen + intake:
    c = norm(r['concl'])
    m = EQ.match(c)
    if m and (r in frozen and not r['reaches_open'] or set(r.get('axioms') or []) <= STD):
        equiv.add(norm(m.group(1) or m.group(4)))
full, one, left = [], [], collections.Counter()
for kind, r in doors:
    if r.get('reaches_open'): continue
    if EQ.match(norm(r['concl'])): continue
    props = inputs(r['hyps'], r['concl'])
    undis = [t for t in props if t not in proved]
    for t in undis: left[t] += 1
    if not undis: full.append((kind, r['name'], props))
    elif len(undis) == 1: one.append((kind, r['name'], undis[0]))
print('doors:', len(doors), '(frozen', sum(1 for k, _ in doors if k == 'frozen'), ', intake', sum(1 for k, _ in doors if k == 'intake'), ')')
print('closed proved statements:', sum(len(v) for v in proved.values()))
print('\n== doors with every Prop hypothesis discharged by a closed proved statement:', len(full))
for k, n, ps in full: print(' ', k, n, '| hyps:', ps[:4])
print('\n== doors with exactly one hypothesis left:', len(one))
for k, n, t in sorted(one, key=lambda x: x[2])[:400]: print(' ', k, n, '| left:', t[:220])
print('\n== distinct inputs left:', len(left), ' of which the record has as equivalent to RH:', sum(1 for t in left if t in equiv))
print('== every input left (doors needing it, RH-equivalent in the record?, input):')
for t, c in left.most_common(): print(' ', c, '| EQUIV' if t in equiv else '| -', '|', t[:240])
