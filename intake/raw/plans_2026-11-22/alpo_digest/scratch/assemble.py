"""The door table of paper/digest_vs_path_2026-11-22.md: check it against dag/ROUTES.md section 2, print the counts, scan
for false one-variable hypotheses, and write the per-door appendix.

Files in this folder:
- doors.json: every door of dag/ROUTES.md section 2 with its hypothesis lines (`python3 -I assemble.py --doors` rebuilds it).
- door_dates.json: the first commit of each door's Theorems/ module (`--dates` rebuilds it; runs git log once per door).
- digest_map.md: the codes and grades given to the graders.
- doors_vs_digest.tsv: one row per hypothesis line, `door k hypothesis code grade note`, written by four Opus agents that
  looked up every opaque predicate's Lean definition; the grades are their reading, not Lean facts.
Usage, from the repository root: /usr/bin/python3 -I intake/raw/plans_2026-11-22/alpo_digest/scratch/assemble.py [appendix.md]
"""
import collections, csv, json, os, re, subprocess, sys

D = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(D, "../../../../.."))


def build_doors():
    t = open(os.path.join(ROOT, "dag/ROUTES.md")).read()
    sec2 = t.split("## 2. Every route")[1].split("## 3. Equivalences")[0]
    doors = []
    for b in re.split(r"\n### `", sec2)[1:]:
        lines = b.split("\n")
        m = re.search(r"```\n(.*?)```", b, re.S)
        body = m.group(1) if m else ""
        hyps = [l for l in body.split("\n") if l.startswith("(") and l != "(no hypotheses)"]
        concl = [l for l in body.split("\n") if l.startswith("⊢")]
        doors.append(dict(name=b.split("`")[0], live="LIVE" in lines[0], status=lines[1] if len(lines) > 1 else "",
                          hyps=hyps, concl=concl))
    json.dump(doors, open(os.path.join(D, "doors.json"), "w"), ensure_ascii=False, indent=0)


def build_dates():
    mods = {}
    for l in open(os.path.join(ROOT, "dag/routes.jsonl")):
        r = json.loads(l)
        if r["door"]:
            mods[r["name"]] = r["module"]
    out = {}
    for name, m in mods.items():
        p = m.replace(".", "/") + ".lean"
        d = subprocess.run(["git", "-C", ROOT, "log", "--diff-filter=A", "--format=%ad",
                            "--date=format:%Y-%m-%d %H:%M", "--", p], capture_output=True, text=True).stdout.split("\n")
        d = [x for x in d if x.strip()]
        out[name] = d[-1] if d else "?"
    json.dump(out, open(os.path.join(D, "door_dates.json"), "w"), indent=0)


if "--doors" in sys.argv:
    build_doors(); sys.exit()
if "--dates" in sys.argv:
    build_dates(); sys.exit()

doors = json.load(open(os.path.join(D, "doors.json")))
dates = json.load(open(os.path.join(D, "door_dates.json")))
rows = []
with open(os.path.join(D, "doors_vs_digest.tsv"), newline="") as f:
    rd = csv.reader(f, delimiter="\t", quoting=csv.QUOTE_NONE)
    next(rd)
    for line in rd:
        if line and line[0].strip():
            rows.append(dict(zip(["door", "k", "hypothesis", "code", "grade", "note"], [x.strip() for x in line])))

names = [d["name"] for d in doors]
by = collections.defaultdict(list)
for r in rows:
    by[r["door"]].append(r)
badk = []
for d in doors:
    hy = [h for h in d["hyps"] if h != "(no hypotheses)"]
    ks = sorted(int(r["k"]) for r in by.get(d["name"], []) if r["k"].isdigit())
    if ks != (list(range(1, len(hy) + 1)) or [0]):
        badk.append(d["name"])
print("rows", len(rows), "doors", len(doors), "covered", len(set(by) & set(names)),
      "missing", len(set(names) - set(by)), "extra", len(set(by) - set(names)), "bad k", badk)
print("rows by grade", dict(collections.Counter(r["grade"] for r in rows)))
print("S/W/M/N rows by code and grade", sorted(collections.Counter((r["code"], r["grade"]) for r in rows
                                                                 if r["grade"] in "SWMN").items()))
pre = lambda n: dates.get(n, "?") < "2026-11-20 09:59"
print("doors before the first commit naming the outside proof (2026-11-20 09:59):",
      sum(pre(n) for n in names), "after:", [n for n in names if not pre(n)])

# hypotheses that are a bound in one variable over all of R or N with nothing else in them: false at one point
pat = re.compile(r"^\((\S+) : ∀ \((\w+) : (ℝ|ℕ)\), (.*)\)\s*$")
false_forms = collections.Counter()
vacuous = set()
for d in doors:
    for h in d["hyps"]:
        m = pat.match(h.strip())
        if not m:
            continue
        v, body = m.group(2), m.group(4)
        rest = re.sub(r"\b" + re.escape(v) + r"\b", "", body).replace("Real.goldenRatio", "")
        if re.fullmatch(r"[\s\d\./<≤+\-*()↑^]*", rest):
            false_forms[f"∀ ({v} : {m.group(3)}), {body}"] += 1
            vacuous.add(d["name"])
print("doors with a one-variable bound over all of R or N as a hypothesis:", len(vacuous),
      dict(collections.Counter(n.split(".")[1] for n in vacuous)))
# the appendix's mark: doors whose false hypothesis is refuted in Lean (intake RH.VacuousDoors, checked against the binder)
VAC = os.path.join(ROOT, "intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.out")
lean_vac = set()
if os.path.exists(VAC):
    out_ = open(VAC).read()
    if not re.search(r"\berror\b", out_):
        lean_vac = {m.group(1) for m in re.finditer(r"VACUOUS (\S+) \d+ \S+", out_)}
print("doors marked vacuous in Lean (VacuousDoors.out):", len(lean_vac), "; of the scan's", len(vacuous), "all marked:",
      vacuous <= lean_vac)
for f_, c in false_forms.most_common():
    print("   ", c, f_)

for g in ("S", "W", "M", "N"):
    print(f"rows graded {g}:")
    for r in rows:
        if r["grade"] == g:
            print(f"   {dates.get(r['door'], '?')[:10]} {r['door']} [{r['k']}] {r['code']}: {r['note'][:150]}")

if len(sys.argv) > 1:
    out = open(sys.argv[1], "w")
    ns_of = lambda n: ".".join(n.split(".")[:2]) if n.startswith("RH.") else n.split(".")[0]
    groups = collections.OrderedDict()
    for d in doors:
        groups.setdefault(ns_of(d["name"]), []).append(d)
    for ns, ds in groups.items():
        out.write(f"\n**`{ns}`** ({len(ds)})\n\n")
        for d in ds:
            rs = sorted(by.get(d["name"], []), key=lambda r: int(r["k"]) if r["k"].isdigit() else 0)
            t = sum(1 for r in rs if r["grade"] == "T")
            parts = [f"{r['k']}:{r['grade']}/{r['code']}" for r in rs if r["grade"] != "T"]
            tags = [dates.get(d["name"], "?")[:10]] + (["LIVE"] if d["live"] else []) + \
                   (["vacuous"] if d["name"] in lean_vac else [])
            body = " ".join(parts) if parts else "no hypothesis with content"
            out.write(f"- `{d['name']}` ({', '.join(tags)}): {body}" + (f" (+{t} T)" if t else "") + "\n")
    out.close()
