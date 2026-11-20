# Parse dag/ROUTES.md section 2: every door, its status line and its hypotheses; list the predicate names each uses.
import re, sys, json, collections
txt = open(sys.argv[1]).read()
sec2 = txt.split("## 2. Every route (door) and its hypotheses", 1)[1].split("## 3. Equivalences", 1)[0]
blocks = re.split(r"^### `", sec2, flags=re.M)[1:]
doors = []
for b in blocks:
    name, rest = b.split("`", 1)
    live = "LIVE" in rest.split("\n", 1)[0]
    status = rest.split("\n", 2)[1]
    code = re.search(r"```\n(.*?)```", rest, re.S)
    hyps = code.group(1) if code else ""
    concl = hyps.strip().splitlines()[-1] if hyps.strip() else ""
    body = "\n".join(l for l in hyps.splitlines() if not l.startswith("⊢"))
    preds = sorted(set(re.findall(r"(?:RH|DesertTargetAudit|Brandt\w*)\.[\w.']+", body)))
    doors.append(dict(name=name, live=live, sealed=status.startswith("sealed"), status=status.strip(), concl=concl,
                      hyps=body.strip(), preds=preds))
json.dump(doors, open(sys.argv[2], "w"), indent=1, ensure_ascii=False)
print(len(doors), "doors;", sum(d["sealed"] for d in doors), "sealed;", sum(d["live"] for d in doors), "live")
c = collections.Counter(p for d in doors for p in d["preds"])
print("most used predicates:")
for p, k in c.most_common(70): print(f"{k:4d} {p}")
print("doors with no RH.* predicate in hypotheses:", sum(1 for d in doors if not d["preds"]))
