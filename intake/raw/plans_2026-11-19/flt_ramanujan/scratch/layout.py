"""Lays out a closure of fetched Prove2me sources (crawl state JSON + exact records from fetch_names.py) as Lean modules
under OUT/FLTRam/ (module FLTRam.Definitions.Def_<k>, FLTRam.Theorems.Thm_<k>, FLTRam.Sol.S_<k>), self-contained: nothing
under Vendor/ is imported except Vendor.P2M.Util (the platform's Def_P2M_Util; asserted equal to what that module holds).
Rules, as in scripts/pipeline/vendor_p2m.py: import lines `Definitions.<X>` -> `FLTRam.Definitions.<X>`, `Theorems.<X>` ->
`FLTRam.Theorems.<X>`; mode `full`: rule THM (a statement's one `sorry` -> `p2m_exact_reverting @_root_.P2MW.S_<ns>.solution`
with `import P2M.Util` and `import FLTRam.Sol.S_<k>` added after the import block); mode `stmt`: statements keep their `sorry`
and no solution is laid out (a fast check of what is stated). Every file is scanned (comments and strings removed) for code
that runs at compile time or is forbidden; any hit stops the layout. Missing definitions are fetched by GET (cached).
Usage: python3 -I layout.py MODE STATE.json RECORDS_DIR SELECTION.txt OUT"""
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

mode, state_p, rec_dir, sel_p, out = sys.argv[1:6]
assert mode in ("stmt", "full")
st = json.load(open(state_p))
T, D = dict(st["thm"]), dict(st["def"])
for f in os.listdir(rec_dir):   # exact records (fetch_names.py) for theorems the crawl has not reached
    if f.endswith(".json"):
        for t in json.load(open(os.path.join(rec_dir, f))).get("exact", []):
            k = t["theorem_name"].replace(".", "_")
            T.setdefault(k, {"theorem_name": t["theorem_name"], "status": t["status"], "preamble": t["preamble"],
                             "formal_statement": t["formal_statement"], "mathlib_rev": t["mathlib_rev"]})
cache_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "extra_defs.json")
extra = json.load(open(cache_p)) if os.path.exists(cache_p) else {}
D.update(extra)

def get_def(k):
    if k in D: return D[k]
    from fetch_names import get
    r = get("definitions", {"definition_name": k})
    ds = (r or {}).get("definitions", [])
    assert ds, ("definition not found on the platform", k)
    d = get("definitions/" + ds[0]["definition_id"])
    D[k] = extra[k] = {"definition_id": d["definition_id"], "definition_name": d["definition_name"], "code": d["definition"]}
    json.dump(extra, open(cache_p, "w"), indent=1)
    return D[k]

def code_only(t):
    out_, i, n = [], 0, len(t)
    while i < n:
        if t[i] == '"':
            i += 1
            while i < n and t[i] != '"': i += 2 if t[i] == "\\" else 1
            i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i); i = n if j == -1 else j
        elif t.startswith("/-", i):
            d = 0
            while i < n:
                if t.startswith("/-", i): d += 1; i += 2
                elif t.startswith("-/", i):
                    d -= 1; i += 2
                    if d == 0: break
                else: i += 1
        else: out_.append(t[i]); i += 1
    return "".join(out_)

BAD = {"axiom": r"(^|\s)axiom\s", "native_decide": r"native_decide|decide \+native", "unsafe": r"\bunsafe\b",
       "extern": r"@\[extern", "implemented_by": r"implemented_by", "partial def": r"\bpartial def\b", "#eval": r"#eval",
       "#exit": r"#exit", "skipKernelTC": r"skipKernelTC", "debug.": r"\bdebug\.", "run_cmd": r"\brun_(cmd|elab|meta|tac)\b",
       "initialize": r"^\s*(builtin_)?initialize\b", "IO/System": r"\b(IO|System)\.", "elab/macro/syntax":
       r"^\s*(elab|macro|syntax|macro_rules|elab_rules|declare_syntax_cat|simproc|dsimproc)\b", "csimp": r"@\[csimp\]",
       "opaque": r"^\s*opaque\b"}

def scan(name, text, allow_sorry):
    c = code_only(text)
    hits = [k for k, p in BAD.items() if re.search(p, c, re.M)]
    if not allow_sorry and re.search(r"\bsorry\b", c): hits.append("sorry")
    assert not hits, ("scan", name, hits)

IMP = re.compile(r"^import (Definitions|Theorems)\.(\S+)(.*)$", re.M)
def rewrite(t):
    def sub(m):
        kind, key = m.group(1), m.group(2)
        if kind == "Definitions" and key == "Def_P2M_Util": return "import Vendor.P2M.Util" + m.group(3)
        return f"import FLTRam.{kind}.{key}{m.group(3)}"
    return IMP.sub(sub, t)

def header_end(t):
    pos, last, depth = 0, 0, 0
    for ln in t.splitlines(keepends=True):
        s = ln.strip()
        if depth or s.startswith("/-"):
            depth = max(depth + s.count("/-") - s.count("-/"), 0)
        elif s == "" or s.startswith("--"): pass
        elif s.startswith("import "): last = pos + len(ln)
        else: break
        pos += len(ln)
    return last

def imports(t): return re.findall(r"^import (\S+)", t, re.M)

# the platform's Def_P2M_Util must carry exactly the command Vendor/P2M/Util.lean holds
REPO = "/Users/tomblackburn/Developer/rh-lean"
ut = get_def("P2M_Util")["code"]; i = ut.index("open Lean Elab Command in\n/-- Tolerant attribute erasure")
vu = open(os.path.join(REPO, "Vendor/P2M/Util.lean")).read()
assert ut[i:].rstrip("\n") in vu, "platform Def_P2M_Util command differs from Vendor/P2M/Util.lean"

sel = [l.strip().replace(".", "_") for l in open(sel_p) if l.strip() and not l.startswith("#")]
files, stack, seen = {}, [("T", k) for k in sel], set()
while stack:
    node = stack.pop()
    if node in seen: continue
    seen.add(node); kind, k = node
    if kind == "D":
        if k == "P2M_Util": continue
        code = get_def(k)["code"]
        scan("Def_" + k, code, allow_sorry=False)
        files[f"FLTRam/Definitions/Def_{k}.lean"] = rewrite(code)
        deps = imports(code)
    elif kind == "T":
        assert k in T, ("theorem not fetched", k)
        v = T[k]; assert v["status"] == "Proved", ("not Proved", k)
        text = v["preamble"].rstrip("\n") + "\n\n" + v["formal_statement"].rstrip("\n") + "\n"
        scan("Thm_" + k, text, allow_sorry=True)
        assert len(re.findall(r"\bsorry\b", code_only(text))) == 1, ("statement without exactly one sorry", k)
        t = rewrite(text)
        deps = imports(text)
        if mode == "full":
            sol = v.get("solution"); assert sol, ("no solution fetched", k)
            ns = re.search(r"^namespace P2MW\.S_(\S+)", sol, re.M); assert ns, ("solution not wrapped", k)
            e = header_end(t)
            t = t[:e] + f"import P2M.Util\nimport FLTRam.Sol.S_{k}\n" + t[e:]
            t = re.sub(r"\bsorry\b", f"p2m_exact_reverting @_root_.P2MW.S_{ns.group(1)}.solution", t)
            stack.append(("S", k))
        files[f"FLTRam/Theorems/Thm_{k}.lean"] = t
    else:
        sol = T[k]["solution"]
        scan("Sol_" + k, sol, allow_sorry=False)
        files[f"FLTRam/Sol/S_{k}.lean"] = rewrite(sol)
        deps = imports(sol)
    for m in deps:
        if m.startswith("Definitions.Def_"): stack.append(("D", m[len("Definitions.Def_"):]))
        elif m.startswith("Theorems.Thm_"): stack.append(("T", m[len("Theorems.Thm_"):]))
        else: assert m.split(".")[0] in ("Mathlib", "Lean", "Batteries", "Aesop", "Qq", "Std", "Init"), ("import", node, m)

for p, t in files.items():
    q = os.path.join(out, p); os.makedirs(os.path.dirname(q), exist_ok=True)
    if not (os.path.exists(q) and open(q).read() == t): open(q, "w").write(t)
kinds = {}
for p in files: kinds[p.split("/")[1]] = kinds.get(p.split("/")[1], 0) + 1
print(mode, "files:", len(files), kinds)
