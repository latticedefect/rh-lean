"""Compile OpenAI's statement layer under their Theorem 1.1 on our pin.

Reads their files from `sources/lean/` (openai/math @ 0a7d702b, copied unchanged), writes ported copies to
`<out>/src/` with only the edits listed in RENAME and EDITS (each marked `-- PORT:` in the copy), and compiles them in
import order with `lake env lean` into `<out>/` under their own module names (`OAI.NumberTheory.…`). Their files keep their
`module` headers: the module system works on Lean v4.33.1.

Usage (repository root): python3 -I intake/raw/plans_2026-12-12/openai_erh/port_layer.py <out> [--force] <root module>...
A module whose .olean exists is not recompiled unless --force.
"""
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
L = os.path.join(HERE, "sources", "lean")

# Mathlib modules renamed between their pin (d13f23b7) and ours (0df444a).
RENAME = {
    "Mathlib.Basic.Finite.Prod": "Mathlib.Data.Finite.Prod",
    "Mathlib.Basic.Real.Basic": "Mathlib.Data.Real.Basic",
}
# Proof-text edits: (module, their text, ours). No statement or definition is edited.
EDITS = [
    ("OAI.NumberTheory.Transcendence.Tensor.Flat.Defs",
     "  · exact ite_eq_left ‹_›\n",
     "  · exact if_pos ‹_› -- PORT: their `ite_eq_left ‹_›` (not at Mathlib 0df444a)\n"),
]
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(\S+)", re.M)


def path(m):
    return os.path.join(L, *m.split(".")) + ".lean"


def port(m, src):
    t = open(path(m)).read()
    for a, b in RENAME.items():
        t = re.sub(r"^(public\s+)?import\s+" + re.escape(a) + r"\s*$",
                   lambda mm: (mm.group(1) or "") + "import " + b + "  -- PORT: their " + a, t, flags=re.M)
    for mm, a, b in EDITS:
        if mm == m:
            assert t.count(a) == 1, (m, a)
            t = t.replace(a, b)
    q = os.path.join(src, *m.split(".")) + ".lean"
    os.makedirs(os.path.dirname(q), exist_ok=True)
    open(q, "w").write(t)
    return q


def main():
    args = sys.argv[1:]
    out = os.path.abspath(args.pop(0))
    force = "--force" in args
    roots = [a for a in args if a != "--force"]
    src = os.path.join(out, "src")
    deps = {}

    def visit(m):
        if m in deps or not m.startswith("OAI."):
            return
        deps[m] = [i for i in IMPORT.findall(open(path(m)).read()) if i.startswith("OAI.")]
        for i in deps[m]:
            visit(i)

    for r in roots:
        visit(r)
    order, done = [], set()

    def topo(m):
        if m in done:
            return
        for i in deps[m]:
            topo(i)
        done.add(m)
        order.append(m)

    for m in sorted(deps):
        topo(m)
    built = 0
    for m in order:
        o = os.path.join(out, *m.split(".")) + ".olean"
        if os.path.exists(o) and not force:
            continue
        os.makedirs(os.path.dirname(o), exist_ok=True)
        t0 = time.time()
        q = port(m, src)
        r = subprocess.run(["lake", "env", "sh", "-c",
                            f"LEAN_PATH={out}:$LEAN_PATH lean --root={src} -o {o} -i {o[:-6]}.ilean {q}"],
                           capture_output=True, text=True)
        if r.returncode != 0:
            print(f"FAIL {m}\n{(r.stdout + r.stderr).strip()}")
            sys.exit(1)
        built += 1
        print(f"== {m}: {time.time() - t0:.0f} s")
    print(f"their layer: {len(order)} modules, {built} compiled now")


main()
