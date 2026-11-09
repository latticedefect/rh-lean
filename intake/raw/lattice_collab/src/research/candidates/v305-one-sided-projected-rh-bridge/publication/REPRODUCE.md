# Reproduce V305 from the published checkout

This is a portable translation of V303's checkout reproduction, adapted to the
frozen V305 graph: 37 upstream modules, four owned modules, then `V305Audit`.
This example was source-reviewed by root; it has not been executed as a portable
checkout test. It is not an independent review, acceptance receipt or resource
admission. Inspect the exact example before execution. In the active shared
workspace, root must separately admit the job through the existing collaboration
wrapper and limits; do not run the example directly to bypass those controls.

Use the checkout's `lean-toolchain` (Lean 4.28.0, compiler commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`) and unchanged
`lake-manifest.json` (Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`).
Complete the repository's dependency setup first. The author used the recorded
upstream compiled cache; neither its audit nor this procedure establishes a
source rebuild of Mathlib. Dependency acquisition is outside this example.

From the repository root, the later admitted command is:

```sh
lake env python3 -B - <<'PYTHON'
import hashlib, importlib.util, json, os, pathlib, subprocess, sys
sys.dont_write_bytecode = True
repo = pathlib.Path.cwd().resolve()
unit = repo / "research/candidates/v305-one-sided-projected-rh-bridge"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(unit / "AUTHOR_BUILD_PLAN.json") == "229c55a158662fedf9e346308a21fe712b1d8cc235c68800cba7eff75ae28491"
assert sha(unit / "audit_schema.py") == "4694aa9b00a9072f0bc2c7ffc1cbd65e84b109faf632c6d1149b5016347be101"
assert sha(repo / "lake-manifest.json") == "e3ce02d32872a6142e5db68c9ef1766b4ffa59758068a95186bdfed926749942"
plan = json.loads((unit / "AUTHOR_BUILD_PLAN.json").read_text())
old_repo = pathlib.Path(plan["repository"])
owned = set(plan["owned_modules"])
upstream = set(plan["upstream_modules"])
assert len(owned) == 4 and len(upstream) == 37 and not owned & upstream
assert set(plan["modules"]) == owned | upstream | {"V305Audit"}
assert list(plan["modules"])[-1] == "V305Audit"
sources, seen = {}, set()
for module, historical in plan["modules"].items():
    source = repo / pathlib.Path(historical).relative_to(old_repo)
    assert source.resolve().is_relative_to(repo) and not source.is_symlink()
    assert source.name == module + ".lean"
    assert sha(source) == plan["pins"][historical]
    assert set(plan["project_dependencies"][module]) <= seen
    sources[module] = source
    seen.add(module)
out = repo / "local/v305-reproduction"
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ)
env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], env=env, text=True)
assert "version 4.28.0," in version and "commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b" in version
records = {}
for module, source in sources.items():
    expected = plan["pins"][plan["modules"][module]]
    assert sha(source) == expected
    log_path, obj = out / (module + ".log"), out / (module + ".olean")
    argv = ["lean", "-j1", "-o", str(obj), str(source)]
    with log_path.open("xb") as log:
        result = subprocess.run(argv, cwd=source.parent, env=env,
                                stdout=log, stderr=subprocess.STDOUT)
    records[module] = {"source": str(source.relative_to(repo)),
                       "source_sha256": expected, "source_sha256_after": sha(source),
                       "argv": argv, "cwd": str(source.parent),
                       "returncode": result.returncode, "log": str(log_path),
                       "log_sha256": sha(log_path), "object": str(obj),
                       "object_sha256": sha(obj) if obj.is_file() else None}
    (out / "BUILD_RECORDS.json").write_text(json.dumps(records, indent=2) + "\n")
    result.check_returncode()
    assert sha(source) == expected
    if module != "V305Audit":
        assert log_path.read_bytes() == b"", module + " emitted diagnostics"
    print(module, "PASS", flush=True)
spec = importlib.util.spec_from_file_location("v305_audit", unit / "audit_schema.py")
schema = importlib.util.module_from_spec(spec)
spec.loader.exec_module(schema)
raw = out / "V305Audit.log"
owned_rows, axioms, direct, counts = schema.audit_text(raw.read_text())
assert (len(owned_rows), len(axioms), len(direct), len({r["module"] for r in direct})) == (108, 108, 1133, 234)
author_path = unit / "evidence/AUTHOR_AUDIT.json"
assert sha(author_path) == "69b111284cc6e2ddc14335f007793d89bdb2ecc4763819ecd671b42def8c383a"
author = json.loads(author_path.read_text())
assert (owned_rows, axioms, direct, counts) == (author["owned_constants"]["records"], author["axiom_records"], author["direct_constants"], author["owned_constants"]["counts_by_module"])
assert sha(unit / "run/V305Audit.log") == "611a2551bdd362ae7db1295b607cdd4a3d934aa199a5ee54d7e86d6b9a393a81"
assert raw.read_bytes() == (unit / "run/V305Audit.log").read_bytes()
compat = unit / "evidence/lean-full-check.log"
assert sha(compat) == "5867a5e81d0768cbd455034fbd90f4ab5b32f52d57796e2b40bee4334e1d33b9"
assert compat.read_text() == schema.normalize(owned_rows, axioms, sha(raw), sha(author_path))
print("All 42 targets and complete raw audit reproduced; no acceptance is asserted.")
PYTHON
```

The parser enforces one axiom record per owned declaration, exact defining-module
coverage, unique direct constants and only `propext`, `Classical.choice` and
`Quot.sound`. The full raw audit also retains the printed endpoint types and
supplier definitions. Review those intended objects; counts alone are not a
semantic review. The unchanged compatibility log is derived metadata, not
compiler stdout and not a substitute for the complete raw log.

Source, object and log hashes are retained in the new local records. Original
author and completed independent records remain immutable historical evidence;
cross-platform object-byte equality is not claimed by this portable recipe.
The completed independent acceptance build separately established its prescribed
source/object/log comparisons and reviewer harness coverage; see ../review/REVIEW.md. Preserve failures
and use a distinct output directory for any separately approved corrected run.
The example never writes into the frozen candidate or the pending review tree.

Final independent evidence is linked in [REVIEW_VALIDATION.json](REVIEW_VALIDATION.json)
and [the release](RELEASE.json). This procedure's
success would reproduce the conditional theorem; it would not prove
`OneSidedProjectedTwoWidthBound sigma`, H, S, I or RH unconditionally.
