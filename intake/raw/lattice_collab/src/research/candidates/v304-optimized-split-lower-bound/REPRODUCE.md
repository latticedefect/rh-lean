# Reproduce V304

Use this branch's `lean-toolchain` (Lean 4.28.0) and unchanged `lake-manifest.json` (Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365). Follow the repository dependency setup before running. Existing author/reviewer records used the approved native Mathlib cache; they do not claim a fresh build of Mathlib itself.

Run from the repository root. The following example compiles exactly the 29 project dependencies, fourteen V304 modules and audit into a new local directory, in the frozen order. It uses the checkout's Lake environment, rebases historical source paths, checks each source hash and retains every log. It does not invoke the machine-specific author/reviewer control scripts. Set resource limits according to the active collaboration protocol; the recorded runs used one Lean thread and a 16 GB job allowance under a 90 GB shared ceiling.

```sh
lake env python3 -B - <<'PYTHON'
import hashlib, json, os, pathlib, subprocess
repo = pathlib.Path.cwd().resolve()
unit = repo / "research/candidates/v304-optimized-split-lower-bound"
plan = json.loads((unit / "AUTHOR_BUILD_PLAN.json").read_text())
old_repo = pathlib.Path(plan["repository"])
out = repo / "local/v304-reproduction"
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ)
env["LEAN_PATH"] = str(out) + ":" + env.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], env=env, text=True)
assert version.startswith("Lean (version 4.28.0,")
for module, historical in plan["modules"].items():
    source = repo / pathlib.Path(historical).relative_to(old_repo)
    assert hashlib.sha256(source.read_bytes()).hexdigest() == plan["pins"][historical]
    with (out / (module + ".log")).open("wb") as log:
        subprocess.run(["lean", "-j1", "-o", str(out / (module + ".olean")), str(source)],
                       cwd=source.parent, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    print(module, "PASS", flush=True)
print("Inspect V304Audit.log for the exact target types and complete axiom inventory.")
PYTHON
```

The audit emits exactly one `V304_AXIOMS` record for each `V304_OWNED` declaration. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Mathematical logs should be empty; the audit log is intentionally nonempty. The publication compatibility log is a separately labelled, lossless projection of this raw inventory, not compiler stdout.

The reproduction example is a portable translation of the recorded command graph, not an additional claimed execution. Original author and independent runs retain their precise source/object/log identities. `python3 tools/verify_current_proofs.py` checks registered publication evidence; it is not a Lean rebuild. Failed runs should be kept and diagnosed, rather than overwritten.

The final author evidence combines35 retained clean builds with9 corrected/previously unbuilt modules; the initial warning failure is preserved (45 total kernel calls, one changed-source retry). The independent reviewer compiled all44 final modules afresh with zero retries. The portable example above is a fresh final-source reproduction and does not replay historical failures.
