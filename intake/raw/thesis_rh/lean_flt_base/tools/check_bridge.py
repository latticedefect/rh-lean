#!/usr/bin/env python3
"""Check selected bridge modules and missing imports, with one Lean process.

Uses the pinned Lake environment. Existing package objects are reused; only
missing objects, changed port sources, and requested targets are checked.
No Lake build or dependency fetching is invoked.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


ROOT = Path(__file__).resolve().parents[1]
PORT = ROOT / "rhclose_port"
RECEIPTS = ROOT / "receipts" / "bridge_2026_09_25"


def imports(path: Path) -> list[str]:
    # Lean comments nest; line comments use --. Preserve newlines while
    # removing comments and strings, so documentation is never an import.
    text = path.read_text()
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        pair, char = text[i:i + 2], text[i]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
                continue
            if pair == "-/":
                depth -= 1
                i += 2
                continue
            if char == "\n":
                out.append(char)
            i += 1
            continue
        if quoted:
            if char == "\\":
                i += 2
                continue
            if char == '"':
                quoted = False
            if char == "\n":
                out.append(char)
            i += 1
            continue
        if pair == "/-":
            depth = 1
            out.append(" ")
            i += 2
            continue
        if pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            continue
        if char == '"':
            quoted = True
            out.append(" ")
            i += 1
            continue
        out.append(char)
        i += 1
    return re.findall(
        r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][\w.]*)",
        "".join(out), re.MULTILINE,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("targets", nargs="+", help="Lean module names")
    parser.add_argument("--memory", type=int, default=6144)
    parser.add_argument("--threads", type=int, choices=[1, 2], default=2)
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    if not 0 < args.memory <= 12288:
        parser.error("memory must be in 1..12288 MiB")
    RECEIPTS.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads))
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, env=env, text=True,
    ).strip()
    env["LEAN_PATH"] = lean_path
    lean = subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=ROOT, env=env, text=True,
    ).strip()
    roots = [PORT, ROOT] + sorted(
        p for p in (ROOT / ".lake/packages").iterdir() if p.is_dir()
    )
    visited, active, order, unresolved = set(), set(), [], []

    def visit(module: str) -> None:
        if module in active:
            raise RuntimeError(f"import cycle at {module}")
        if module in visited:
            return
        visited.add(module)
        rel = Path(*module.split(".")).with_suffix(".lean")
        match = next(((base, base / rel) for base in roots if (base / rel).is_file()), None)
        if match is None:
            obj = rel.with_suffix(".olean")
            if not any((Path(p) / obj).is_file() for p in lean_path.split(":")):
                unresolved.append(module)
            return
        base, source = match
        active.add(module)
        for dependency in imports(source):
            visit(dependency)
        active.remove(module)
        package = ROOT if base == PORT else base
        output = package / ".lake/build/lib/lean" / rel.with_suffix(".olean")
        changed_port = base == PORT and (
            not output.exists() or source.stat().st_mtime_ns > output.stat().st_mtime_ns
        )
        if not output.exists() or changed_port or module in args.targets:
            order.append((module, base, source, output))

    for target in args.targets:
        visit(target)
    plan = {
        "targets": args.targets, "visited": len(visited), "unresolved": unresolved,
        "to_check": [x[0] for x in order], "memory_mb": args.memory,
        "compiler_processes": 1, "workers": args.threads,
    }
    (RECEIPTS / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")
    print(f"Plan: {len(order)} selected/missing modules; {len(unresolved)} unresolved imports", flush=True)
    if unresolved:
        print(json.dumps(unresolved), flush=True)
        return 2
    if args.plan:
        return 0
    for index, (module, base, source, output) in enumerate(order, 1):
        if shutil.disk_usage(ROOT).free < 2 * 1024 ** 3:
            print("STOP: less than 2 GiB of free disk remains; cached successes retained.", flush=True)
            return 3
        output.parent.mkdir(parents=True, exist_ok=True)
        auto_implicit = base == PORT and module.startswith(("PrimeNumberTheoremAnd.", "Architect"))
        command = [
            lean, f"-j{args.threads}", f"-M{args.memory}", f"--root={base}",
            f"-DautoImplicit={str(auto_implicit).lower()}", "-DmaxHeartbeats=4000000",
            "-DsynthInstance.maxHeartbeats=400000",
            "-Dbackward.isDefEq.respectTransparency.types=false",
            "-o", str(output), "-i", str(output.with_suffix(".ilean")), str(source),
        ]
        if base == PORT:
            command.insert(5, f"-DrelaxedAutoImplicit={str(auto_implicit).lower()}")
        log = RECEIPTS / f"{module}.M{args.memory}.j{args.threads}.{time.time_ns()}.log"
        started = time.time()
        print(f"[{index}/{len(order)}] {module}", flush=True)
        with log.open("w") as stream:
            try:
                result = subprocess.run(command, cwd=base, env=env, stdout=stream,
                                        stderr=subprocess.STDOUT, timeout=args.timeout)
                code = result.returncode
            except subprocess.TimeoutExpired:
                code = 124
        record = {
            "module": module, "source": str(source),
            "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "command": command, "exit_code": code, "seconds": time.time() - started,
            "log": str(log),
        }
        with (RECEIPTS / "runs.jsonl").open("a") as stream:
            stream.write(json.dumps(record) + "\n")
        if code:
            print(f"STOP {module}: exit {code}; {log}", flush=True)
            print(log.read_text()[-12000:], flush=True)
            return code
    print("Selected target checks completed.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
