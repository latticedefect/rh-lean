# MCP fan-out containment — 2026-09-06

The direct Data/Finite selected-file compilations and 773-declaration axiom
manifest completed. The compiler agent then used the provided Lean MCP tool
instead of the mandated task-local guarded script. The tool attempted to
rebuild dependencies, reporting partial progress through more than 1,600
modules. Those MCP responses are **failed/inconclusive**, saved separately in
`September06HomShellMcpAttempt.json`.

Root inspected the actual process tree and found more than two Lean file
workers beneath Lake PID 57508. Root immediately instructed the agent to stop
and terminated PID 57508 and every descendant found in a fresh process-tree
snapshot. All exited on SIGTERM; no SIGKILL was needed. A subsequent full
Lean/Lake process check returned no matches. The user was informed when the
fan-out was detected and after containment.

Root then ran `September06SafeLeanMcp.py` with
`September06HomShell.safe-mcp-requests.json`. It exited 0 and saved three
complete successful responses in `September06HomShell.safe-mcp.json`:

- `lean_diagnostic_messages`: success true, partial false, timed_out false,
  no diagnostic items and no failed dependencies.
- `lean_verify` for `mem_homShell_iff`: only the standard three axioms.
- `lean_verify` for `homShell_card_eq_brandt`: only the standard three axioms.

The verified public Finite source SHA-256 is
`f9e59f4f2ddfdc85f137d90eddf5b06a24a569d2ec27a19b9389782c2a59b1cd`.
The wrapper disabled dependency builds and capped one normal document worker
plus one serial scratch worker at 4096 MiB each, with two threads per process.
It printed known asynchronous cleanup warnings only after the completed
successful responses; a process inspection again showed no surviving Lean
processes.

Current mitigation: agents use direct selected-file CLI checks only. Root
owns MCP invocation through the guarded script after an explicit compiler-lane
handoff. No global user MCP configuration was changed. The failed direct-tool
attempt must never be reported as a successful bounded verification.
