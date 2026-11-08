# Claude Code entry point

Read and follow [AGENTS.md](AGENTS.md). It is the shared research contract for
Claude Code, Codex/ChatGPT and human collaborators.

Start with `python3 tools/resume.py`. The authoritative live handoff is
`research/current/`; historical evidence is under `evidence/source/`.
No installed Codex plugin, previous chat, Mac-specific path or cached project
object is required. Never treat a previous assistant's prose as proof.

Use one nonauthor coordinator and bounded workers with independent proof
review. Save state at task boundaries and before context compaction. Do not
automatically launch research from historical task records.
