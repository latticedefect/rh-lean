# intake/ — material copied in to be read and rebuilt

The inbox. Old material (Lean from `brandt_bridge` and the OpenAI-side Bridge, the map and notes, receipts) is copied
here **as it is**, to be read, and then carefully rebuilt into the workspace through the pipeline and the DAG. Nothing
here is part of the build: `intake/` is not a Lean library, nothing imports from it, and the forbidden scan skips it.

- One subfolder per source: `brandt_bridge/`, `openai_bridge/`, `notes/`, `receipts/`.
- Every copy is recorded in `MANIFEST.md` (source path, commit, date, files) in the same commit.
- A piece leaves `intake/` when its ledger row in `dag/transfer.yaml` reaches `verified` (or `dropped`, with a note);
  the inbox shrinks as the build proceeds, visibly in git history.
- Nothing is copied here until the setup is complete and Tom says what comes first.
