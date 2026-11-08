# Preliminary tool diagnostics

Before any Lean build, an unprivileged read-only Docker query returned:
`permission denied while trying to connect to the docker API at unix:///Users/seth/.docker/run/docker.sock`.
An approved sandbox escalation for the pinned offline image resolved socket access.
The image lacked rg (`sh: 1: rg: not found`); read-only grep was used for its
Mathlib source lookup. No repository or image source was modified by these reads.
Lean diagnostics are preserved with their exact failed sources in failed-iter*.
