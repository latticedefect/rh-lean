# The door's H3 at ζ level 2: the ground state of `qWeil 2` is even

Work in progress. `Parity.lean` (namespace `RH.DoorH3`), compiled at the pin by `test.sh` against `.lake/intake_build/`, oleans
in `.lake/intake_build_h3/`; `Parity.out`: no errors, every theorem on `[propext, Classical.choice, Quot.sound]`.

| statement | what it says |
|---|---|
| `qWeil_symm`, `qWeil_neg_neg` | for `x > 1`, `qWeil x` is symmetric and `qWeil x (−m) (−n) = qWeil x m n` (from `specialQ_qWeil`) |
| `qForm_split` | `v·Q_N v = e·Q_N e + o·Q_N o`, `e`, `o` the even and odd parts of `v` |
| `odd_part_le` | with `OddBound x c` (every odd `u` has `c·u·u ≤ u·Q_N u`), `(c − lamStar x)·o·o ≤ v·Q_N v − lamStar x·v·v` |
| `even_trial_of_oddBound` | with `OddBound x c` and `lamStar x < c`: for every `ε > 0` an even unit `u` with `u·Q_N u < lamStar x + ε` |
