# gz_auxiliary — the Stepanov count joined to the `Gz` door (2026-11-20)

Tom: "GzDoor.lean … StepanovM5.lean … can you try", "read what we have and think about the routes".
`GzAuxiliary.lean` (`RH.GzAuxiliary`, imports the sealed `Vendor.Whole.Nov20.GzDoor` and `Vendor.Whole.Nov20.StepanovM5`;
`lake env lean`, no errors; standard axioms; not sealed).

* `GzAux x E`: a nonzero integer `N`, divisible by `p^{mult p}` for the primes of `S`, with `Sz x ≤ Σ mult p · log p` and
  `log |N| ≤ x log x − (1 + γ) x + E`.
* `Gz_le_of_aux`: such an integer gives `Gz x ≤ E` (`sum_mult_log_le_log_abs`).
* **`riemannHypothesis_of_gzAux`**: such integers with `E = C x^{1/2+ε}` at every large `x`, for every `ε`, give
  `RiemannHypothesis` (`riemannHypothesis_of_Gz_bound`, the sign from above).

## The first auxiliary: the factorial (by hand; its Lean is being written into the same file)

`N = ⌊x⌋!`, `S` the primes up to `x`, `mult p = v_p(⌊x⌋!) = Σ_k ⌊x/p^k⌋ ≥ Σ_{p^k ≤ x} (x/p^k − 1)`, so the count holds; and
`log ⌊x⌋! ≤ x log x − x + log x + 1`. So the factorial is an auxiliary with excess `E = γ x + log x + 1`: `Gz x ≤ γ x + log x + 1`.
The door asks `E = C x^{1/2+ε}`: the factorial is too large by `e^{γ x}`. The miss is the sawtooth:
`Gz x = Σ_{n ≤ x} Λ(n){x/n} − ψ(x) + γ x + (log ⌊x⌋! − x log x + x)`, and `Σ Λ(n){x/n} = (1 − γ) x + …`.
What the door needs from a construction: an integer with the factorial's divisibility (up to the `−1` per prime power)
and of size `x! · e^{−γ x + O(x^{1/2+ε})}`.
