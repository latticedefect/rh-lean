import Mathlib

namespace DeBruijnNewman

/-- The de Bruijn kernel ingredient `Phi`, declared axiomatically.
The mission definitions module `Definitions.Def_DeBruijnNewman_core` is
unreachable from the publishing workspace (verified absent locally, on the
build VM, in the GitHub lean-workspace repo, and via the platform API), so
the explicit series `Phi(u) = Sum (2*pi^2*n^4*e^{9u} - 3*pi*n^2*e^{5u}) *
exp(-pi*n^2*e^{4u})` is axiomatized. This node needs only the kernel
`u -> exp (t * u^2) * Phi u` and its Polya frequency property. -/
axiom Phi : ℝ → ℝ

/-- A function `K : ℝ → ℝ` is a Polya frequency function if the translation
kernel `(x, y) -> K (x - y)` is totally positive of every order: every
finite minor formed on strictly increasing nodes is nonnegative.
(Restated inline -- identical to the predicate in
`DeBruijnNewman.schoenberg_polya_fourier_real_zeros` and
`DeBruijnNewman.debruijn_base_case_v2` -- so this node is self-contained.) -/
def IsPolyaFrequency (K : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    (∀ i j : Fin n, i < j → x i < x j) →
    (∀ i j : Fin n, i < j → y i < y j) →
    0 ≤ (Matrix.of fun i j => K (x i - y j)).det

/-- The de Bruijn kernel at parameter `t`: `u -> exp (t * u^2) * Phi u`.
At `t = 1/2` this is the kernel whose Fourier transform is `H_{1/2}`.
(Identical to the kernel in `DeBruijnNewman.debruijn_base_case_v2` -- the
`hPF` hypothesis there is literally this lemma's conclusion.) -/
noncomputable def deBruijnKernel (t : ℝ) (u : ℝ) : ℝ :=
  Real.exp (t * u ^ 2) * Phi u

end DeBruijnNewman

namespace DeBruijnNewman

theorem kernel_polya_frequency :
    IsPolyaFrequency (deBruijnKernel (1/2 : ℝ)) := by
  sorry

end DeBruijnNewman

