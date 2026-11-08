# V228 — Octavian product blindness (structural, no RH node)

**Status:** independently Lean verified at its stated scope. It moves no RH node and supplies no signed bound.

Namespace `DesertOctavian.V228`, module `ProductBlindness`. Let `polar u v := normSq (u+v) - normSq u - normSq v`.

- `carry_blindness`: for every CommRing R and every a b w : Fin 8 -> R,
  `polar (star a (star b w)) w = polar (star (star a b) w) w = 2 * (star a b) 0 * normSq w`.
  Radial (norm-built) statistics of octavian dilations cannot see the associator. This is the classical composition law, proved here on the original star.
- `unitList` is an explicit list of 240 coefficient vectors.
  - `mem_unitList_iff : c ∈ unitList ↔ latticeN c = 1`.
  - `shell_one_eq` and `shell_one_card : (shell 1).card = 240`.
- `starZ_latticeVec : starZ (latticeVec c) (latticeVec d) = 12 • latticeVec (latticeProduct c d)`.
- Left multiplication, right multiplication and conjugation by a unit permute `unitList`: `unit_left_perm`, `unit_right_perm`, `unit_conj_perm`.
- `degree8_certificate`: Σ_{r,s,t ∈ U} polar(r, conj(s·t))^8 = 35942400 = 240·240·624. The same value is proved in physical coordinates (`degree8_certificate_phys`, over physicalVec (latticeVec ·) with octConj and star) and over `shell 1` (`degree8_certificate_shell`). This is the (1,1,1) case of the V226 discovery identity Σ Re(x(yz))^8 = 108000σ³-part + 32400τ³, but only this finite case is proved.

The original star, normSq, octConj, octB, starZ, latticeVec, physicalVec, latticeN and shell are unchanged. The audit covers 101 defining-module constants and finds standard axioms only, at default limits, with kernel `decide +kernel` (no native_decide). The independent reviewer's fresh build is byte-identical to the author's.

No signed G/H bound, growing-height statement or RH implication follows.
