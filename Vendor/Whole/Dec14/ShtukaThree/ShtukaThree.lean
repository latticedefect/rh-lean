import Mathlib
import Vendor.Whole.Dec14.ShtukaMassLaw.ShtukaMassLaw
import Vendor.Whole.Dec14.CodeLadder.CodeLadder

/-!
# The shtuka at rank 24: `shtukaThree`, the Niemeier genus with its 2-neighbour table

Tom, 2026-12-14: "Yes, build them" (the rank-24 member of the shtuka family). `RH.ShtukaFamily.Shtuka k` is a glued genus
of rank `8k` in which every class has `photonCount (8k) p` Kneser `p`-neighbours at every prime; the tree had
`shtukaOne` (`E₈`) and `shtukaTwo` (rank 16, the table at 2 measured, the odd primes an input with the
Chenevier–Lannes spectrum). This module is the member `k = 3`, built the same way.

**The genus** (`rank24`, `aut24`, `roots24`, `theta24`). The 24 classes in the tree's order
(`RH.Rank24Ladder.niemeier`: `D₂₄, D₁₆E₈, E₈³, …, A₁²⁴, Λ`), `|Aut L| = |W(R)|·|G₁||G₂|` (Conway–Sloane Table 16.1),
and theta coefficients `θ_L(n) = r_Λ(n) + r_L τ(n)`, i.e. `θ_L = Θ_Λ + r_L Δ = E₁₂ + (r_L − 65520/691) Δ`, so each
theta series is fixed by the root count (`theta24_one`, `theta24_eq_leech`, `theta24_eq_E12`, `theta24_leech`, below
`q¹²`). Siegel–Weil holds coefficientwise below `q¹²` (`siegel_weil`), and the mass is Siegel's (`mass_rank24`).

**The 2-neighbour table** (`nbr24Two`), cited data: Chenevier–Lannes' list of `N(2, L(i), L(j))`
(`gaetan.chenevier.perso.math.cnrs.fr/niemeier/neighblist`, the data of their book *Automorphic forms and even unimodular
lattices*; at `p = 2` the counts go back to Borcherds' thesis, see Nebe–Venkov 2001). Checked by the kernel:
* (a) every row sums to `photonCount 24 2 = 8390655` (`rowSum_two`);
* (b) reciprocity with the `|Aut|` weights for all 576 pairs (`balanced_two`, `balancedAt_rank24_two`);
* (c) 24 integer eigenvectors with Nebe–Venkov's 24 eigenvalues (`nv_eigen`), hence the characteristic polynomial is
  `∏ (X − λ)` over them (`charpoly_eq_prod_of_eigen`, `charpoly_two`, `charpoly_two_list`), with trace, trace of the
  square and determinant (`trace_two`, `det_two`);
* (d) the Leech row is `98280` to `Λ` and `8292375` to `N(A₁²⁴)`, the Leech shells `r_Λ(2)/2` and `r_Λ(4)/48`, and the
  reverse count `4096` is the one reciprocity forces (`leech_row`, `a1_to_leech`, `leech_row_shells`).

**The spectrum at 2** (`eigen_eq_smul`, `eigenvalue_two`, `eigen_two_eq_smul`): every eigenvalue of the gluing at 2 is
one of the 24 and every eigenvector is a multiple of the matching `eₖ`. The first excited state is the root count,
`24 e₁(L) = 691 r_L − 65520` (`nvVec_one_roots`).

**The mass gap at 2** (`massGap_two`, `massGap_two_attained`): on every photon-free eigenvector `λ ≤ 4192830`, so the
gap is at least `4197825 = 3⁵·5²·691 = (691/65520) r_Λ(4)`, attained by `e₁`. The 2-neighbour graph is connected
(`connected_of_tree`, `connected_two`; Leech is five steps from `D₂₄`).

**The mass law** (`cusp_charpoly`, `cuspDet_two`, `breaks_law`): the spectral hypothesis of
`RH.ShtukaMassLaw.rank24_two_consistency` is now a theorem, so the cusp determinant at 2 is the product of the 23 gaps
and `131·283·593·617·691²·3617·43867` divides it; at every prime `691·N₁₂N₁₆N₁₈N₂₀N₂₂` divides the cusp determinant.

**The member** (`NiemeierOdd`, `shtukaThree`, `heckeEigen_systems`, `globalHolonomy_iff`, `shtuka_three`,
`family_at_three`, `rung_three`, `modes_eigen`). At the odd primes the gluing is an input `nbrOdd` with the hypothesis
`NiemeierOdd`: Kneser's count, reciprocity, and commutation with the gluing at 2. Under it the 24 `eₖ` are common
eigenvectors at every prime (24 eigen-systems), `GlobalHolonomy` is exactly 24 Galois representations, and the family's
theorems (photon, its Galois representation `R₂₄`, the gap, the mass law, the code rung `E₈³`) hold at rank 24.

Cited, not proved: the table itself (data; the kernel checks (a)–(d) are consistency checks, not a derivation of the
neighbour counts); the glue orders; that the 24 classes are the Niemeier lattices and Leech, and that `theta24` counts
their vectors; Nebe–Venkov's eigenvalues as the published list (here they are proved to be the table's spectrum);
`NiemeierOdd` (a hypothesis wherever used; Chenevier–Lannes' tables at `3 ≤ p ≤ 31` satisfy it, receipt
`compute/receipts/2026-12-14_shtuka_three/`).
-/

set_option autoImplicit false

namespace RH.ShtukaThree

open Finset Matrix Polynomial
open RH.GluedGenus
open RH.ShtukaFamily (photonCount photonPoly Shtuka Connected)
open RH.Rank24Ladder (niemeier NiemeierClass)
open RH.ShtukaMassLaw (niemeierAut niemeierAut_pos nbrZ cuspOp cuspDet nebeVenkovT2 cuspGaps2)

/-! ## 1. The 2-neighbour table of the Niemeier genus -/

/-- **The 2-neighbour counts of the 24 Niemeier classes** (cited data): row `i`, column `j` is the number of Kneser
2-neighbours of the `i`-th class of `RH.Rank24Ladder.niemeier` that are isometric to the `j`-th. Source:
G. Chenevier and J. Lannes, the list `[p, i, j, N(p, L(i), L(j))]` at
`http://gaetan.chenevier.perso.math.cnrs.fr/niemeier/neighblist` (entries with `p = 2`), the data of their book
*Automorphic forms and even unimodular lattices* (Ergebnisse 69, 2019); at `p = 2` the counts go back to Borcherds'
thesis (1985), see Nebe–Venkov (Crelle 2001). Their ordering of the classes is the tree's (`D₂₄, D₁₆E₈, …, A₁²⁴, Λ`). -/
def nbr24TwoL : List (List ℕ) :=
  [[21253, 1470942, 0, 4194304, 2704156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [135, 48960, 12870, 0, 491400, 1966080, 1921920, 2211840, 1737450, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 54675, 43605, 0, 0, 0, 5832000, 0, 2460375, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [25, 0, 0, 65780, 0, 1081575, 0, 2042975, 0, 5200300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1980, 0, 0, 68558, 0, 243936, 901120, 980100, 2097152, 3244032, 0, 0, 853776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 153, 0, 1296, 0, 77022, 43758, 192780, 0, 616896, 2951676, 0, 2756754, 0, 1750320, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 126, 90, 0, 3969, 36864, 128808, 51840, 357210, 0, 2774016, 395136, 2322432, 1666980, 0, 653184, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 18, 0, 256, 1820, 20160, 6435, 80628, 115830, 465920, 1035216, 0, 3395392, 0, 1647360, 1621620, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 3, 1, 0, 420, 0, 9408, 24576, 112959, 0, 688128, 0, 1376256, 658560, 1048576, 4128768, 0, 0, 343000, 0, 0, 0, 0, 0],
  [0, 0, 0, 26, 169, 2574, 0, 18590, 0, 167388, 267696, 0, 1492777, 0, 1840410, 1656369, 2944656, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 27, 1272, 1419, 4266, 13365, 27648, 280296, 19404, 795960, 174636, 506880, 3576474, 1824768, 1164240, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4374, 0, 0, 0, 419904, 86616, 0, 531441, 0, 5668704, 0, 1679616, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 90, 90, 1060, 2025, 11680, 60300, 0, 328990, 44100, 446400, 1655640, 2188800, 3016440, 0, 635040, 0, 0, 0, 0],
  [0, 0, 0, 0, 3, 0, 360, 0, 5400, 0, 73728, 10368, 245760, 197620, 0, 2557440, 1048576, 3686400, 405000, 0, 160000, 0, 0, 0],
  [0, 0, 0, 0, 0, 27, 0, 243, 729, 6804, 18144, 0, 210924, 0, 281556, 918540, 2286144, 2667168, 0, 2000376, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 20, 240, 512, 10704, 784, 65408, 18130, 76800, 891828, 974848, 3104640, 122500, 2634240, 490000, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 294, 1764, 0, 27930, 2401, 61740, 314874, 884296, 2355381, 0, 3241350, 1500625, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 12, 6156, 1350, 11520, 160380, 376704, 1665828, 50625, 3110400, 2767500, 240000, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 45, 0, 0, 0, 0, 6480, 0, 276480, 0, 2211840, 172098, 2359296, 3317760, 0, 46656, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 375, 0, 2500, 39375, 150000, 900000, 15625, 2532780, 3750000, 1000000, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 3024, 28672, 330624, 9072, 1548288, 4043560, 2322432, 104976, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40095, 0, 577368, 3247695, 3994056, 531441, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1771, 0, 1457280, 5275648, 1651860, 4096],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8292375, 98280]]

/-- The table as a function on the classes. -/
def nbr24Two (i j : Fin 24) : ℕ := (nbr24TwoL.getD i []).getD j 0

/-! ## 2. The genus -/

/-- `|Aut L|` of the 24 classes, from the tree's table (`RH.ShtukaMassLaw.niemeierAut`). -/
def aut24 (i : Fin 24) : ℕ := niemeierAut i

theorem aut24_pos (i : Fin 24) : 0 < aut24 i := niemeierAut_pos i

/-- The number of roots (norm-2 vectors) of each class. -/
def roots24 (i : Fin 24) : ℕ := (niemeier.get i).rootCount

/-- The theta coefficients: `θ_L = Θ_Λ + r_L Δ = E₁₂ + (r_L − 65520/691) Δ`, so `θ_L(n) = r_Λ(n) + r_L τ(n)`, with `r_Λ`
the coefficients of `E₄³ − 720Δ` (`RH.LadderRing.leechc`) and `τ` those of `Δ` (`RH.LadderRing.tauc`). -/
def theta24 (i : Fin 24) (n : ℕ) : ℕ :=
  (RH.LadderRing.leechc n + (roots24 i : ℤ) * RH.LadderRing.tauc n).toNat

/-- **The genus of rank 24**: the 24 Niemeier classes (23 Niemeier lattices and Leech), `|Aut|` and theta as above, the
gluing at 2 the table `nbr24Two`, at the other primes the input `nbrOdd`. -/
abbrev rank24 (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) : GluedGenus where
  ι := Fin 24
  rank := 24
  aut := aut24
  aut_pos := aut24_pos
  nbr p := if p = 2 then nbr24Two else nbrOdd p
  theta := theta24

theorem rank24_nbr_two (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) : (rank24 nbrOdd).nbr 2 = nbr24Two := by simp

theorem rank24_nbr_odd (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) {p : ℕ} (hp : p ≠ 2) :
    (rank24 nbrOdd).nbr p = nbrOdd p := by simp [hp]

/-! ## 3. The kernel checks of the table -/

/-- **(a) Kneser's count**: every row sums to `photonCount 24 2 = 8390655`. -/
theorem rowSum_two : ∀ i, ∑ j, nbr24Two i j = photonCount 24 2 := by decide +kernel

theorem photonCount_24_two : photonCount 24 2 = 8390655 := by decide +kernel

/-- **(b) Reciprocity with the `|Aut|` weights**: `N(L, M) |Aut M| = N(M, L) |Aut L|` for all 576 pairs. -/
theorem balanced_two : ∀ i j, nbr24Two i j * aut24 j = nbr24Two j i * aut24 i := by decide +kernel

theorem balancedAt_rank24_two (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) : BalancedAt (rank24 nbrOdd) 2 := by
  intro i j
  rw [rank24_nbr_two]
  exact balanced_two i j

/-- **(d) The Leech row**: `Λ` has `98280` 2-neighbours isometric to `Λ` and `8292375` isometric to `N(A₁²⁴)`, nothing
else; and `N(A₁²⁴)` has `4096` isometric to `Λ`. -/
theorem leech_row : ∀ j : Fin 24, nbr24Two 23 j = if j = 22 then 8292375 else if j = 23 then 98280 else 0 := by
  decide +kernel

theorem a1_to_leech : nbr24Two 22 23 = 4096 := by decide +kernel

/-- **The Leech row is counted by the Leech shells** (`RH.Rank24Ladder.leech_row_two`): `N(Λ, Λ) = r_Λ(2)/2 = 98280`
(the norm-4 classes of `Λ/2Λ`), `N(Λ, N(A₁²⁴)) = r_Λ(4)/48 = 8292375` (the frames of norm-8 vectors), and the reverse
count `N(N(A₁²⁴), Λ) = 4096` is the one forced by reciprocity (`RH.Rank24Ladder.leech_a1_reciprocity`). -/
theorem leech_row_shells :
    (nbr24Two 23 23 : ℂ) = (UpperHalfPlane.qExpansion 1 RH.LeechLock.ThetaLeech).coeff 2 / 2 ∧
    (nbr24Two 23 22 : ℂ) = (UpperHalfPlane.qExpansion 1 RH.LeechLock.ThetaLeech).coeff 4 / 48 ∧
    nbr24Two 23 22 + nbr24Two 23 23 = photonCount 24 2 ∧
    nbr24Two 22 23 * RH.Rank24Ladder.leechClass.aut = nbr24Two 23 22 * RH.Rank24Ladder.a1Class.aut := by
  obtain ⟨h2, h4, h, -⟩ := RH.Rank24Ladder.leech_row_two
  have e1 : nbr24Two 23 23 = 98280 := by decide +kernel
  have e2 : nbr24Two 23 22 = 8292375 := by decide +kernel
  refine ⟨by rw [h2, e1]; norm_num, by rw [h4, e2]; norm_num, by rw [e1, e2]; exact h, ?_⟩
  rw [a1_to_leech, e2]
  exact (RH.Rank24Ladder.leech_a1_reciprocity).symm

/-! ## 4. (c) The spectrum: 24 integer eigenvectors with Nebe–Venkov's eigenvalues -/

/-- The table as an integer matrix. -/
def B2 : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of fun i j => (nbr24Two i j : ℤ)

/-- Nebe–Venkov's eigenvalues (`RH.ShtukaMassLaw.nebeVenkovT2`) as a function on `Fin 24`. -/
def nvVal (k : Fin 24) : ℤ := nebeVenkovT2.getD k 0

/-- For each eigenvalue a primitive integer eigenvector (computed in Sage, checked here by the kernel). -/
def nvVecL : List (List ℤ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [29056, 18000, 18000, 14545, 12472, 9708, 9708, 8326, 6944, 6253, 5562, 5562, 4180, 4180, 3489, 2798, 2107, 1416, 1416, 725, 34, -657, -1348, -2730],
  [945654016, 358992000, 358992000, 232757125, 170066944, 101705904, 101705904, 74050756, 50745856, 40724749, 31791204, 31791204, 17186800, 17186800, 11515941, 6932644, 3436909, 1028736, 1028736, -291875, -524924, 329589, 2271664, 9418500],
  [1535281656832, 351739584000, 351739584000, 181119948625, 111716121088, 50306635008, 50306635008, 30585622312, 16790208512, 11787205573, 7872727608, 7872727608, 2785513600, 2785513600, 1350861057, 480900488, 44673643, -88777728, -88777728, -50411875, 28812952, 17938503, -213993472, -1864863000],
  [12191460176896, 2079063866880, 2754934156800, 505119439825, 393500580352, 115871884128, 195075433728, 47355924616, 39562686464, 2635777573, 11738074392, 26824464792, 298958560, 7087834240, -1646382591, 426075368, -529221413, 8405856, 762725376, 22200125, 9802744, -34024617, 136919552, 2610808200],
  [9564318539776, 1130223144960, 875527833600, 579855551275, 246722240512, 85707983088, 55860876288, 45851006656, 11685632000, 14664641563, 3966916032, -1718247168, 1266004720, -1292318720, 821404395, -335653312, 40997467, -37923984, -322182144, 25050875, 3041920, -18146997, 75713792, 1491890400],
  [278096268369920, 27037447557120, 35990699673600, 4893728014175, 3135489843200, 616079383920, 1086459816960, 179743403840, 114527967232, -9259000465, 15540845760, 50010566400, -3671631760, 3570759680, -2688962913, -753373760, 338328095, 115674480, -917167104, 28303375, -66640000, 83052783, -214446848, -10443232800],
  [260750690185216, 11649595668480, -1637009740800, 8577434623450, 1914751455232, 541688589288, -155738806272, 272040172096, -23586282496, 74489062648, -5412784608, -56389747968, 637629160, -10022051840, 355702914, -165737152, -378572873, 178457256, 1722926592, -38984500, -18491648, 33190641, -92262016, -5221616400],
  [100059829309440, 8468874086400, 13491515520000, -451763061750, 678556200960, -10340333640, 148722739200, 252383040, 16109829120, -5324808060, -1736540640, -5971034880, 5139000, -457113600, 242919810, -5576640, 19273905, 2195640, 135793152, -11400000, 6580224, -4835457, 7027328, 1243242000],
  [256652700688384, 7797337067520, 6867054028800, 3523565970925, 234920992768, 157487842512, 34130460672, 13141832704, -24206608384, 1651727077, -503217792, 7386951168, -491098160, -557096960, -144447219, 118641152, 29810473, -14011056, -110840832, -2804875, 4334848, -3760911, 4987136, 1491890400],
  [903980400074752, 11700341452800, -47587067136000, 10480717121875, 3634361049088, -54421999632, -604272033792, 189371133952, 85606377472, 1125247123, -8214256512, -55464279552, -338550800, 7715430400, -1252695213, 236282368, 93495283, -46572048, -684573696, 13481875, 453376, -1959309, 453376, 2486484000],
  [89507749027840, 11590166016000, 13865230080000, -3191688768125, 959616655360, -87318213840, 7020380160, -1820149760, -6253148160, 2873391235, -202055040, 1360488960, 17566000, -785408000, -29474685, 87298560, -34686365, -10218960, -99283968, 9871875, -3451136, 1419363, 712448, -828828000],
  [1109600194560, 267465369600, 319966848000, -100790171625, 38903377920, -5694666120, 457850880, -170639040, -1042191360, 783652155, -151541280, 1020366720, -5269800, 235622400, 5201415, -10912320, 3356745, 806760, 7838208, -658125, 199104, -72171, -32384, 31081050],
  [948207758417920, 19551000268800, 43129739520000, 4529714814625, -724773969920, 66860473680, 11178639360, -30130580480, -6119966720, -3341673335, -1375355520, -8817984000, 657874000, 1771724800, 151760385, -44817920, -33711755, -5010480, 10884096, 9165625, -3277568, 248589, 8614144, -2486484000],
  [6813358575063040, 308853312768000, 315419287680000, -57618381445625, -2292157091840, 845606721960, -2447251107840, 29162573440, -43712578560, -62439692315, 51487349760, -62506909440, 131761000, -2233856000, -3697778385, -1409600640, 529804660, 270327240, 784968192, -161034375, 30265984, 15733278, -147120512, 26108082000],
  [1307052461338624, 7411077273600, -34176546432000, 4345663196875, 1089235603456, -56410538184, -82129711104, -11706670976, -391924736, -6655147499, 1484816256, 11775787776, 17025400, -785715200, 298444419, -58669184, 7546, 3072024, 124558848, -2639375, 1405312, -1860408, 7869312, -1243242000],
  [255480005580800, -729207198720, 15195737894400, 1261776090575, -201194076160, -54344810520, -16450560000, 2961358400, 6005189120, 1598191595, 69078240, 3690956160, -128221240, -358205440, 21605535, 7743680, -1428595, 754200, -1836288, 57875, -449344, 793881, -3286976, 435134700],
  [873155271532544, 817169633280, -8013000038400, -149286312175, -100908408832, -8836315488, 22766026752, -5926176256, -456902656, 1236612377, -43287552, -1733363712, 52307360, 33873920, -42770511, 1874432, -5882107, 1587744, -18238464, 979625, -1079296, 1339173, -4598528, 497296800],
  [820886575308800, 6102480384000, -8641624320000, -2505147019375, -639914598400, 54032378400, -22759833600, 18206988800, 10800384000, 1027051025, -1117670400, 6046617600, -389452000, -68608000, 177116625, 35750400, 12545225, -9871200, 27233280, -159375, 2272256, -3247695, 11334400, -1160359200],
  [949212925652992, -9278814504960, 13139579980800, -550109835275, 209431957504, -5006265264, 2108768256, 9683145472, -4758240256, -900798899, 439617024, -2378336256, -6707120, 7720960, -108236331, -657664, 17199049, -107568, 787968, -3839875, 2748928, -2798631, 8387456, -745945200],
  [4104432876544000, -45429576192000, 64332092160000, -12525735096875, -139639808000, 270161892000, -113799168000, 486566080000, -67945830400, -89553839375, -18627840000, 100776960000, 6844516000, 775168000, 1585714725, -304192000, -454089125, 62532000, -181232640, 59665625, -47645696, 47191815, -133745920, 10443232800],
  [99618164918272, -2178765388800, 3085314624000, -216585994625, 144014768128, 28041701688, -11811889152, -7762122368, 1510272512, 149662513, 3725568, -20155392, -89621000, 103168000, 90811287, 280448, -3009482, -2527848, 18517248, 2088125, -1062656, 895212, -2339008, 169533000],
  [17432169058304, -704345241600, 997411968000, -95501531125, 81422544896, 25648839216, -10803953664, -10396562176, 3911670784, 765255491, -439617024, 2378336256, 167678000, -193024000, -84779541, -30464, -8761249, 7852464, -57521664, -3258125, 1207808, -823041, 1826944, -103194000],
  [662165504, -46126080, 65318400, -8083075, 8357888, 3675672, -1548288, -1857856, 928256, 217217, -155232, 839808, 115640, -133120, -111699, -448, 14063, -5976, 43776, 1625, -448, 243, -448, 18900]]

def nvVec (k i : Fin 24) : ℤ := (nvVecL.getD k []).getD i 0

/-- **The 24 eigenvectors**: `B₂ eₖ = λₖ eₖ`. -/
theorem nv_eigen : ∀ k, B2 *ᵥ nvVec k = nvVal k • nvVec k := by decide +kernel

theorem nvVec_ne_zero : ∀ k, nvVec k ≠ 0 := by decide +kernel

theorem nvVal_injective : Function.Injective nvVal := by decide +kernel

theorem ofFn_nvVal : List.ofFn nvVal = nebeVenkovT2 := by decide +kernel

/-- **A matrix with a full set of eigenvectors for distinct eigenvalues has those eigenvalues as the roots of its
characteristic polynomial**, over any domain: if `M vₖ = μₖ vₖ`, `vₖ ≠ 0`, `μ` injective, then `χ_M = ∏ₖ (X − μₖ)`. -/
theorem charpoly_eq_prod_of_eigen {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R]
    (M : Matrix n n R) (μ : n → R) (hμ : Function.Injective μ) (v : n → n → R) (hv0 : ∀ k, v k ≠ 0)
    (hv : ∀ k, M *ᵥ v k = μ k • v k) : M.charpoly = ∏ k, (X - C (μ k)) := by
  have hroot : ∀ k, M.charpoly.IsRoot (μ k) := by
    intro k
    rw [IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨v k, hv0 k, ?_⟩
    rw [sub_mulVec, hv k]
    ext i
    simp [Matrix.scalar_apply]
  have hne : M.charpoly ≠ 0 := (charpoly_monic M).ne_zero
  have hdvd : (∏ k, (X - C (μ k))) ∣ M.charpoly := by
    have hs : (univ.val.map μ) ≤ M.charpoly.roots := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map hμ univ.nodup)]
      intro a ha
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 ha
      exact (mem_roots hne).2 (hroot k)
    have h := (Multiset.prod_X_sub_C_dvd_iff_le_roots hne _).2 hs
    rwa [Multiset.map_map, Finset.prod_eq_multiset_prod] at *
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _)
    (charpoly_monic M) hdvd ?_
  rw [charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
  simp

/-- **(c) The characteristic polynomial of the table is `∏ (X − λ)` over Nebe–Venkov's 24 eigenvalues.** -/
theorem charpoly_two : B2.charpoly = ∏ k, (X - C (nvVal k)) :=
  charpoly_eq_prod_of_eigen B2 nvVal nvVal_injective nvVec nvVec_ne_zero nv_eigen

theorem prod_nvVal {M : Type*} [CommMonoid M] (f : ℤ → M) : ∏ k, f (nvVal k) = (nebeVenkovT2.map f).prod := by
  rw [← List.prod_ofFn, ← ofFn_nvVal, List.map_ofFn]
  rfl

theorem charpoly_two_list : B2.charpoly = ((nebeVenkovT2 : Multiset ℤ).map fun μ => X - C μ).prod := by
  rw [charpoly_two, prod_nvVal (fun μ => X - C μ), Multiset.map_coe, Multiset.prod_coe]

/-- The trace is the sum of the eigenvalues, `17924625`; the trace of the square their sum of squares,
`94261092915285`. -/
theorem trace_two : B2.trace = 17924625 ∧ nebeVenkovT2.sum = 17924625 ∧
    (B2 * B2).trace = 94261092915285 ∧ (nebeVenkovT2.map fun l => l ^ 2).sum = 94261092915285 := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel⟩ <;> decide +kernel

/-- The determinant is the product of the eigenvalues. -/
theorem det_two : B2.det = nebeVenkovT2.prod := by
  rw [det_eq_sign_charpoly_coeff, charpoly_two, coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, Fintype.card_fin, card_univ]
  rw [← mul_assoc, ← pow_add, show (24 + 24 : ℕ) = 2 * 24 by rfl, pow_mul, neg_one_sq, one_pow, one_mul]
  exact (prod_nvVal id).trans (by rw [List.map_id])

/-! ## 5. The cusp operator at 2 and the rank-24 mass law -/

theorem cusp_eigen : ∀ k, cuspOp (8390655 : ℤ) B2 *ᵥ nvVec k = (8390655 - nvVal k) • nvVec k := by
  intro k
  rw [RH.ShtukaMassLaw.cuspOp_mulVec, nv_eigen, sub_smul]

theorem ofFn_cuspGaps : List.ofFn (fun k : Fin 23 => 8390655 - nvVal k.succ) = cuspGaps2 := by decide +kernel

/-- **The cusp operator `N₂₄(2) − T₂` has spectrum `0` and Nebe–Venkov's 23 cusp gaps**, the hypothesis `hspec` of
`RH.ShtukaMassLaw.rank24_two_consistency`, now a theorem. -/
theorem cusp_charpoly :
    (cuspOp (8390655 : ℤ) B2).charpoly = X * (((cuspGaps2 : Multiset ℤ)).map fun μ => X - C μ).prod := by
  have hinj : Function.Injective fun k => (8390655 : ℤ) - nvVal k := fun a b h =>
    nvVal_injective (by simpa using h)
  rw [charpoly_eq_prod_of_eigen _ _ hinj nvVec nvVec_ne_zero cusp_eigen, Fin.prod_univ_succ,
    Multiset.map_coe, Multiset.prod_coe, ← ofFn_cuspGaps, List.map_ofFn, List.prod_ofFn]
  have h0 : (8390655 : ℤ) - nvVal 0 = 0 := by decide +kernel
  rw [h0, map_zero, sub_zero]
  rfl

/-- The row sums and the reciprocity of the table in the integer form of `RH.ShtukaMassLaw`. -/
theorem B2_rowSum : ∀ i, ∑ j, B2 i j = 8390655 := by
  intro i
  have h := rowSum_two i
  rw [photonCount_24_two] at h
  simp only [B2, of_apply]
  exact_mod_cast h

theorem B2_rec : ∀ i j, B2 i j * niemeierAut j = B2 j i * niemeierAut i := by
  intro i j
  simp only [B2, of_apply]
  exact_mod_cast balanced_two i j

/-- **The mass law at 2, with the table**: the cusp determinant of the measured gluing is the product of the 23 gaps,
and the rank-24 mass numerator `131·283·593·617·691²·3617·43867` divides it (`RH.ShtukaMassLaw.rank24_two_consistency`,
every hypothesis discharged). -/
theorem cuspDet_two :
    cuspDet (8390655 : ℤ) B2 = cuspGaps2.prod ∧ (1027637932586061520960267 : ℤ) ∣ cuspDet (8390655 : ℤ) B2 :=
  RH.ShtukaMassLaw.rank24_two_consistency B2 B2_rowSum B2_rec cusp_charpoly

/-! ## 6. Simple spectrum: the eigenvectors at 2 are the only ones -/

/-- **Simple spectrum.** If `M` has eigenvectors `vₖ ≠ 0` for pairwise distinct eigenvalues `μₖ`, as many as the
dimension, every eigenvector of `μₖ` is a multiple of `vₖ`. -/
theorem eigen_eq_smul {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (M : Matrix n n K) (μ : n → K) (hμ : Function.Injective μ) (v : n → n → K) (hv0 : ∀ k, v k ≠ 0)
    (hv : ∀ k, M *ᵥ v k = μ k • v k) (k : n) (w : n → K) (hw : M *ᵥ w = μ k • w) : ∃ c : K, w = c • v k := by
  have hli : LinearIndependent K v := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) μ hμ v fun j => ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact ⟨hv j, hv0 j⟩
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    have : Nonempty n := ⟨k⟩
    exact hli.span_eq_top_of_card_eq_finrank (by simp)
  have hwmem : w ∈ Submodule.span K (Set.range v) := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwmem
  have h1 : M *ᵥ w = ∑ j, (c j * μ j) • v j := by
    rw [← hc, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hv j, smul_smul]
  have h2 : μ k • w = ∑ j, (c j * μ k) • v j := by
    rw [← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_comm]
  have hcomb : ∑ j, (c j * (μ j - μ k)) • v j = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, ← h1, ← h2, hw, sub_self]
  have hz := Fintype.linearIndependent_iff.1 hli _ hcomb
  refine ⟨c k, ?_⟩
  rw [← hc, Finset.sum_eq_single k]
  · intro j _ hj
    rcases mul_eq_zero.1 (hz j) with h | h
    · rw [h, zero_smul]
    · exact absurd (sub_eq_zero.1 h) (hμ.ne hj)
  · intro h
    exact absurd (mem_univ k) h

/-- The eigenvectors over `ℚ`. -/
def eQ (k i : Fin 24) : ℚ := (nvVec k i : ℚ)

theorem eQ_ne_zero (k : Fin 24) : eQ k ≠ 0 := by
  intro h
  apply nvVec_ne_zero k
  funext i
  have := congrFun h i
  simp only [eQ, Pi.zero_apply, Int.cast_eq_zero] at this
  exact this

theorem eQ_zero : eQ 0 = fun _ => 1 := by
  have h : ∀ i, nvVec 0 i = 1 := by decide +kernel
  funext i
  simp [eQ, h i]

theorem nvValQ_injective : Function.Injective fun k => (nvVal k : ℚ) :=
  Int.cast_injective.comp nvVal_injective

/-- The gluing at 2 of the genus is the table. -/
theorem hecke_two_apply (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (i j : Fin 24) :
    heckeAt (rank24 nbrOdd) 2 i j = ((B2 i j : ℤ) : ℚ) := by
  simp [heckeAt, B2]

theorem nv_eigen_Q (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (k : Fin 24) :
    heckeAt (rank24 nbrOdd) 2 *ᵥ eQ k = (nvVal k : ℚ) • eQ k := by
  ext i
  have h := congrFun (nv_eigen k) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [hecke_two_apply, eQ]
  exact_mod_cast h

/-- **Every eigenvalue of the gluing at 2 is one of Nebe–Venkov's 24.** -/
theorem eigenvalue_two (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (v : Fin 24 → ℚ) (lam : ℚ)
    (hv : heckeAt (rank24 nbrOdd) 2 *ᵥ v = lam • v) (hne : v ≠ 0) : ∃ k, lam = nvVal k := by
  have hch := charpoly_eq_prod_of_eigen (heckeAt (rank24 nbrOdd) 2) _ nvValQ_injective eQ eQ_ne_zero
    (nv_eigen_Q nbrOdd)
  have hroot : (heckeAt (rank24 nbrOdd) 2).charpoly.eval lam = 0 := by
    rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨v, hne, ?_⟩
    rw [sub_mulVec, hv]
    ext i
    simp [Matrix.scalar_apply]
  rw [hch, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨k, -, hk⟩ := hroot
  exact ⟨k, by simpa [sub_eq_zero] using hk⟩

/-- Every eigenvector of the gluing at 2 for `λₖ` is a multiple of `eₖ`. -/
theorem eigen_two_eq_smul (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (k : Fin 24) (w : Fin 24 → ℚ)
    (hw : heckeAt (rank24 nbrOdd) 2 *ᵥ w = (nvVal k : ℚ) • w) : ∃ c : ℚ, w = c • eQ k :=
  eigen_eq_smul _ _ nvValQ_injective eQ eQ_ne_zero (nv_eigen_Q nbrOdd) k w hw

/-! ## 7. The mass gap at 2 -/

/-- The 23 excited eigenvectors are photon-free: `∑ᵢ eₖ(i)/|Aut i| = 0` for `k ≠ 0`. -/
theorem nvVec_photonFree : ∀ k : Fin 24, k ≠ 0 → ∑ i, (nvVec k i : ℚ) / aut24 i = 0 := by decide +kernel

/-- **The first excited state is the root count**: `24 e₁(L) = 691 r_L − 65520`, `r_L` the number of roots. -/
theorem nvVec_one_roots : ∀ i, 24 * nvVec 1 i = 691 * (roots24 i : ℤ) - 65520 := by decide +kernel

theorem nvVal_le : ∀ k : Fin 24, k ≠ 0 → nvVal k ≤ 4192830 := by decide +kernel

theorem nvVal_ge : ∀ k : Fin 24, -98280 ≤ nvVal k := by decide +kernel

theorem mass24_pos : 0 < ∑ i, (1 : ℚ) / aut24 i :=
  Finset.sum_pos (fun i _ => by have := aut24_pos i; positivity) univ_nonempty

/-- **The mass gap at rank 24, `p = 2`.** Every eigenvalue `λ` of the gluing at 2 on a nonzero photon-free vector
(`∑ᵢ vᵢ/|Aut i| = 0`) has `λ ≤ 4192830`, so the gap `N₂₄(2) − λ` is at least `4197825 = 3⁵·5²·691`; the bound is
attained by the root-count vector `e₁` (`nvVec_one_roots`). No hypothesis: the table, its 24 eigenvectors and their
distinct eigenvalues. -/
theorem massGap_two (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (v : Fin 24 → ℚ) (lam : ℚ)
    (hv : heckeAt (rank24 nbrOdd) 2 *ᵥ v = lam • v) (hne : v ≠ 0) (hperp : ∑ i, v i / (aut24 i : ℚ) = 0) :
    lam ≤ 4192830 ∧ 4197825 ≤ (photonCount 24 2 : ℚ) - lam := by
  obtain ⟨k, rfl⟩ := eigenvalue_two nbrOdd v lam hv hne
  have hk : k ≠ 0 := by
    rintro rfl
    obtain ⟨c, rfl⟩ := eigen_two_eq_smul nbrOdd 0 v hv
    rw [eQ_zero] at hperp hne
    have : c * ∑ i, (1 : ℚ) / aut24 i = 0 := by
      rw [Finset.mul_sum, ← hperp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [div_eq_mul_inv]
    rcases mul_eq_zero.1 this with h | h
    · exact hne (by simp [h])
    · exact absurd h mass24_pos.ne'
  have hle : (nvVal k : ℚ) ≤ 4192830 := by exact_mod_cast nvVal_le k hk
  refine ⟨hle, ?_⟩
  rw [photonCount_24_two]
  push_cast
  linarith

/-- The gap `4197825 = 3⁵·5²·691` is the Leech count `(691/65520) r_Λ(4)` and the degree-one gap of
`RH.Rank24Ladder.gaps_two`; it is attained. -/
theorem massGap_two_attained (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) :
    heckeAt (rank24 nbrOdd) 2 *ᵥ eQ 1 = (4192830 : ℚ) • eQ 1 ∧ ∑ i, eQ 1 i / (aut24 i : ℚ) = 0 ∧
      (photonCount 24 2 : ℚ) - 4192830 = 4197825 ∧ (4197825 : ℕ) = 3 ^ 5 * 5 ^ 2 * 691 ∧
      691 / 65520 * (UpperHalfPlane.qExpansion 1 RH.LeechLock.ThetaLeech).coeff (2 ^ 2) = 4197825 := by
  refine ⟨?_, nvVec_photonFree 1 (by decide), ?_, by norm_num, RH.Rank24Ladder.gaps_two.2.2.2.1⟩
  · rw [nv_eigen_Q]
    rfl
  · rw [photonCount_24_two]
    norm_num

/-! ## 8. Connectivity of the 2-neighbour graph -/

/-- **A spanning tree gives connectivity.** If every class other than a root `r` has a parent closer to `r` (in a
depth function `d`) joined to it both ways, the `p`-neighbour graph is `Connected`. -/
theorem connected_of_tree (G : GluedGenus) (p : ℕ) (r : G.ι) (par : G.ι → G.ι) (d : G.ι → ℕ)
    (hd : ∀ i, i ≠ r → d (par i) < d i) (hpos : ∀ i, i ≠ r → 0 < G.nbr p (par i) i ∧ 0 < G.nbr p i (par i)) :
    Connected G p := by
  intro s hs hne
  by_cases hr : r ∈ s
  · have hc : (univ \ s).Nonempty := by
      by_contra h
      apply hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact Finset.eq_univ_of_forall fun x => h (mem_univ x)
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ d hc
    have hjs : j ∉ s := (Finset.mem_sdiff.1 hj).2
    have hjr : j ≠ r := fun h => hjs (h ▸ hr)
    have hpar : par j ∈ s := by
      by_contra h
      have := hmin (par j) (Finset.mem_sdiff.2 ⟨mem_univ _, h⟩)
      exact absurd (hd j hjr) (not_lt.2 this)
    exact ⟨par j, hpar, j, hjs, (hpos j hjr).1⟩
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ d hs
    have hir : i ≠ r := fun h => hr (h ▸ hi)
    have hpar : par i ∉ s := by
      intro h
      exact absurd (hd i hir) (not_lt.2 (hmin _ h))
    exact ⟨i, hi, par i, hpar, (hpos i hir).2⟩

/-- Breadth-first search from `D₂₄`: parents and depths (the Leech lattice is at depth 5). -/
def bfsPar : Fin 24 → Fin 24 := fun i =>
  ([0, 0, 1, 0, 0, 1, 1, 1, 1, 3, 4, 6, 5, 4, 5, 6, 9, 10, 8, 12, 13, 17, 18, 22] : List (Fin 24)).getD i 0

def bfsDepth : Fin 24 → ℕ := fun i =>
  ([0, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 2, 3, 3, 3, 3, 3, 4, 3, 4, 4, 5] : List ℕ).getD i 0

theorem bfs_ok : ∀ i : Fin 24, i ≠ 0 →
    bfsDepth (bfsPar i) < bfsDepth i ∧ 0 < nbr24Two (bfsPar i) i ∧ 0 < nbr24Two i (bfsPar i) := by
  decide +kernel

/-- **The 2-neighbour graph of the Niemeier genus is connected** (Kneser's strong approximation at 2, checked). -/
theorem connected_two (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) : Connected (rank24 nbrOdd) 2 := by
  refine connected_of_tree (rank24 nbrOdd) 2 (0 : Fin 24) bfsPar bfsDepth (fun i hi => (bfs_ok i hi).1)
    fun i hi => ?_
  rw [rank24_nbr_two]
  exact (bfs_ok i hi).2

/-! ## 9. The odd primes: a hypothesis -/

/-- **Node (the odd primes), a hypothesis, cited, not proved.** At every odd prime `p` the gluing `nbrOdd p` of the
Niemeier classes has Kneser's count `photonCount 24 p` in every row (the constants are an eigenvector with the photon's
eigenvalue), is reciprocal for the `|Aut|` weights (Kneser, Eichler), and commutes with the gluing at 2 (the Kneser
operators commute: the Hecke algebra of the genus is commutative). Chenevier–Lannes' tables at `3 ≤ p ≤ 31` satisfy all
three exactly (receipt `compute/receipts/2026-12-14_shtuka_three/`). -/
def NiemeierOdd (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) : Prop :=
  ∀ p, p.Prime → p ≠ 2 →
    (∀ i, ∑ j, nbrOdd p i j = photonCount 24 p) ∧ BalancedAt (rank24 nbrOdd) p ∧
      heckeAt (rank24 nbrOdd) p * heckeAt (rank24 nbrOdd) 2 = heckeAt (rank24 nbrOdd) 2 * heckeAt (rank24 nbrOdd) p

/-- **The member `k = 3`**: the genus of rank 24 with the measured table at 2 and, at the odd primes, the input `nbrOdd`
with the hypothesis `NiemeierOdd`, which gives Kneser's count there. -/
def shtukaThree (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) : Shtuka 3 where
  G := rank24 nbrOdd
  rank_eq := rfl
  nonempty := ⟨0⟩
  kneser p hp i := by
    by_cases h2 : p = 2
    · subst h2
      rw [rank24_nbr_two]
      exact rowSum_two i
    · rw [rank24_nbr_odd nbrOdd h2]
      exact (hodd p hp h2).1 i

theorem shtukaThree_G (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) :
    (shtukaThree nbrOdd hodd).G = rank24 nbrOdd := rfl

theorem balanced_rank24 (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) :
    Balanced (rank24 nbrOdd) := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2
    exact balancedAt_rank24_two nbrOdd
  · exact (hodd p hp h2).2.1

/-- At every odd prime the 24 eigenvectors of the gluing at 2 are eigenvectors (commutation and simple spectrum). -/
theorem eigen_at_odd (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (k : Fin 24) : ∃ c : ℚ, heckeAt (rank24 nbrOdd) p *ᵥ eQ k = c • eQ k := by
  have hcomm := (hodd p hp h2).2.2
  apply eigen_two_eq_smul nbrOdd k
  rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec, nv_eigen_Q, mulVec_smul]

/-- **The 24 eigen-systems of the rank-24 shtuka.** Under `NiemeierOdd`, each `eₖ` is a common eigenvector of the gluing
at every prime, with eigenvalue Nebe–Venkov's `λₖ` at 2. -/
theorem heckeEigen_systems (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) (k : Fin 24) :
    ∃ a : ℕ → ℚ, IsHeckeEigen (rank24 nbrOdd) (eQ k) a ∧ a 2 = nvVal k := by
  have hex : ∀ p, ∃ c : ℚ, (p.Prime → heckeAt (rank24 nbrOdd) p *ᵥ eQ k = c • eQ k) ∧ (p = 2 → c = nvVal k) := by
    intro p
    by_cases h2 : p = 2
    · subst h2
      exact ⟨nvVal k, fun _ => nv_eigen_Q nbrOdd k, fun _ => rfl⟩
    · by_cases hp : p.Prime
      · obtain ⟨c, hc⟩ := eigen_at_odd nbrOdd hodd hp h2 k
        exact ⟨c, fun _ => hc, fun h => absurd h h2⟩
      · exact ⟨0, fun h => absurd h hp, fun h => absurd h h2⟩
  choose a ha using hex
  exact ⟨a, ⟨eQ_ne_zero k, fun p hp => (ha p).1 hp⟩, (ha 2).2 rfl⟩

/-- **The holonomy of the rank-24 shtuka is 24 Galois representations.** Under `NiemeierOdd`, for any choice of the 24
eigen-systems `aₖ` of the `eₖ`, `GlobalHolonomy` holds exactly when each `aₖ` is the Frobenius traces of a continuous
24-dimensional `ℓ`-adic representation: every eigen-system of the genus is one of the 24. -/
theorem globalHolonomy_iff (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (a : Fin 24 → ℕ → ℚ)
    (ha : ∀ k, IsHeckeEigen (rank24 nbrOdd) (eQ k) (a k)) :
    GlobalHolonomy (rank24 nbrOdd) ↔ ∀ k, HasGaloisRep 24 (a k) := by
  constructor
  · intro h k
    exact h _ _ (ha k)
  · intro h f b hf
    obtain ⟨k, hk⟩ := eigenvalue_two nbrOdd f (b 2) (hf.2 2 Nat.prime_two) hf.1
    have hf2 := hf.2 2 Nat.prime_two
    rw [hk] at hf2
    obtain ⟨c, hc⟩ := eigen_two_eq_smul nbrOdd k f hf2
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf.1 (by rw [hc, zero_smul])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (eQ_ne_zero k)
    have hb : ∀ p, p.Prime → b p = a k p := by
      intro p hp
      have h1 := hf.2 p hp
      have h2 := (ha k).2 p hp
      rw [hc, mulVec_smul, h2, smul_smul, smul_smul, mul_comm] at h1
      have := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this hi
      have := mul_right_cancel₀ hi this
      exact (mul_right_cancel₀ hc0 this).symm
    obtain ⟨ℓ, hℓ, ρ, S, hcont, htr⟩ := h k
    exact ⟨ℓ, hℓ, ρ, S, hcont, fun p hp hS σ hσ => by rw [htr p hp hS σ hσ, hb p hp]⟩

/-! ## 10. The mass law of `RH.ShtukaMassLaw` and the code rung of `RH.CodeLadder` -/

/-- **The mass of the genus is Siegel's**: `∑ 1/|Aut L| = siegelMass 24`. -/
theorem mass_rank24 (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) :
    (rank24 nbrOdd).mass = RH.GluedGenus.siegelMass 24 := by
  rw [RH.ShtukaMassLaw.siegelMass_eq, ← RH.ShtukaMassLaw.sum_inv_niemeierAut]
  rfl

/-- **The breaks of the ζ ladder divide every cusp determinant of the rank-24 shtuka**: at every prime `p`,
`691·N₁₂N₁₆N₁₈N₂₀N₂₂ ∣ cuspDet`, with Siegel's mass now proved for this genus (`mass_rank24`). At `p = 2` with no
hypothesis beyond the table (`cuspDet_two`); at odd `p` reciprocity is part of `NiemeierOdd`. -/
theorem breaks_law (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) {p : ℕ} (hp : p.Prime) :
    691 * ((RH.ZetaLadder.zetaNeg 12).num * (RH.ZetaLadder.zetaNeg 16).num * (RH.ZetaLadder.zetaNeg 18).num *
        (RH.ZetaLadder.zetaNeg 20).num * (RH.ZetaLadder.zetaNeg 22).num) ∣
      cuspDet (photonCount 24 p : ℤ) (nbrZ (shtukaThree nbrOdd hodd).G p) :=
  RH.ShtukaMassLaw.shtuka24_breaks_law (shtukaThree nbrOdd hodd) hp (balanced_rank24 nbrOdd hodd p hp)
    (mass_rank24 nbrOdd)

/-- **The code rung**: Construction A of three Hamming blocks, `E₈³`, is an even unimodular lattice of the member's rank
(`RH.CodeLadder.rung_on_family`), the class `E₈³` of the genus (index 2 of `niemeier`). -/
theorem rung_three (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) :
    (shtukaThree nbrOdd hodd).G.rank = 3 * 8 ∧
    (∃ e : (Fin (3 * 8) → ℤ) ≃+ RH.OpenAIERH.Tensor.constrA (RH.CodeLadder.hamPow 3),
      ∀ c c', (e c : Fin (3 * 8) → ℤ) ⬝ᵥ (e c' : Fin (3 * 8) → ℤ) = 2 * (c ⬝ᵥ (RH.CodeLadder.e8Pow 3 *ᵥ c'))) ∧
    (∀ c : Fin (3 * 8) → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (RH.CodeLadder.e8Pow 3 *ᵥ c)) ∧ (RH.CodeLadder.e8Pow 3).det = 1 ∧
    (niemeier.get ⟨2, by decide⟩).comps = [.E8, .E8, .E8] := by
  obtain ⟨h1, h2, h3, h4⟩ := RH.CodeLadder.rung_on_family (shtukaThree nbrOdd hodd)
  exact ⟨h1, h2, h3, h4, rfl⟩

/-! ## 11. The theta series of the 24 classes -/

section Theta

open UpperHalfPlane
open scoped ArithmeticFunction.sigma

/-- The coefficients `q⁰, …, q¹¹` of `Θ_Λ = E₄³ − 720Δ` (`RH.LadderRing.leechc`). -/
def leechVals : List ℤ :=
  [1, 0, 196560, 16773120, 398034000, 4629381120, 34417656000, 187489935360, 814879774800, 2975551488000,
    9486551299680, 27052945920000]

/-- The coefficients `q⁰, …, q¹¹` of `Δ` (`RH.LadderRing.tauc`). -/
def tauVals : List ℤ := [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612]

theorem leechc_values : RH.LadderRing.lst RH.LadderRing.leechc 12 = leechVals := by decide +kernel

theorem leechc_eq {n : ℕ} (hn : n < 12) : RH.LadderRing.leechc n = leechVals.getD n 0 := by
  rw [← leechc_values]
  simp [RH.LadderRing.lst, List.getD_eq_getElem?_getD, hn]

theorem vals_nonneg : ∀ i : Fin 24, ∀ n : Fin 12, 0 ≤ leechVals.getD n 0 + (roots24 i : ℤ) * tauVals.getD n 0 := by
  decide +kernel

/-- Below `q¹²` the theta coefficients are the integer formula: `θ_L(n) = r_Λ(n) + r_L τ(n)`. -/
theorem theta24_int (i : Fin 24) {n : ℕ} (hn : n < 12) :
    (theta24 i n : ℤ) = RH.LadderRing.leechc n + (roots24 i : ℤ) * RH.LadderRing.tauc n := by
  unfold theta24
  rw [Int.toNat_of_nonneg]
  rw [leechc_eq hn, RH.LeechLock.tauc_value n hn]
  exact vals_nonneg i ⟨n, hn⟩

theorem theta24_zero : ∀ i, theta24 i 0 = 1 := by decide +kernel

/-- `θ_L(1)` is the number of roots of `L`. -/
theorem theta24_one : ∀ i, theta24 i 1 = roots24 i := by decide +kernel

/-- **`θ_L = Θ_Λ + r_L Δ`** below `q¹²`, with `Θ_Λ` the Leech theta series of `RH.LeechLock` and `τ` Mathlib's `Δ`. -/
theorem theta24_eq_leech (i : Fin 24) {n : ℕ} (hn : n < 12) :
    (theta24 i n : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff n + (roots24 i : ℂ) * RH.LeechLock.tau n := by
  rw [RH.LeechLock.leech_coeff_leechc hn, RH.LeechLock.tau_eq_tauc hn]
  exact_mod_cast theta24_int i hn

/-- **`θ_L = E₁₂ + (r_L − 65520/691) Δ`** (`n ≠ 0`, below `q¹²`). -/
theorem theta24_eq_E12 (i : Fin 24) {n : ℕ} (hn : n < 12) (hn0 : n ≠ 0) :
    (theta24 i n : ℂ) = 65520 / 691 * (σ 11 n : ℂ) + ((roots24 i : ℂ) - 65520 / 691) * RH.LeechLock.tau n := by
  rw [theta24_eq_leech i hn, RH.LeechLock.leech_coeff hn0]
  ring

/-- The Leech class (index 23, no roots) has the Leech theta series. -/
theorem theta24_leech {n : ℕ} (hn : n < 12) :
    (theta24 23 n : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff n := by
  rw [theta24_eq_leech 23 hn]
  have : roots24 23 = 0 := by decide +kernel
  simp [this]

theorem sum_inv_aut24 : ∑ i, (1 : ℚ) / aut24 i = RH.Rank24Ladder.siegelMass 24 :=
  RH.ShtukaMassLaw.sum_inv_niemeierAut

theorem sum_roots_aut24 : ∑ i, (roots24 i : ℚ) / aut24 i = 65520 / 691 * RH.Rank24Ladder.siegelMass 24 := by
  rw [RH.Rank24Ladder.siegelMass_24, ← RH.Rank24Ladder.sum_roots_aut, ← List.sum_ofFn]
  congr 1

/-- **Siegel–Weil for the Niemeier genus** (below `q¹²`): the mass-weighted sum of the 24 theta series is the mass
times `E₁₂`, `∑_L θ_L(n)/|Aut L| = mass · (65520/691) σ₁₁(n)` for `0 < n < 12`. -/
theorem siegel_weil (n : ℕ) (hn : n < 12) (hn0 : n ≠ 0) :
    ∑ i, (theta24 i n : ℂ) / aut24 i =
      (RH.Rank24Ladder.siegelMass 24 : ℂ) * (65520 / 691 * (σ 11 n : ℂ)) := by
  have hinv : ∑ i, (1 : ℂ) / aut24 i = (RH.Rank24Ladder.siegelMass 24 : ℂ) := by
    rw [← sum_inv_aut24]
    push_cast
    rfl
  have hroots : ∑ i, (roots24 i : ℂ) / aut24 i = 65520 / 691 * (RH.Rank24Ladder.siegelMass 24 : ℂ) := by
    have h : ((∑ i, (roots24 i : ℚ) / aut24 i : ℚ) : ℂ) =
        ((65520 / 691 * RH.Rank24Ladder.siegelMass 24 : ℚ) : ℂ) := by
      rw [sum_roots_aut24]
    push_cast at h
    exact h
  have hsplit : ∀ i, (theta24 i n : ℂ) / aut24 i =
      (qExpansion 1 RH.LeechLock.ThetaLeech).coeff n * (1 / aut24 i) +
        RH.LeechLock.tau n * ((roots24 i : ℂ) / aut24 i) := by
    intro i
    rw [theta24_eq_leech i hn]
    ring
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinv,
    hroots, RH.LeechLock.leech_coeff hn0]
  ring

end Theta

/-! ## 12. What the family gives at rank 24 -/

/-- **Seven of the table's eigenvalues are the tree's mode traces** (`RH.ShtukaMassLaw.nebeVenkov_tree_modes`): the
photon `e₀`, the degree-one mode `Sym²Δ₁₁ ⊕ [21]` on the root-count vector `e₁`, the four Ikeda modes of weights 22, 20,
18, 16 on `e₂, e₄, e₁₀, e₁₂`, and `Δ₁₁[12]` on `e₂₃`; each `eₖ` is an eigenvector of the measured table. -/
theorem modes_eigen :
    (∀ k, B2 *ᵥ nvVec k = nvVal k • nvVec k) ∧
    ((nvVal 0 : ℤ) : ℂ) = photonPoly 24 (2 : ℂ) ∧
    ((nvVal 1 : ℤ) : ℂ) = RH.Rank24Ladder.sym2Mode (RH.LeechLock.tau 2) (2 : ℂ) ∧
    ((nvVal 2 : ℤ) : ℂ) = RH.Rank24Ladder.ikedaMode 2 ((UpperHalfPlane.qExpansion 1 RH.Rank24Ladder.f22).coeff 2) 2 ∧
    ((nvVal 4 : ℤ) : ℂ) = RH.Rank24Ladder.ikedaMode 4 ((UpperHalfPlane.qExpansion 1 RH.Rank24Ladder.f20).coeff 2) 2 ∧
    ((nvVal 10 : ℤ) : ℂ) = RH.Rank24Ladder.ikedaMode 6 ((UpperHalfPlane.qExpansion 1 RH.Rank24Ladder.f18).coeff 2) 2 ∧
    ((nvVal 12 : ℤ) : ℂ) = RH.Rank24Ladder.ikedaMode 8 ((UpperHalfPlane.qExpansion 1 RH.LeechLock.f16).coeff 2) 2 ∧
    ((nvVal 23 : ℤ) : ℂ) = RH.Rank24Ladder.deltaMode (RH.LeechLock.tau 2) (2 : ℂ) :=
  ⟨nv_eigen, RH.ShtukaMassLaw.nebeVenkov_tree_modes⟩

/-- **The member `k = 3` of the shtuka family.** Under the odd-prime hypothesis `NiemeierOdd` (cited), what the family's
general theorems give, with the rank-24 data:
- the photon: the constant vector is an eigenvector at every prime with eigenvalue `photonCount 24 p`, its Galois
  representation `R₂₄` exists (`RH.ShtukaFamily.photon_eigen`, `photon_woven`);
- the gap is nonnegative at every prime (`abs_eigen_le`), positive on photon-free eigenvectors at 2 since the
  2-neighbour graph is connected (`eigen_lt_of_connected`, `connected_two`), and at 2 it is at least `4197825`
  (`massGap_two`);
- the 24 eigen-systems `eₖ`, with Nebe–Venkov's `λₖ` at 2 (`heckeEigen_systems`);
- Siegel's mass (`mass_rank24`) and the mass law at every prime (`breaks_law`, `RH.ShtukaMassLaw`). -/
theorem shtuka_three (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) :
    (shtukaThree nbrOdd hodd).G = rank24 nbrOdd ∧
    (∀ p, p.Prime →
      (heckeAt (rank24 nbrOdd) p).mulVec (fun _ => 1) = (photonCount 24 p : ℚ) • (fun _ => 1)) ∧
    HasGaloisRep 24 (fun p => (photonCount 24 p : ℚ)) ∧
    (∀ p, p.Prime → ∀ (v : Fin 24 → ℚ) (lam : ℚ), (heckeAt (rank24 nbrOdd) p).mulVec v = lam • v → v ≠ 0 →
      |lam| ≤ photonCount 24 p) ∧
    Connected (rank24 nbrOdd) 2 ∧
    (∀ (v : Fin 24 → ℚ) (lam : ℚ), (heckeAt (rank24 nbrOdd) 2).mulVec v = lam • v → v ≠ 0 →
      ∑ i, v i / (aut24 i : ℚ) = 0 → lam < photonCount 24 2 ∧ 4197825 ≤ (photonCount 24 2 : ℚ) - lam) ∧
    (∀ k, ∃ a : ℕ → ℚ, IsHeckeEigen (rank24 nbrOdd) (eQ k) a ∧ a 2 = nvVal k) ∧
    (rank24 nbrOdd).mass = RH.GluedGenus.siegelMass 24 ∧
    (∀ p, p.Prime →
      691 * ((RH.ZetaLadder.zetaNeg 12).num * (RH.ZetaLadder.zetaNeg 16).num * (RH.ZetaLadder.zetaNeg 18).num *
        (RH.ZetaLadder.zetaNeg 20).num * (RH.ZetaLadder.zetaNeg 22).num) ∣
      cuspDet (photonCount 24 p : ℤ) (nbrZ (rank24 nbrOdd) p)) := by
  set S := shtukaThree nbrOdd hodd
  refine ⟨rfl, fun p hp => RH.ShtukaFamily.photon_eigen S p hp, RH.ShtukaFamily.photon_woven S (by norm_num),
    fun p hp v lam hv hne => RH.ShtukaFamily.abs_eigen_le S p hp v lam hv hne, connected_two nbrOdd,
    fun v lam hv hne hperp => ⟨RH.ShtukaFamily.eigen_lt_of_connected S 2 Nat.prime_two (connected_two nbrOdd) v lam hv
      hne hperp, (massGap_two nbrOdd v lam hv hne hperp).2⟩,
    heckeEigen_systems nbrOdd hodd, mass_rank24 nbrOdd, fun p hp => breaks_law nbrOdd hodd hp⟩

/-- **The family's two general theorems at `k = 3`**, `RH.ShtukaFamily.shtuka_every_dimension` and
`massGap_every_dimension`, for `shtukaThree`. -/
theorem family_at_three (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hodd : NiemeierOdd nbrOdd) (p : ℕ) (hp : p.Prime) :
    (∀ (v : Fin 24 → ℚ) (lam : ℚ), (heckeAt (rank24 nbrOdd) p).mulVec v = lam • v → v ≠ 0 →
      0 ≤ (photonCount 24 p : ℚ) - lam) ∧
    (∀ M M' : ℚ, M' = (p : ℚ) ^ 4 * M + ∑ j ∈ range 4, (p : ℚ) ^ j + ∑ j ∈ range 4, (p : ℚ) ^ (8 * 3 + 3 + j) →
      (photonCount 32 p : ℚ) - M' = (p : ℚ) ^ 4 * ((photonCount 24 p : ℚ) - M)) ∧
    (∀ m, 2 * (m + 1) = 24 → ∀ q, [Fact q.Prime] →
      ((((univ : Finset ((Fin (m + 1) → ZMod q) × (Fin (m + 1) → ZMod q))).filter
        fun v => v.1 ⬝ᵥ v.2 = 0).card : ℕ) : ℤ) - 1 = ((q : ℤ) - 1) * (photonCount 24 q : ℤ)) := by
  obtain ⟨h1, -, h3⟩ := RH.ShtukaFamily.massGap_every_dimension 3 (by norm_num) (shtukaThree nbrOdd hodd) p hp
  obtain ⟨-, h2, -⟩ := RH.ShtukaFamily.shtuka_every_dimension 3 (by norm_num) (shtukaThree nbrOdd hodd)
  exact ⟨h1, h3, h2⟩

end RH.ShtukaThree
