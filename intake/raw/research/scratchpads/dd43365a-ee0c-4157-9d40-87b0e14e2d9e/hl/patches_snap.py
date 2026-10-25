import re

"""Edits to the ½ chain owned by one agent (merged into `half_patches` at its end).
PATCHES: extra (module, old, new) edits. UNSORRY: SORRY names this module's work removes. SORRY: new named inputs.

The free-row lines at θ = ½ (2026-10-24). OpenAI puts its free rows on lines `Re x ≥ 51/100` ("a line just right of
½") and pays the Euler tail with `FirstTail (1/4) S`, whose defect is capped at `N(P)^{−1−1/50}` (`1/50 = 2·51/100 − 1`).
At θ = ½ the free-row line of the small rows is `σ = β + 8e`, which is only `> ½`.
* `HalfLinesEuler`: OpenAI's first-region local Euler bounds hold on `Re x ≥ ½` (OpenAI's proofs; two exponents move).
* `HalfLinesRows`: OpenAI's `x`-contour move on any line `l > ½` (`first_x_integral_eq_line`).
* Here: the line margin is a parameter `ε₀` with OpenAI's tail `FirstTail ε₀ S` and the line `½ + 2ε₀ ≤ σ`, threaded
  through the free-row integrability and tuple sum (`calibrated_physical_tuple_sum_half`, `..._row_dyad_half`,
  `..._dyad_integral_half`, `continuedPhysicalRowKernel_integrable_half`, `rowIntegral_source_lines_half`,
  `finitePhysicalRows_eq_integral_half`, `norm_finitePhysicalRows_le_absolute_half`). Lines `σ ∈ {2, 3}` take
  `ε₀ = 1/4` (OpenAI's `FirstTail (1/4)`); the small rows at `σ = β + 8e` take `ε₀ = 4e`, OpenAI's own source tail
  `SourceData.first : FirstTail (4e) S`, available in `canonical_probe_minus_cube_half`, with `½ + 8e ≤ β + 8e` from
  `½ ≤ β`. The `z`- and `w`-contour moves are used only on the line `Re x = 3`, so they keep OpenAI's `θ ≤ Re x`.
"""

HL_ROWS = 'OAI.Bridge.HalfLinesRows'


def _import(mod, imp):
    """add `import imp` to the ½ copy of `mod` (rel. path)"""
    src = 'OAI.NumberTheory.DirichletL.' + mod.replace('/', '.')
    return (mod, re.compile(r'\n\n/-! Boundary copy of `' + re.escape(src) + '`'),
            '\nimport ' + imp + r'\n\n/-! Boundary copy of `' + src + '`')


_X_TRANSPORT = """theorem continuedRowOnLines_x_transport_half {K : ℕ}
    (e l r υ ξ : ℝ) (he : 0<e) (he' : e<1/1000)
    (hl : (1/2:ℝ)≤l) (hlβ : HeckeZeroSupremum.beta+8*e≤l) (hlr : l≤r)
    (hυ : (1/2:ℝ)≤υ) (hξ : (17/50:ℝ)≤ξ)
    (S : Finset (Ideal O)) (hS : SourceExclusions_half S) (hmax : ∀P∈S,P.IsMaximal)
    (ε₀ : ℝ) (hfirst : FirstTail ε₀ S) (hl₀ : (1/2:ℝ)+2*ε₀≤l)
    (P : Fin K→PrimeIdeal) (hP : Function.Injective P)
    (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    (∫p : HeightSpace,continuedRowOnLines_half S hS hmax P hPS η u W0 W1 X Y Z l υ ξ p ∂heightMeasure)=
      ∫p : HeightSpace,continuedRowOnLines_half S hS hmax P hPS η u W0 W1 X Y Z r υ ξ p ∂heightMeasure := by
  have hε₀ := hfirst.positive
  have hi (q : ℝ) (hq : l≤q) :
      Integrable (continuedRowOnLines_half S hS hmax P hPS η u W0 W1 X Y Z q υ ξ) heightMeasure :=
    continuedPhysicalRowKernel_integrable_half e q υ ξ he he' (hl.trans hq) (hlβ.trans hq) hυ hξ
      S hS hmax ε₀ hfirst (hl₀.trans hq) P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  have hfirst2 : FirstTail ((2*ε₀)/2) S := by rw [show (2*ε₀)/2=ε₀ by ring];exact hfirst
  rw [height_integral_wzx _ (hi l le_rfl),height_integral_wzx _ (hi r hlr)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro tw
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro tz
  exact first_x_integral_eq_line e (2*ε₀) he he' (by linarith) S hS hfirst2 hmax P hPS η u W0 W1 X Y Z hZ
    ((υ:ℂ)+tw*I) ((ξ:ℂ)+tz*I) l r hlr (by linarith) hlβ
    (by simp;linarith) (by simpa using hξ) (by simp;linarith)

"""

_SOURCE_LINES = """theorem rowIntegral_source_lines_half {K : ℕ}
    (e σ υ r : ℝ) (he : 0<e) (he' : e<1/1000)
    (hσ : (1/2:ℝ)≤σ) (hσβ : HeckeZeroSupremum.beta+8*e≤σ) (hσ3 : σ≤3)
    (hυ : (1/2:ℝ)≤υ) (hυ3 : υ≤3) (hr : (17/50:ℝ)≤r)
    (S : Finset (Ideal O)) (hS : SourceExclusions_half S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S) (ε₀ : ℝ) (hfirst₀ : FirstTail ε₀ S) (hσ₀ : (1/2:ℝ)+2*ε₀≤σ)
    (P : Fin K→PrimeIdeal) (hP : Function.Injective P)
    (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Integrable (continuedRowOnLines_half S hS hmax P hPS η u W0 W1 X Y Z σ υ r) heightMeasure ∧
    rowIntegral η S (calibrationForSet S hmax)
      (fun i=>CompletedGauss.primaryGenerator (P i).val) W0 W1 X Y Z u=
      ((1/(2*Real.pi):ℝ):ℂ)^3*
        ∫p : HeightSpace,continuedRowOnLines_half S hS hmax P hPS η u W0 W1 X Y Z σ υ r p ∂heightMeasure := by
  have hi := continuedPhysicalRowKernel_integrable_half e σ υ r he he' hσ hσβ hυ hr
    S hS hmax ε₀ hfirst₀ hσ₀ P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  obtain ⟨_,hphysical⟩ := rowIntegral_wz_transport_half S hS hmax hfirst P hP hPS η u hu W0 W1
    a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ υ 2 hυ hυ3 (by norm_num) le_rfl
  have hβ3 : HeckeZeroSupremum.beta+8*e≤3 := hσβ.trans hσ3
  have hz : (∫p : HeightSpace,continuedRowOnLines_half S hS hmax P hPS η u W0 W1 X Y Z 3 υ r p ∂heightMeasure)=
      ∫p : HeightSpace,continuedRowOnLines_half S hS hmax P hPS η u W0 W1 X Y Z 3 υ 2 p ∂heightMeasure := by
    by_cases hr2 : r≤2
    · exact continuedRowOnLines_z_transport_half e 3 υ r 2 he he' (by norm_num) hβ3 hυ hr hr2
        S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
    · exact (continuedRowOnLines_z_transport_half e 3 υ 2 r he he' (by norm_num) hβ3 hυ (by norm_num) (le_of_not_ge hr2)
        S hS hmax hfirst P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ).symm
  have hx := continuedRowOnLines_x_transport_half e σ 3 υ r he he' hσ hσβ hσ3 hυ hr
    S hS hmax ε₀ hfirst₀ hσ₀ P hP hPS η u hu W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  exact ⟨hi,hphysical.trans (by rw [hx,hz])⟩

"""

_FREE_ROWS = [
    # --- the tuple sum: OpenAI's first-region correction on Re x ≥ ½ (HalfLinesRows)
    _import('PrimeRows/TupleBound', HL_ROWS),
    ('PrimeRows/TupleBound', 'unselectedCorrection_first_subpower_half (δ/2)', 'unselectedCorrection_first_subpower_line (δ/2)'),
    # the selected local factors on Re x ≥ ½ with the margin `1 + eps ≤ Re x + Re w` (HalfLinesSelected)
    _import('PrimeRows/TupleBound', 'OAI.Bridge.HalfLinesSelected'),
    ('PrimeRows/TupleBound', 'continued_selected_tuple_bound_half K (δ/2) a b r B (by linarith) ha hb hr hB',
     'continued_selected_tuple_bound_line K (δ/2) a b r B (by linarith) ha hb hr hB'),
    ('PrimeRows/TupleBound', '      exact hmain η u T hT Y hY W hWS hWB x w z hx hw hz',
     '      exact hmain η u T hT Y hY W hWS hWB x w z hx hw hz eps hfirst.positive hxw'),
    ('PrimeRows/PhysicalBound', """    (hfirst : FirstTail (1/4) S) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →""", """    (ε₀ : ℝ) (hfirst : FirstTail ε₀ S) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →"""),
    ('PrimeRows/PhysicalBound', '      ∀(x w z : ℂ),(1/2:ℝ)≤x.re → HeckeZeroSupremum.beta+8*e≤x.re →',
     '      ∀(x w z : ℂ),(1/2:ℝ)+2*ε₀≤x.re → HeckeZeroSupremum.beta+8*e≤x.re →'),
    ('PrimeRows/PhysicalBound', '    hG (1/4) S hS hfirst η u T ht Y hY W hWS hWB x w z hx hw hz (by linarith)',
     '    hG ε₀ S hS hfirst η u T ht Y hY W hWS hWB x w z (by linarith [hfirst.positive]) hw hz\n'
     '      (by linarith [hfirst.positive])'),
    # --- the dyad bound
    ('PrimeRows/DyadBound', """    (hfirst : FirstTail (1/4) S) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (U : ℝ),1≤U →""", """    (ε₀ : ℝ) (hfirst : FirstTail ε₀ S) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (U : ℝ),1≤U →"""),
    ('PrimeRows/DyadBound', '      ∀(x w z : ℂ),(1/2:ℝ)≤x.re → HeckeZeroSupremum.beta+8*e≤x.re →',
     '      ∀(x w z : ℂ),(1/2:ℝ)+2*ε₀≤x.re → HeckeZeroSupremum.beta+8*e≤x.re →'),
    ('PrimeRows/DyadBound', 'calibrated_physical_tuple_sum_half K e δ a b r B he he\' hδ hδ\' ha hb hr hB S hS hmax hfirst',
     'calibrated_physical_tuple_sum_half K e δ a b r B he he\' hδ hδ\' ha hb hr hB S hS hmax ε₀ hfirst'),
    # --- the dyad integral on the lines (σ, υ, r)
    ('PrimeRows/DyadIntegral', """    (hfirst : FirstTail (1/4) S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (U : ℝ),1≤U → ∀R : Finset FreeRow,""",
     """    (ε₀ : ℝ) (hfirst : FirstTail ε₀ S) (hσ₀ : (1/2:ℝ)+2*ε₀≤σ)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (U : ℝ),1≤U → ∀R : Finset FreeRow,"""),
    ('PrimeRows/DyadIntegral', 'calibrated_physical_row_dyad_half K e δ a b r B he he\' hδ hδ\' ha hb hr hB S hS hmax hfirst',
     'calibrated_physical_row_dyad_half K e δ a b r B he he\' hδ hδ\' ha hb hr hB S hS hmax ε₀ hfirst'),
    ('PrimeRows/DyadIntegral', '(by simpa using hσ) (by simpa using hσβ)', '(by simpa using hσ₀) (by simpa using hσβ)'),
    # --- integrability of a free row on the lines
    ('PrimeRows/FixedIntegral', """    (hfirst : FirstTail (1/4) S) (P : Fin K→PrimeIdeal) (hP : Function.Injective P)""",
     """    (ε₀ : ℝ) (hfirst : FirstTail ε₀ S) (hσ₀ : (1/2:ℝ)+2*ε₀≤σ)
    (P : Fin K→PrimeIdeal) (hP : Function.Injective P)"""),
    ('PrimeRows/FixedIntegral', """    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr (by norm_num) hσ hσβ hυ
    S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1""",
     """    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr (by norm_num) hσ hσβ hυ
    S hS hmax ε₀ hfirst hσ₀ W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1"""),
    # --- the z-contour move: used only on the line Re x = 3, so OpenAI's θ ≤ σ is kept
    ('PrimeRows/WZTransport', """    (hσ : (1/2:ℝ)≤σ) (hσβ : HeckeZeroSupremum.beta+8*e≤σ)
    (hυ : (1/2:ℝ)≤υ) (hl : (17/50:ℝ)≤l) (hlr : l≤r)""",
     """    (hσ : (41999/48000:ℝ)≤σ) (hσβ : HeckeZeroSupremum.beta+8*e≤σ)
    (hυ : (1/2:ℝ)≤υ) (hl : (17/50:ℝ)≤l) (hlr : l≤r)"""),
    ('PrimeRows/WZTransport',
     'continuedPhysicalRowKernel_integrable_half e σ υ q he he\' hσ hσβ hυ hq S hS hmax hfirst P hP hPS η u hu',
     'continuedPhysicalRowKernel_integrable_half e σ υ q he he\' (by linarith) hσβ hυ hq S hS hmax\n'
     '      (1/50) (hfirst.of_ge_one_fiftieth le_rfl) (by linarith) P hP hPS η u hu'),
    ('PrimeRows/WZTransport', """    continuedPhysicalRowKernel_integrable_half (1/2000) 3 υ q (by norm_num) (by norm_num) (by norm_num) hβ hυ hq
      S hS hmax hfirst P hP""", """    continuedPhysicalRowKernel_integrable_half (1/2000) 3 υ q (by norm_num) (by norm_num) (by norm_num) hβ hυ hq
      S hS hmax (1/4) hfirst (by norm_num) P hP"""),
    # --- the x-contour move and the source lines
    _import('PrimeRows/SourceTransport', HL_ROWS),
    ('PrimeRows/SourceTransport', re.compile(r'theorem continuedRowOnLines_x_transport_half .*?(?=\ntheorem rowIntegral_source_lines_half)', re.S),
     lambda m: _X_TRANSPORT),
    ('PrimeRows/SourceTransport', re.compile(r'theorem rowIntegral_source_lines_half .*?(?=\nend SevenEighths)', re.S),
     lambda m: _SOURCE_LINES),
    ('PrimeRows/FirstTransport', """    (by norm_num) hβ (by norm_num) (by norm_num) le_rfl hr S hS hmax hfirst P hP hPS η u hu W0 W1""",
     """    (by norm_num) hβ (by norm_num) (by norm_num) le_rfl hr S hS hmax hfirst (1/4) hfirst (by norm_num)
    P hP hPS η u hu W0 W1"""),
    # --- the physical dyads (section variables: the line margin ε₀ with its tail)
    ('PrimeRows/PhysicalDyad', """    (hfirst : FirstTail (1/4) S) (η : Character) (R : Finset FreeRow) (hR : ∀u∈R,u.val≠1)""",
     """    (hfirst : FirstTail (1/4) S) (ε₀ : ℝ) (hfirst₀ : FirstTail ε₀ S) (hσ₀ : (1/2:ℝ)+2*ε₀≤σ)
    (η : Character) (R : Finset FreeRow) (hR : ∀u∈R,u.val≠1)"""),
    ('PrimeRows/PhysicalDyad', 'include he he\' hσ hσβ hσ3 hυ hυ3 hr hfirst hR hdis ha0 ha1 hW0 hW1 hX hY hZ in',
     'include he he\' hσ hσβ hσ3 hυ hυ3 hr hfirst hfirst₀ hσ₀ hR hdis ha0 ha1 hW0 hW1 hX hY hZ in'),
    ('PrimeRows/PhysicalDyad', """    S hS hmax hfirst (fun i=>(P i).val) (hdis P) (fun i=>hT i _ (P i).property) η u (hR u hu)""",
     """    S hS hmax hfirst ε₀ hfirst₀ hσ₀ (fun i=>(P i).val) (hdis P) (fun i=>hT i _ (P i).property) η u (hR u hu)"""),
    ('PrimeRows/PhysicalDyad', """    have hi := continuedPhysicalRowKernel_integrable_half e σ υ r he he' hσ hσβ hυ hr S hS hmax hfirst
      (fun i=>(P i).val)""", """    have hi := continuedPhysicalRowKernel_integrable_half e σ υ r he he' hσ hσβ hυ hr S hS hmax ε₀ hfirst₀ hσ₀
      (fun i=>(P i).val)"""),
    ('PrimeRows/PhysicalDyad', """    hfirst η R hR T hT hdis W Yp W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ""",
     """    hfirst ε₀ hfirst₀ hσ₀ η R hR T hT hdis W Yp W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ"""),
    # --- the large dyads (lines σ = υ = 2): ε₀ = 1/4
    ('PrimeRows/LargeDyad', """    (by norm_num) (by linarith [HeckeZeroSupremum.beta_le_one]) (by norm_num)
    S hS hmax hfirst W0 W1""", """    (by norm_num) (by linarith [HeckeZeroSupremum.beta_le_one]) (by norm_num)
    S hS hmax (1/4) hfirst (by norm_num) W0 W1"""),
    ('PrimeRows/PhysicalLargeTail', """    S hS hmax hfirst η (R n) (fun u hu=>(hR n u hu).1) T hT hdis W _ W0 W1""",
     """    S hS hmax hfirst (1/4) hfirst (by norm_num) η (R n) (fun u hu=>(hR n u hu).1) T hT hdis W _ W0 W1"""),
    # --- the small dyads (line σ = β + 8e): ε₀ = 4e, OpenAI's source tail FirstTail (4e) S
    ('PrimeRows/SmallTail', """    (hfirst : FirstTail (1/4) S)""", """    (hfirst : FirstTail (4*e) S)"""),
    ('PrimeRows/SmallTail', """    (by linarith) le_rfl le_rfl S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1""",
     """    (by linarith) le_rfl le_rfl S hS hmax (4*e) hfirst (by linarith) W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1"""),
    _import('PrimeRows/PhysicalSmallTail', 'OAI.NumberTheory.DirichletL.PrimeRows.FirstTransport'),
    ('PrimeRows/PhysicalSmallTail', """    (hfirst : FirstTail (1/4) S)""", """    (hfirst : FirstTail (4*e) S)"""),
    ('PrimeRows/PhysicalSmallTail', """    S hS hmax hfirst η (R n) (fun u hu=>(hR n hn u hu).1) T hT hdis W _ W0 W1""",
     """    S hS hmax (hfirst.mono_parameter (by linarith)) (4*e) hfirst (by linarith)
    η (R n) (fun u hu=>(hR n hn u hu).1) T hT hdis W _ W0 W1"""),
    ('PrimeRows/CanonicalTails', """    (ha : 0<a) (hb : 0<b) (hB : 0≤B) (hβ : (1/2:ℝ)≤HeckeZeroSupremum.beta)
    (S : Finset (Ideal O)) (hS : SourceExclusions_half S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)""", """    (ha : 0<a) (hb : 0<b) (hB : 0≤B) (hβ : (1/2:ℝ)≤HeckeZeroSupremum.beta)
    (S : Finset (Ideal O)) (hS : SourceExclusions_half S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S)"""),
    _import('PrimeRows/CanonicalReduction', 'OAI.NumberTheory.DirichletL.PrimeRows.FirstTransport'),
    ('PrimeRows/CanonicalReduction', """    (hfirst : FirstTail (1/4) S)""", """    (hfirst : FirstTail (4*e) S)"""),
    ('PrimeRows/CanonicalReduction', """  obtain ⟨Cl,hCl,hl⟩ := canonical_large_original_tail_half K δ a b B ζ saving hδ (by linarith) hζ ha hb hB
    S hS hmax hfirst W0 W1""", """  obtain ⟨Cl,hCl,hl⟩ := canonical_large_original_tail_half K δ a b B ζ saving hδ (by linarith) hζ ha hb hB
    S hS hmax (hfirst.mono_parameter (by linarith)) W0 W1"""),
    ('PrimeRows/CanonicalCubeReduction', """    S hS hmax (hfirst.mono_parameter (by linarith)) W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  obtain ⟨C1,hC1,h1⟩ := finite_cube_arbitrary_saving_half""", """    S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  obtain ⟨C1,hC1,h1⟩ := finite_cube_arbitrary_saving_half"""),
    # --- the w-contour move: used only on the line Re x = 3 (rowIntegral_w_shift), so OpenAI's θ ≤ Re x is kept;
    #     the selected local factors are then OpenAI's own (continuedCompensatedLocal_bound at Re x ≥ θ)
    ('PrimeRows/NonprincipalShift', '(hx : (1/2:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re) (hxw : 1+eps≤x.re+1/2) :',
     '(hx : (41999/48000:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re) (hxw : 1+eps≤x.re+1/2) :'),
    ('PrimeRows/WGrowth', """    (hx : (1/2:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+1/2) :""", """    (hx : (41999/48000:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+1/2) :"""),
    ('PrimeRows/WGrowth', 'continuedCompensatedLocal_bound_half η u P.val _ hQ x w z hx hw hz',
     'continuedCompensatedLocal_bound η u P.val _ hQ x w z hx hw hz'),
]

# --- the terminal energy certificate at the zero bound `betaLine` (the band ½ < β < 51/100 is gone)
_TERMINAL = [
    _import('Detector/FinalAssemblyUnconditional', 'OAI.Bridge.HalfLinesEnergy.Energy.CertifiedExistence'),
    ('Detector/FinalAssemblyUnconditional', '  apply terminal_certificate (α:=Fin D.N) F.modulus ⊤ le_top',
     '  apply terminal_certificate_line (α:=Fin D.N) F.modulus ⊤ le_top'),
    # the band input `terminal_band_half` (inserted by `half_patches`) has no consumer left
    ('Detector/FinalAssemblyUnconditional',
     re.compile(r'/-- \*\*Open input at θ = ½: the band below `51/100`\.\*\*.*?theorem terminal_band_half .*?sorry\n\n', re.S), ''),
    ('Detector/FinalAssemblyUnconditional', """  · linarith [terminal_band_half hβ]
  · unfold kappaPlain_half
    linarith""", """  · exact HalfLines.floor_le_betaLine
  · unfold kappaPlain_half
    linarith [HalfLines.betaLine_le_beta_add]"""),
]

# --- OpenAI's energy chain at the zero bound `betaLine = max β (51/100)` (its own copy, `Bridge/HalfLinesEnergy/`):
#     `BOUNDARY_CFG=half_lines_patches python3 scripts/gen_half.py <SP>/half_lines_energy_listing.txt`, the listing
#     from `scripts/HalfLinesEnergyListing.lean` (68 declarations of the closure of `terminal_certificate` whose
#     statement carries `β`). The copy replaces `β` and its basic facts by `HalfLines.betaLine` (`HalfLinesBeta`).
_B = r"(?<![\w.'])(?:HeckeZeroSupremum\.)?"
_ENERGY = [
    (None, re.compile(r'\n\n/-! Boundary copy of '), '\nimport OAI.Bridge.HalfLinesBeta\n\n/-! Boundary copy of '),
    (None, re.compile(_B + r"beta_le_one(?![\w'])"), 'HalfLines.betaLine_le_one'),
    (None, re.compile(_B + r"half_le_beta(?![\w'])"), 'HalfLines.half_le_betaLine'),
    (None, re.compile(_B + r"zero_re_le_beta(?![\w'])"), 'HalfLines.zero_re_le_betaLine'),
    (None, re.compile(_B + r"LFunction_ne_zero_of_beta_lt(?![\w'])"), 'HalfLines.LFunction_ne_zero_of_betaLine_lt'),
    (None, re.compile(_B + r"beta(?![\w'])"), 'HalfLines.betaLine'),
    # the generator keeps an `omit … in` separated from its (dropped) theorem by a blank line; it would then scope
    # the next `variable` command
    ('Energy/CapacityRemoval', re.compile(r'\nomit \[(?:DecidableEq|Fintype) ι\] in\n'), '\n'),
]

import os as _os
if _os.environ.get('BOUNDARY_CFG') == 'half_lines_patches':
    THETA = '1/2, zero bound betaLine'
    LITS = []
    DST_PREFIX = 'OAI.Bridge.HalfLinesEnergy.'
    SUFFIX = 'line'
    SKIP = set()
    PATCHES = _ENERGY
    UNSORRY = set()
    SORRY = {}
else:
  PATCHES = _FREE_ROWS + _TERMINAL
  UNSORRY = {
    'continuedRowOnLines_x_transport_half', 'continuedRowOnLines_z_transport_half',
    'calibrated_physical_tuple_sum_half', 'continued_selected_tuple_with_correction_half',
    'nonprincipal_w_integral_eq_half', 'calibrated_physicalRow_w_growth_half',
  }
  SORRY = {}
