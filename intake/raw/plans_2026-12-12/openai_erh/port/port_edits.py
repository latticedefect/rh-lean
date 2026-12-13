"""Applies the port's repairs to src/ in place, each marked `-- PORT:`. Idempotent: a repair already applied is skipped.
1. A Mathlib import that does not exist at this repository's pin is renamed by RENAME, or Mathlib.Basic.X -> Mathlib.Data.X
   when that file exists.
2. A file that uses a name of SHIM_NAMES gets `public import OAI.PortShim` (plain `import` in a file outside the module
   system) after its last import line.
3. EDITS: (file under src/, their text, ours), each new text carrying a `-- PORT:` comment.
4. A structured `induction ... with` whose alternatives are `tmul` and `add` and no `zero` (tensor-product induction:
   our principle has a zero case, theirs does not) gets `| zero => simp`.
Usage: python3 -I intake/raw/plans_2026-12-12/openai_erh/port/port_edits.py
Prints the Mathlib imports it could not resolve.
"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..', 'Ports', 'OpenaiErh'))  # the OAIPort lean_lib (2026-12-13; was ./src)
ML = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..', '.lake', 'packages', 'mathlib'))
RENAME = {'Mathlib.Analysis.Normed.Module.Seminorm.Basic': 'Mathlib.Analysis.Seminorm'}
SHIM_NAMES = [r'\bite_eq_left\b', r'\bite_eq_right\b', r'\bdite_eq_left\b', r'\bdite_eq_right\b', r'\bFinset\.prod_le_prod₀\b', r'(?<![\w.])prod_le_prod₀\b', r'\bfinprod_le_finprod₀\b', r'\blogDeriv_fun_mul\b', r'\blogDeriv_fun_prod\b', r'\bprod_le_one₀\b', r'\bisClosed_of_discreteTopology\b', r'\bmapDomain_apply_of_injective\b', r'\bone_le_prod₀\b', r'\bmonomial_mul_monomial\b', r'\bisIntegral_I\b']
# names stated in src/OAI/PortShim2.lean (a plain file; its users are outside the module system)
SHIM2_NAMES = [r'\bMeasurable\.of_eval\b', r'\bFinset\.sum_sq_eq_zero_iff\b']
EDITS = [
    ('OAI/NumberTheory/Transcendence/Arith/Galois.lean',
     "@[expose] public section\nnoncomputable section\n",
     "@[expose] public section\nnoncomputable section\n\n-- PORT: the `Algebra ℚ` diamond on intermediate fields of `ℂ` (`qbar.algebra'` against\n-- `DivisionRing.toRatAlgebra`) unifies on their pin, not at instance transparency on ours.\nset_option backward.isDefEq.respectTransparency false\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Galois.lean',
     "theorem qPart_bot : qPart ⊥ = ⊥ := by\n  simpa using qPart_map ⊥\n",
     "theorem qPart_bot : qPart ⊥ = ⊥ := by\n  have h := qPart_map (⊥ : IntermediateField ℚ qbar)  -- PORT: their `simpa using qPart_map ⊥`\n  rwa [IntermediateField.map_bot] at h\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "    rfl\n  · exact h.measurable.aemeasurable\n",
     "    rfl  -- PORT: their next bullet `· exact h.measurable.aemeasurable`; our `conv` leaves no such goal\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "  · rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm hi,",
     "  · rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,  -- PORT: our lemma takes no argument"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "  have hf : MemLp f 1 μ := h.trans_lt ENNReal.ofReal_lt_top\n",
     "  have hf : MemLp f 1 μ := ⟨hm.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩  -- PORT: our `MemLp` is a pair\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean',
     "    (fun n => (hfm n).aestronglyMeasurable) hm.aestronglyMeasurable (Eventually.of_forall htend)\n",
     "    (fun n => (hfm n).aestronglyMeasurable) (Eventually.of_forall htend)  -- PORT: our lemma takes no measurability of the limit\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Relative.lean',
     "@[expose] public section\n",
     "@[expose] public section\n\n-- PORT: the `Algebra ℚ` diamond on intermediate fields of `ℂ`, as in `Arith/Galois.lean`.\nset_option backward.isDefEq.respectTransparency false\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Local/Adic.lean',
     "  ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mp\n",
     "  ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp  -- PORT: their `.out 1 2`; our list starts with the class\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Local/FiniteLevel.lean',
     "@[expose] public section\n",
     "@[expose] public section\n\n-- PORT: the `Algebra ℚ` diamond on intermediate fields of `ℂ`, as in `Arith/Galois.lean`.\nset_option backward.isDefEq.respectTransparency false\n"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "    induction x with\n    | add x y ih ih' =>\n      rw [map_add, LinearMap.add_comp",
     "    induction x with\n    | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n    | add x y ih ih' =>\n      rw [map_add, LinearMap.add_comp"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "  induction x with\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c f =>",
     "  induction x with\n  | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c f =>"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "  induction x with\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c v =>",
     "  induction x with\n  | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n  | add x y ih ih' => simp [ih, ih']\n  | tmul c v =>"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/HomBaseChange.lean',
     "  induction v with\n  | add v w ih ih' =>",
     "  induction v with\n  | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n  | add v w ih ih' =>"),
    ('OAI/NumberTheory/Transcendence/Arith/Artin/EulerMultiplicity.lean',
     "    simp [sub_eq_add_neg, reverse_X]\n    exact neg_mul _ _\n",
     "    simp [sub_eq_add_neg, reverse_X]  -- PORT: their next line `exact neg_mul _ _`; our `simp` closes the goal\n"),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Valuation.lean',
     '  refine le_antisymm (hv.apply_natCast_le_one (by simp) (map_one v)) ?_\n',
     '  refine le_antisymm (hv.apply_natCast_le_one) ?_  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n'),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Valuation.lean',
     '        hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg\n',
     '        hv.apply_intCast_le_one  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n'),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/ArtinHasse.lean',
     '  exact hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg\n',
     '  exact hv.apply_intCast_le_one  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n'),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Relay.lean',
     'p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)\n',
     'p.ultra.apply_intCast_le_one  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n'),
    ('OAI/NumberTheory/Transcendence/Arith/Place/Budget.lean',
     '      (w.isNonarchimedean.apply_natCast_le_one (map_zero_le w.abv 1) (map_one w.abv))\n',
     '      (w.isNonarchimedean.apply_natCast_le_one)  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n'),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Kernel.lean',
     '    simple a a φ (fun _ => p.ultra.apply_natCast_le_one (by simp) (by simp)) U le_rfl\n',
     '    simple a a φ (fun _ => p.ultra.apply_natCast_le_one) U le_rfl  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n'),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Contraction.lean',
     "  refine law.kernel a' b φ (fun _ => p.ultra.apply_natCast_le_one (by simp) (by simp))\n",
     "  refine law.kernel a' b φ (fun _ => p.ultra.apply_natCast_le_one)  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n"),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean',
     '  exact p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)\n',
     '  exact p.ultra.apply_intCast_le_one  -- PORT: our lemma takes no side conditions (type classes give f 0, f 1)\n'),
    ('OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchLocal.lean',
     '  exact Finset.prod_le_prod fun v _ => (hr v).card\n',
     "  exact Finset.prod_le_prod' fun v _ => (hr v).card  -- PORT: their one-argument monoid `Finset.prod_le_prod` is our `prod_le_prod'`\n"),
    ('OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean',
     '  refine (Finset.prod_le_prod (fun i _ => (P i).data_card (p.bits w))).trans ?_\n',
     "  refine (Finset.prod_le_prod' (fun i _ => (P i).data_card (p.bits w))).trans ?_  -- PORT: their one-argument monoid `Finset.prod_le_prod` is our `prod_le_prod'`\n"),
    ('OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Hasse.lean',
     '    exact Finset.prod_le_prod fun _ _ => Nat.choose_le_two_pow _ _\n',
     "    exact Finset.prod_le_prod' fun _ _ => Nat.choose_le_two_pow _ _  -- PORT: their one-argument monoid `Finset.prod_le_prod` is our `prod_le_prod'`\n"),
    ('OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Coefficient.lean',
     '/-- Extract a coefficient with the exponent before the polynomial. -/\npublic abbrev coeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) : R :=\n  AddMonoidAlgebra.coeff p m\n',
     "-- PORT: their `abbrev coeff (m) (p) := AddMonoidAlgebra.coeff p m` is Mathlib's `MvPolynomial.coeff` on our pin.\n"),
    ('OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Norm.lean',
     '    rw [AddMonoidAlgebra.coeff_zero]\n',
     '    rw [MvPolynomial.coeff_zero]  -- PORT: their `AddMonoidAlgebra.coeff_zero`; our `ext` gives `MvPolynomial.coeff`\n'),
    ('OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean',
     '  unfold width\n  gcongr\n',
     '  unfold width\n  gcongr\n  all_goals norm_num  -- PORT: our `gcongr` leaves its numeric side goal\n'),
    ('OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean',
     '  unfold area\n  gcongr\n',
     '  unfold area\n  gcongr\n  all_goals norm_num  -- PORT: our `gcongr` leaves its numeric side goal\n'),
    ('OAI/NumberTheory/Transcendence/Arith/Gauge/Operations.lean',
     '  induction z with\n  | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n  | tmul x y => exact ⟨g x * h y',
     '  induction z with\n  | zero =>  -- PORT: our `TensorProduct.induction_on` has a zero case; `r 0 = 0` from `smul` at 0\n    refine ⟨0, ?_⟩\n    rintro _ ⟨r, rfl⟩\n    have h := r.2.1.smul 0 0\n    simp at h\n    simp [h]\n  | tmul x y => exact ⟨g x * h y'),
    ('OAI/NumberTheory/Transcendence/Arith/Gauge/Operations.lean',
     '    induction z with\n    | zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case\n    | tmul x y => exact hb ..',
     '    induction z with\n    | zero =>  -- PORT: our `TensorProduct.induction_on` has a zero case; `r 0 = 0` from `smul` at 0\n      have h := hr.smul 0 0\n      simp at h\n      simp [h]\n    | tmul x y => exact hb ..'),
    ('OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Crossing.lean',
     '  convert hv using 1\n  · ring\n  · unfold cost; ring_nf\n',
     '  convert hv using 1\n  all_goals first | rfl | ring1 | (unfold cost; ring_nf)  -- PORT: our `convert` also leaves an `LE` instance equation, and orders the goals differently\n'),
    ('OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostPacket.lean',
     '    simp [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt, -Fintype.sum_option]\n',
     '    simp [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt, -Fintype.sum_option, -Finset.sum_boole]  -- PORT: our `Finset.sum_boole` is `simp`\n'),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/TagPressure.lean',
     '  simp [Mask.Tap, Sum.forall, Mask.tapSig, Mask.tapLoc, ha]\n',
     '  simp [Mask.Tap, Sum.forall, Mask.tapSig, Mask.tapLoc, ha]\n  exact fun _ _ b => (he b.1).elim b.2  -- PORT: our `simp` leaves the empty sigma type; `he` makes it vacuous\n'),
    ('OAI/LinearAlgebra/SpectralBooks/SphereProjections.lean',
     "import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic\n",
     "import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic\nimport OAI.PortShim2  -- PORT: their charFun_map_eq_charFun_map_inner_one (no lemma with that statement at our pin)\n"),
    ('OAI/LinearAlgebra/SpectralBooks/TriangleDensity.lean',
     "((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (by simp)).comp\n",
     "((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (by exact_mod_cast le_top)).comp  -- PORT: their simp proves ↑n ≤ ∞; ours makes no progress there (with this file's imports); exact_mod_cast le_top does, as at line 165\n"),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/CapacityVertical.lean',
     "      ((LipschitzWith.dist_right o).comp hf.lipschitzWith).ae_differentiableAt\n",
     "      ((LipschitzWith.dist_right o).comp hf.lipschitz).ae_differentiableAt  -- PORT: their Isometry.lipschitzWith (2026-08-16 rename) is our Isometry.lipschitz\n"),
    ('OAI/Probability/Perceptron/Variational/Trial.lean',
     "  unfold sphereLaw\n  infer_instance\n",
     "  unfold sphereLaw\n  rw [Measure.isProbabilityMeasure_map_iff (by fun_prop)]  -- PORT: their pin has an unconditional instance IsProbabilityMeasure (map f μ) (their Measure.map is a Dirac measure when f is not AEMeasurable and μ ≠ 0); our Measure.map is 0 there, so ours needs AEMeasurable f μ\n  infer_instance\n"),
    ('OAI/NumberTheory/Transcendence/Shared/Grid/Mv.lean',
     '  exact hm (by simp [mvL, coeff_monomial, h])\n',
     "  exact hm (by simp [mvL, coeff_sum, coeff_monomial, h])  -- PORT: their `coeff` is their reducible `abbrev coeff (m) (p) := AddMonoidAlgebra.coeff p m`, so the simp lemma AddMonoidAlgebra.coeff_sum (simp at both pins) reaches it; ours is Mathlib's def `MvPolynomial.coeff`, whose `coeff_sum` is not simp\n"),
    ('OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Crossing.lean',
     "  convert hq using 1\n  · ring\n  · unfold cost; ring_nf\n",
     "  convert hq using 1\n  · rfl  -- PORT: our `convert` also leaves the `LE` instance equation `Real.instPreorder.toLE = Real.instLE` as its first goal (e'_2); their two bullets then meet their goals in their order\n  · ring\n  · unfold cost; ring_nf\n"),
    ('OAI/Probability/Perceptron/Variational/CovarianceMatrix.lean',
     "  ⟨(Measure.pi (fun _ : Fin n => μ)).map gramCovariance,\n    inferInstance⟩\n",
     "  ⟨(Measure.pi (fun _ : Fin n => μ)).map gramCovariance,\n    Measure.isProbabilityMeasure_map gramCovariance_continuous.measurable.aemeasurable⟩  -- PORT: their pin has an unconditional instance IsProbabilityMeasure (map f μ) (Typeclasses/Probability.lean:123; their Measure.map is a Dirac measure when f is not AEMeasurable); ours is the theorem Measure.isProbabilityMeasure_map (hf : AEMeasurable f μ), so the instance is given with gramCovariance's measurability\n"),
    ('OAI/Probability/Perceptron/Interpolation/FiniteOverlap.lean',
     "    filter_upwards [ha] with ω hω\n    simp [hω, hx]\n  · rw [ite_eq_right hx]\n",
     "    filter_upwards [ha] with ω hω\n    change (a ω = x ∧ v ω = y) = (v ω = y)  -- PORT: our simp cannot read the goal `{ω | …} ω = {ω | …} ω` that filter_upwards leaves (function expected at instance transparency); their second branch already uses `change` this way\n    simp [hω, hx]\n  · rw [ite_eq_right hx]\n"),
    ('OAI/Probability/Perceptron/Cascade/PoissonLaplace.lean',
     "  unfold countablePoissonLaw\n  infer_instance\n",
     "  unfold countablePoissonLaw\n  rw [Measure.isProbabilityMeasure_map_iff measureSum_measurable.aemeasurable]  -- PORT: their pin has an unconditional instance IsProbabilityMeasure (map f μ) (their Measure.map is a Dirac measure when f is not AEMeasurable and μ ≠ 0); ours is 0 there and needs AEMeasurable f μ, here from this file's measureSum_measurable\n  infer_instance\n"),
    ('OAI/Probability/Perceptron/Sphere/SphereIsometryMap.lean',
     "  rw [Measure.map_smul _ (sphereIsometryMap_measurable e).aemeasurable,\n",
     "  rw [Measure.map_smul _ _ (sphereIsometryMap e),  -- PORT: their `Measure.map_smul _ (sphereIsometryMap_measurable e).aemeasurable`; their map_smul takes (c) {μ} {f} (hf : AEMeasurable f μ), ours (c) (μ) (f) and no hypothesis (our Measure.map is 0 off AEMeasurable f)\n"),
    ('OAI/Probability/Perceptron/Variational/MarkedTotalBiasedLaw.lean',
     "  simp only [normalizedMeasure,Measure.map_smul _ hf.aemeasurable,\n",
     "  simp only [normalizedMeasure,Measure.map_smul _ _ f,  -- PORT: their `Measure.map_smul _ hf.aemeasurable`; their map_smul takes (c) {μ} {f} (hf : AEMeasurable f μ), ours (c) (μ) (f) and no hypothesis (our Measure.map is 0 off AEMeasurable f)\n"),
    ('OAI/Probability/Perceptron/Sphere/SphereHeat.lean',
     "  have H := mgf_gaussianReal\n    ⟨(innerSL ℝ v).continuous.measurable.aemeasurable,\n      IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)⟩ a\n",
     "  have H := mgf_gaussianReal (HasLaw.map_eq  -- PORT: their mgf_gaussianReal takes (hX : HasLaw X (gaussianReal μ v) p), ours (hX : p.map X = gaussianReal μ v); their HasLaw pair is kept and its map_eq passed\n    ⟨(innerSL ℝ v).continuous.measurable.aemeasurable,\n      IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)⟩) a  -- PORT: closes `(HasLaw.map_eq`\n"),
]
IMP = re.compile(r'^((?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?)(\S+)(.*)$')
def exists(mod):
    return os.path.exists(os.path.join(ML, *mod.split('.')) + '.lean')
unresolved = set()
changed = 0
for d, _, fs in os.walk(SRC):
    for f in fs:
        if not f.endswith('.lean') or f == 'PortShim.lean' and d.endswith('OAI'): continue
        p = os.path.join(d, f); rel = os.path.relpath(p, SRC)
        t = open(p, encoding='utf-8').read(); t0 = t
        lines = t.split('\n'); last_imp = -1
        for i, l in enumerate(lines):
            m = IMP.match(l)
            if m:
                last_imp = i
                mod = m.group(2)
                if mod.startswith('Mathlib.') and not exists(mod) and '-- PORT' not in l:
                    new = RENAME.get(mod)
                    if new is None and mod.startswith('Mathlib.Basic.') and exists('Mathlib.Data.' + mod[len('Mathlib.Basic.'):]):
                        new = 'Mathlib.Data.' + mod[len('Mathlib.Basic.'):]
                    if new: lines[i] = f"{m.group(1)}{new}{m.group(3)}  -- PORT: their {mod}"
                    else: unresolved.add(mod)
            elif l.strip() and not l.startswith('module') and not l.startswith('--') and last_imp >= 0 and not l.startswith('/-'):
                break
        t = '\n'.join(lines)
        body = re.sub(r'/-.*?-/', '', t, flags=re.S)
        if 'import OAI.PortShim' not in t and any(re.search(s, body) for s in SHIM_NAMES) and last_imp >= 0:
            lines = t.split('\n')
            kw = 'public import' if t.lstrip().startswith('module') else 'import'  # PORT-tool: `public import` only in module files
            lines.insert(last_imp + 1, kw + ' OAI.PortShim  -- PORT: names of their pin missing at ours')
            t = '\n'.join(lines)
        body = re.sub(r'/-.*?-/', '', t, flags=re.S)
        if rel != os.path.join('OAI', 'PortShim2.lean') and 'import OAI.PortShim2' not in t and any(re.search(x, body) for x in SHIM2_NAMES) and last_imp >= 0:
            lines = t.split('\n')
            lines.insert(last_imp + 1, 'import OAI.PortShim2  -- PORT: names of their pin our pin spells differently (OAI/PortShim2)')
            t = '\n'.join(lines)
        L = t.split('\n'); out = []; i = 0
        while i < len(L):
            out.append(L[i])
            m = re.match(r'^(\s*).*\binduction\b.*\bwith\s*$', L[i])
            if m:
                j = i + 1; alts = []; ind = None
                while j < len(L) and L[j].lstrip().startswith('|'):
                    k = len(L[j]) - len(L[j].lstrip())
                    if ind is None: ind = k
                    if k == ind:
                        mm = re.match(r'^\s*\|\s*(\w+)', L[j]); alts.append(mm.group(1) if mm else '')
                    j += 1
                    while j < len(L) and L[j].strip() and (len(L[j]) - len(L[j].lstrip())) > (ind or 0):
                        j += 1
                if 'tmul' in alts and 'add' in alts and 'zero' not in alts:
                    out.append(' ' * ind + '| zero => simp  -- PORT: our `TensorProduct.induction_on` has a zero case')
            i += 1
        t = '\n'.join(out)
        for (ef, a, b) in EDITS:
            if ef == rel and b not in t:
                assert t.count(a) == 1, (ef, a)
                t = t.replace(a, b)
        if t != t0:
            open(p, 'w', encoding='utf-8').write(t); changed += 1
print("files changed:", changed)
print("unresolved Mathlib imports:", sorted(unresolved))
