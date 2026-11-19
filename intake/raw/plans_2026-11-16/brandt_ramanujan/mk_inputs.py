#!/usr/bin/env python3
# mk_inputs.py — FLT theorem statements as propositions, one module per theorem (2026-11-19).
#
#   /usr/bin/python3 -I mk_inputs.py <cache-dir> <out-dir> [--drop <names.txt>]
#
# For each FLT theorem file Theorems/Thm_<Stem>.lean in <cache-dir> (anthropics/fermats-last-theorem @ 6e837e753555,
# read as data) listed in STEMS, writes <out-dir>/<Stem>.lean:
#   * its import lines, rewritten as scripts/pipeline/vendor_flt.py rewrites them (Definitions./Theorems./P2M.Sol. ->
#     Vendor.FLT.…, the five frozen bundles -> our Definitions.…, P2MDUP -> Vendor.P2M.Definitions.…), its own P2M.Sol
#     import dropped (the proof);
#   * its `attribute [-instance]` / `[-simp]` lines, one name per line, rule INST applied (`inst…_definitions` ->
#     `inst…_vendor`), less the names in --drop (names absent from the statement-only environment, found by compiling);
#   * its `set_option` / `open` lines, verbatim, and `open` of the theorem name's namespace prefixes (a `theorem A.B.c`
#     elaborates its signature inside `A.B`);
#   * the theorem `theorem N B : T := by p2m_exact_reverting …` as `def RHIntake.FLTInputs.<Stem> : Prop := ∀ B, T`
#     (B the binders, T the type, both verbatim).
# Nothing in <cache-dir> is run.
import os, re, sys

STEMS = {   # stem -> role on the proof path (the docstring's second sentence)
 'WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder':
   'Deuring: every maximal order is the endomorphism ring of a supersingular curve, the input to the class-set equivalence',
 'CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring':
   'the Brandt matrix of a maximal order is the supersingular Hecke matrix at level one, through a class-set equivalence',
 'ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC':
   'the toric part of `J₀(q)` at `q` is `Hom(X, κ̄ˣ)` with `T_ℓ` acting by the supersingular Hecke matrix',
 'ModularCurve_heckeOperatorsCommuteBar':
   'the Hecke operators on `J₀(N)` commute, so `heckeGen ℓ` acts on `J₀(N)` as `T_ℓ`',
 'ModularCurve_frobeniusQuadratic_JZero':
   'Eichler–Shimura on the prime-power torsion of `J₀(N)`',
 'ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar':
   'Galois commutes with the Hecke algebra on `J₀(N)`, the input to Eichler–Shimura',
 'ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt':
   'the Weil polynomial of the modular curve mod `ℓ`: it kills Frobenius on prime-to-`ℓ` torsion, its roots have norm `√ℓ`',
 'ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt':
   'reduction mod `ℓ` carries a Frobenius at `ℓ` to the Frobenius of the curve mod `ℓ`',
 'ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero':
   'reduction mod `ℓ` is injective on prime-to-`ℓ` torsion',
 'ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd':
   'the inputs of the Weil polynomial and of the reduction, for `ℓ` prime to the level',
 'ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull':
   'the `q`-expansion function field of `Γ₀(M)` is the one `J₀(M)` is built on',
 'ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure':
   'a valuation ring over each prime with a Frobenius there',
 'ValuationSubring_isAlgClosed_residueField_of_isAlgClosed':
   'the residue fields are algebraically closed',
 'ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat':
   'the residue fields are algebraic over `𝔽_p`',
 'ModularCurve_ssPlaces_finite':
   'there are finitely many supersingular places',
 'ModularCurve_kroneckerCongruence':
   'Kronecker\'s congruence for modular polynomial data, an input to the toric part',
 'ModularCurve_heckeAlphaCIntegral_unconditional':
   'the first degeneracy map is integral, an input to the supersingular Hecke matrix',
 'ModularCurve_heckeBetaCIntegral_unconditional':
   'the second degeneracy map is integral, an input to the supersingular Hecke matrix',
}
DUP = {'Def_QuaternionAlgebra_ReducedNorm', 'Def_QuaternionAlgebra_Order', 'Def_QuaternionAlgebra_ClassSetHecke',
       'Def_Submodule_FiniteAdeleBox', 'Def_FLTPrelim_GaloisRep'}
P2MDUP = {'Def_AlgebraicCurve_Repartitions'}   # as scripts/pipeline/vendor_flt.py: the Vendor/P2M copy is the one imported
INST = re.compile(r"((?<![\w'])inst[\w']*)_definitions\b")
OPEN = '([{⦃'; CLOSE = ')]}⦄'

def split_sig(sig):   # 'B : T' -> (B, T), the top-level colon after the last binder group
    i = 0; n = len(sig)
    while True:
        while i < n and sig[i].isspace(): i += 1
        if i < n and sig[i] in OPEN:
            d = 0
            while True:
                c = sig[i]
                if c in OPEN: d += 1
                elif c in CLOSE: d -= 1
                i += 1
                if d == 0: break
            continue
        assert sig[i] == ':', sig[i:i + 40]
        return sig[:i].strip(), sig[i + 1:].strip()

def convert(stem, text, drop):
    lines = text.split('\n'); out_imp, out_pre = [], []
    k = next(i for i, l in enumerate(lines) if l.startswith('theorem '))
    own = 'P2M.Sol.S_' + stem
    for l in lines[:k]:
        m = re.match(r'^import (Definitions|Theorems|P2M\.Sol)\.(\S+)\s*$', l)
        if l.startswith('import '):
            if l.strip() == 'import ' + own: continue
            if m:
                kind, rest = m.group(1), m.group(2)
                l = ('import Definitions.' + rest) if (kind == 'Definitions' and rest in DUP) else \
                    ('import Vendor.P2M.Definitions.' + rest) if (kind == 'Definitions' and rest in P2MDUP) else \
                    ('import Vendor.FLT.' + kind + '.' + rest)
            out_imp.append(l)
        elif l.startswith('attribute [-'):
            kind = l[len('attribute [-'):l.index(']')]
            for name in l[l.index(']') + 1:].split():
                name = INST.sub(r'\1_vendor', name) if kind == 'instance' else name
                if name not in drop: out_pre.append(f'attribute [-{kind}] {name}')
        elif l.strip():
            out_pre.append(l)
    body = '\n'.join(lines[k:])
    j = body.index(':= by p2m_exact_reverting')
    sig = body[len('theorem '):j].rstrip()
    name, rest = sig.split(None, 1)
    binders, typ = split_sig(rest)
    doc = (f'/-- The statement of `{name}` as a proposition: its binders, then its conclusion, as the theorem states them. '
           f'On the proof path: {STEMS[stem]}. -/')
    head = ('-- GENERATED by intake/raw/plans_2026-11-16/brandt_ramanujan/mk_inputs.py from FLT Theorems/Thm_' + stem +
            '.lean @ 6e837e753555 (its proof, P2M/Sol, not imported). Do not edit; regenerate.')
    d = f'def RHIntake.FLTInputs.{stem} : Prop :=\n  ∀ {binders},\n  {typ}' if binders else f'def RHIntake.FLTInputs.{stem} : Prop :=\n  {typ}'
    # `theorem A.B.c` elaborates its signature inside namespace `A.B`; the def lives elsewhere, so open the prefixes
    parts = name.split('.')[:-1]
    ns = ['.'.join(parts[:i]) for i in range(1, len(parts) + 1)]
    opn = ['open ' + ' '.join(ns) + ' in'] if ns else []
    lint = ['set_option linter.unusedVariables false  -- the statement names binders its conclusion does not use']
    return '\n'.join([head] + out_imp + [''] + lint + out_pre + [''] + opn + [doc, d, ''])

if __name__ == '__main__':
    cache, out = sys.argv[1], sys.argv[2]
    drop = set()
    if '--drop' in sys.argv:
        drop = set(l.strip() for l in open(sys.argv[sys.argv.index('--drop') + 1]) if l.strip())
    os.makedirs(out, exist_ok=True)
    for stem in STEMS:
        t = open(os.path.join(cache, 'Theorems', 'Thm_' + stem + '.lean'), encoding='utf-8').read()
        open(os.path.join(out, stem + '.lean'), 'w', encoding='utf-8').write(convert(stem, t, drop))
    print(len(STEMS), 'statement modules written to', out)
