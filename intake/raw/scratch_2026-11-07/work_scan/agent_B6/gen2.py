import json,re,collections
rows=json.load(open('rows0.json'))
PFP="RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (leaf, LIVE door)"
CAS="RH.CascadeBridge.rh_of_cascadeBridge"
WID="RH.Stitch.TransferStep.widen_core (open; live input)"
def setv(r,**kw):
    for k,v in kw.items(): r[k]=v
O={}
def o(fileend,last,**kw): O[(fileend,last)]=kw
# ---- Horn / HornWick / Companion new-route entries
o('horn/Horn.lean','rh_of_hornLimit',verdict='SPECIAL_CASE_OF',match='RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree + RH.riemann_hypothesis_of_zeta_ne_zero',
  role="RH from HornLimit, PositivityDescends, HornBridge (all universally quantified over adm Dn Dc); the three Props compose to PhotonFreePositivity (hb (hd hL))",
  evidence="Lean (work_scan/agent_B6/chk/b1.lean): closed by riemann_hypothesis_of_zeta_ne_zero (fun s hs => zeta_ne_zero_of_photonFree (hb (hd hL)) s hs); so it is the live PFP door with one extra layer of Props, not a new door. Axioms standard trio.")
o('horn_v2/HornWick.lean','photonFree_of_shedIsWeil',role="ShedIsWeil L => PhotonFreePositivity (shed Hodge form is -Lap<=0, so W=-Q>=0)",
  evidence="dupscan NEW; axioms standard trio; ShedIsWeil is an existential form of CascadeBridge fields U,U_weil,vis_exhaust (file's claim, not checked by me against the structure); NEW hypothesis shape feeding the PFP door")
o('horn_v2/HornWick.lean','rh_of_shedIsWeil',verdict='SPECIAL_CASE_OF',match='RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree + RH.riemann_hypothesis_of_zeta_ne_zero',
  role="RH from ShedIsWeil L (open step: every photon-free window W_x(g) = -Q_k(D) for a shed vector D)",
  evidence="Lean (chk/b1.lean): closed by the live PFP door applied to photonFree_of_shedIsWeil h. New HYPOTHESIS, not new door. File says it is blocked by registered negatives (Eichler: zeta is the photon part; u167_wick, cand_theta NEG)")
o('horn_v2/HornWick.lean','rh_of_door',verdict='SPECIAL_CASE_OF',match='HornWick.rh_of_shedIsWeil (D.openStep)',role="RH from the packaged Door (jitterbug, cuspWick proofs + shed ladder per level + openStep)",
  evidence="rh_of_door D := rh_of_shedIsWeil D.openStep (source); fields jitterbug, cuspWick are proved (ladderStatement_holds, cuspStatement_holds), so only shed and openStep are real hypotheses")
for nm in ('companionUnitary_imp_mathlibRH','companionUnitary_imp_thesisRH','companionUnitary_imp_leaf'):
    o('companion/Companion.lean',nm,verdict='SPECIAL_CASE_OF',match='RH.Hub.leaf_iff_mathlibRH / leaf_iff_thesisRH applied to companionUnitary_imp_photonFree',
      evidence="every implication factors through the sealed hub applied to companionUnitary_imp_photonFree (v=0); B1_tower.tsv reaches the same conclusion for the FillM3M7 copies; not re-proved by me beyond reading the proofs")
o('companion/Companion.lean','companionUnitary_imp_photonFree',role="CompanionUnitary => PFP (take v=0: Q(u,0)=W(u))",route=PFP+" (circular: CompanionUnitary is at least as strong as the leaf)")
o('companion/Companion.lean','companionUnitary_of',role="PFP + RamanujanBound + WeilTriangle => CompanionUnitary",route=PFP+" (so CompanionUnitary is equivalent to the leaf given the two side Props)")
o('companion/Companion.lean','companionUnitary_imp_ramanujan',role="CompanionUnitary => Ramanujan-type bound W_y(T_p v) <= 4p W_y(v) on photon-free windows",route=WID+" (Ramanujan bound is the input of the widening step)")
# ---- check_feeds
o('scan/check_feeds.lean','rh_of_eichlerGram_even',verdict='SPECIAL_CASE_OF',match="RH.ConnectLeeYang.riemannHypothesis_of_evenSector' + RH.PencilGaps.evenSectorPositive_of_eichlerGram",
  route="RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors (weaker hypotheses: even sector only) / "+"RH.ConnectLeeYang.riemannHypothesis_of_evenSector'",
  role="RH from the EVEN half of the Eichler Gram hypothesis (B, ve, hGe) alone",
  evidence="Lean (chk/a.lean): riemannHypothesis_of_evenSector' (evenSectorPositive_of_eichlerGram B ve hGe) closes it; harch is not even needed. exact? only found the root S_RH_riemann_hypothesis (rests on widen_core), not used as evidence. Also drops the sealed door's hW, odd sector B', vo, hGo.")
o('scan/check_feeds.lean','hpf_of_hGe',route="RH.ConnectLeeYang.photonFreePositivity_of_evenSector (sealed) / EVEN door",role="Eichler Gram identity on the even sector gives 0 <= weil(conv g g) (ip_re_nonneg)")
o('scan/check_feeds.lean','pfp_of_specZ',verdict='SPECIAL_CASE_OF',match='RH.HodgeRealisation.rh_of_hodgeRealisation_vendored + hodgeRealisation_of_specZCohomology + hub',
  route="RH.HodgeRealisation.rh_of_hodgeRealisation",role="SpecZCohomology (definite spec) => PFP",
  evidence="Lean (chk/a4.lean): leaf_iff_photonFree.1 (leaf_iff_mathlibRH.2 (rh_of_hodgeRealisation_vendored (hodgeRealisation_of_specZCohomology C))) closes it; direct proof in file is one line (weil = ||U||^2 >= 0)")
o('scan/check_feeds.lean','weil_stepanov_of_hec',verdict='SPECIAL_CASE_OF',match='WeilStepanov.weil_stepanov [Vendor.P2M.Theorems]; derived in-file from RH.Thesis.RHCurves.riemann_hypothesis_hec',
  route="none (finite-field curves RH: sealed RH.Thesis.RHCurves.riemann_hypothesis_hec)",role="sealed hyperelliptic Weil bound (const 5, q>6m, m>=3) implies P2M weil_stepanov for m>=3",
  evidence="statement is the sealed WeilStepanov.weil_stepanov with 3<=deg in place of 1<=deg (special case; checked by #check of the sealed signature); file's own proof from riemann_hypothesis_hec compiles")
o('scan/check_feeds.lean','hmat_of_widenCore',route="RH.ConnectWeil.riemannHypothesis_of_matrices (hmat) ; RH.Stitch.TransferStep.widen_core",role="hmat (Galerkin PFMat) is implied by WidenCore n, so it is not weaker than its target",evidence="dupscan NEW; proof is one application of sealed widenCore_iff_allSpans_all_vendored (file compiles; axioms standard)")
o('scan/check_feeds.lean','bridge_B_U_heckeW',route=CAS,role="CascadeBridge.U_T makes B(U g', U h) = B(U g, U h') for Hecke-related windows")
o('scan/check_feeds.lean','ramanujan_of_levelForm',route=CAS+" / RH.CMWindow Level",role="Level-form Eichler correspondence + Deligne field gives |lam| <= 2 sqrt l on photon-orthogonal Brandt eigenvectors")
o('scan/check_feeds.lean','weilHodgeIndex_iff_photonFree',route=PFP,role="'no photon-free window with W<0' is PFP (definitional negation)",evidence="dupscan NEW (WeilHodgeIndex is a local def); file header says copied from paths/WeilHodge.lean; one-line simp proof")
o('scan/check_feeds.lean','phi_same',role="RH.LPMargin.phi equals the scattering coefficient phi(s)=Lambda(2s-1)/Lambda(2s) of the triangle files, by rfl")
for nm,rl in (('primeCos_eq_dirichletKernel',"GoldenKernel.primeCos equals BandHM.dirichletKernel"),('combEnergy_eq',"LevyEnergy.combEnergy = 2*combMass*int g^2 - 2*GoldenKernel.combAt 1")):
    o('scan/check_feeds.lean',nm,role=rl,route="none (identity between two sealed definitions)")
for nm,rl in (('nrd_eq_normSq',"FLT QuaternionAlgebra.nrd on H[Q,-1,-1] equals Quaternion.normSq"),('hq_decomp',"DLadder.Four.hq decomposes over the four basis vectors"),('HurΛ_isOrder',"Hurwitz order of DLadder.Four is an FLT IsOrder")):
    o('scan/check_feeds.lean',nm,role=rl,route="none (D=4 quaternion / FLT API link)")
# ---- HornWick Part A: ArchSplit copies are all 12 (only 4 flagged by dupscan)
AS=['archKernel_split','ellipticKernel_two','archKernel_eq_cont_sub_order_two','archKernelOdd_split','archKernelOdd_sub_even','archKernel_even_add_odd','archKernel_lt_cont']
for r in rows:
    if r['file'].endswith('HornWick.lean') and r['theorem'].split('.')[-1] in AS and r['verdict']=='NEW':
        setv(r,verdict='COPY',match='ArchSplit.lean::'+r['theorem'].split('.')[-1],evidence="not flagged by dupscan (local defs differ in name), but ArchSplit.lean has the same name and body: diff of ArchSplit lines 32-297 against HornWick lines 33-313 differs only by the header and archKernel_eq_thesis; canonical = attack_thermal/ArchSplit.lean (original)")
# ---- Scattering 11-01 sorry rows etc. handled earlier
# ---- Rankin: weil_rh_of_hodge
o('attack_curves/Rankin.lean','weil_rh_of_hodge',role="Hodge hypothesis + Lefschetz trace for all powers => every Frobenius eigenvalue has |alpha_i|=sqrt q (RH for curves, all powers; extends sealed RH.WeilCS.weil_bound which only bounds N_1)",
  evidence="dupscan NEW; exact? could not close; sealed RH.WeilCS.weil_bound has the same Hodge hypotheses but concludes only (N-q-1)^2<=4g^2q; axioms standard trio")
# ---- Scattering equivalences
for nm in ('rh_iff_zeta_two_mul','rh_iff_resonances_quarter','rh_iff_resonances_re_le_quarter','rh_iff_casimir_parabola'):
    o('scattering/Scattering.lean',nm,evidence="dupscan NEW; equivalence with Mathlib RiemannHypothesis through the substitution s -> 2s and the poles of phi; sealed sibling RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter is a different statement (no pole condition); axioms standard trio")
# ---- FoldOrbits RH facts
FO_RH={'rh_of_foldStep':"FoldStep => RH",'foldStep_of_rh':"RH => FoldStep",'foldStep_iff_rh':"FoldStep <=> RH",'rh_of_rungDefinite':"(for all D in (2,4], zeta(D/4+it) and zeta(1-D/4+it) non-vanishing) => RH",
 'rungDefinite_of_rh':"RH => RungDefinite D for D in (2,4]",'noSplit_iff_rh':"NoSplit D <=> RH, for every D",'rh_iff_strip':"RH <=> every strip zero has Re=1/2",'rh_iff_no_badRung':"RH <=> no bad rung in (2,4]",
 'foldStep_iff_noSplit':"FoldStep <=> NoSplit on (2,4]",'orbitFoldStep_iff_foldStep':"orbitwise FoldStep <=> FoldStep"}
for nm,rl in FO_RH.items(): o('fold_orbits/FoldOrbits.lean',nm,role=rl)
o('fold_orbits/FoldOrbits.lean','rh_iff_strip',evidence="dupscan NEW; Lean (chk/b1.lean): StripZero = RH.Thesis.IsNontrivialZero by rfl and the statement is leaf_iff_mathlibRH.symm.trans leaf_iff_thesisRH, i.e. equal to the sealed hub equivalence up to rfl (could be marked SPECIAL_CASE_OF RH.Hub.leaf_iff_thesisRH)",verdict='SPECIAL_CASE_OF',match='RH.Hub.leaf_iff_mathlibRH.symm.trans RH.Hub.leaf_iff_thesisRH')
for r in rows:
    last=r['theorem'].split('.')[-1]
    for (fe,nm),kw in O.items():
        if r['file'].endswith(fe) and last==nm:
            if kw.get('verdict'): r['verdict']=kw['verdict']
            for k in ('match','role','route','evidence'):
                if k in kw: r[k]=kw[k]
json.dump(rows,open('rows1.json','w'))
c=collections.Counter(r['verdict'] for r in rows); print(c)
