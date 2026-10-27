# l5_tables.py -- tables.md from the json outputs.
import json
A = json.load(open("analysis_5003.json")); K = json.load(open("kappa_5003.json")); B = json.load(open("binned_cmp.json"))
S4 = json.load(open("strip_iv.json")); DC = json.load(open("decomp_5003.json"))
P2 = {p: json.load(open("p2_%d.json" % p)) for p in (5003, 20021, 50021)}
o = []
o.append("# exp_link5 tables (2026-10-27)\n")
o.append("Eigenvalues are generalised against A0 (L²-orthonormal coordinates); inertia (n₊, n₀, n₋) is basis-free (Sylvester), so it is also the inertia of the Lean's `matForm` matrix in the span basis. Support |w| < a, L = log 46.\n")
o.append("## T1. P1 at p = 5003: the level's Weil form, the target's form, two evaluations\n")
o.append("| span | Q_η inertia, λ_min | Q_level inertia (per-eigenvalue) | λ₁ | λ₂ | λ₃ | smallest positive | 2nd evaluation | max shift on negatives |")
o.append("|---|---|---|---|---|---|---|---|---|")
for k in A:
    r = A[k]; kk = K[k]; neg = kk['neg'] + [None] * 3
    if k.startswith('L/2'):
        sec = "receipt (ii) binned 2^19: %s negatives" % (len([x for x in r['Qlevel_ii_receipt']['ev'] if x < 0]))
        sh = ", ".join("%.0e" % s for s in kk['neg_err'])
    else:
        b = B[k]; sec = "(ii) binned rerun 2^%s: n₋ = %s" % ('16–18' if 'L/4' in k else '15–17', b['nneg_by_binning'])
        sh = ", ".join("%.0e" % d for d, x in zip(b['d_cs'], b['ev_cs']) if x < 0) or "–"
    f = lambda x: "%.5g" % x if x is not None else "–"
    o.append("| %s | %s, %.3g | %s | %s | %s | %s | %.4g | %s | %s |" % (k, tuple(r['Qeta']['inertia']), r['Qeta']['lmin'], tuple(kk['inertia']), f(neg[0]), f(neg[1]), f(neg[2]), kk['lmin_pos'], sec, sh))
o.append("\n## T2. The defect's pieces, R_level = Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem (norm = max |gen. eigenvalue|; inertia)\n")
o.append("| span | ‖R_level‖ | Γcorr | cond·A0 (log(p/108N₀) = −0.0145) | comb_η^{1s} | comb_D^rem | comb_D^rem − (Γcorr + cond·A0 + comb_η^{1s}) (the non-L(η) part) | ‖R − Z_far − (Z_strip − Z_η)‖ | κ(Q_η + Z_far) |")
o.append("|---|---|---|---|---|---|---|---|---|")
for k in A:
    pc = A[k]['pieces']; d = DC[k]
    g = lambda n: "%.3g %s" % (pc[n]['norm'], tuple(pc[n]['inertia']))
    o.append("| %s | %s | %s | %s | %s | %s | %s | %.3g | %d |" % (k, g('R_level'), g('Gamma_corr'), g('cond*A0'), g('comb_eta1s'), g('-combD_rem').replace('(', '(−: ').replace('(−: ', '('), g('combD_rem - (Gamma+cond*A0+comb_eta1s)'), d['rest'], d['kappa_Qeta_plus_Zfar']))
o.append("\n(comb_D^rem column: the inertia shown is that of −comb_D^rem.)\n")
o.append("## T3. M0 = refinement (iii), the Lean's own hypothesis (∃ ℓ, ∃ vec): minimal defect over ALL pencil Grams (F1, Weyl; attained)\n")
o.append("| span | κ(Q_level) | hypothesis with photon allowed (κ ≤ 1)? | min ‖Q_level − Gram‖, any vec (= −λ₂) | hypothesis photon-free (Q ⪰ 0)? | min defect photon-free (= −λ₁) |")
o.append("|---|---|---|---|---|---|")
for k in A:
    kk = K[k]; n = len(kk['neg']); neg = kk['neg']
    o.append("| %s | %d | %s | %s | %s | %s |" % (k, n, 'TRUE' if n <= 1 else 'FALSE', "%.4g" % -neg[1] if n >= 2 else '0', 'TRUE' if n == 0 else 'FALSE', "%.4g" % -neg[0] if n >= 1 else '0'))
o.append("\n## T4. Pencil Grams under the registered maps (ℓ = 2; normalisation ⟨P,P⟩ = 1), against Q_level and Q_η\n")
o.append("M1 = sampling v_g = Σ_{n<e^a} g(log n)n^{−1/2}T(n)P; M2 = autocorrelation (Gram test E literal); tw± = (i) Fricke-twisted T(n)(1 ± W)P; cond = (ii) conductor-normalised (W-orbit indexed from N₀ at log(n/N₀)). d_fit = relative Frobenius distance after the best scalar (**a one-parameter fit, printed only for comparison with the record**).\n")
o.append("| span | map | Gram inertia | rank | ‖Q_level − Gram‖ | its inertia | ‖Q_η − Gram‖ | d_fit vs Q_η | d_fit vs Q_level |")
o.append("|---|---|---|---|---|---|---|---|---|")
for k in A:
    for m in ('eta_pen2_M1', 'eta_pen2_M2', 'eta_pen2_M1twp', 'eta_pen2_M1twm', 'eta_pen2_M2twp', 'eta_pen2_M2twm', 'eta_pen2_M1cond', 'P0_pen2_M1', 'P0_pen2_M2', 'P0_pen2_M1cond', 'eta_ip_M2', 'eta_pen3_M2'):
        v = A[k]['pencil'].get(m)
        if v is None: continue
        o.append("| %s | %s | %s | %d | %.4g | %s | %.4g | %.3f | %.3f |" % (k, m, tuple(v['inertia']), v['rank'], v['delta_level_norm'], tuple(v['delta_level_inertia']), v['delta_eta_norm'], v['dfit_eta'], v['dfit_level']))
o.append("\n## T5. Refinement (iv), the limit-compatible form Q_η + (Z_strip,level − Z_η) on the FIXED spans (zeros cut at height ≈ 40)\n")
o.append("| level | span | strip zeros (off-line) | ‖Z_strip − Z_η‖ | its λ_min | Q_(iv) inertia | λ_min(Q_(iv)) | λ_min(Q_η) |")
o.append("|---|---|---|---|---|---|---|---|")
for k, r in S4.items():
    p, tag, spn = k.split()
    o.append("| %s | %s %s | %d (%d) | %.3g | %.3g | %s | %.4g | %.4g |" % (p, tag, spn, r['nstrip'], r['offline'], r['strip_diff_norm'], r['strip_diff_lmin'], tuple(r['Qiv_inertia']), r['Qiv_lmin'], r['Qeta_lmin']))
o.append("\n## T6. P2: fixed support, growing p — located far-left zeros (far_left_zeros receipt boxes) on the fixed spans\n")
o.append("| span | 5003: top single-zero weight log10 (zero s) | 20021 | 50021 | located far-zero form, resolved inertia 5003 / 20021 / 50021 |")
o.append("|---|---|---|---|---|")
for k in P2[5003]['res']:
    c = lambda p: "%.2f (%s%+.1fi)" % (P2[p]['res'][k]['top_weights_log10'][0][2], P2[p]['res'][k]['top_weights_log10'][0][0], P2[p]['res'][k]['top_weights_log10'][0][1])
    o.append("| %s | %s | %s | %s | %s / %s / %s |" % (k, c(5003), c(20021), c(50021), *[tuple(P2[p]['res'][k]['partial_inertia_resolved']) for p in (5003, 20021, 50021)]))
open("tables.md", "w").write("\n".join(o) + "\n")
print("\n".join(o))
