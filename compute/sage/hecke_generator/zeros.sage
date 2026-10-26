# zeros.sage -- zeros of L(eta) = zeta_{Q(cbrt2)}/zeta, zeta, L(chi_-3) to height 60 (PARI lfunzeros, default 38 digits).
import json, time
t0 = time.time()
pari.set_real_precision(38)
Leta = pari('lfundiv(lfuncreate(x^3-2), lfuncreate(1))')
out = {}
out['eta_params'] = str(pari('lfunparams')(Leta)) if False else None
z_eta = pari.lfunzeros(Leta, 60)
z_zeta = pari.lfunzeros(pari.lfuncreate(1), 60)
z_chi = pari.lfunzeros(pari.lfuncreate(-3), 60)
out['eta'] = [str(z) for z in z_eta]; out['zeta'] = [str(z) for z in z_zeta]; out['chi-3'] = [str(z) for z in z_chi]
out['eta_check_L(1/2)'] = str(pari.lfun(Leta, 0.5))
out['eta_conductor_and_gamma'] = str(pari('(L)->[L[5], L[3], L[4]]')(pari.lfuncreate(pari('lfundiv(lfuncreate(x^3-2), lfuncreate(1))'))))
out['eta_first_coeffs'] = str(pari.lfunan(Leta, 30))
out['seconds'] = time.time() - t0
json.dump(out, open('zeros.json', 'w'), indent=1)
print(len(z_eta), len(z_zeta), len(z_chi), out['eta'][:5], out['eta_check_L(1/2)'], out['eta_conductor_and_gamma'], out['eta_first_coeffs'], out['seconds'])
