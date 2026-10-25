#!/usr/bin/env sage
"""
Resolvent at every prime 11-700, FULLY CLASSIFIED:
- golden-φ: B₂(p) has φ as T₂ eigenvalue (cascade/tunnel/GP)
- φ-closure: golden eigenform of B₂(167) has integer a_p
- particle: framework level {167, 197, 263, 349}
- type: cascade rung / GP node / tunnel / closure / particle / generic
"""

CODATA = 137.035999084
phi_val = float((sqrt(5)-1)/2)

# Pre-compute golden-phi primes (from receipt 160)
golden_phi_set = set()
gp_nodes = {}  # p -> GP index
cascade_set = {23, 67, 107, 167}  # triangular rungs
for p in prime_range(11, 700):
    try:
        B = BrandtModule(p)
        d = B.dimension()
        if d < 2: continue
        T2 = B.hecke_matrix(2)
        evals = [float(e) for e in T2.eigenvalues()]
        if min(abs(e - phi_val) for e in evals) < 1e-6:
            golden_phi_set.add(int(p))
            # Check GP
            for k in range(-20, 21):
                if k*(3*k-1)//2 == d:
                    gp_nodes[int(p)] = k
                    break
    except: pass

# Pre-compute phi-closure primes (from receipt 163)
# These are primes where the golden eigenform of B₂(167) has integer a_p
N_forms = Newforms(167, 2, names='a')
f = N_forms[0]
K = f.base_ring()
embs = K.embeddings(RR)
phi_emb = embs[1] if abs(float(embs[1](f[2])) - 0.618) < 0.01 else embs[0]

closure_set = set()
closure_vals = {}
for p in prime_range(2, 700):
    ap = float(phi_emb(f[p]))
    if abs(ap - round(ap)) < 1e-8:
        closure_set.add(int(p))
        closure_vals[int(p)] = int(round(ap))

particle_levels = {167: 'VACUUM', 197: 'ELECTRON', 263: 'MUON', 349: 'TAU'}

print(f"Golden-phi primes: {sorted(golden_phi_set)}")
print(f"Phi-closure primes: {sorted(closure_set)} with values {closure_vals}")
print(f"GP nodes: {gp_nodes}")
print()

R_prec = RealField(200)

print(f"{'p':>5} {'dim':>4} {'res':>10} {'fixed_pt':>16} {'vsCODATA':>10} {'gold':>5} {'clos':>5} {'type':>18}")
print("-" * 100)

for p in prime_range(11, 700):
    try:
        B = BrandtModule(p)
        d = B.dimension()
        T2 = B.hecke_matrix(2)

        beta_n = R_prec(137.0)
        res_val = R_prec(0)
        for i in range(15):
            B_rr = matrix(R_prec, T2)
            I_rr = matrix.identity(R_prec, d)
            try:
                res_val = (B_rr * (beta_n * I_rr - B_rr).inverse()).trace()
            except: break
            beta_new = R_prec(137) + res_val
            if abs(float(beta_new - beta_n)) < 1e-20: break
            beta_n = beta_new

        fp = float(beta_n)
        resolvent = float(res_val)
        delta = fp - CODATA

        is_gold = int(p) in golden_phi_set
        is_clos = int(p) in closure_set

        # Classify
        if int(p) in cascade_set:
            tk = {23:2, 67:3, 107:4, 167:5}[int(p)]
            typ = f'CASCADE T_{tk}'
        elif int(p) in gp_nodes:
            typ = f'GP({gp_nodes[int(p)]})'
        elif int(p) in particle_levels:
            typ = particle_levels[int(p)]
        elif is_gold:
            typ = 'tunnel'
        elif is_clos:
            cv = closure_vals[int(p)]
            typ = f'closure a={cv}'
        else:
            typ = ''

        gold_s = 'G' if is_gold else ''
        clos_s = 'C' if is_clos else ''
        if is_clos:
            clos_s = f'C={closure_vals[int(p)]}'

        print(f"{p:>5} {d:>4} {resolvent:>10.6f} {fp:>16.9f} {delta:>+10.6f} {gold_s:>5} {clos_s:>5} {typ:>18}")
    except: pass

print(f"\n{'':>5} {'':>4} {'':>10} {CODATA:>16.9f} {'CODATA':>10}")
print("\nDONE")
