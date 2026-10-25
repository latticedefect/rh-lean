# Model T: sieve exponent s needed for theta <= target (bisection on s, 18 steps; theta(s) is nondecreasing in s).
import json, time
t0 = time.time()
load('openai_param_lp.sage')
targets = [('theta*_OpenAI', RDF(0.8749570698)), ('5/6', RDF(5/6)), ('2/3', RDF(2/3)), ('1/2', RDF(1/2))]
res = []
for z0 in [0, QQ(1)/6, QQ(1)/3, QQ(1)/2]:
    for name, tgt in targets:
        lo, hi = QQ(0), QQ(1)           # theta(1) > all targets for these z0 (brandt_template.log); s < 0 is meaningless
        th_lo = RDF(solve(Par(z0=z0, brandt={'s': lo}))[0]['th'])
        if th_lo > tgt:
            res.append({'z0': str(z0), 'target': name, 's_needed': None, 'note': 'not reached even at s=0'}); continue
        for it in range(18):
            mid = (lo + hi)/2
            th = RDF(solve(Par(z0=z0, brandt={'s': mid}))[0]['th'])
            if th <= tgt: lo = mid
            else: hi = mid
        res.append({'z0': str(z0), 'target': name, 's_needed': float(lo)})
        print('z0=%s target %-14s s_needed ~ %.5f' % (z0, name, float(lo))); import sys; sys.stdout.flush()
json.dump(res, open('template_sneeded.json', 'w'), indent=1)
print('runtime %.1fs' % (time.time() - t0))
