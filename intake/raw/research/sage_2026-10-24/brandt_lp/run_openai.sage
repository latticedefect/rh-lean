# (i) Sanity: OpenAI's own system through the parametric copy; must give theta* ~ 0.8749571 (full_lp.sage 'paper').
import json, time
t0 = time.time()
load('openai_param_lp.sage')
par = Par()
sol, viol, pts = solve(par)
print('OpenAI parametric copy: theta* =', RDF(sol['th']), ' exact LP value', sol['th'], ' viol', viol)
print('  lx', RDF(sol['lx']), 'ly', RDF(sol['ly']), 'ell', RDF(sol['ell']), 'M+l', RDF(sol['lx']+sol['ly']+sol['ell']))
print('  binding:', binding(sol, par, pts))
json.dump({'theta': str(sol['th']), 'theta_float': float(sol['th']), 'lx': str(sol['lx']), 'ly': str(sol['ly']),
           'ell': str(sol['ell']), 'binding': binding(sol, par, pts), 'cuts': len(pts)}, open('openai_sanity.json', 'w'), indent=1)
print('runtime %.1fs' % (time.time() - t0))
