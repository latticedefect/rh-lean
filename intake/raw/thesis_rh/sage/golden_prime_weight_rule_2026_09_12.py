"""Test tau_(P,q^e) = (2/q) * 8 * lambda_min^+ on saved tooth spectra."""
from pathlib import Path
from fractions import Fraction
import hashlib
import json

source = Path(__file__).resolve()
data_path = source.parent / '_out/golden_tooth_resolved_compression_2026_09_12.json'
data = json.loads(data_path.read_text())
checks = []

def check(name, value):
    assert value, name
    checks.append(name)

rows = []
for row in data['rows']:
    spectrum = []
    teeth = []
    for tooth in row['teeth']:
        q = tooth['prime']
        ratio = Fraction(2, q)
        check(f"{row['level']}_{tooth['n']}_ratio", 0 < ratio <= 1)
        positive = [x for x in tooth['weighted_eigenvalues'] if x > 1e-10]
        if not positive:
            continue
        minimum = min(positive)
        tau = 8 * minimum * float(ratio)
        values = [x/tau for x in positive]
        spectrum.extend(values)
        check(f"{row['level']}_{tooth['n']}_floor",
              abs(min(values)-q/16) < 1e-10)
        teeth.append({'n':tooth['n'], 'q':q, 'exponent':tooth['exponent'],
                      'ratio':str(ratio), 'tau':tau, 'spectrum':values})
    spectrum.sort()
    cases = []
    for target in data['targets']:
        target_values = sorted(target['eigenvalues'])
        n, m = len(spectrum), len(target_values)
        check(f"{row['level']}_{target['basis']}_dimension", n >= m)
        lower_ratios = [target_values[i]/spectrum[i+n-m] for i in range(m)]
        upper_ratios = [target_values[i]/spectrum[i] for i in range(m)]
        low, high = max(lower_ratios), min(upper_ratios)
        index = min(range(m), key=lambda i:upper_ratios[i])
        cases.append({'basis':target['basis'], 'rank':m,
                      'scale_interval':[low,high], 'fixed_scale_one_pass':low<=1<=high,
                      'sufficient_upper_spectrum':low<=1,
                      'binding_lower_index_zero_based':index,
                      'binding_graph_eigenvalue':spectrum[index],
                      'binding_target_eigenvalue':target_values[index]})
    rows.append({'level':row['level'], 'spectrum':spectrum,'teeth':teeth,'targets':cases})

result = {'rule':'tau_(P,q^e) = 16 lambda_min^+(K_(P,q^e)) / q',
          'normalization':'Scale alpha=1; q is the base prime, not q^e or P.',
          'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
          'input_source':str(data_path),
          'input_sha256':hashlib.sha256(data_path.read_bytes()).hexdigest(),
          'checks_passed':len(checks),'checks':checks,'rows':rows,
          'scope':'Exploratory floating-point spectra and uncertified Polya target reused from Sol. No all-window positivity or lift limit is certified.'}
out = source.parent/'_out/golden_prime_weight_rule_2026_09_12.json'
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'levels':len(rows),'output':str(out)}))
