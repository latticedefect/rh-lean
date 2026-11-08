# Author diagnostic retained

The first saved-script execution, before any output JSON was written, failed
the expected-values assertion. Python Fraction retained NumPy int64 numerators
when initialized directly from cached matrix entries, causing runtime overflow
warnings during degree-eight evaluation. The preceding read-only calculation
had correctly converted entries to Python int and returned the recorded values.

Correction: convert every NumPy integer to Python int before constructing any
Fraction in q. Matrix construction remains safely bounded int64 (entries arise
from the fixed norm2/norm3 shells); degree-eight arithmetic is now arbitrary
precision. The assertion failure was not bypassed or relaxed. A fresh replay
must pass all original expected rational values and create exact_operator.json.
