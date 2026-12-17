# Size of OpenAI's explicit multiplier at delta = 1: K_1 = cutoff 1 = 3 ^ 2 ^ 2 ^ N, N = 3 * 2 ^ 9600000.
from decimal import Decimal, getcontext
getcontext().prec = 60
l2 = Decimal(2).log10(); l3 = Decimal(3).log10()
log10N = l3 + 9600000 * l2
print("decimal digits of N = 3*2^9600000:", int(log10N) + 1, "(log10 N =", log10N, ")")
# log10 log10 log10 log10 K_1 = log10( N log10 2 + log10 log10 2 + ... ) ~ log10 N + log10 log10 2
print("log10^4 K_1 ~", log10N + l2.log10())
# heightThreshold(1/3) = 2^2^N; digitCount = 2^2^9600000; wittLength = 2^192000
print("decimal digits of wittLength(1/3) = 2^192000:", int(192000 * l2) + 1)
print("decimal digits of 2^9600000:", int(9600000 * l2) + 1)
# The (6 + eps) form at eps = 1 uses cutoff(1/6): eta = 1/8, ceil(64000*8) = 512000, (2^512000)^50 = 2^25600000
print("cutoff(1/6) = 3^2^2^(3*2^25600000); decimal digits of 3*2^25600000:", int(l3 + 25600000 * l2) + 1)
