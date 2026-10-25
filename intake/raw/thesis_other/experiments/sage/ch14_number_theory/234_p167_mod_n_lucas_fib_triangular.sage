#!/usr/bin/env sage
# 234_p167_mod_n_lucas_fib_triangular.sage
#
# Run 167 mod n for n = 2..40 (and a few special n), and check connections
# to triangular numbers T_n, Fibonacci F_n, Lucas L_n.

from sage.all import *

p = 167

def lucas(n):
    a, b = 2, 1
    if n == 0: return 2
    if n == 1: return 1
    for _ in range(n - 1):
        a, b = b, a + b
    return b

def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def triangular(n):
    return n * (n + 1) // 2

# Build sets up to a generous bound
N_max = 1000
L_set = set(lucas(k) for k in range(0, 30))
F_set = set(fibonacci(k) for k in range(0, 30))
T_set = set(triangular(k) for k in range(0, 50))

L_idx = {lucas(k): k for k in range(0, 30)}
F_idx = {fibonacci(k): k for k in range(2, 30)}  # skip F_0=0, F_1=1
T_idx = {triangular(k): k for k in range(0, 50)}

# Framework integers (curated, for cross-reference)
fw = {
    1: "L_1, F_2",
    2: "L_0, F_3",
    3: "L_2=F_4=T_2=n_c",
    4: "L_3=sigma_1",
    5: "F_5=Q(sqrt5) disc",
    6: "T_3",
    7: "L_4=b",
    8: "F_6=rank(E_8)",
    10: "T_4",
    11: "L_5=beta_0",
    12: "Z_A=FCC kissing",
    13: "F_7",
    15: "T_5=h(167)",
    17: "m_5=h(197)",
    18: "L_6=h(E_7)",
    19: "m_6",
    21: "F_8=T_6",
    23: "h(263)",
    24: "Leech dim, m_7-1",
    28: "T_7=dim SO(8)",
    29: "L_7=m_8=F_? no",
    30: "h(E_8) coxeter",
    34: "F_9",
    36: "T_8=Z_A^2/4",
    45: "T_9",
    47: "L_8=thermal",
    55: "F_10=T_10",
    66: "T_11",
    76: "L_9",
    78: "T_12",
    89: "F_11",
    91: "T_13",
    105: "T_14",
    120: "T_15=dim SU(5)?",
    123: "L_10",
    136: "T_16=dim SO(17)",
    144: "F_12=Z_A^2",
    153: "T_17",
    167: "p_alpha",
    199: "L_11~p_e",
    240: "|Phi(E_8)|",
}

print("=" * 78)
print(f"RECEIPT 234: 167 mod n for n = 2..40, and 167 mod L_k, F_k, T_k")
print("=" * 78)

# ---------------------------------------------------------------------
# 167 mod n for n = 2..40 — small divisors
# ---------------------------------------------------------------------
print(f"\nTable A: 167 mod n for n = 2..40")
print("-" * 78)
print(f"  {'n':>3s} | {'167 mod n':>9s} | {'n is':>20s} | {'residue is':>30s}")
print(f"  {'-'*3:>3s} | {'-'*9:>9s} | {'-'*20:>20s} | {'-'*30:>30s}")
for n in range(2, 41):
    r = p % n
    n_tags = []
    if n in L_set: n_tags.append(f"L_{L_idx[n]}")
    if n in F_set: n_tags.append(f"F_{F_idx.get(n, '?')}")
    if n in T_set: n_tags.append(f"T_{T_idx[n]}")
    if n in fw: n_tags.append(f"fw")
    n_str = ", ".join(n_tags) if n_tags else ""

    r_tags = []
    if r in L_set: r_tags.append(f"L_{L_idx[r]}")
    if r in F_set: r_tags.append(f"F_{F_idx.get(r, '?')}")
    if r in T_set: r_tags.append(f"T_{T_idx[r]}")
    if r in fw: r_tags.append(fw[r][:18])
    r_str = ", ".join(r_tags) if r_tags else ""

    flag = " <- both" if (n_tags and r_tags) else ""
    print(f"  {n:>3d} | {r:>9d} | {n_str[:20]:>20s} | {r_str[:30]:>30s}{flag}")

# ---------------------------------------------------------------------
# 167 mod L_k for k = 0..14
# ---------------------------------------------------------------------
print(f"\n\nTable B: 167 mod L_k for k = 0..14")
print("-" * 78)
print(f"  {'k':>3s} | {'L_k':>6s} | {'167 mod L_k':>12s} | residue identification")
print(f"  {'-'*3:>3s} | {'-'*6:>6s} | {'-'*12:>12s} | ----------------------")
for k in range(0, 15):
    Lk = lucas(k)
    if Lk == 0: continue
    r = p % Lk if Lk <= p else p
    tags = []
    if r in fw: tags.append(fw[r])
    if r in L_set: tags.append(f"L_{L_idx[r]}")
    if r in F_set: tags.append(f"F_{F_idx.get(r, '?')}")
    if r in T_set: tags.append(f"T_{T_idx[r]}")
    tag_str = "; ".join(tags) if tags else ""
    flag = ""
    if r == 15: flag = " <- 15 = h(167) class number!"
    if r == 11: flag = " <- 11 = beta_0 = L_5"
    print(f"  {k:>3d} | {Lk:>6d} | {r:>12d} | {tag_str[:40]}{flag}")

# ---------------------------------------------------------------------
# 167 mod F_k for k = 2..14
# ---------------------------------------------------------------------
print(f"\n\nTable C: 167 mod F_k for k = 2..14")
print("-" * 78)
print(f"  {'k':>3s} | {'F_k':>6s} | {'167 mod F_k':>12s} | residue identification")
print(f"  {'-'*3:>3s} | {'-'*6:>6s} | {'-'*12:>12s} | ----------------------")
for k in range(2, 15):
    Fk = fibonacci(k)
    if Fk == 0: continue
    r = p % Fk if Fk <= p else p
    tags = []
    if r in fw: tags.append(fw[r])
    if r in L_set: tags.append(f"L_{L_idx[r]}")
    if r in F_set: tags.append(f"F_{F_idx.get(r, '?')}")
    if r in T_set: tags.append(f"T_{T_idx[r]}")
    tag_str = "; ".join(tags) if tags else ""
    print(f"  {k:>3d} | {Fk:>6d} | {r:>12d} | {tag_str[:40]}")

# ---------------------------------------------------------------------
# 167 mod T_k for k = 2..17
# ---------------------------------------------------------------------
print(f"\n\nTable D: 167 mod T_k for k = 2..17")
print("-" * 78)
print(f"  {'k':>3s} | {'T_k':>6s} | {'167 mod T_k':>12s} | residue identification")
print(f"  {'-'*3:>3s} | {'-'*6:>6s} | {'-'*12:>12s} | ----------------------")
for k in range(2, 18):
    Tk = triangular(k)
    if Tk == 0: continue
    r = p % Tk if Tk <= p else p
    tags = []
    if r in fw: tags.append(fw[r])
    if r in L_set: tags.append(f"L_{L_idx[r]}")
    if r in F_set: tags.append(f"F_{F_idx.get(r, '?')}")
    if r in T_set: tags.append(f"T_{T_idx[r]}")
    tag_str = "; ".join(tags) if tags else ""
    print(f"  {k:>3d} | {Tk:>6d} | {r:>12d} | {tag_str[:40]}")

# ---------------------------------------------------------------------
# Special: 167 mod n where n is a framework constant
# ---------------------------------------------------------------------
print(f"\n\nTable E: 167 mod n for n = framework constants")
print("-" * 78)
fw_keys = sorted([k for k in fw.keys() if 2 <= k <= 167])
print(f"  {'n':>4s} | {'167 mod n':>9s} | n meaning | residue tags")
print(f"  {'-'*4:>4s} | {'-'*9:>9s} | --------- | ------------")
for n in fw_keys:
    r = p % n if n <= p else p
    n_label = fw[n][:25]
    tags = []
    if r in fw: tags.append(fw[r][:20])
    if r in L_set: tags.append(f"L_{L_idx[r]}")
    if r in F_set: tags.append(f"F_{F_idx.get(r, '?')}")
    if r in T_set: tags.append(f"T_{T_idx[r]}")
    tag_str = "; ".join(tags) if tags else ""
    print(f"  {n:>4d} | {r:>9d} | {n_label:>25s} | {tag_str[:40]}")

# ---------------------------------------------------------------------
# Specific catches
# ---------------------------------------------------------------------
print(f"\n\nSpecific identities to spotlight:")
print("-" * 78)
print(f"  167 mod 76 = {167 % 76}   <-- mod L_9 = 76 gives 15 = h(167) class number")
print(f"  167 mod 24 = {167 % 24}   <-- mod Leech dim gives 23 = h(263)")
print(f"  167 mod 47 = {167 % 47}   <-- mod thermal L_8 = 26")
print(f"  167 mod 12 = {167 % 12}   <-- mod Z_A = 11 = beta_0 = L_5")
print(f"  167 mod 8  = {167 % 8}    <-- mod rank(E_8) = 7 = b = L_4")
print(f"  167 mod 7  = {167 % 7}    <-- mod b = 6 = T_3 triangular")
print(f"  167 mod 11 = {167 % 11}   <-- mod beta_0 = 2 = L_0")
print(f"  167 mod 4  = {167 % 4}    <-- mod sigma_1 = 3 = n_c = L_2")
print(f"  167 mod 3  = {167 % 3}    <-- mod n_c = 2 = L_0")
print(f"  167 mod 30 = {167 % 30}   <-- mod h(E_8) coxeter = 17 = m_5 = h(197)")
print(f"  167 mod 28 = {167 % 28}   <-- mod dim SO(8) = 27 = h(E_6)?")
print(f"  167 mod 240 = {167 % 240} <-- mod |Phi(E_8)| = 167 (since 167 < 240)")
print(f"  167 mod 144 = {167 % 144} <-- mod Z_A^2 = 23 = h(263)")
print(f"  167 mod 47*2 = {167 % 94} <-- mod 2*L_8 = 73 (prime)")
