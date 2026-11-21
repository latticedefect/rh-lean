import time
load("qr_lib.sage")
for p in [71]:
    C,g = qr_code(p); t=time.time()
    try:
        print(p, C.minimum_distance(algorithm="guava"), time.time()-t)
    except Exception as e: print("guava fail", e)
