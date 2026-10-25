load("corrected.sage")
# loss (1 + (1 + 2 th) ell - 2M)/8 : th = effective active-mark fraction z_a / l' (paper: th <= 1)
print("\nfloor vs active-mark fraction th (mk3 = 1 + 2 th):")
for th in [1, QQ(3)/4, QQ(1)/2, QQ(1)/4, 0]:
    row = []
    for zc in [QQ(17)/50, QQ(7)/40]:
        for kf, c in [(1, 1), (QQ(1)/2, 2)]:
            row.append(float(best(zc=zc, kf=kf, c=c, mk3=1 + 2*th)[0]))
    print(f"  th = {str(th):4s}: 17/50 OpenAI {row[0]:.4f} teeth {row[1]:.4f} | 7/40 OpenAI {row[2]:.4f} teeth {row[3]:.4f}")
