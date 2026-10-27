#!/bin/sh
# (B) binned Q_level (P_I5=0) and Q_corr ingredient (P_I5=1) at the class levels, own L = log N, a = L/2 (FRAC 1), L/4 (FRAC 0.5)
cd "$(dirname "$0")"
r() { P_I5=$2 L5FRAC=$3 nice -n 10 sage -python dr_forms_lv.py $1 15 400 > formslv_$1_$2_$3.log 2>&1; }
for p in 167 1013 1019 1049 1061 1091 1097 1103 1109 1151 1163 1181 1187 1193 1283 1361 1889; do
  r $p 0 1 & r $p 1 1 & r $p 0 0.5 & r $p 1 0.5 & wait
done
echo done > runBf.done
