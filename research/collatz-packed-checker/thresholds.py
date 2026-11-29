"""Exact thresholds for the cycle argument.

A cycle with o odd steps, e even steps (standard map) and minimum m needs 3^o < 2^e and 2^e * m^o <= (3m+1)^o.
For each o, with e minimal (e = bitlength(3^o)), find the largest m for which the second inequality can hold:
m_max(o).  If every n < N has a smaller iterate, a cycle needs m >= N, hence only o with m_max(o) >= N remain.
"""
import sys
from fractions import Fraction

def m_max(o):
    e = (3 ** o).bit_length()          # minimal e with 3^o < 2^e
    P3, P2 = 3 ** o, 2 ** e
    # (3m+1)^o >= 2^e m^o  <=> (3 + 1/m)^o >= 2^e ; monotone decreasing in m. binary search largest m.
    def ok(m):
        return (3 * m + 1) ** o >= P2 * m ** o
    if not ok(1):
        return 0
    lo, hi = 1, 2
    while ok(hi):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid): lo = mid
        else: hi = mid
    return lo

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 16000
# only good approximations matter; scan all o but print record holders
best = 0
records = []
for o in range(1, LIMIT + 1):
    # cheap float prefilter using high-precision fraction of log2(3) is risky; just compute for candidates:
    e = (3 ** o).bit_length()
    # excess = 2^e / 3^o ; skip when clearly large (ratio > 1.01) and o large enough that m_max is tiny
    num, den = 1 << e, 3 ** o
    if num * 1000 > den * 1010 and o > 20:
        continue
    m = m_max(o)
    if m > best:
        best = m
        records.append((o, e, m))
for o, e, m in records:
    print("o=%6d e=%6d  largest possible cycle minimum m_max=%d" % (o, e, m))
