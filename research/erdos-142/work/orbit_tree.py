from functools import cache
from collections import Counter
import digit_orbit as d
rules=list(d.rules)
@cache
def rec(s):
    if s.bit_count()<=10: return 1
    inside=[m for m in rules if s&m==m]
    freq=Counter(i for m in inside for i in range(19) if m>>i&1)
    m=min(inside,key=lambda e:(e.bit_count(),sum(freq[i] for i in range(19) if e>>i&1)))
    return 1+sum(rec(s^(1<<i)) for i in range(19) if m>>i&1)
print(rec((1<<19)-1),rec.cache_info())
