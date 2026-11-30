"""Exact variance and rejection certificates for one-digit addition tables."""

from collections import Counter
from fractions import Fraction
from itertools import product


def lift(x):
    return (x + 8) % 16 - 8


def middle_exists(f, h):
    n = len(f)
    for w in range(n):
        sums = {(f[x] + h[(w-x) % n]) % 16 for x in range(n)}
        if not any(all(abs(lift(s-c)) <= 1 for s in sums) for c in range(0, 16, 2)):
            return False
    return True


def decompose(f, h):
    n = len(f)
    phi, psi, means = [], [], []
    for d in range(n):
        anchor = h[d] - h[0]
        a = [anchor + lift(f[(x+d) % n]-f[x]-anchor) for x in range(n)]
        b = [a[0] + lift(h[(x+d) % n]-h[x]-a[0]) for x in range(n)]
        assert max(max(a)-min(b), max(b)-min(a)) <= 2
        assert sum(a) == sum(b)
        phi.append(n*a[0] - sum(a))
        psi.append(n*b[0] - sum(b))
        means.append(sum(a) % (16*n))
    for u, v in product(range(n), repeat=2):
        assert means[(u+v) % n] == (means[u] + means[v]) % (16*n)
    for source, err in [(f, phi), (h, psi)]:
        assert max(err)-min(err) <= 2*n
        for i in range(n):
            assert (n*(source[i]-source[0]) - means[i] - err[i]) % (16*n) == 0
    return phi, psi


def certify(f, h):
    n = len(f)
    phi, psi = decompose(f, h)  # real errors have been multiplied by n
    var = Fraction(0)
    failure = 0
    for s, err in [(f, phi), (h, psi)]:
        v = Fraction(n*sum(x*x for x in err)-sum(err)**2, n**4)
        qsum = 0
        for x, d in product(range(n), repeat=2):
            lo, hi = (x-d) % n, (x+d) % n
            r = err[lo] + err[hi] - 2*err[x]
            qsum += r*r
            fail = abs(lift(s[lo]+s[hi]-2*s[x])) > 1
            assert not fail or r*r >= 4*n*n
            failure += fail
        if n % 2 == 1:
            assert Fraction(qsum, n**4) == 6*v
        else:
            assert Fraction(qsum, n**4) <= 8*v
        var += v
    odd = Fraction(sum((u+v) % 2 for u in f for v in h), n*n)
    fail_rate = Fraction(failure, n*n)
    assert var <= odd
    assert fail_rate <= (Fraction(3, 2) if n % 2 else 2)*odd
    return fail_rate


def exhaustive(n):
    # Arbitrary endpoint translations change only the parity of the offset
    # of their sum relative to even centers, so these two normalizations suffice.
    tails = list(product(range(16), repeat=n-1))
    counts = Counter()
    for a, b, parity in product(tails, tails, (0, 1)):
        f = (0, *a)
        h = (parity, *b)
        if middle_exists(f, h):
            counts[certify(f, h)] += 1
    print("Group order", n, "endpoint map pairs", 2*len(tails)**2,
          "admissible pairs", sum(counts.values()), "max combined internal fail rate", max(counts))
    return max(counts)


if __name__ == "__main__":
    assert exhaustive(2) > 0
    assert exhaustive(3) > 0
    eps = Fraction(1, 128)
    general = (Fraction(69, 4)-2*eps) / (Fraction(1, 4)-18*eps)
    odd = (Fraction(53, 4)-2*eps) / (Fraction(1, 2)-14*eps)
    print("Exact order ceilings at epsilon=1/128:", general, odd, "floors", int(general), int(odd))
