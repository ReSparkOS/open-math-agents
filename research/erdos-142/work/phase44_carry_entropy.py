"""Exact finite checks for conditional ordinary addition carries (standard library)."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import log


def path(x, y, q, k):
    c = 0
    result = []
    for _ in range(k):
        c = (x % q + y % q + c) // q
        result.append(c)
        x //= q
        y //= q
    return tuple(result)


def prime_logs(n):
    """Formal log n as its vector of prime exponents."""
    out = Counter()
    p = 2
    while n > 1:
        if p * p > n:
            out[n] += 1
            break
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1
    return out


def add(*terms):
    out = Counter()
    for power, vector in terms:
        for p, e in vector.items():
            out[p] += power * e
    return {p: e for p, e in out.items() if e}


def masslog(values):
    """Return sum n_j log n_j for the empirical counts (unnormalized)."""
    return add(*[(m, prime_logs(m)) for m in Counter(values).values()])


def cond(rows, get_a, get_b):
    """Formal value of len(rows) * H(A|B)."""
    return add((1, masslog(get_b(r) for r in rows)),
               (-1, masslog((get_b(r), get_a(r)) for r in rows)))


def evaluate(expr):
    return sum(power * log(p) for p, power in expr.items())


def balances(rows, q, k):
    """Check both chain identities with exact formal sums of logarithms."""
    all_j, all_t, all_tf, all_ef, all_g = [], [], [], [], []
    full_past = lambda _: ()
    h = cond(rows, lambda r: r[:3], full_past)
    for i in range(k):
        scale = q**i
        def past(r):
            return tuple(a % scale for a in r[:3])
        def digit(r):
            return tuple((a // scale) % q for a in r[:3])
        def future(r):
            return r[3][i]
        def ext(r):
            return past(r), future(r)
        j = cond(rows, digit, past)
        b = cond(rows, future, past)
        t = add(*[(1, cond(rows, lambda r: digit(r)[s], past)) for s in range(3)])
        tf = add(*[(1, cond(rows, lambda r: digit(r)[s], ext)) for s in range(3)])
        jf = cond(rows, digit, ext)
        ef = add((2, tf), (-3, jf))
        g = add((3, b), (-2, t), (2, tf))
        assert add((3, j), (-2, t), (1, ef), (-1, g)) == {}
        all_j.append((1,j)); all_t.append((1,t)); all_tf.append((1,tf))
        all_ef.append((1,ef)); all_g.append((1,g))
    assert add(*all_j, (-1,h)) == {}
    T = add(*[(1,cond(rows,lambda r:r[s],full_past)) for s in range(3)])
    loss = add((1,T),(-1,add(*all_t)))
    assert add((2,T),(-3,h),(-2,loss),(-1,add(*all_ef)),(1,add(*all_g))) == {}


def full_reference(q, k, verbose=True):
    size = q**k
    rows = [(x,y,(x+y)%size,path(x,y,q,k)) for x,y in product(range(size), repeat=2)]
    for role in range(3):
        hist = Counter((r[role],r[3]) for r in rows)
        for (r, code), count in hist.items():
            prev = 0
            expected = 1
            for nxt in code:
                digit = r % q
                on = (digit if role < 2 else q-1-digit) + prev
                expected *= on if nxt else q-on
                prev = nxt
                r //= q
            assert expected == count
        for i in range(1,k+1):
            pred = defaultdict(int)
            for (site, word), count in hist.items():
                pred[site] += count * word[i-1]
            lower = q**i
            for site in range(size):
                adjusted = site if role < 2 else size-1-site
                assert F(pred[site], size) == F(adjusted % lower, lower)
            misses = sum(min(t, size-t) for t in pred.values())
            expected = F(1,4) if q % 2 == 0 else (1-F(1,lower**2))/4
            assert F(misses,size**2) == expected
        for s in (1,2,3):
            G = sum(F(j,q)**(1+s) + F(q-j,q)**(1+s) for j in range(q))/q
            observed = sum(F(count,size)**(1+s) for count in hist.values())/size
            assert observed == G**k
        if role == 0 and verbose:
            collision = sum(F(count,size)**2 for count in hist.values())/size
            print(f'modular reference q={q} k={k} rows={len(rows)} conditional collision={collision}')
    return rows


def is_cap(A):
    return all(x == z or (x+z)%2 or (x+z)//2 not in A for x in A for z in A)


def report(name, A, q, k, must_be_cap):
    X,Y,Z = map(set,A)
    assert all(0 <= x < q**k for group in (X,Y,Z) for x in group)
    if must_be_cap:
        assert all(is_cap(group) for group in (X,Y,Z))
    rows = [(x,y,x+y,path(x,y,q,k)) for x,y in product(X,Y) if x+y in Z]
    assert all(r[3][-1] == 0 for r in rows)
    balances(rows,q,k)
    infos = []
    guesses = []
    for role in range(3):
        h=cond(rows,lambda r:r[3],lambda r:r[role])
        infos.append(round(evaluate(h)/len(rows),6))
        words = defaultdict(Counter)
        for r in rows:
            words[r[role]][r[3]]+=1
        guesses.append(sum(max(v.values()) for v in words.values()))
    print(f'{name}: q={q} k={k} rows={len(rows)} H(carries|X,Y,Z separately)={infos} best single-guess hits={guesses}')


def main():
    for q,k in ((2,5),(3,4),(4,3),(5,2)):
        full_reference(q,k)
    report('ordinary interval control', [range(32)]*3, 2,5,False)
    report('five-site integer caps',[(0,1,3,4,9),(0,1,3,8,9),(1,3,4,9,12)],2,4,True)
    def words(digits):
        return {sum(t*3**i for i,t in enumerate(w)) for w in product(digits,repeat=4)}
    report('four-digit ternary integer caps',[words((0,2)),words((0,2)),words((0,1))],3,4,True)
    print('All recurrence counts, Renyi identities through order 4, optimal single-bit loss, and local/global Shannon balances verified exactly.')


if __name__ == '__main__':
    main()
