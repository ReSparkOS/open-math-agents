"""Exact integer checks for locally indistinguishable digit progressions."""
from collections import Counter
from itertools import product
from math import factorial


def digits(value, base, length):
    answer = []
    for _ in range(length):
        value, digit = divmod(value, base)
        answer.append(digit)
    assert value == 0
    return tuple(reversed(answer))


def integer(word, base):
    result = 0
    for digit in word:
        result = base * result + digit
    return result


def types(word, memory):
    return Counter(word[i:i + memory + 1] for i in range(len(word) - memory))


def witness(base, memory):
    length = memory + 1
    s = length
    while (2*base**s - 1)*base**memory >= (base**s - 1)**2:
        s += 1
    q = base**s
    assert s <= length + 1 and (base < 4 or s == length)
    period = s*(q-1)
    factor, rem = divmod(base**period - 1, (q-1)**2)
    assert rem == 0
    assert digits(factor, q, q-1) == tuple(range(q-2)) + (q-1,)
    tail = (0,)*memory
    a, b, c = (digits(i*factor, base, period) for i in (1,q,2*q-1))
    assert b == a[s:] + a[:s]
    assert c == b[s:] + b[:s]
    result = [w+tail for w in (a,b,c)]
    assert all(w[:memory] == tail for w in result)
    laws = [types(w, memory) for w in result]
    assert laws[0] == laws[1] == laws[2]
    assert max(laws[0].values()) <= s*(base**(s-length)+1)
    x, y, z = (integer(w,base) for w in result)
    assert x < y < z and x+z == 2*y
    return result, laws[0], s


def completion(base, memory):
    words, used, s = witness(base, memory)
    residual = Counter({edge: 1 for edge in product(range(base), repeat=memory+1)})
    start = (base-1,)*memory
    finish = start[1:]+(0,) if memory else start
    residual[start+(0,)] += 1
    target = residual+used
    stack, rev = [start], []
    edges = []
    while stack:
        vertex = stack[-1]
        for a in range(base):
            edge = vertex+(a,)
            if residual[edge]:
                residual[edge] -= 1
                stack.append(edge[1:])
                edges.append(a)
                break
        else:
            stack.pop()
            if edges:
                rev.append(edges.pop())
    assert not any(residual.values())
    tail = tuple(reversed(rev))
    path = start+tail
    assert path[len(tail):] == finish
    cut = next(i for i in range(len(tail)+1) if path[i:i+memory] == (0,)*memory)
    extended = [path[:cut]+w+path[cut+memory:] for w in words]
    values = [integer(w,base) for w in extended]
    assert values[0]+values[2] == 2*values[1]
    for w in extended:
        assert types(w,memory) == target and w[:memory] == start
        assert w[len(w)-memory:] == finish
    return len(words[0]), max(used.values()), s


def balanced_count(n, k):
    q,r = divmod(n,k)
    return factorial(n)//(factorial(q)**(k-r)*factorial(q+1)**r)


def short_types(base, n, memory):
    classes = {}
    for w in product(range(base), repeat=n):
        key = w[:memory], tuple(sorted(types(w, memory).items()))
        classes.setdefault(key, set()).add(integer(w, base))
    assert sum(map(len,classes.values())) == base**n
    for values in classes.values():
        assert not any(x<y and 2*y-x in values for x in values for y in values)
    largest = max(map(len,classes.values()))
    assert largest == (2 if n == 2 and memory == 0 else 1)
    return len(classes), largest


if __name__ == "__main__":
    for b,t in [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(4,0),(4,1),(5,2),(7,1)]:
        n,count,s = completion(b,t)
        print(f"b={b} t={t} s={s} length={n} max_pattern_count={count} integer_AP_before_and_after_insertion=verified")
    for b in (2,3):
        for n in (1,2):
            for t in range(n):
                number,largest = short_types(b,n,t)
                print(f"b={b} n={n} t={t} types={number} maximum_type={largest} all_types_AP_free=True")
    for b in range(2,6):
        for n in range(1,8):
            samples = Counter(tuple(sorted(w)) for w in product(range(b),repeat=n))
            assert max(samples.values()) == balanced_count(n,b)
    print("Balanced multinomial maxima agree with all 28 small exhaustive tests.")
