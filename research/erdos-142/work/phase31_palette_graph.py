"""Explicit progression-free full graphs over prime fields. Standard library only.

The large example provides an evaluable function on F_p^4. It checks the scalar
digit budgets and primality, not every point in the graph. The small example
checks all midpoint equations directly.
"""
from itertools import product
from math import isqrt

EXPONENT = 521
PRIME = (1 << EXPONENT) - 1
RADIX_BITS = 16
COUNTER_BITS = 36
DIGITS = 33
WIDTH = 1 + DIGITS + COUNTER_BITS
DIMENSION = 4


def prove_mersenne_prime():
    """Lucas-Lehmer criterion for odd prime exponents."""
    assert all(EXPONENT % d for d in range(2, isqrt(EXPONENT) + 1))
    s = 4
    for _ in range(EXPONENT - 2):
        s = (s*s - 2) % PRIME
    assert s == 0


def digit_colour(x, p=PRIME, digit_bits=RADIX_BITS, digits=DIGITS):
    if not 0 <= x < p or not 1 <= digit_bits or not p <= 1 << (digits*digit_bits):
        raise ValueError('invalid representative or insufficient digit capacity')
    base = 1 << digit_bits
    half = base//2
    upper_mask = 0
    squared_sum = 0
    word = x
    for j in range(digits):
        digit = word % base
        word //= base
        upper_mask |= (digit//half) << j
        squared_sum += (digit % half)**2
    return (2*x//p) | (upper_mask << 1) | (squared_sum << (1+digits))


def ternary_bits(word):
    tag = 0
    power = 1
    while word:
        tag += (word & 1)*power
        word >>= 1
        power *= 3
    return tag


def graph_value(point):
    if len(point) != DIMENSION:
        raise ValueError('expected four coordinates')
    colour_bits = sum(digit_colour(x) << (WIDTH*i) for i,x in enumerate(point))
    return ternary_bits(colour_bits)


def check_digit_colours():
    rows = checks = 0
    for p in (5,7,11,17,19,31,41,73,127):
        for bits in (2,3,4):
            digits = (p.bit_length()+bits-1)//bits
            colours = [digit_colour(x,p,bits,digits) for x in range(p)]
            for y, step in product(range(p), range(1,p)):
                assert not (colours[(y-step)%p] == colours[y] == colours[(y+step)%p])
                rows += 1
            checks += 1
    return checks,rows


def small_graph(p):
    """First-fit cap partition of F_p; palette is a binary-word ternary encoding."""
    classes = []
    labels = []
    for x in range(p):
        for i,sites in enumerate(classes):
            if all((x+y)*pow(2,-1,p)%p not in sites and (2*x-y)%p not in sites
                   and (2*y-x)%p not in sites for y in sites):
                break
        else:
            i = len(classes)
            classes.append(set())
        classes[i].add(x)
        labels.append(ternary_bits(i))
    assert 2*max(labels) < p
    for y,step in product(range(p),range(1,p)):
        assert (labels[(y-step)%p]+labels[(y+step)%p]-2*labels[y])%p != 0
    return len(classes),max(labels),p*(p-1)


def main():
    prove_mersenne_prime()
    max_residual = (1 << (RADIX_BITS-1))-1
    max_square_sum = DIGITS * max_residual**2
    assert (1 << (RADIX_BITS*DIGITS)) >= PRIME
    assert max_square_sum < (1 << COUNTER_BITS)
    assert WIDTH == 70 and WIDTH*DIMENSION == 280
    assert 3**(WIDTH*DIMENSION) < PRIME
    assert graph_value([0]*DIMENSION) == 0
    special = [0,1,PRIME//2,PRIME//2+1,PRIME-1,1<<16,1<<510]
    for pt in product(special,repeat=DIMENSION):
        assert 0 <= 2*graph_value(pt) < PRIME
    configs,rows = check_digit_colours()
    groups,top,small_rows = small_graph(73)
    print('Lucas-Lehmer passed for 2^521 - 1')
    print('field input dimension',DIMENSION,'graph ambient dimension',DIMENSION+1)
    print('radix',1<<RADIX_BITS,'digits',DIGITS,'max squared norm',max_square_sum,
          'square counter bits',COUNTER_BITS)
    print('bits per colour',WIDTH,'ternary positions',WIDTH*DIMENSION,
          '3^280 bit length',(3**280).bit_length(),'prime bits',PRIME.bit_length())
    print('large-domain sample tag checks',len(special)**DIMENSION)
    print('small cyclic digit-colourings',configs,'nonzero-step rows verified',rows)
    print('full graph over F_73: colour count',groups,'maximum palette label',top,
          'nonzero-step rows verified',small_rows)


if __name__ == '__main__':
    main()
