"""Find small illustrations and verify all positive steps by recursive intersections."""
from random import Random


def check(mask, size, minimum=1, factor=1):
    if factor * mask.bit_count() > size:
        return False
    for step in range(minimum, mask.bit_length()):
        common = mask & (mask >> step)
        if common and not check(common, size, step, 3 * factor):
            return False
    return True


def triples(mask, size):
    return [(a, a + h, a + 2*h) for a in range(size)
            for h in range(1, (size-1-a)//2+1)
            if all((mask >> x) & 1 for x in (a, a+h, a+2*h))]


rng = Random(142)
for size in (16, 24, 32, 54):
    best = 0
    for _ in range(3000):
        arr = list(range(size))
        rng.shuffle(arr)
        mask = 0
        for x in arr:
            trial = mask | (1 << x)
            if check(trial, size):
                mask = trial
        if mask.bit_count() > best.bit_count():
            best = mask
    print(size, best.bit_count(), len(triples(best, size)),
          [x for x in range(size) if (best >> x) & 1], flush=True)
