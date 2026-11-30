"""Independent center/step replay and exact sign optimization after refinement."""
from hashlib import sha256
from phase20_binary_lifts import indices, numer, ratio


def refine(mask, factor):
    return sum(((1 << factor)-1) << (factor*i) for i in indices(mask))


def center_numer(side, mask):
    # The fractional midpoint and step determine independent binary carries
    # left and right, by the four equal triangles cut by the square diagonals.
    points = set(indices(mask))
    # For given middle, first endpoint and lower carry, the step is forced.
    return sum((2*mid-x-left+right) % side in points
               for mid in points for x in points for left in (0,1) for right in (0,1))


def exact_lift(side, mask, componentwise=False):
    letters = tuple(indices(mask))
    points = set(letters)
    k = len(letters)
    weight = [[] for _ in letters]
    zero = 0
    for i, x in enumerate(letters):
        for j in range(i+1):
            y = letters[j]
            def score(tag):
                return sum(((x+y+tag*side+d)//2) % side in points for d in (0,1))
            same = score(0)
            zero += same if i == j else 2*same
            if i != j and (edge := 2*(score(1)-same)):
                weight[i].append((j,edge))
                weight[j].append((i,edge))
    # Distinct connected components contribute additively and allow independent signs.
    components = []
    unseen = set(range(k))
    if not componentwise:
        components = [tuple(range(k))]
        unseen.clear()
    while unseen:
        seed = min(unseen)
        group, todo = {seed}, [seed]
        while todo:
            i = todo.pop()
            fresh = {j for j,_ in weight[i]} - group
            group.update(fresh)
            todo.extend(fresh)
        unseen -= group
        components.append(tuple(sorted(group)))
    best, winner = zero, 0
    for group in components:
        tags = local_best = local_winner = total = 0
        # Absolute sign is immaterial. Enumerate the remaining tags by a Gray walk.
        for step in range(1,1 << (len(group)-1)):
            i = group[(step & -step).bit_length()-1]
            for j, edge in weight[i]:
                total += -edge if ((tags >> i) ^ (tags >> j)) & 1 else edge
            tags ^= 1 << i
            if total < local_best:
                local_best, local_winner = total, tags
        best += local_best
        winner |= local_winner
    out = sum(1 << (x+side*((winner >> i) & 1)) for i,x in enumerate(letters))
    return best, out, max(map(len,components))


def test(side, mask, factor, componentwise=False):
    base = refine(mask,factor)
    q = side*factor
    k = base.bit_count()
    n0 = center_numer(q,base)
    assert ratio(q,n0,k) == ratio(side,center_numer(side,mask),mask.bit_count())
    n, dest, largest = exact_lift(q,base,componentwise)
    assert n == center_numer(2*q,dest)
    if 2*q<=2048:
        assert n == numer(2*q,dest)
    r0,r1 = ratio(q,n0,k),ratio(2*q,n,k)
    certificate = hex(dest) if 2*q<=2000 else "sha256:"+sha256(
        ",".join(map(str,indices(dest))).encode()).hexdigest()
    print(f"{side} x{factor} -> {2*q}: k={k} counts={n0},{n} "
          f"ratios={r0},{r1} change={r1-r0} max-component={largest} lift={certificate}", flush=True)
    return 2*q,dest,r1<r0


if __name__ == "__main__":
    start = 0x406201
    for q, mask in [(6,0x1f),(12,0x607),(24,start)]:
        assert center_numer(q,mask)==numer(q,mask)
    for factor in (2,3):
        q,mask,improves = test(24,start,factor)
        if improves:
            test(q,mask,1)
            if mask.bit_count()<=10:
                q,mask,improves = test(q,mask,2)
                for _ in range(5):
                    if not improves:
                        break
                    q,mask,improves = test(q,mask,2,componentwise=True)
            else:
                test(q,mask,2,componentwise=True)
