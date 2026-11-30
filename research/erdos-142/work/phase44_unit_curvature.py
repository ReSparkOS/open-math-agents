"""Replay the index reduction and small interval curvature identities."""
from itertools import combinations, product


def second(f, j, d):
    return f[j-d] + f[j+d] - 2*f[j]


def cap(points):
    return all(a != b and a+b != 2*c for a,b in combinations(points, 2) for c in points)


def tags():
    labels = (0, 1, 3, 4)
    n = len(labels)
    examples = 0
    for shift in range(n):
        right = labels[shift:] + labels[:shift]
        for r in (0,n):
            values = {}
            for i in range(n):
                values[2*i] = 16*labels[i]
                values[5*n+i] = 8*labels[i]+1
                values[10*n+2*i-2*r] = 16*right[i]+3
            assert len(values) == 3*n and cap(list(values.values()))
            expected = sum(i+j-k==r and labels[i]+right[j]==labels[k]
                           for i,j,k in product(range(n), repeat=3))
            actual = 0
            for i,j,k in product(range(n), repeat=3):
                left, mid, end = 2*i,5*n+k,10*n+2*j-2*r
                if left+end == 2*mid:
                    actual += values[left]+values[end]-2*values[mid] == 1
            assert actual == expected
            for i in range(12*n):
                if i not in values:
                    values[i] = 4*max(values.values())+16
            f = [values[i] for i in range(12*n)]
            assert cap(f) and len(set(f)) == len(f)
            curvatures = [second(f,j,d) for j in range(len(f))
                          for d in range(1, min(j,len(f)-1-j)+1)]
            assert 0 not in curvatures and curvatures.count(1) >= expected
            examples += 1
    return examples


def piece_test(f):
    # Both an interval partition and an interlaced partition. Verify the
    # at-most-two-hits assertion on every fixed pair of assigned pieces.
    for partition in (tuple(i//3 for i in range(len(f))),
                      tuple(i%2 for i in range(len(f)))):
        signs = {}
        for piece in set(partition):
            sites = [i for i,c in enumerate(partition) if c == piece]
            differences = [(f[c]-f[b])*(b-a)-(f[b]-f[a])*(c-b)
                           for a,b,c in combinations(sites,3)]
            if all(v>0 for v in differences):
                signs[piece] = 1
            elif all(v<0 for v in differences):
                signs[piece] = -1
        if len(signs) != len(set(partition)):
            continue
        by_anchor = {}
        for j in range(len(f)):
            for d in range(1,min(j,len(f)-j-1)+1):
                if second(f,j,d)!=1:
                    continue
                a,b,c = (partition[t] for t in (j-d,j,j+d))
                if signs[a]==signs[c]:
                    key = ("middle",j,a,c)
                elif signs[a]==signs[b]:
                    key = ("left",j-d,b,c)
                else:
                    key = ("right",j+d,a,b)
                by_anchor[key] = by_anchor.get(key,0)+1
        assert max(by_anchor.values(),default=0)<=2


if __name__ == "__main__":
    print("tagged cyclic charts checked:", tags())
    checked = admissible = best = 0
    total = 8
    for a in product((-2,-1,1,2),repeat=total-2):
        f = [0,0]
        for v in a:
            f.append(2*f[-1]-f[-2]+v)
        defects = []
        for j in range(total):
            for d in range(1,min(j,total-1-j)+1):
                value = second(f,j,d)
                defects.append(value)
                assert value == sum((d-abs(s))*a[j-1+s] for s in range(1-d,d))
                if j>=2*d and j+2*d<total:
                    assert second(f,j,2*d) == second(f,j-d,d)+2*value+second(f,j+d,d)
        piece_test(f)
        checked += 1
        if 0 not in defects:
            admissible += 1
            best = max(best,defects.count(1))
    print(f"m={total}, curvature alphabet -2,-1,1,2: {checked} tests, "
          f"{admissible} zero-free sequences, best unit count in this search {best}")
