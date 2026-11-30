"""Verify the explicit, repeated interval-halving construction."""
from fractions import Fraction as F


def lift(components, side):
    # In half-open pixel coordinates the two children have the parent's width.
    return sorted((2*r+offset,width) for r,width in components
                  for offset in (0,width+2*side))


def counts(side, components):
    kind = {i:j for j,(r,w) in enumerate(components) for i in range(r,r+w)}
    assert len(kind) == sum(w for _,w in components)
    # Endpoints and midpoint/step are enumerated using different conditional laws.
    endpoint = 0
    foreign = []
    for x in kind:
        for z in kind:
            for e in (0,side):
                for d in (0,1):
                    y = ((x+z+e+d)//2) % side
                    if y in kind:
                        endpoint += 1
                        if len({kind[x],kind[y],kind[z]})>1:
                            foreign.append((x,y,z))
    center = sum((2*y-x-left+right)%side in kind for y in kind for x in kind
                 for left in (0,1) for right in (0,1))
    assert endpoint == center
    return endpoint,sorted(foreign)


if __name__ == "__main__":
    components = [(0,1),(9,1),(13,2),(22,1)]
    for j in range(8):
        side = 24*4**j
        k = 5*2**j
        x, z = 9*2**j, side-1-9*2**j
        n, foreign = counts(side,components)
        assert components.count((x,1)) == components.count((0,1)) == components.count((z-1,2)) == 1
        assert foreign == [(x,0,z),(z,0,x)]
        assert n == 14*2**j+2
        r = F(n*side,4*k**3)
        assert r == F(84,125)+F(12,125*2**j)
        print(f"j={j} side={side} k={k} endpoint=center={n} "
              f"unique unordered cross row=({x},0,{z}) R={r}",flush=True)
        components = lift(components,side)
