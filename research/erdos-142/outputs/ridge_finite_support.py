"""Generate a finite dyadic midpoint certificate in the zero-trim first ridge.

Coordinates in the certificate are integers in [0,q). Run with a positive number
of doubling steps and optionally --output FILE to save the points and rows.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path


class RowSums:
    """A nonnegative rational combination of rows, kept as a shared expression."""
    def __init__(self):
        self.steps = [(None, ())]
        self.leaves = {}

    def leaf(self, row):
        if row not in self.leaves:
            self.leaves[row] = len(self.steps)
            self.steps.append((row, ()))
        return self.leaves[row]

    def add(self, terms):
        active = [(index, weight) for index,weight in terms if index and weight]
        if not active:
            return 0
        self.steps.append((None,active))
        return len(self.steps)-1

    def flatten(self, last, row_ids):
        weights = [F(0)]*len(self.steps)
        weights[last] = F(1)
        result = []
        for i in reversed(range(1,len(self.steps))):
            total = weights[i]
            if not total:
                continue
            row, children = self.steps[i]
            if row is not None:
                result.append((row_ids[row], total))
            else:
                for child, weight in children:
                    weights[child] += total*weight
        return sorted(result)

def portable_dual(dual, points, rows, q, target):
    """Use compact integer weights when exact integer tests preserve the claimed bound."""
    rounded = [(i,(w*(1 << 64)).__floor__()) for i,w in dual]
    loads = [0]*len(points)
    physical = unit = 0
    for i,w in rounded:
        a,m,b = rows[i]
        loads[a] += w
        loads[b] += w
        loads[m] -= 2*w
        physical += w*sum((x-y)**2 for x,y in zip(points[a],points[b]))
        unit += w*(a != b)
    charge = sum(max(x,0) for x in loads)
    if charge and 8*physical >= target*charge*q*q and 2*unit >= target*charge:
        return [(i,str(w),"1") for i,w in rounded if w]
    return [(i,str(w.numerator),str(w.denominator)) for i,w in dual]


def make_certificate(n, tree_path):
    if n < 1:
        raise ValueError("at least one doubling step is required")
    tree = json.loads(Path(tree_path).read_text(encoding="utf-8"))
    if tree["den"] != 16:
        raise ValueError("unexpected anchor tree denominator")
    ell = (4096 * max(100000, 3200*n) - 1).bit_length()
    q = 1 << ell
    e = F(4096, q)
    L, H = F(11,19), F(7,19)
    t0 = F(7,50)
    points, ids, rows = [], {}, set()
    sums = RowSums()
    half = F(1,2)

    def idx(p):
        if p not in ids:
            if not all(isinstance(z,int) and 0 <= z < q for z in p):
                raise ValueError(("outside canonical grid", p))
            ids[p] = len(points)
            points.append(p)
        return ids[p]

    def row(a, m, b):
        if any((x+z-2*y) % q for x,y,z in zip(a,m,b)):
            raise ValueError(("invalid modular row", a,m,b))
        i,j,k = idx(a),idx(m),idx(b)
        if i != j or j != k:
            key = min(i,k),j,max(i,k)
            rows.add(key)
            return sums.leaf(key)
        return 0

    def floor_point(p):
        return tuple((q*z).__floor__() for z in p)

    def nearby(p):
        x,y = floor_point(p)
        return [(x+a,y+b) for a in (0,1) for b in (0,1)]

    def mid(a,b):
        if any((x+y)%2 for x,y in zip(a,b)):
            raise ValueError("off-grid midpoint")
        return tuple((x+y)//2 for x,y in zip(a,b))

    def top(t):
        return (1-t/2, (1-L+t+H-2*e)/2)

    def midpoint_proof(a,pa,b,pb,m):
        return sums.add([(pa,half),(pb,half),(row(a,m,b),half)])

    def dyadic_target(a, pa, b, pb, target):
        # Each rectangle edge spans a power of two grid steps in one coordinate.
        axis = 0 if a[0] != b[0] else 1
        width = b[axis]-a[axis]
        if width <= 0 or width & (width-1):
            raise ValueError("non-dyadic edge")
        if not a[axis] <= target[axis] <= b[axis] or a[1-axis] != target[1-axis]:
            raise ValueError(("target outside edge",a,b,target))
        while target != a and target != b:
            m = mid(a,b)
            pm = midpoint_proof(a,pa,b,pb,m)
            if target[axis] <= m[axis]:
                b,pb=m,pm
            else:
                a,pa=m,pm
        return pa if target == a else pb

    initial = floor_point(top(t0))
    seed = (initial[0]-q//2, initial[1])
    nodes = {}
    bound = {}
    roots = []
    for node in tree["nodes"]:
        name = tuple(node["k"])
        p = tuple((z+i*(q//16))%q for z,i in zip(seed,name))
        nodes[name] = p
        idx(p)
        if node["parents"] is None:
            roots.append(p)
            bound[p] = sums.add([(row(initial,p,initial),half)])
        else:
            a,b = (nodes[tuple(k)] for k in node["parents"])
            bound[p] = midpoint_proof(a,bound[a],b,bound[b],p)
    for a in roots:
        for b in roots:
            row(a,b,a)
    assert initial in roots

    def old_anchor(p, which):
        spec = tree["anchors"][which]
        v = nodes[tuple(spec["one"])]
        w = tuple(2*x-y for x,y in zip(p,v))
        lb, lt, rb, rt = [nodes[tuple(c)] for c in spec["box"]]
        left, right = (lb[0],w[1]), (rb[0],w[1])
        pl = dyadic_target(lb,bound[lb],lt,bound[lt],left)
        pr = dyadic_target(rb,bound[rb],rt,bound[rt],right)
        pw = dyadic_target(left,pl,right,pr,w)
        if v[1] - w[1] < q//2:
            raise ValueError("anchor loses its squared-chord gap")
        return midpoint_proof(v,bound[v],w,pw,p)

    distribution = {initial:F(1)}
    climb = 0
    amplification = F(1)
    for j in range(n):
        t = t0+32*j*e
        s = t+32*e
        ratio = 2*(2*t+e-s)/(L-s)
        a_far = (s+L)/2
        n_far = (H-2*e)/2-3*e
        far = (1-a_far/2, (1-L+a_far+n_far)/2)
        current, following, remote = nearby(top(t)), nearby(top(s)), nearby(far)
        numerator = (q*ratio).__floor__()
        if not 0 <= numerator < q:
            raise ValueError("interpolation parameter outside [0,1)")
        z1 = following[0]
        endpoint_weights = {z1:F(1)}
        interpolation = 0
        for bit in range(ell):
            choices = remote if numerator & (1 << bit) else following
            end = next(pt for pt in choices if all((x-y)%2 == 0 for x,y in zip(z1,pt)))
            next_point = mid(z1,end)
            interpolation = sums.add([(interpolation,half),(row(z1,next_point,end),half)])
            endpoint_weights = {p:w/2 for p,w in endpoint_weights.items()}
            endpoint_weights[end] = endpoint_weights.get(end,F(0))+half
            z1 = next_point
        z0 = (z1[0]-q//2,z1[1])
        row(z0,z1,z0)
        step = [(row(z1,z0,z1),half),(interpolation,1)]
        for p in current:
            anchor = (2*p[0]-z0[0]-q, 2*p[1]-z0[1])
            weight = distribution.get(p,F(0))
            step.extend([(old_anchor(anchor,0),weight),(row(anchor,p,z0),weight)])
        following_weights = {p:endpoint_weights.get(p,F(0)) for p in following}
        for d in remote:
            anchor = tuple(2*x-y for x,y in zip(d,following[0]))
            anchor_proof = old_anchor(anchor,1)
            weight = endpoint_weights.get(d,F(0))/2
            step.extend([(anchor_proof,weight),(row(anchor,d,following[0]),weight)])
            following_weights[following[0]] += weight
        mass = sum(following_weights.values())
        assert mass == 1-F(numerator,2*q) and F(numerator,q) >= F(3,5)
        distribution = {p:w/mass for p,w in following_weights.items()}
        climb = sums.add([(climb,2/mass),(sums.add(step),1/mass)])
        amplification *= 2/mass
    if len(points) > 20+n*(25*ell+80):
        raise ValueError("certificate exceeds its proved size bound")
    ordered = sorted(rows)
    dual = sums.flatten(sums.add([(climb,1),(anchor_proof,1)]),
                        {r:i for i,r in enumerate(ordered)})
    return {"steps":n, "modulus":q, "points":points, "rows":ordered,
            "dual":portable_dual(dual,points,ordered,q,amplification),
            "amplification":[str(amplification.numerator),str(amplification.denominator)]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int)
    parser.add_argument("--tree", type=Path, default=Path(__file__).with_name("ridge_anchor_tree.json"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = make_certificate(args.steps, args.tree)
    print(f"{result['steps']} steps, grid side {result['modulus']}, "
          f"{len(result['points'])} sites, {len(result['rows'])} midpoint constraints")
    if args.output:
        args.output.write_text(json.dumps(result,separators=(",",":"))+"\n", encoding="utf-8")
