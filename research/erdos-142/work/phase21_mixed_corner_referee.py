"""Exact continuous counterexample tests for a raised strip with one removed corner.

Run python work/phase21_mixed_corner_referee.py using z3-solver. All area
enclosures use the standard library. The finite score exponent may depend on
the positive trims, which are fixed before going to an integer grid.
"""
from fractions import Fraction as F
from phase19_old_level_rows import z3


A, B, C0 = F(125,192), F(221,192), F(245,192)
L0, d = F(43,96), F(19,96)
TAGS = ((0,0), (0,1), (1,0))


def new_rows():
    step, eps, eta, u = z3.Reals("step eps eta u")
    c = C0-step/2
    h = F(1,4)+step
    L = L0+step
    D = F(1,4)-step
    common = [step > 0, step <= F(1,64), eps > 0, eta > 0,
              u > 0, u <= F(1,1000)]
    assert 3-2*C0 == L0 and L0-F(1,4) == d
    counts = {}

    def prove(label, *hypotheses):
        solver = z3.Solver()
        solver.add(*common, *hypotheses)
        status = solver.check()
        assert status == z3.unsat, (label, status, solver.model() if status == z3.sat else "")
        counts[label] = counts.get(label, 0)+1

    def point(name):
        return z3.Reals(name+"x "+name+"y")

    p, q, e, m, f = (point(name) for name in "pqemf")

    def old(p):
        x,y = p
        s = x+y
        return z3.And(x>0,x<1,y>0,y<1,s<c,z3.Or(
            z3.And(x>F(1,2),s>A,s<B),
            z3.And(x>F(1,2),y<F(1,2),s>B+eps),
            z3.And(x<F(1,2),y>F(1,2),s>B+eps,s+x>F(3,2)+eps)))

    def level(v):
        return L-v[0]-v[1]

    def strip(v):
        return z3.And(*[coord>0 for coord in v],level(v)>eta,level(v)<h)

    def retained(v,tag):
        # The true zero patch also has the convex-score inequality; this
        # superset suffices for checking all returns and the corner exclusion.
        return z3.And(strip(v), v[0]<2*d if tag==(0,0)
                      else z3.Or(level(v)>step, v[1]>level(v)))

    def lift(v,tag):
        return [(1-t+k)/2 for t,k in zip(v,tag)]

    def row(x,y,z):
        k,l = z3.Ints("carry_x carry_y")
        return z3.And(*[xx+zz==2*yy+i for xx,yy,zz,i in zip(x,y,z,(k,l))])

    en, mn = level(e), level(m)
    prove("uniform lower-branch score margin",2*D<=L+u)
    prove("fixed old-set inclusion",c>C0)
    for mt in TAGS:
        middle = lift(m,mt)
        prove("disjoint",old(p),strip(m),*[x==y for x,y in zip(p,middle)])
        prove("two old endpoints",old(p),old(q),strip(m),row(p,middle,q))
        for et in TAGS:
            endpoint = lift(e,et)
            old_new = [old(p),strip(e),strip(m),row(p,middle,endpoint)]
            if et == (0,0):
                prove("zero endpoint",*old_new,2*m[0]>=e[0])
            else:
                prove("odd upper return",*old_new,sum(p)>B,
                      z3.Or(en<=2*mn,e[1]>=2*m[1]))
                prove("odd lower return",*old_new,sum(p)<B,
                      z3.Or(en<=D+2*mn,mn>=step))
                prove("lower return on retained middle",*old_new,sum(p)<B,
                      retained(m,mt),m[1]<=mn)
            for ft in TAGS:
                prove("three new sites",strip(e),strip(m),strip(f),
                      row(endpoint,middle,lift(f,ft)),
                      z3.Or(et!=ft,e[0]+f[0]!=2*m[0],e[1]+f[1]!=2*m[1]))
    print("no continuous counterexamples for any 0<step<=1/64:",counts)


def log_bounds(x):
    y = (x-1)/(x+1)
    assert 0 < y < 1
    n = 40
    lo = 2*sum(y**(2*i+1)/(2*i+1) for i in range(n))
    return lo,lo+2*y**(2*n+1)/((2*n+1)*(1-y*y))


def zero_area_bounds(K):
    assert K>=2*d
    base = (-2*K*d+F(3,2)*d*d)/4
    coefficient = K*(K-d)/2
    return tuple(base+coefficient*x for x in log_bounds(K/(K-d)))


def area(step):
    # The untrimmed old area plus the two full sheets is constant along
    # c=C0-step/2, h=1/4+step because d is fixed and P'(c)=3-2c.
    fixed = F(7,24)-F(3,8192)
    lo,hi = zero_area_bounds(L0+step)
    assert 0 < step < L0-2*d
    delete = step**2/4  # two base triangles of area step²/2, Jacobian 1/4
    return fixed+lo-delete, fixed+hi-delete


def finite_lower(step, bins=10000):
    # All four parameters are positive and fixed before passing to any grid.
    eps = eta = u = t = F(1,10**8)
    c,h,L = C0-step/2, F(1,4)+step, L0+step
    C = L+u
    assert t*C<u and 2*(F(1,4)-step)>(1+t)*C
    # Bernoulli gives (1+t)^(10^8)>=2, so the displayed exponent is enough
    # to convert the ratio of root scores to a 5/2 ratio of convex ranks.
    exponent=28*10**8
    assert t*(10**8)==1 and (u/C)*2**(exponent//(10**8))>F(5,2)
    assert F(5,4)<c<C0
    five = F(7,24)-F(3,8192)  # untrimmed old set and both uncut odd sheets
    # The old divider gap and the slant gap each cut at most eps physical area.
    # The low-level trim removes at most L*eta/2 from the two odd sheets.
    five -= 2*eps + L*eta/2 + step**2/4
    precision = 10**14
    zero_sum = 0
    for i in range(bins):
        left, right = 2*d*i/bins,2*d*(i+1)/bins
        bottom = max(eta, (1+t)*h*(C-left)/(C-left/2))
        top = min(h,L-right)
        # The score threshold decreases in a. The physical area is 1/4
        # times the doubled (a,n) area. Round each area down exactly.
        rectangle = (right-left)*max(F(0),top-bottom)/4
        zero_sum += (rectangle.numerator*precision)//rectangle.denominator
    return five+F(zero_sum,precision)


def six_patch_lower(step):
    """Six affine tangents to the concave limiting-curve numerator quotient."""
    trim = F(1,10**8)
    h,L = F(1,4)+step, L0+step
    C = L+trim
    total = F(7,24)-F(3,8192)-2*trim-L*trim/2-step**2/4
    for i in range(6):
        left,right = d*i/3,d*(i+1)/3
        m = (left+right)/2
        value = (1+trim)*h*(C-m)/(C-m/2)
        slope = -(1+trim)*h*C/(2*(C-m/2)**2)
        # The roof is affine throughout this bin because d is a bin boundary.
        v,w = [min(h,L-a)-value-slope*(a-m) for a in (left,right)]
        assert value+slope*(right-m)>trim
        if max(v,w)<=0:
            continue
        if min(v,w)<0:
            area = (right-left)*max(v,w)**2/(2*abs(v-w))
        else:
            area = (right-left)*(v+w)/2
        total += area/4
    return total


if __name__ == "__main__":
    new_rows()
    lower,upper = area(F(1,96))
    assert F("0.2943438145591940") < lower < upper < F("0.2943438145591944")
    assert lower-(F(7,24)-F(3,8192)+zero_area_bounds(L0)[1]) > F(292,10**7)
    print("limiting physical area at step 1/96 is in (0.2943438145591940, 0.2943438145591944)")
    finite=finite_lower(F(1,96))
    assert finite>F("0.2943400")
    print("explicit positive trims and 10000 rectangular zero patches give area at least",finite)
    six=six_patch_lower(F(1,96))
    assert six>F("0.2943184190")
    print("six polygonal zero patches at the same trims already give area > 0.2943184190")
