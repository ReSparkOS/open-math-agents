"""Prove window bounds for every positive trimming parameter of the EHPS template.

On 0 < delta = 12*epsilon < 1 the lines listed below have no change of
combinatorial type inside the phase square. Thus the area of every chamber,
and every integrated local bound, is quadratic in delta. Three evaluations
give its coefficients exactly (constant, linear, quadratic).
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json,sys
from phase3_orbit_local import run


def determinant(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))


def critical_parameters():
    # a*u + b*v + c*delta = k. Include phase-square edges. Every potential
    # face change needs line concurrence, or two parallel moving lines to coincide.
    lines=[(1,0,0,j) for j in (0,1)]+[(0,1,0,j) for j in (0,1)]
    lines += [(1,1,0,1)]+[(1,1,-1,j) for j in (0,1)]+[(2,1,-1,j) for j in (0,1,2)]
    critical=set()
    for triple in combinations(lines,3):
        a,b,c,k=zip(*triple)
        D=determinant(a,b,c)
        if D:
            coord=(F(determinant(k,b,c),D),F(determinant(a,k,c),D),F(determinant(a,b,k),D))
            if all(0<=v<=1 for v in coord): critical.add(coord[2])
    for (a,b,c,k),(A,B,C,K) in combinations(lines,2):
        if (a,b)==(A,B) and c!=C:
            d=F(k-K,c-C)
            if 0<=d<=1: critical.add(d)
    return critical


def quadratic(values):
    a,b,c=values
    sq=8*(a-2*b+c)
    lin=4*(b-a)-F(3,4)*sq
    return a-sq/16-lin/4,lin,sq


def maximum(poly):
    a,b,c=poly;points=[F(0),F(1)]
    if c and 0<-b/(2*c)<1:points.append(-b/(2*c))
    return max(a+b*x+c*x*x for x in points)


def main(out):
    crit=critical_parameters()
    assert crit=={0,1}
    ds=(F(1,4),F(1,2),F(3,4))
    runs=[run(12,d/12) for d in ds]
    area=quadratic([F(r["template_area"]) for r in runs])
    assert area==(F(7,24),F(-7,144),F(1,192))
    # At epsilon >=1/12 nesting gives this area-at-one + total four-lift window area.
    coarse_ceiling=sum(area)+F(4,144)
    assert coarse_ceiling<F(7,24)
    records=[]
    for i in range(36):
        cell=[r["cells"][i] for r in runs]
        gain=quadratic([F(s["mean_extra_lifts"])/144 for s in cell])
        upper=tuple(a+b for a,b in zip(area,gain))
        records.append(dict(base_cell=cell[0]["base_cell"],gain=list(map(str,gain)),
                            upper=list(map(str,upper)),all_eps_impossible=maximum(upper)<=F(7,24),
                            unchanged_small_eps=all(x==0 for x in gain)))
    result=dict(critical=list(map(str,sorted(crit))),baseline=list(map(str,area)),
                large_eps_ceiling=str(coarse_ceiling),windows=records)
    out.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print("All positive eps: window cannot beat 7/24 in",sum(r["all_eps_impossible"] for r in records),
          "of 36 positions. For 0<eps<1/12 exact local optima at",
          [r["base_cell"] for r in records if r["unchanged_small_eps"]])
    print("At eps >= 1/12 every window has total area at most",coarse_ceiling)


if __name__=="__main__":
    main(Path(sys.argv[1]))
