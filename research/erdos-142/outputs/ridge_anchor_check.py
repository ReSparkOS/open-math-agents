"""Exact checks for the three-term unconditional height barrier. Requires z3-solver.

Run beside ridge_anchor_tree.json, the original Lean cell files and ridge_convex_crop_check.py.
The field variables range over real intervals. Every query searches for a counterexample.
"""
import json
import re
from fractions import Fraction
from pathlib import Path
import sys
import z3

root = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
tree = json.loads((root/"ridge_anchor_tree.json").read_text(encoding="utf-8"))
Q=z3.RealVal
e,t,u,x,y=z3.Reals("eps t u box_x box_y")
L,H,d=Q("11/19"),Q("7/19"),Q("149981/1900000")
N=H-2*e
s=t+32*e
seed=((1-Q("7/50"))/2,(1-L+Q("7/50")+N)/2)
den=tree["den"]
fixed=Q("1/1000000000000")
dx,dy=z3.Reals("physical_dx physical_dy")
tiny=[e==fixed,-e/100<=dx,dx<=e/100,-e/100<=dy,dy<=e/100]
common=[0<e,e<=Q("1/100000000"),Q("7/50")<=t,t<=Q("3/20"),
        (L-s)*u==2*(2*t+e-s)]

def query(name,formula,extra=()):
    solver=z3.SolverFor("QF_NRA")
    solver.add(*common,*extra,z3.Not(formula))
    ans=solver.check()
    if ans!=z3.unsat:
        raise AssertionError((name,ans,solver.model() if ans==z3.sat else solver.reason_unknown()))

def rational_row(text):
    return list(map(Q,re.findall(r"\((-?\d+(?:/\d+)?)\)",text)))

base=(root/"HorizonCornerBase.lean").read_text(encoding="utf-8")
cells=[rational_row(row) for row in re.findall(r"Cell\.mk((?:\s*\(-?\d+(?:/\d+)?\)){6})",
       base.split("def cells :",1)[1].split("]",1)[0])]
curve_src=(root/"HorizonCornerCurves.lean").read_text(encoding="utf-8")
curves=[rational_row(row) for row in re.findall(r"def c[1-6] : Cell := ⟨([^⟩]+)⟩",curve_src)]
assert (len(cells),len(curves),den)==(18,6,16)

def crop(pt,which):
    X,Y=pt
    if which<18:
        l,r,m,b,M,B=cells[which]
        inside=z3.And(l<X,X<r,m*X+b<Y,Y<M*X+B)
    else:
        l,r,M,B,m,b,g,p=curves[which-18]
        inside=z3.And(l<X,X<=r,0<X+p,(m*X+b-Y)*(X+p)<g,Y<M*X+B)
    return z3.And(inside,Q("13/50")*(X-Q("191/300"))<Y)

def shifted(p):
    return p[0]+dx,p[1]+dy

def family(pt,trim=e):
    X,Y=pt
    lev=X+Y
    old=z3.And(lev<(3-L)/2,z3.Or(
        z3.And(X>Q("1/2"),L<lev,lev<L+Q("1/2"),d<X-Q("1/2")+lev-L),
        z3.And(X>Q("1/2"),Y<Q("1/2")-2*trim,L+Q("1/2")+trim<lev),
        z3.And(X<Q("1/2"),Y>Q("1/2"),L+Q("1/2")+trim<lev,Q("3/2")-trim<2*X+Y)))
    alts=[old]
    for i,j in ((1,0),(0,1),(0,0)):
        bx,by=2*X-i,2*Y-j
        a,level=1-bx,bx+by-2+L
        low=3*L-Q("3/2")
        start=L-Q("1/2")+2*trim-d
        strip=z3.And(0<bx,bx<1,0<by,by<1,trim<level,level<H,a<Q("1/2"),
                     z3.Or(level<low,level-low+start<a))
        if i==j==0:
            C=L-trim
            shoulder=z3.If(a/2>start,low+a/2-start,low)
            roof=z3.If(H<shoulder,H,shoulder)
            roof=z3.If(L-a/2<roof,L-a/2,roof)
            strip=z3.And(strip,(1+trim)*roof*(C-a)<level*(C-a/2))
        alts.append(strip)
    return z3.And(0<X,X<1,0<Y,Y<1,z3.Or(*alts))

def point(k):
    orig=(Fraction(43,100), (1-Fraction(11,19)+Fraction(7,50)+Fraction(7,19))/2)
    return tuple(seed[i]+Q(a)/den-int(orig[i]+Fraction(a,den)) for i,a in enumerate(k))

def row(a,m,b):
    return z3.And(*[z3.Or(*[a[i]+b[i]-2*m[i]==n for n in (-1,0,1)]) for i in range(2)])

seen={}
sources={(0,0),(0,8),(8,0)}
for node in tree["nodes"]:
    k=tuple(node["k"])
    assert k not in seen
    pt=point(k)
    query(("family node",k),family(pt))
    query(("zero-trim node",k),family(pt,Q(0)))
    query(("fixed crop node under translation",k),crop(shifted(pt),node["cell"]),tiny)
    parents=node["parents"]
    if parents is None:
        assert k in sources
    else:
        a,b=[seen[tuple(v)] for v in parents]
        query(("parent row",k),row(a,pt,b))
    seen[k]=pt
for a in sources:
    for b in sources:
        query(("tie",a,b),row(seen[a],seen[b],seen[a]))

z=2*t+e
nz=N*(1-u/2)-3*e*u
anchors=[(Q("1/2")+e/2,Q("1/2")-(L-t-N)+(L-z-nz)/2),
         (1-L/2,Q("1/2")-3*e)]
for idx,(p,a) in enumerate(zip(anchors,tree["anchors"])):
    v=seen[tuple(a["one"])]
    w=tuple(2*p[i]-v[i] for i in range(2))
    corners=[seen[tuple(k)] for k in a["box"]]
    (xl,yl),(xl2,yh),(xh,yl2),(xh2,yh2)=corners
    query(("ordered corners",idx),z3.And(xl==xl2,xh==xh2,yl==yl2,yh==yh2,xl<xh,yl<yh))
    box=[xl<=x,x<=xh,yl<=y,y<=yh]
    query(("whole box family",idx),family((x,y)),box)
    query(("whole box zero trim",idx),family((x,y),Q(0)),box)
    query(("whole translated box cropped",idx),crop(shifted((x,y)),a["cell"]),[*box,*tiny])
    query(("reflected endpoint in box",idx),z3.And(xl<=w[0],w[0]<=xh,yl<=w[1],w[1]<=yh))
    query(("old anchor in family",idx),family(p))
    query(("old anchor at zero trim",idx),family(p,Q(0)))
    query(("old anchor retained under translation",idx),crop(shifted(p),[0,3][idx]),tiny)
    query(("squared chord",idx),(v[0]-w[0])**2+(v[1]-w[1])**2>=Q("1/4"))
def lift(a,n,tag):
    return ((1-a+tag)/2,(1-L+a+n)/2)

v=z3.Real("segment_parameter")
def segment(w):
    return (s+w*(L-s)/2,N*(1-w/2)-3*e*w)

A=shifted(lift(t,N,1))
next_A=shifted(lift(s,N,1))
D=shifted(lift(*segment(Q(1)),1))
Z0=shifted(lift(*segment(u),0))
Z1=shifted(lift(*segment(u),1))
X,Y=shifted(lift(*segment(v),1))
seams=z3.Or(X==Q("17/19"),X==Q("63/76"),X+Y==Q("101/76"))
query("translated top sites and far endpoint",z3.And(crop(A,10),crop(next_A,10),crop(D,7)),tiny)
query("both translated interior lifts",z3.And(crop(Z0,18),z3.Or(*[crop(Z1,i) for i in (7,8,9,10)])),tiny)
query("translated segment except three seams",z3.Or(seams,*[crop((X,Y),i) for i in (7,8,9,10)]),
      [*tiny,0<=v,v<=1])
query("nonconstant seam coordinates",z3.And(next_A[0]!=D[0],sum(next_A)!=sum(D)),tiny)
query("zero-trim top, far and interior sites",
      z3.And(*[family(p,Q(0)) for p in (lift(t,N,1),lift(s,N,1),lift(*segment(Q(1)),1),
                                      lift(*segment(u),0),lift(*segment(u),1))]))
query("whole odd segment in the zero-trim open set",family(lift(*segment(v),1),Q(0)),[0<=v,v<=1])
print(f"PASS: {len(seen)} physical nodes, {len(seen)-3} parent rows, all seed ties, two closed rectangles, two anchor gaps of at least 1/8, crop coverage under translations of size eps/100.")
print("PASS: all of these finite supports, rectangles and complete odd segments lie in the single zero-trim open score patch for every positive gadget trim in the stated range.")
