"""Exact old vertex and reflection checks in the three-fifths ceiling."""
from fractions import Fraction as Q
from itertools import combinations
from phase19_old_level_rows import z3

F=Q(1,2)
A,B,c=Q(3,5),Q(11,10),Q(6,5)
ep=z3.Real("eps")
x,y=z3.Reals("x y")
checked=0


def verify(name,conditions,claim):
    global checked
    solver=z3.Solver()
    solver.add(0<=ep,ep<=Q(1,100),*conditions,z3.Not(claim))
    out=solver.check()
    assert out==z3.unsat,(name,out,solver.model() if out==z3.sat else "")
    checked+=1


def faces(idx):
    # Store each inequality as r*x+s*y+t >= 0.
    base=[(1,0,0),(-1,0,1),(0,1,0),(0,-1,1),(-1,-1,c)]
    return base+(
        [(1,0,-F),(1,1,-A),(-1,-1,B)],
        [(1,0,-F),(0,-1,F),(1,1,-B-ep)],
        [(-1,0,F),(0,1,-F),(1,1,-B-ep),(2,1,-Q(3,2)-ep)]
    )[idx]


def belongs(idx,p):
    return z3.And(*[r*p[0]+s*p[1]+t>0 for r,s,t in faces(idx)])


verts=[
    [(F,Q(1,10)),(Q(3,5),0),(1,0),(1,Q(1,10)),(F,Q(3,5))],
    [(1,Q(1,10)+ep),(1,Q(1,5)),(Q(7,10),F),(Q(3,5)+ep,F)],
    [(Q(2,5),Q(7,10)+ep),(F,Q(3,5)+ep),(F,Q(7,10)),(Q(3,10)+ep,Q(9,10)-ep)]
]
for idx,vs in enumerate(verts):
    ff=faces(idx)
    bounds=[r*x+s*y+t for r,s,t in ff]
    closure=[b>=0 for b in bounds]
    candidates=z3.Or(*[z3.And(x==a,y==b) for a,b in vs])
    for i,j in combinations(range(len(ff)),2):
        if ff[i][0]*ff[j][1]!=ff[j][0]*ff[i][1]:
            verify("every vertex accounted for",closure+[bounds[i]==0,bounds[j]==0],candidates)

# An interior pair suffices at the indicated doubled vertex residues.
for t in (Q(0),ep):
    pairs=[
        ((Q(3,5),Q(9,20)),(Q(2,5),Q(3,4)+2*t),(0,Q(1,5)+2*t),(1,1),0,2),
        ((Q(3,5),Q(1,4)),(Q(2,5),Q(3,4)),(0,0),(1,1),0,2),
        ((Q(4,5),Q(1,4)),(Q(2,5)+2*t,Q(3,4)),(Q(1,5)+2*t,0),(1,1),0,2),
        ((Q(19,20),Q(1,5)),(Q(17,20),Q(1,5)+2*ep),(Q(4,5),Q(2,5)+2*ep),(1,0),1,0)]
    for p,q,r,k,i,j in pairs:
        verify("interior reflection",[],z3.And(belongs(i,p),belongs(j,q),p[0]!=q[0],
            p[0]+q[0]==r[0]+k[0],p[1]+q[1]==r[1]+k[1]))

# Uniform interior of the face branches for a nearby middle on a near-top
# level. The endpoints vary on that level, so the cut s<c is preserved.
lev=z3.Real("level")
for v,first,carry,i,j in ((Q(3,10)+ep,Q(3,4),1,1,1),(Q(7,10),Q(9,20),0,2,1)):
    second=2*x+carry-first
    p=(first,lev-first)
    q=(second,lev-second)
    verify("top-face endpoints",
           [x>v-Q(1,1000),x<v+Q(1,1000),lev>c-Q(1,1000),lev<c],
           z3.And(belongs(i,p),belongs(j,q),second>first+Q(1,20),
                  p[0]+q[0]==2*x+carry,p[1]+q[1]==2*(lev-x)-carry))

# Returned tags 00 and 01 have first coordinate (1-a)/2. All rectangle
# tests below include the ordinary chord, not only the modular reflection.
a,b,n=z3.Reals("a b n")
base=[a>0,a<F,b>0,n>0,n<Q(2,5),a+b+n==Q(3,5)]
for cond,t,v,k,idx in [
    ([n>Q(1,5)],1,Q(2,5)+b/2,1,0),
    ([n<Q(1,5),b>Q(1,5)],0,b/2-Q(1,10),0,0),
    ([n<Q(1,5)-2*ep,b<Q(1,5)],1,Q(2,5)+b/2,1,1)]:
    p=((1+a)/2,v)
    u=((1-a)/2,(1-b+t)/2)
    verify("present tag reflects inside old polygon",base+cond,z3.And(
        belongs(idx,p),p[0]+u[0]==1,p[1]+u[1]==Q(2,5)+k,p[0]-u[0]==a))
verify("old divider pays exceptional band",[],Q(2,5)*ep-ep**2/2>=ep/10)
print(checked,"exact real-geometry checks passed for 0 <= eps <= 1/100.")
