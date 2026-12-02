import sys,math
from pathlib import Path
from fractions import Fraction as F
sys.path.insert(0,str(Path('outputs').resolve()))
from seam_height_range import read_trapezoids,grid_points
from seam_anchor_mesh import Q,L,R,P,T

def make(n,scale,extra=True,shift=(F(0),F(0)),width=(F(0),F(0))):
    xx,yy=shift;u,v=width
    candidate=Q[0]+xx,Q[1]+yy
    den=math.lcm(n,160,860000,scale*2,xx.denominator,yy.denominator)
    old=read_trapezoids('HorizonCornerBase.lean')
    new=read_trapezoids('SeamPoleMass.lean')
    cells=[(l+u,r-u,a,b+abs(a+F(5,8))*u+v,c,d-abs(c+F(5,8))*u-v)
           for l,r,a,b,c,d in new+old]
    pad=abs(F(13,50)+F(5,8))*u+v
    def inside(x,y,g):
        l,r,a,b,c,d=cells[g]
        return l<x<r and a*x+b<y<c*x+d and (g<len(new) or y>F(13,50)*(x-F(191,300))+pad)
    # Conservative inner cells. The search needs only one subset of retained points.
    points={((candidate[0]+F(i,n))%1,(candidate[1]+F(j,n))%1) for i,j in grid_points(n,*candidate)}
    for k in range(65):
        p=tuple(((64-k)*l+k*r)/128 for l,r in zip(L,R))
        points.add((p[0]+xx,p[1]+yy))
    points.update([(p[0]+xx,p[1]+yy) for p in (P,T)])
    if extra:
        for g,(l,r,a,b,c,d) in enumerate(cells):
            left=math.floor(l*scale)+1; right=math.ceil(r*scale)-1
            if left>right:continue
            for i in {left,right,(left+right)//2}:
                x=F(i,scale)
                low=a*x+b;hi=c*x+d
                if g>=len(new):low=max(low,F(13,50)*(x-F(191,300))+pad)
                bottom=math.floor(low*scale)+1;top=math.ceil(hi*scale)-1
                if bottom>top:continue
                for j in {bottom,top,(bottom+top)//2}:
                    points.add((x,F(j,scale)))
    points={( (x+dx)%1,(y+dy)%1) for x,y in points for dx in (0,F(1,2)) for dy in (0,F(1,2))}
    points.add(candidate)
    out=[]
    for x,y in sorted(points):
        gs=[g for g in range(len(cells)) if inside(x,y,g)]
        if (x,y)==candidate:gs.append(len(cells))
        if gs:
            assert (x*den).denominator==(y*den).denominator==1
            out.append((int(x*den),int(y*den),gs))
    return den,cells,out

if __name__=='__main__':
    n,scale=map(int,sys.argv[1:3]); args=list(map(F,sys.argv[4:]))
    den,cells,pts=make(n,scale,shift=tuple(args[:2]) if args else (F(0),F(0)),
                       width=tuple(args[2:]) if args else (F(0),F(0)))
    with open(sys.argv[3],'w') as f:
        print(den,len(cells)+1,len(pts),file=f)
        for x,y,gs in pts:print(x,y,len(gs),*gs,file=f)
