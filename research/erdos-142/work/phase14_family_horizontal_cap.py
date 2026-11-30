"""Exact arbitrary-height upper bound for the cut-c, two-full-one-bit family."""
from fractions import Fraction as F
from phase9_three_lift_certificate import polygon,area


def shear_cells(c,eta,h):
    """Closed supports with epsilon sent to zero for an upper bound."""
    unit=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1)]
    old=[
      [(1,0,F(1,2)),(1,1,F(2,3)),(-1,-1,F(-7,6))],
      [(1,0,F(1,2)),(0,-1,F(-1,2)),(1,1,F(7,6))],
      [(-1,0,F(-1,2)),(0,1,F(1,2)),(1,1,F(7,6)),(2,1,F(3,2))]]
    result=[polygon(unit+region+[(-1,-1,-c)]) for region in old]
    v=polygon(unit+[(1,1,2*c-1+eta),(-1,-1,-(2*c-1+h))])
    result.extend([((x+i)/2,(y+j)/2) for x,y in v]
                  for i,j in [(1,0),(0,1),(0,0)])
    return [p for p in result if p]


def width(poly,y):
    xs=[]
    for (x1,y1),(x2,y2) in zip(poly,poly[1:]+poly[:1]):
        if min(y1,y2)<y<max(y1,y2):
            xs.append(x1+(x2-x1)*(y-y1)/(y2-y1))
    assert len(xs) in (0,2)
    return max(xs)-min(xs) if xs else F(0)


def calculate(c,eta,h):
    assert 0<=eta<h and 3-2*c-eta<=F(1,2) and 2*c-1+h<=F(11,6)
    cells=shear_cells(c,eta,h)
    cuts=sorted({F(0),F(1)}|{y for p in cells for x,y in p})
    result=F(0)
    for l,r in zip(cuts,cuts[1:]):
        y1=(2*l+r)/3; y2=(l+2*r)/3
        w1=sum(width(p,y1) for p in cells); w2=sum(width(p,y2) for p in cells)
        wl=2*w1-w2; wr=2*w2-w1
        half=F(1,2)
        if min(wl,wr)>=half:
            result+=(r-l)*half
        elif max(wl,wr)<=half:
            result+=(r-l)*(wl+wr)/2
        else:
            # Subtract the triangle above the half-density line.
            result+=(r-l)*((wl+wr)/2-(max(wl,wr)-half)**2/(2*abs(wr-wl)))
    return result


def ideal(c):
    w=min(F(1,12),F(17,12)-max(c,F(5,4)))
    u=max(F(0),F(5,4)-c)
    return F(7,24)+w/12-w*w/2-u/4-u*u/2


if __name__=='__main__':
    assert __debug__
    printed=[F(7,6),F(6,5),F(5,4),F(31,24),F(4,3),F(11,8),F(7,5)]
    for c in printed:
        eta=max(F(0),F(5,2)-2*c)
        h=F(17,6)-2*c
        vals=[calculate(c,eta,h),calculate(c,eta+(h-eta)/10,h-(h-eta)/10)]
        assert vals[0]==ideal(c)<=F(85,288) and vals[1]<=vals[0]
        print('cut',c,'maximal-strip cap',vals[0],float(vals[0]),'trimmed-strip cap',vals[1])
    for i in range(31):
        eps=F(i,120)
        corners=sorted({F(7,6),F(7,6)+eps,min(F(5,4),F(7,6)+eps)})
        width_at=lambda s:min(s-1,F(3,2)-s)
        lost=sum((r-l)*(width_at(r)+width_at(l))/2 for l,r in zip(corners,corners[1:]))
        assert lost>=eps/8
        for j in range(1,20):
            s=F(11,6)+eps+F(j,120)
            c=F(17,12)
            if s>=2 or c<=F(7,6)+eps:continue
            t=min((s-F(11,6)-eps)/2,(c-F(7,6)-eps)/2,F(1,100))
            p=(F(3,8),F(7,6)+eps+t-F(3,8))
            z=(s/2-p[0],s/2-p[1])
            assert 0<p[0]<F(1,2)<p[1]<1 and sum(p)>F(7,6)+eps
            assert p[0]+sum(p)>F(3,2)+eps and sum(p)<c
            assert F(1,2)<z[0]<1 and 0<z[1]<1 and F(2,3)<sum(z)<F(7,6)
    print('old-gap cancellation and explicit old-old midpoint coordinates checked')
