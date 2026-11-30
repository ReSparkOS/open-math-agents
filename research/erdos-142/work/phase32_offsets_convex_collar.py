"""Exact planar check of the circumscribed-polytope collar used in the pooled-bohr bound."""
from fractions import Fraction as Q


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def diff(x,y):
    return x[0]-y[0],x[1]-y[1]


def unit_net(k):
    """Four quadrants with chord spacing at most 2/k by slope parametrization."""
    result=[]
    for quarter in range(4):
        for i in range(k):
            t=Q(i,k)
            x,y=(1-t*t)/(1+t*t),2*t/(1+t*t)
            for _ in range(quarter):
                x,y=-y,x
            result.append((x,y))
    return result


def edges(vertices):
    return zip(vertices,vertices[1:]+vertices[:1])


def polygon_area(poly):
    return sum(x*z-y*w for (x,y),(w,z) in edges(poly))/2


def clip(poly,origin,normal):
    output=[]
    for x,y in edges(poly):
        a=dot(normal,diff(x,origin))
        b=dot(normal,diff(y,origin))
        if a<=0:output.append(x)
        if a*b<0:
            t=a/(a-b)
            output.append((x[0]+t*(y[0]-x[0]),x[1]+t*(y[1]-x[1])))
    return output


def run(k,body):
    inner=[(Q(9,5)*x,Q(6,5)*y) for x,y in unit_net(body)]
    sides=[]
    for x,y in edges(inner):
        v=diff(y,x)
        normal=(v[1],-v[0])
        dist_num=dot(normal,x)
        assert dist_num>0 and dist_num**2>=dot(normal,normal)
        sides.append((x,v,dot(v,v),normal,dist_num))
    R=Q(2)
    assert all(dot(v,v)<=R**2 for v in inner)
    r=Q(2,k)
    assert r<=Q(1,16) and 32*2*R*r*r<=1
    outer=[(Q(-3),Q(-3)),(Q(3),Q(-3)),(Q(3),Q(3)),(Q(-3),Q(3))]
    net=unit_net(k)
    assert all(dot(diff(x,y),diff(x,y))<=r*r for x,y in edges(net))
    for sx,sy in net:
        z=(2*R*sx,2*R*sy)
        foot=None
        closest=None
        for x,v,squared,_,_ in sides:
            t=max(0,min(1,dot(diff(z,x),v)/squared))
            f=(x[0]+t*v[0],x[1]+t*v[1])
            value=dot(diff(z,f),diff(z,f))
            if closest is None or value<closest:closest,foot=value,f
        outward=diff(z,foot)
        assert all(dot(outward,diff(x,foot))<=0 for x in inner)
        outer=clip(outer,foot,outward)
    expansion=32*R*r*r
    for _,_,_,normal,b in sides:
        assert all(dot(normal,v)<=(1+expansion)*b for v in outer)
    area=polygon_area(inner)
    excess=polygon_area(outer)-area
    assert 0<excess<=64*2*R*r*r*area
    ratio=excess/area
    print('net',len(net),'inner vertices',len(inner),'upper bound for relative excess in millionths',
          -(-ratio*10**6//1))


if __name__=='__main__':
    run(32,39)
    run(48,55)
