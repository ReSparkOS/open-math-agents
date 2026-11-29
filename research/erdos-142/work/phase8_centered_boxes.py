"""Check the sharp common cube side and the centered rectangle volume bound."""
from fractions import Fraction as F


levels={(0,2):(2,3), (0,3):(0,1), (1,0):(0,1),
        (1,1):(0,1), (2,0):(2,3), (2,1):(0,1)}
sites={(*xy,k) for xy,ks in levels.items() for k in ks}


def height(p):
    a,b,c=(4*i+1 for i in p)
    return F(20*(a+b+c)**2+12*(a+b)**2+10*(a%8)**2,256)


def center(p,offset): return tuple(F(i,4)+offset for i in p)


def main():
    assert len(sites)==12
    half_side=F(1,16)
    distinct=[]; trivial=0; torsion=0
    for x in sites:
        for y in sites:
            z=tuple((2*b-a)%4 for a,b in zip(x,y))
            if z not in sites: continue
            gain=height(x)+height(z)-2*height(y)
            if x==z:
                assert gain==0
                torsion+=int(x!=y); trivial+=int(x==y)
            else:
                distinct.append(gain)
    assert (len(distinct),trivial,torsion)==(8,12,8)
    assert min(distinct)==F(285,8)>3
    assert 4*half_side==F(1,4)

    trio=[(0,3),(1,0),(2,1)]
    assert len(sites)-sum((*p,k) in sites for p in trio for k in (0,1))==6
    for offset in (F(1,16),F(1,8)):
        assert all(half_side<=t<=1-half_side for p in sites for t in center(p,offset))
        p0=center((*trio[0],0),offset)
        # Start 1/16 behind the first center, then advance by 1/8 diagonally.
        sample=[tuple((v-half_side+j*F(1,8))%1 for v in p0[:2]) for j in range(6)]
        for j in range(6):
            base=center((*trio[j//2],0),offset)
            assert sample[j]==tuple((v+(-1)**(j+1)*half_side)%1 for v in base[:2])
        for middle,(a,b) in enumerate([(3,5),(0,2),(1,3),(2,4),(3,5),(0,2)]):
            assert a!=b and all((u+w-2*v).denominator==1 for u,v,w in zip(sample[a],sample[middle],sample[b]))

    uniform_volume=12*(2*half_side)**3
    ceiling=F(1,2)*F(1,4)*F(1,2)+6*F(1,4)**3
    margin=F(7,24)**3-ceiling**2
    assert (uniform_volume,ceiling,margin)==(F(3,128),F(5,32),F(11,27648))
    print('center rows, distinct/trivial/torsion:',len(distinct),trivial,torsion)
    print('minimum distinct center gap:',min(distinct),'in physical squared-distance units')
    print('sharp uniform side and volume:',2*half_side,uniform_volume)
    print('rectangle ceiling and squared target margin:',ceiling,margin)


if __name__=='__main__': main()
