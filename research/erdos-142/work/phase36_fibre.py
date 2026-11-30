"""Exact finite product check for the measurable fibre transfer."""
from fractions import Fraction as Q
from itertools import product


def mass(sets, modulus):
    left, mid, right = sets
    return Q(sum(1 for x in mid for step in range(modulus)
                 if (x-step)%modulus in left and (x+step)%modulus in right),modulus**2)


def test(bsize, fsize):
    model = set(range(3*fsize//4))
    U = {i for i in range(bsize) if i%7 != 3}
    fibre = {i: model ^ {(13*i+5)%fsize} for i in U}
    height = {i: ((7*i+11)**2%29)-3*(i%4) for i in U}
    core = mass([model]*3,fsize)
    changes = Q(1,fsize)
    assert 6*changes < core
    # Compute the worst actual fibre compatibility independently of base rows.
    worst = min(mass([fibre[b] for b in row],fsize) for row in product(U,repeat=3))
    assert worst >= core-3*changes
    # Enumerate full product rows with an independent physical four-index loop.
    for u in (0,2,6):
        base=0
        for y in U:
            for z in range(bsize):
                l,r=(y-z)%bsize,(y+z)%bsize
                if l in U and r in U and height[l]+height[r]-2*height[y]<=u:
                    base+=1
        joint=sum(1 for y in U for t in fibre[y] for z,s in product(range(bsize),range(fsize))
                  if (y-z)%bsize in U and (y+z)%bsize in U
                  and (t-s)%fsize in fibre[(y-z)%bsize]
                  and (t+s)%fsize in fibre[(y+z)%bsize]
                  and height[(y-z)%bsize]+height[(y+z)%bsize]-2*height[y]<=u)
        Fbase=Q(base,bsize*bsize)
        F=Q(joint,(bsize*fsize)**2)
        assert F>=worst*Fbase>=core/2*Fbase
        print("base",bsize,"fibre",fsize,"threshold",u,"model",core,
              "worst triple",worst,"base mass",Fbase,"full mass",F)


if __name__=="__main__":
    for n,k in [(7,19),(9,23),(11,29)]:
        test(n,k)

