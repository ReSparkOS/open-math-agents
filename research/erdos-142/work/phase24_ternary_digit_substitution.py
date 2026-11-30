"""Exact integer referee for the stable ternary digit replacement theorem."""

from itertools import combinations


# Bit i is present iff integer i+1 is in the named Gavin Theobald data row
# of https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT.
FIRST = int("10340861001680c300000030c05a0021840b020000000820002008802000208000000206810c2002d01860000006180b40043081600000000000000000000000000000000000000000000000000000000000000000000008000000208000802200800082000000081a0430800b406180000018602d0010c20581000000041000100440100010400000010340861001680c3", 16)
SECOND = int("200000000000000000008060530000b100982801419008d00004a06010000000000000201814c0002c40260a00506402340001281804000000000000000000000000000000000000000000000000000000000000000201814c0002c40260a0050640234000128180400000000000008060530000b100982801419008d0000ca0601", 16)


def trits(s):
    q={0}
    for j in range(s):
        q |= {x+3**j for x in q}
    return q


def cap(v):
    return all(2*y-x not in v for x,y in combinations(sorted(v),2))


def completions(v):
    forbidden=set()
    for x,y in combinations(sorted(v),2):
        forbidden.update((2*x-y,2*y-x))
        if (x+y)%2==0:
            forbidden.add((x+y)//2)
    return forbidden


def fixture():
    def unpack(x):
        return {i for i in range(x.bit_length()) if x>>i&1}
    a,b=unpack(FIRST),unpack(SECOND)
    assert (len(a),len(b),max(a),max(b))==(136,126,1160,1033) and cap(a) and cap(b)
    digits=b | {2118+max(a)-i for i in a}
    assert len(digits)==262 and max(digits)==3278 and cap(digits)
    assert 3278<=(3**8-1)//2
    return digits


def exhaustive():
    count=0
    for N in (11,):
        for bits in range(1,1<<N):
            a={i for i in range(N) if bits>>i&1}
            if not cap(a):
                continue
            for s,d in ((1,1),(2,1),(2,2)):
                q=trits(s)
                starts={x for x in a if all(x+d*y in a for y in q)}
                full={x+d*y for x in starts for y in q}
                rest=a-full
                den=sum(len(a)-2*sum(x+d*3**j in a for x in a) for j in range(s))
                assert len(rest)<=s*(2**(s-1))*den
                hulls=[{t+d*k for k in range(max(q)+1)} for t in starts]
                assert all(not (h&rest) for h in hulls)
                assert all(not (g&h) for g,h in combinations(hulls,2))
                ban=completions(rest)
                options=[{k for k in range(max(q)+1) if mask>>k&1}
                         for mask in range(1<<(max(q)+1))]
                for v in options:
                    if not cap(v):
                        continue
                    merged={t+d*k for t in starts for k in v}
                    assert cap(merged)
                    assert cap(rest | (merged-ban))
                    count+=1
    return count


if __name__=="__main__":
    v=fixture()
    for s in range(1,7):
        q=trits(s); m=max(q)
        assert {u-v for u in q for v in q}==set(range(-m,m+1))
        assert {u+v for u in q for v in q}==set(range(2*m+1))
        assert {2*u-v for u in q for v in q}==set(range(-m,2*m+1))
    print("Verified 262 elements in [0,3278] by testing every distinct increasing pair.")
    print("Verified sum, difference and doubled-difference intervals up to six digits.")
    print(exhaustive(),"small replacements and residual-preserving checks.")
