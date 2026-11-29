"""Read and verify the three continuum cost certificates using exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations,product
import json
from pathlib import Path


def check(filename):
    cert = json.loads(filename.read_text(encoding="utf8"))
    q, radius = cert["q"], F(cert["radius"])
    assert (q,radius,F(cert["top"]),F(cert["bottom"])) == (36,F(1,200),F(1,24),F(1,48))
    expected = [(F(25,84),F(41,88)),(F(19,56),F(41,88)),(F(8,21),F(14,33))]
    assert [tuple(map(F,record["center"])) for record in cert["certs"]] == expected
    actual_level = lambda i,j:(F(i+j)+F(1,7)+F(2,11))/24
    assert {F(17,12)-actual_level(i,j) for i,j in [(10,23),(11,22),(22,11),(23,10)]}=={F(13,462)}
    assert actual_level(15,1)-F(2,3)==F(25,1848)
    def original(x,y):
        s=x+y
        return (x>=F(1,2) and F(2,3)<s<=F(7,6)
                or x>=F(1,2) and y<F(1,2) and F(7,6)<=s<=F(17,12)
                or x<F(1,2) and y>=F(1,2) and F(7,6)<=s<=F(17,12) and 2*x+y>=F(3,2))
    for a,b in expected:
        for u,v in [(1,0),(0,1),(1,1),(1,-1)]:
            assert not all(original((a+F(sign*u,3))%1,(b+F(sign*v,3))%1)
                           for sign in (-1,1))

    # A pair of the three centers, taken modulo the subgroup, differ in
    # some coordinate by more than the common square diameter.
    for p1,p2 in combinations(expected,2):
        assert max(min((x-y)%(F(1,q)),(y-x)%(F(1,q)))
                   for x,y in zip(p1,p2))>2*radius
    assert F(1,q)>2*radius

    for center, record in zip(expected,cert["certs"]):
        rows = record["rows"]
        used = {index for triple in rows for index in triple}
        assert 0 in used and all(0<=index<q*q for index in used)
        for index in sorted(used-{0}):
            u,v = divmod(index,q)
            x,y = ((center[0]+F(u,q))%1,(center[1]+F(v,q))%1)
            corners = [(x+sx*radius,y+sy*radius) for sx,sy in product((-1,1),repeat=2)]
            assert all(0<a<1 and 0<b<1 and F(2,3)+F(1,48)<a+b<F(17,12)-F(1,24)
                       for a,b in corners)
            eps = F(1,300)
            pieces = [lambda a,b: a>F(1,2) and F(2,3)<a+b<F(7,6),
                      lambda a,b: a>F(1,2) and b<F(1,2) and F(7,6)+eps<a+b<F(17,12),
                      lambda a,b: a<F(1,2) and b>F(1,2) and F(7,6)+eps<a+b<F(17,12)
                                              and 2*a+b>F(3,2)+eps]
            assert any(all(piece(a,b) for a,b in corners) for piece in pieces)

        def base(index):
            a,b = divmod(index,q)
            return (2*a%q,2*b%q)

        mids = {base(y) for y,_,_ in rows}
        assert len(mids) == len(rows)>0
        for y,x,z in rows:
            a,b = divmod(x,q); d,e = divmod(z,q)
            assert (x!=z and ((a+d)%q,(b+e)%q)==base(y)
                    and base(x) in mids and base(z) in mids)
        print("PASS",tuple(map(str,center)),len(rows),"midpoint rows,",len(used)-1,"charged boxes")


if __name__ == "__main__":
    check(Path(__file__).with_name("phase3_0055_core.json"))
