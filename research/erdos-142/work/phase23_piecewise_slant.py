"""The minimum of several old-boundary tangents gives a stronger continuous tile."""
from fractions import Fraction as Q
from itertools import combinations
from phase23_slant_parameter_certificate import Tile, check_rows, measure, z3


def extreme(values, smaller):
    out=values[0]
    for val in values[1:]:
        if isinstance(val,z3.ArithRef) or isinstance(out,z3.ArithRef):
            out=z3.If(val<out,val,out) if smaller else z3.If(val>out,val,out)
        else:
            out=(min if smaller else max)(val,out)
    return out


class Slants:
    def __init__(self,tile,anchors,top_anchors=(),old_gap_factor=1):
        self.tile=tile
        self.old_gap=old_gap_factor*tile.eps
        self.old_gap_factor=old_gap_factor
        _,B,self.c,self.h,self.T,self.D,self.H,_,_,_,C0=tile.derive()
        self.L,self.xi=tile.L,tile.xi
        m=C0-Q(1,2)
        self.tangents=[]
        self.slants=[]
        for r in anchors:
            # Tangent to (m+r)/(2m+r), a sufficient displacement at every level.
            mu=m/(2*m+r)**2
            lam=(m+r)/(2*m+r)-mu*r
            self.tangents.append((lam,mu))
            _,_,_,_,_,_,_,_,g,b0,_=Tile(tile.d,self.L,self.xi,lam,mu,tile.eps).derive()
            self.slants.append((b0,g))
        # A second bound uses n_middle <= (H-r)/2, where r=n_end-2*n_middle.
        # Its required displacement (xi+r)/2 - r*m/(H-r) is concave.
        for r in top_anchors:
            derivative=Q(1,2)-m*self.H/(self.H-r)**2
            value=(self.xi+r)/2-r*m/(self.H-r)
            lam=(value-r*derivative)/self.xi
            mu=derivative/self.xi
            self.tangents.append((lam,mu))
            slope=1-2*derivative
            b0=self.T+self.xi*(lam+mu*self.D)
            assert 0<slope and b0>0
            self.slants.append((b0,slope))

    def displacement(self,s):
        return self.xi*extreme([l+2*m*(self.c-s) for l,m in self.tangents],True)

    def verify_old_width(self):
        tile=self.tile
        _,B,c,*_=tile.derive()
        gap=self.old_gap
        cuts={B+tile.eps,c}
        for (l1,m1),(l2,m2) in combinations(self.tangents,2):
            if m1!=m2:
                s=c-(l2-l1)/(2*(m1-m2))
                if B+tile.eps<s<c:
                    cuts.add(s)
        cuts=sorted(cuts)
        for s in cuts:
            tau=self.displacement(s)
            right=s-Q(1,2)+tau
            left=Q(3,2)+gap-tau-s
            assert max(Q(1,2),s-1)<right<min(s,1)
            assert max(0,s-1)<left<min(Q(1,2),s-Q(1,2))
            assert 1-right+Q(1,2)-left==Q(1,2)-gap and tau>=0
        for l,r in zip(cuts,cuts[1:]):
            assert abs((r+self.displacement(r))-(l+self.displacement(l)))<=self.old_gap_factor*(r-l)

    def left(self,n):
        return extreme([b+g*(n-self.h) for b,g in self.slants],True)

    def roof(self,a):
        if isinstance(a,z3.ArithRef):
            # Keep the constant as a Z3 term even for a single tangent.
            base=z3.RealVal(str(self.h))
        else:
            base=self.h
        high=extreme([base]+[self.h+(a-b)/g for b,g in self.slants],False)
        return extreme([high,self.H,self.L-a],True)

    def roof_intervals(self):
        lines=[(Q(0),self.h),(Q(0),self.H),(Q(-1),self.L)]
        lines.extend((1/g,self.h-b/g) for b,g in self.slants)
        cuts={Q(0),Q(1,2)}
        for (s,b),(t,c) in combinations(lines,2):
            if s!=t:
                a=(c-b)/(s-t)
                if 0<a<Q(1,2): cuts.add(a)
        out=[]
        for l,r in zip(sorted(cuts),sorted(cuts)[1:]):
            a=(l+r)/2
            high=self.roof(a)
            match=[(s,b) for s,b in lines if s*a+b==high]
            assert len(match)==1
            s,b=match[0]
            assert s*l+b==self.roof(l) and s*r+b==self.roof(r)
            if out and out[-1][2:]==(s,b):
                out[-1]=(out[-1][0],r,s,b)
            else:
                out.append((l,r,s,b))
        return out


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--anchors',nargs='+',type=Q,default=[Q(1,48),Q(3,32),Q(1,6)])
    parser.add_argument('--mesh',type=int,default=8192)
    parser.add_argument('--top-anchors',nargs='*',type=Q,default=[])
    parser.add_argument('--old-gap-factor',type=Q,default=Q(1))
    parser.add_argument('--d',type=Q,default=Q(13,42))
    parser.add_argument('--L',type=Q,default=Q(8,13))
    parser.add_argument('--xi',type=Q,default=Q(1,98))
    args=parser.parse_args()
    tile=Tile(args.d,args.L,args.xi,Q(23,42),Q(33,29),Q(1,10**9))
    profile=Slants(tile,args.anchors,args.top_anchors,args.old_gap_factor)
    print('anchors',*[str(x) for x in args.anchors],'upper-height tangents',*[str(x) for x in args.top_anchors],
          'old gap factor',args.old_gap_factor,flush=True)
    print('upper section count',len(profile.roof_intervals()),flush=True)
    measure(tile,args.mesh,profile)
    check_rows(tile,profile)

