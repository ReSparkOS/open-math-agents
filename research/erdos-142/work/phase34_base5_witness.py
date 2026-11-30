"""All-length invariant and independent checks of the two-state radix-5 cap."""
from itertools import product


def main():
    edges=(((0,1),(1,1),(2,0),(3,1),(4,1)),((0,0),))
    # State order is (lower endpoint automaton, midpoint automaton,
    # upper endpoint automaton, carry, unequal endpoint digits so far).
    start=(0,0,0,0,False)
    found={start}
    while True:
        after=set(found)
        for a,b,c,carry,flag in found:
            for (x,u),(y,v),(z,w) in product(edges[a],edges[b],edges[c]):
                quotient,remainder=divmod(x+z-2*y+carry,5)
                if remainder==0:
                    after.add((min(u,w),v,max(u,w),quotient,flag or x!=z))
        if after==found:
            break
        found=after
    expected={
        (0,0,0):((0,False),), (0,0,1):((0,True),(1,True)),
        (0,1,0):((-1,True),(0,True)),(0,1,1):((-1,True),(0,True),(1,True)),
        (1,0,1):((0,True),(1,True)),
        (1,1,1):((-1,True),(0,False),(1,True))}
    rows={key:tuple(sorted((n,f) for a,b,c,n,f in found if (a,b,c)==key))
          for key in sorted({p[:3] for p in found})}
    assert rows==expected and (0,0,0,0,True) not in found
    print("Reachable states modulo endpoint exchange:",len(found))
    for key,values in rows.items():
        print(key,values)
    # Construct by appending a complete token on the low side. Verify the
    # endpoint relation directly with integer arithmetic on several lengths.
    caps=[{0},{2}]
    for n in range(2,9):
        current={2+5*v for v in caps[n-1]} | {a+25*v for a in (0,1,3,4)
                                               for v in caps[n-2]}
        assert len(current)==len(caps[n-1])+4*len(caps[n-2])
        assert caps[n-2]<=current
        assert all(2*y-x not in current for x in current for y in current if x<y)
        caps.append(current)
    print("Integer caps at lengths 0 through 8:",[len(x) for x in caps])

    best=0
    nonempty=(set(i for i in range(5) if mask>>i&1) for mask in range(1,32))
    alph=list(nonempty)
    for A,B in product(alph,repeat=2):
        pending=[(0,0,False)]
        seen=set(pending)
        while pending:
            t,c,different=pending.pop()
            choices=(A,B)[t]
            for x,y,z in product(choices,repeat=3):
                q,r=divmod(x+z-2*y+c,5)
                if r:
                    continue
                target=(1-t,q,different or x!=z)
                if target not in seen:
                    seen.add(target);pending.append(target)
        if (0,0,True) not in seen:
            best=max(best,len(A)*len(B))
    assert best==4
    print("Largest stationary-alternating two-alphabet product",best)


if __name__=="__main__":
    main()
