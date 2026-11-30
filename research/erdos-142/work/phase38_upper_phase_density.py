"""Test whether the largest negative alignment coefficients select denser site classes."""
from itertools import combinations
from phase37_upper_ternary_shifts import make_tables,progression_packing

n=3
vs,plus,neg,third=make_tables(n)
size=len(vs)
def dot(i,j):
    return sum(a*b for a,b in zip(vs[i],vs[j]))%3
real=[[2 if dot(i,j)==0 else -1 for j in range(size)] for i in range(size)]
field_lines=[]
for a,b in combinations(range(size),2):
    c=third[a][b]
    if b<c:field_lines.append((a,b,c))
ordinary={tuple(sorted((a,(a+c)//2,c))) for a,c in combinations(range(size),2) if (a+c)%2==0}
aligned=[tuple(int(tuple(sorted(plus[t][i] for i in line)) in ordinary) for t in range(size)) for line in field_lines]
# The response below uses coordinatewise alignment; on a ternary line the two criteria coincide.
for line,vals in zip(field_lines,aligned):
    for t,val in enumerate(vals):
        u=[vs[plus[t][i]] for i in line]
        exact=any(all(z[j]==1 or z[0]==z[1]==z[2] for z in zip(*u)) for j in range(3))
        assert val==exact
def test(A):
    selected=[v for line,v in zip(field_lines,aligned) if all(x in A for x in line)]
    if not selected:return None
    f=[sum(s[i] for s in selected) for i in range(size)]
    assert f[0]==0
    signed=[sum(x*y for x,y in zip(f,w)) for w in real]
    least=min(signed)
    chi=[i for i in range(1,size) if signed[i]==least]
    site=[[sum(dot(i,a)==v for a in A) for v in range(3)] for i in chi]
    if all(len(set(hist))==1 for hist in site):
        assert least<0
        return len(selected),sum(f),least,[vs[i] for i in chi],site

def find(prefix,options):
    if len(prefix)==9:
        result=test(set(prefix))
        if result:return prefix,result
        return
    for j,x in enumerate(options):
        if len(prefix)+len(options)-j<9:break
        forbidden=set()
        for y in prefix:
            forbidden.add(2*x-y)
            if (x+y)%2==0:forbidden.add((x+y)//2)
            forbidden.add(2*y-x)
        z=find(prefix+[x],[u for u in options[j+1:] if u not in forbidden])
        if z:return z
if __name__=='__main__':
    A,res=find([],list(range(size)))
    assert progression_packing(A)==0
    print('ordinary progression-free set:',A)
    print('number of field lines, sum of 27 response counts, least real coefficient times 54, minimizing frequencies (low digit first), site-class sizes:',res)
    high={0,5,7}
    product_set={81*v+a for v in high for a in A}
    assert all(2*x-y not in product_set and 2*y-x not in product_set
               for x,y in combinations(product_set,2))
    for k in [i for i in range(size) if vs[i] in res[-2]]:
        assert [sum(dot(k,x%27)==v for x in product_set) for v in range(3)]==[9,9,9]
    print('integer product control:',len(product_set),'sites, only constant progressions; each selected phase has site counts 9,9,9')

