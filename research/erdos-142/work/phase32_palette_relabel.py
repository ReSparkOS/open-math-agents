"""Look for smaller output alphabets for the full 35-site mixed-prime graph."""
from itertools import combinations

def catalog(k):
    images=set(); result=[]
    for labels in combinations(range(11),k):
        if labels in images: continue
        result.append(labels)
        for a in range(1,11):
            for b in range(11):
                images.add(tuple(sorted((a*x+b)%11 for x in labels)))
    return result

def solve(palette, base):
    labels=sorted(set(base),key=lambda x:(-base.count(x),x))
    ids={x:i for i,x in enumerate(labels)}
    rules=[set() for _ in labels]
    for x,z in combinations(range(35),2):
        y=(x+z)*18%35
        a,b,c1=ids[base[x]],ids[base[y]],ids[base[z]]
        rules[max(a,b,c1)].add((min(a,c1),b,max(a,c1)))
    result=[0]*len(labels)
    nodes=0
    def visit(i):
        nonlocal nodes
        nodes+=1
        if i==len(labels): return tuple(result)
        for t in palette:
            result[i]=t
            if any((result[a]+result[c1]-2*result[b])%11==0 for a,b,c1 in rules[i]):
                continue
            out=visit(i+1)
            if out is not None:return out
    out=visit(0)
    if out:
        return tuple(out[ids[x]] for x in base),nodes
    return None,nodes

def main():
    a=(0,5,0,7,7); b=(0,1,0,1,1,-1,0)
    base=[(a[x%5]+8*b[x%7])%11 for x in range(35)]
    for k in range(5,9):
        nodes=0
        for palette in catalog(k):
            out,cnt=solve(palette,base);nodes+=cnt
            if out:
                print("postprocessed witness at size",k,"nodes through first",nodes, "palette",sorted(set(out)),"word",out)
                return
        print("no postprocessing to",k,"labels;",len(catalog(k)),"affine palette types; nodes",nodes)
if __name__=='__main__':
    main()

