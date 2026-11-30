"""Check the six-row colored cycle in all three projections."""
from itertools import combinations, product
from collections import defaultdict


def verify():
    rows=((0,0,0),(1,1,0),(1,2,1),(2,0,1),(2,2,2),(0,1,2))
    for color in range(3):
        i,j=[t for t in range(3) if t!=color]
        lengths=[]
        for classes in combinations(range(3),2):
            graph=defaultdict(set)
            for row in rows:
                if row[color] in classes:
                    l,r=(0,row[i]),(1,row[j])
                    graph[l].add(r)
                    graph[r].add(l)
            while graph:
                vertices=[next(iter(graph))]
                reached=set(vertices)
                for v in vertices:
                    for w in graph[v]:
                        if w not in reached:
                            reached.add(w)
                            vertices.append(w)
                ne=sum(len(graph[v]) for v in reached)//2
                assert ne==len(reached)-1 and ne<=3
                lengths.append(ne)
                for v in reached:
                    del graph[v]
        print("colored role",color,"component edge counts",sorted(lengths))
    # Direct symbolic alternating sum. Variables are (role,index).
    co=defaultdict(int)
    for t,row in enumerate(rows):
        for role,w in enumerate((1,-2,1)):
            co[role,row[role]]+=(-1)**t*w
    nonzero={key:v for key,v in co.items() if v}
    assert nonzero=={(1,1):4,(1,2):-4}
    values={sum((-1)**i*x for i,x in enumerate(errors))%16
            for errors in product((-1,0,1),repeat=6)}
    assert 8 not in values
    print("alternating identity",nonzero,"residue 8 excluded in all 729 assignments")


if __name__=="__main__":
    verify()

