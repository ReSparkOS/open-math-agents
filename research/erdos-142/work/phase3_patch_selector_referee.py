"""Check rational antipodal selector obstructions by direct cyclic reflection.

With no arguments, exhaust all unions of equal coarse cells for side 4 to 20
by twos. An optional binary string specifies arbitrary even side and support,
e.g. python work/phase3_patch_selector_referee.py 110010001101.
"""
import sys


def examine(cells):
    n=len(cells)
    assert n%2==0 and all(cells[i]!=cells[(i+n//2)%n] for i in range(n))
    arcs=sum(bool(cell) and not cells[i-1] for i,cell in enumerate(cells))
    if arcs==1:
        return False
    side=2*n
    # Physical site j is (j+1/2)/(2n). Coarse cells are unions of two fine cells.
    occupied={j for j in range(side) if cells[j//2]}
    for p in occupied:
        assert any(x!=(z:=(2*p-x)%side) and z in occupied for x in occupied)
    return True


if __name__=='__main__':
    if len(sys.argv)>1:
        word=sys.argv[1]
        assert set(word)<={'0','1'}
        blocked=examine([s=='1' for s in word])
        print('Verified obstruction on grid of side',2*len(word)) if blocked else print('A semicircle')
    else:
        total=0
        for n in range(4,21,2):
            blocked=0
            for mask in range(1<<(n//2)):
                front=[bool(mask>>i&1) for i in range(n//2)]
                cells=front+[not yes for yes in front]
                blocked+=examine(cells)
            assert blocked==(1<<(n//2))-n
            total+=blocked
            print(n,'coarse cells:',blocked,'nonsemicircle core(s),',n,'semicircles')
        print('PASS',total,'direct full-grid cores.')
