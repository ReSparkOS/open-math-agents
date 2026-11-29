"""Find an integer AP-free ternary cut-width-two support or prove a target infeasible."""
import argparse
import sys
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def make_cnf(digits, target, cyclic=False, separated=False, exclude=()):
    formula, ids = CNF(), IDPool()
    n = 3**digits
    cells = [ids.id(('cell', j)) for j in range(n)]
    for x in range(n):
        for step in range(1, (n-1-x)//2+1):
            formula.append([-cells[x], -cells[x+step], -cells[x+2*step]])
    if cyclic:
        for x in range(n):
            for z in range(x+1,n):
                y = ((x+z)*((n+1)//2)) % n
                if x+z != 2*y:
                    formula.append([-cells[x], -cells[y], -cells[z]])
    if separated:
        # With no block defect ±1, a nonzero carry cannot return to zero.
        for x in range(n):
            for z in range(x,n):
                for y in {(x+z)//2,(x+z+1)//2}:
                    if abs(x+z-2*y)==1:
                        formula.append(sorted({-cells[x],-cells[y],-cells[z]}))
    for gap in exclude:
        for x in range(n):
            for z in range(x,n):
                delta = x+z-gap
                if not delta % 2 and 0 <= delta//2 < n:
                    formula.append(sorted({-cells[x],-cells[z],-cells[delta//2]}))
    formula.extend(CardEnc.atleast(cells, target, vpool=ids, encoding=EncType.totalizer))

    def three_rows(cut, matrix):
        # A dependence over Q with these nonzero coordinates can be scaled to all ones.
        # In each column, an intersection of size one is precisely the impossible case.
        selectors = [ids.id(('selector', cut, mask)) for mask in range(1, 8)]
        formula.append(selectors)
        for mask, sel in enumerate(selectors, 1):
            for col in zip(*matrix):
                group = [val for i, val in enumerate(col) if mask >> i & 1]
                for val in group:
                    formula.append([-sel, -val, *(v for v in group if v != val)])

    for cut in range(1, digits):
        rr, cc = 3**cut, 3**(digits-cut)
        matrix = [cells[r*cc:(r+1)*cc] for r in range(rr)]
        if rr == 3 or cc == 3:
            three_rows(cut, matrix if rr == 3 else list(zip(*matrix)))
            continue
        rows = [ids.id(('r', cut, r)) for r in range(rr)]
        cols = [ids.id(('c', cut, c)) for c in range(cc)]
        for r, row in enumerate(matrix):
            formula.append([-rows[r], *row])
            for c, a in enumerate(row):
                formula.extend([[-a, rows[r]], [-a, cols[c]]])
        for c, col in enumerate(zip(*matrix)):
            formula.append([-cols[c], *col])
        # Among active lines, zeros are a union of vertex-disjoint bicliques.
        # Forbid a three-zero rectangle with one one.
        for r, s in combinations(range(rr), 2):
            for c, e in combinations(range(cc), 2):
                for i, j, k, l in [(r,s,c,e), (s,r,c,e), (r,s,e,c), (s,r,e,c)]:
                    formula.append([-matrix[i][k], -rows[j], -cols[l],
                                    matrix[i][l], matrix[j][k], matrix[j][l]])
    return formula, cells


def check(digits, points):
    A = set(points)
    assert all(2*y-x not in A for x in A for y in A if x<y)
    for i in range(1, digits):
        cc = 3**(digits-i)
        rows = sorted({p//cc for p in A})
        cols = sorted({p%cc for p in A})
        missing = [{c for c in cols if r*cc+c not in A} for r in rows]
        for X,Y in combinations(missing, 2):
            assert X == Y or not X.intersection(Y)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('digits', type=int)
    parser.add_argument('target', type=int)
    parser.add_argument('--solver', default='cadical195')
    parser.add_argument('--cyclic',action='store_true')
    parser.add_argument('--separated',action='store_true')
    parser.add_argument('--exclude',default='',help='comma-separated signed block defects')
    parser.add_argument('--dimacs',help='save the formula in DIMACS format')
    parser.add_argument('--proof',help='save compressed DRAT derivation on UNSAT')
    args = parser.parse_args()
    forbidden = tuple(int(gap) for gap in args.exclude.split(',') if gap)
    formula, cells = make_cnf(args.digits, args.target, args.cyclic, args.separated,forbidden)
    if args.dimacs:
        formula.to_file(args.dimacs)
    print(f'{formula.nv} variables, {len(formula.clauses)} clauses', flush=True)
    with Solver(name=args.solver, bootstrap_with=formula, with_proof=bool(args.proof)) as sat:
        if sat.solve():
            model = set(sat.get_model())
            A = [i for i, x in enumerate(cells) if x in model]
            check(args.digits, A)
            print('SAT',len(A),A)
        else:
            print('UNSAT')
            if args.proof:
                import gzip
                with gzip.open(args.proof,'wt',newline='\n') as out:
                    for line in sat.get_proof():
                        out.write(line+'\n')
        print(sat.accum_stats())
