"""Exhaust finite comparison protocols; every equal pair of inputs is accepted."""

from fractions import Fraction
from itertools import product


def gate_game(B, gate):
    best = 0
    for other in product(range(2), repeat=B):
        score = 0
        for x in range(B):
            choices = []
            for bit in range(2):
                wins = sum(x == y or ((gate >> (2*bit+other[y])) & 1) == (x > y)
                           for y in range(B))
                choices.append(wins)
            score += max(choices)
        best = max(best,score)
    return best


def one_way(B, r):
    best = 0
    for assigned in product(range(r), repeat=B):
        if assigned[0] != 0:
            continue
        classes = [[i for i,t in enumerate(assigned) if t == j] for j in range(r)]
        score = B
        for y in range(B):
            score += sum(max(sum(x > y for x in group), sum(x < y for x in group))
                         for group in classes)
        best = max(best,score)
    return best


def main():
    for q,k in ((2,6),(3,4),(5,3)):
        m=q**k
        for x,y in product(range(m), repeat=2):
            z=(x+y)%m
            for i in range(1,k+1):
                size=q**i
                c=((x%size)+(y%size))//size
                assert c == (x%size > (m-1-y)%size)
                assert c == (x%size > z%size) == (y%size > z%size)
        print(f'All three physical comparisons checked: q={q}, k={k}, {m*m} modular rows')
    for B in (3,4,5,6,8):
        all_gates=[gate_game(B,gate) for gate in range(16)]
        xor = all_gates[6]
        assert 2*xor == B**2+B+B**2//2
        two = max(all_gates)
        assert two == all_gates[8]
        assert Fraction(two,B*B) <= Fraction(5,6)+Fraction(1,B)
        per_r=[one_way(B,r) for r in (1,2,3)]
        assert all(Fraction(score,B*B) <= 1-Fraction(1,4*r)+Fraction(1,B)
                   for r,score in enumerate(per_r,1))
        print(f'B={B} denominator={B*B} successes: XOR={xor}, arbitrary gate={two}, one-way r=1,2,3: {per_r}')


if __name__=='__main__':
    main()
