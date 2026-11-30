"""Exact sample referee for the two charts in Old-deletions-at-the-critical-cut.md."""
from collections import Counter
from fractions import Fraction as F


def audit(eta, grid=72):
    L, h, d, gamma = F(5, 12), F(1, 4), F(1, 6), F(19, 24)
    K = L - eta
    images = {}
    counts = Counter()
    for i in range(1, grid):
        a = F(i, grid)
        for j in range(1, grid):
            n = F(j, grid)
            b = L-a-n
            if not (eta < n < h and 0 < b):
                continue
            U = min(a/2, d)
            eta_bound = h*(K-a)/(K-U)
            assert 0 <= h*(L-a)/(L-U) - eta_bound <= eta
            if n >= eta_bound or n == h*(K-a)/K:
                continue
            if n < h*(K-a)/K:
                side = 'left'
                A, m = F(0), n*K/(K-a)
                jac = (K/(K-a)-F(1, 2))/2
            else:
                side = 'top'
                m, A = h, K-h*(K-a)/n
                jac = (h/n-F(1, 2))/2
            B, z = L-A-m, n/m
            x, y = F(1, 2)+a/2-A, F(1, 2)+b/2-B
            assert 0 < z < 1 and n == z*m and a == K+z*(A-K)
            assert b == z*B+(1-z)*eta
            assert 0 < B and A < a/2 and jac >= F(1, 4)
            assert F(1, 2)<x<1 and 0<y<1 and F(2, 3)<x+y<F(7, 6)
            # One-bit middle with tag (1,0), zero endpoint, ordinary old point.
            assert (x + (1-a)/2) % 1 == (2-A) % 1
            assert (y + (1-b)/2) % 1 == (1-B) % 1
            split = gamma+h/2+h*(x-F(1, 2))/K
            assert (x+y < split) if side=='left' else (x+y > split)
            assert (x, y) not in images
            images[x, y] = (a, n)
            for k in (1, 2, 7):
                for C in (K, L+F(1, 7)):
                    first_q = n**k / (C-a)**(k-1)
                    first_r = m**k / (C-A)**(k-1)
                    for t in (0, F(1, 30)):
                        second_q = n**k / (t+b)**(k-1)
                        second_r = m**k / (t+B)**(k-1)
                        assert max(first_q, second_q) <= z*max(first_r, second_r)
            counts[side] += 1
    return dict(counts)


if __name__ == '__main__':
    for eta in (0, F(1, 64), F(1, 12), F(1, 5)):
        print(f'eta={eta}: {audit(eta)}')
