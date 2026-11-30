"""Check the four-term obstruction and the sharp half-arc witness using integers."""
from collections import Counter


def row(start, step, modulus):
    return tuple((start + i * step) % modulus for i in range(4))


def check_grid(n):
    modulus = 2 * n
    forbidden = [row(i, 1, modulus) for i in range(n - 1)]
    forbidden.append(row(2, n - 1, modulus))
    coefficients = Counter()
    for points in forbidden:
        assert max(points) <= n + 1
        for x, sign in zip(points, (1, -1, -1, 1)):
            coefficients[x] += sign
    assert not any(coefficients.values())
    assert min(min(j, modulus - j) for j in (1, 2, 3)) > 0

    count = 0
    for start in range(n + 1):
        for step in range(modulus):
            a, b, c, d = row(start, step, modulus)
            if max(a, b, c, d) > n:
                continue
            multiples = [(j * step) % modulus for j in (1, 2, 3)]
            distance = min(min(z, modulus - z) for z in multiples)
            assert a*a - b*b - c*c + d*d >= distance*distance
            count += 1
    return count


if __name__ == "__main__":
    number = sum(check_grid(n) for n in range(3, 65))
    print(f"Checked 62 dual certificates and {number} half-arc rows (moduli 6 to 128).")
