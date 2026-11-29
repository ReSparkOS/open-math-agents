"""Verify the number of genuine progressions in small digit extensions."""
from itertools import product


def digit_extension(length, k, modulus, high):
    low = [sum(digit * modulus**i for i, digit in enumerate(word))
           for word in product(range(k), repeat=length)]
    return {a * modulus**length + b for a, b in product(high, low)}


def count_progressions(A, k):
    # Use the first two sites as the unique key of an increasing progression.
    return sum(all(x + j*(y-x) in A for j in range(2, k))
               for x in A for y in A if y > x)


if __name__ == "__main__":
    for k, modulus in ((3, 19), (4, 59), (5, 97)):
        high = {0, 1, 4}
        assert count_progressions(high, k) == 0
        for d in (1, 2, 3):
            A = digit_extension(d, k, modulus, high)
            expected = len(high) * ((k+2)**d - k**d) // 2
            assert len(A) == len(high) * k**d
            assert count_progressions(A, k) == expected
            print(f"k={k}, d={d}, |A|={len(A)}, progressions={expected}")
