"""Check the exact two-dimensional fourth moment and its cyclic restrictions."""
from collections import Counter
from itertools import product


def multiply(left, right):
    result = Counter()
    for (i, j), a in left.items():
        for (k, l), b in right.items():
            result[i + k, j + l] += a * b
    return result


def main():
    coefficients = {
        (i, j): (i + 3) * (2 * j + 5)
        for i, j in product(range(-2, 3), repeat=2)
    }
    conjugate = {(-i, -j): c for (i, j), c in coefficients.items()}
    square_norm = multiply(coefficients, conjugate)
    fourth = multiply(square_norm, square_norm)
    torus = fourth[0, 0]
    assert torus == 534811167
    modulus = 733
    print(f"Torus fourth moment {torus}")
    for base, expected in [(9, 534811167), (8, 537820767)]:
        moment = sum(
            c for (i, j), c in fourth.items() if (i + base * j) % modulus == 0
        )
        assert moment == expected
        print(f"Base {base}, prime {modulus}, fourth moment {moment}")


if __name__ == "__main__":
    main()
