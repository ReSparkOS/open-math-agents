"""Recheck a finite certificate for the base-19 special case of Erdős #142.

Let D = {0,1,2,4,5,7,8,9}, let N = (19**d + 1)/2, and let A be any
nonempty subset of the numbers 1 + sum(a_i * 19**i) with all a_i in D.
Then A has a subset B with no nonconstant three-term arithmetic progression
and |A|**3 <= 3*N*|B|**2.

A row in each cover below is an AP-free set, encoded by a bit mask, and a
positive weight. Choose a row with probability proportional to its weight.
The check establishes marginal inclusion probabilities of at least 8/19
per point in a two-digit block and 4/7 for a single digit.

Choose a row independently for each block of two digits, and for the
remaining digit if d is odd. A midpoint identity x+z=2y in these digit
strings is coordinatewise: each digit sum is at most 18, below radix 19.
Translation by 1 cancels from the identity. Thus the product of the
chosen rows is AP-free. By averaging, some intersection B with A has
size at least p*|A|, where p=(8/19)**(d//2)*(4/7)**(d%2).

Since |A| <= 8**d and N >= 19**d/2, |A|**3/(N*|B|**2) is at most 2
in even dimensions and at most 49/19 in odd dimensions. In particular
K=3 works with one color and no exceptions. This is a special case for
this particular digit family at the stated ambient length.

Run with Python 3. No packages, downloads or credentials are required.
"""

from itertools import combinations

DIGITS = (0, 1, 2, 4, 5, 7, 8, 9)
SINGLE = [(0x3c, 1), (0x73, 2), (0x99, 1), (0xa5, 1), (0xce, 2)]
PAIR = [
    (0x7890a31e72a54045, 253),
    (0x3c18a55a1ac320a5, 8901),
    (0xa419398cd0a6614e, 10522),
    (0x338895463cca2164, 2549),
    (0x8b6c8670a51b4198, 4374),
    (0x35908b980a6581ce, 923),
    (0xc51b38a053334368, 4246),
    (0x6ca29c801a73a445, 282),
    (0x6c98308b9833c465, 4190),
    (0xca03a56c30958463, 4585),
    (0x73720984d0a6c50b, 4777),
    (0xd0ce0ea46162650b, 4897),
    (0x18c5ca73238065ca, 682),
    (0x50168bce6cd0861b, 9444),
    (0xd832610ba5d8c61c, 4738),
    (0xa6ce5801268e66c8, 389),
    (0x0b63d070a60b66d0, 4737),
    (0x94a84c1b73a4a845, 634),
    (0x9c624a162629a895, 6544),
    (0xa6c51324c8c3891e, 3295),
    (0x242cd82953c58936, 10661),
    (0x328b956c70860945, 4645),
    (0x9c43ce5061338998, 1749),
    (0x6305a6d0399509a6, 5441),
    (0x1b316670900e29c5, 1785),
    (0x90ce1ba521086ca4, 344),
    (0x4ea6a0830e6cacd0, 6580),
    (0x738452294ea60cd8, 740),
    (0x6ca5d0214ece8e10, 217),
    (0x5a3c4285a9d8ce14, 633),
    (0x73255221a9d84e14, 627),
    (0xa51b9821451ece90, 3882),
    (0xcecc10215a4ece90, 6427),
    (0x13656671a1124ed8, 12640),
    (0x4530a91e1ea99045, 5596),
    (0x1bd045a64e65308a, 7766),
    (0x29d134c28c0b7136, 487),
    (0x61721382a6a9714c, 910),
    (0x65a99c90003991ce, 3450),
    (0xd8a6460e35d83209, 8327),
    (0x293895c68368328b, 814),
    (0x1b62716ca60812c5, 278),
    (0xa6d80985721e7308, 4244),
    (0xd131488633737308, 2993),
    (0x243c9995caa21364, 608),
    (0x08c3737384087373, 18185),
    (0x2991ac940b6594a2, 1750),
    (0xa51898194e6594a2, 11435),
    (0x72340b8ca3a9d804, 104),
    (0x8b614e9073733808, 2072),
    (0x716416a3cec65818, 723),
    (0xa826ca515321193c, 208),
    (0x43733072850939a6, 896),
    (0x42acc69589385a25, 4006),
    (0xcaa36c8473321a48, 1660),
    (0x736506c0893c1ba4, 7485),
    (0x1b837061cece3c00, 1211),
    (0x73c53641c30e3c10, 193),
    (0x659c80a91b659c20, 2166),
    (0xa03cc51e48a09c35, 75),
    (0x8294654ea9909c65, 5875),
    (0xa5ca1899a3103c65, 3069),
    (0xd8a3438568661e08, 579),
    (0xd04e0eced1801e39, 2850),
]


def check_cover(points, cover, numerator, denominator):
    """Enumerate the actual integer triples and check every mask and weight."""
    triples = [
        (i, j, k)
        for i, j, k in combinations(range(len(points)), 3)
        if points[i] + points[k] == 2 * points[j]
    ]
    coverage = [0] * len(points)
    total = 0
    for mask, weight in cover:
        if weight <= 0 or mask < 0 or mask >> len(points):
            raise ValueError("Invalid mask or weight")
        chosen = [bool(mask & (1 << i)) for i in range(len(points))]
        if any(chosen[i] and chosen[j] and chosen[k] for i, j, k in triples):
            raise ValueError("A certificate row contains an arithmetic progression")
        for i, present in enumerate(chosen):
            if present:
                coverage[i] += weight
        total += weight
    if min(coverage) * denominator < total * numerator:
        raise ValueError("A point has insufficient coverage")
    print(f"{len(points)} points, {len(triples)} triples, "
          f"minimum coverage {min(coverage)}/{total} >= {numerator}/{denominator}")


if __name__ == "__main__":
    check_cover(DIGITS, SINGLE, 4, 7)
    check_cover([19*x+y for x in DIGITS for y in DIGITS], PAIR, 8, 19)
