# A ceiling for enlarging the zero sheet while allowing every height to change

**PROVED ON PAPER and COMPUTED.** For the positive-trim flat tile with \(L=7/12\), \(\delta=3/67\) and \(\epsilon=10^{-9}\), consider the following changes. Keep the old polygons and the two odd sheets. Allow the zero sheet to occupy any measurable subset of their prescribed base strip. A real-valued midpoint height may be chosen afresh on the entire resulting set. The area is strictly below **0.303634918639**. If every point of the original curved zero sheet must also be kept, the area is strictly below **0.299854628297**. These conclusions concern physical area on the unit two-torus. They apply even if the new heights have no cap. Adding a fourth tag, extending the strip or moving the old and odd parts is outside these two bounds. [Tile predicates](FlatCornerData.lean)

| Required retained parts | Certified boxes | Area of boxes | Upper bound after combining with the earlier two regions |
|---|---:|---:|---:|
| Old polygons and both odd sheets | 2,942 | \(1471/73728\) | \(98137234783294962621203/323208000000000000000000\) |
| All of the above and the original curved zero sheet | 14,112 | \(49/2048\) | \(96915414702307712621203/323208000000000000000000\) |

## Why one box excludes a continuum of additions

**PROVED ON PAPER.** For parameters \((a,n)\), the physical zero site is \(q=((1-a)/2,(5/12+a+n)/2)\). The absolute Jacobian is \(1/4\). For one denominator \(m\), consider \(q+(i,j)/m\bmod1\). Pick sites which remain in retained parts for every \(q\) in a parameter box and include the proposed addition \(q\). Repeatedly remove a center if there are no two distinct remaining endpoints whose sum equals twice that center on the torus.

Suppose a nonempty set survives. Choose a point at which a proposed real height is maximal on this finite set. At that center the sum of the endpoint heights minus twice the center height is at most zero, whereas the midpoint inequality requires at least the positive squared distance between the distinct endpoints in the physical square. The same residue pairs work for every translate in the box. Every physical site \(q\) in the box is therefore excluded individually. This argument only uses strict midpoint inequalities.

**COMPUTED.** Each certificate entry gives a box index and a denominator. The independent checker rebuilds the horizontal and vertical translates, as well as all midpoint pairs, directly from those three integers. For the polygonal sheets it bounds each linear inequality over the entire box. For the curved zero sheet it subdivides the score into quadratic pieces and tests their endpoints and any interior minimum. The area sum counts distinct open boxes and includes the physical Jacobian. Boundary lines have area zero. The final union calculation clips each rectangle exactly against both previously certified exclusions and subtracts overlaps once. The raw capacity is the old area plus three copies of the whole strip in physical coordinates. [Period-three region](FlatZeroCycleArea.lean) · [Period-five region](FlatFiveArea.lean)

## Reproduce

Run these commands from the directory containing the sibling folders `outputs` and `work`. The independent checker needs only Python 3.10 or newer and its standard library. Keep Python assertions enabled.

    python work/phase29_cover_referee.py work/phase29_cover192.json
    python work/phase29_cover_referee.py work/phase29_full384.json

The two SHA-256 values are `d2acf5ca8f38e187a32308c023ce1a4f7e0bb5f37f86ca5e96e29e47be4b9554` and `928421feeb2410b8b76f3264c543cd2169edcae232d0ae50d2d82445439c86d4`. The verifier gives the fractions in the table. The larger discovery program uses a floating-point convolution to find potential sets, then checks distinct integer pairs directly. The independent checker uses exact arithmetic throughout. [Checker](../work/phase29_cover_referee.py) · [192 certificate](../work/phase29_cover192.json) · [192 transcript](../work/phase29_cover_referee.log) · [384 certificate](../work/phase29_full384.json) · [384 transcript](../work/phase29_cover_referee_full384.log)

To rerun discovery, install NumPy and read the `orders` field in the corresponding JSON for the original list of denominators. Supply that list to `--orders`, the recorded size to `--size`, and a new JSON filename to `--output`. [Polygon search](../work/phase29_torus_cover.py) · [Search with curved sites](../work/phase29_full_torus_cover.py)

