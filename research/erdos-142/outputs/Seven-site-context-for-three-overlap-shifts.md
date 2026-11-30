# Simultaneously replacing full cubes and retaining three sites of each seven-site cube

**PROVED ON PAPER, with COMPUTED exact certificates.** If $A\subset[0,N)$ has no nonconstant three-term progression, $n=|A|$, $r=r_3(N)$ and $d>0$, let $C_q=|\{x\in A:x+q\in A\}|$. Then
$$
 52(C_d+C_{5d}+C_{25d})\le65n+8r,\qquad
 156\min(C_d,C_{5d},C_{25d})\le65n+8r.
$$
For a true maximizer the smallest overlap is at most $73n/156$. This improves on the sharp geometric hole count by using the neighborhoods where that count can attain equality. [Reproducer](../work/phase24_seven_context.py) · [Exact output](../work/phase24_seven_context.log)

## Retaining the partial cubes

Set $Q=\{0,1,5,6,25,26,30,31\}$. Identify every translate $t+dQ$ with either eight or exactly seven occupied sites. Write $P,M$ for the respective counts. The occupied parts of these distinct translates are pairwise disjoint. Indeed an intersection forces the center difference to be $d(u-v)$ for digits $u,v$ of the two source patterns. For every nonzero possible difference the union of the two occupied patterns contains a proper progression. The checker verifies all 1,946 cases across the nine source types.

Use the following replacements on the original centers and scale.

| Occupied source | Replacement |
|---|---|
| All of $Q$ | $\{0,1,3,7,8,10,18,21,22,25,27,30,31\}$ |
| $Q$ missing one of $0,1,5,6$ | $\{25,27,31\}$ |
| $Q$ missing one of $25,26,30,31$ | $\{0,2,6\}$ |

Every replacement lies between the extreme occupied source digits of its own pattern and is progression-free. For any ordered triple of types $i,j,k$ the replacement alphabets $V$ and occupied source alphabets $U$ satisfy
$$
 V_i+V_k-2\cdot V_j\ \subseteq\ U_i+U_k-2\cdot U_j,
$$
where $2\cdot V_j$ means elementwise multiplication by two. Given a row on the replaced centers, select an old triple with the same discrepancy. Its physical row lies in $A$ and is constant; the disjointness of the source patterns forces all three centers equal. The replacement alphabet on that center then forces the row constant. The same argument applied to a repeated endpoint shows distinct centers cannot collide after replacement. Hence we have produced an ordinary cap in the original interval and $13P+3M\le r$. All 729 ordered discrepancy containments are checked exactly.

## The revised charge balance

Use the graph and eight vertex types of the [sharp geometric inequality](Sharp-hole-count-for-three-integer-shifts.md). After deleting the full cubes it has $m=n-8P$ sites and total missing-color count $D=3n-2\sum C_q$. A type-7 vertex has degree three and three incident faces. Its six distinct neighboring or face-opposite sites form seven vertices of a cube together with the vertex itself. The eighth vertex is absent. Conversely, each seven-site cube has precisely one such distinguished vertex opposite its unique hole. The full seven-patterns are disjoint, so these observations give exactly $M$ type-7 vertices.

Start each site with $12(3-g)$ units, where $g$ is its degree. Use the following antisymmetric edge transfers. A negative transfer reverses direction.

| Edge types in increasing order | (1,4) | (1,5) | (2,4) | (2,5) | (5,6) | (6,7) |
|---|---:|---:|---:|---:|---:|---:|
| Outgoing from the lower type | 4 | 10 | 2 | 6 | 2 | −2 |

On each face with $h=1,2,3$ degree-two vertices use $w_h=2,3,2$, respectively. Debit $w_h(4-h)$ from each degree-two vertex and credit $w_h h$ to every degree-three vertex. The total transfer on each face vanishes. The existing 54 rooted configurations give the following exact minimum final balances for types zero through seven:
$$
 (36,14,6,6,6,6,6,-2).
$$
Thus $12D\ge6m-8M$. Combining this with $m=n-8P\ge n-8r/13+24M/13$ gives the stronger remainder
$$
 D\ge n/2-4r/13+(10/39)M.
$$
Dropping its nonnegative last term proves the stated bounds. [Geometric census](../work/phase24_sharp_face_discharge.py) · [Joint displacement and charge check](../work/phase24_seven_context.py)

**LEAN-CHECKED finite pieces.** Lean checked the two charge tables on all 54 listed signatures, the 729 mixed-discrepancy bitmask inclusions, pairwise incompatibility of intersecting digit shapes, validity and width of the replacement alphabets, and the final cardinal arithmetic. The geometric completeness of the radius-three census, its interpretation on physical integers, and the joint replacement argument above are proved on paper and checked by the linked Python programs. [Lean source](SharpFaceDischarge.lean) · [Pinned kernel log](../work/phase24_sharp_face_lean.log) · [Source generator](../work/phase24_generate_sharp_face_lean.py)

**COMPUTED independent referee.** A second implementation assigns a Boolean indicator to every site of the radius-three lattice ball, imposes every local arithmetic progression and root cube exclusion, and exhausts the resulting signatures with Z3. It matches all 54 signatures from the subset enumerator, with counts $1,4,16,33$ by root degree. [Independent full-ball model](../work/phase24_face_z3_referee.py) · [Exact comparison](../work/phase24_face_z3_referee.log)
