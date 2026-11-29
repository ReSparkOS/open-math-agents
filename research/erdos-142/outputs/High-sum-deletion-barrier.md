# A sharp factor of two for high-sum deletions

**PROVED ON PAPER + COMPUTED.** Let $T$ be the three open polygons in the limiting EHPS planar footprint. Keep its lower part $U=T\cap\{x+y<5/4\}$, allowing changes on a null set, and delete any measurable $D$ from the upper part. Write $P=T\setminus D$. For every measurable torus sumset hole $H$ disjoint from $P+P$,

$$|H|\le 2|D|.$$

Deleting an entire upper diagonal cap attains equality. In particular $3|P|+|H|\le 7/8-|D|$, so deletions within this zone cannot beat the $7/8$ objective for the proposed two-layer construction. The bound needs no assumption on the diameter of $H$ or the height on $P$. It makes no assertion about the admissibility of the untrimmed limiting footprint. [EHPS polygons, Definition 4.1](https://arxiv.org/html/2406.12290v1#S4)

## The portion already covered by two lower points

Write $s=x+y$, using ordinary representatives in the open unit square. The low polygon $A$ satisfies $x>1/2$ and $2/3<s<7/6$. Both upper polygons satisfy $7/6<s<17/12$. The right polygon $R$ requires $x>1/2$, $y<1/2$. The left polygon $L$ requires $x<1/2$, $y>1/2$ and $2x+y>3/2$. All sums below are reduced modulo one in each coordinate.

**COMPUTED.** Up to area zero the complement of $U+U$ in the unit square is exactly

$$W=\{(a,b)\in(0,1)^2: 3/2<a+b<11/6\},\qquad |W|=1/9.$$

The referee constructs the three polygons for $U$ directly from these half-planes. For each of their six unordered pairings, it takes the convex hull of the vertex sums, applies the four possible wrap translations, and intersects with the unit square. Thirteen resulting polygons have positive area. Their union is checked by vertical slicing. The checker partitions the horizontal axis at every vertex coordinate and at the relevant intersections of edge lines, including the predicted boundaries of $W$. On each of the resulting eleven open slabs the vertical endpoint order is fixed. Exact equality of the merged intervals with the complement of $W$ at the slab midpoint proves equality throughout that slab, because unequal affine endpoints could agree there only at an intersection already used as a cut. Polygon edges and slab boundaries have area zero. Run `python work/phase8_high_sum_deletion.py` to reproduce the calculation with standard-library rational arithmetic. [Standalone referee](../work/phase8_high_sum_deletion.py)

**PROVED ON PAPER.** The same coverage outside $W$ survives a null deletion from $U$. Almost every covered sum lies in the interior of one of the pairwise Minkowski sums. For open convex polygons the sum of their interiors is the interior of their sum. At such a sum $w$ the possible first endpoints contain an open set. Deleting a null set at either endpoint removes only a null set of these choices. Thus any measurable hole for $P+P$ lies in $W$ up to area zero.

## Two distinct lifts force the deletion cost

**PROVED ON PAPER.** For $w=(a,b)\in W$, both $a$ and $b$ lie strictly between $1/2$ and $1$. Consider

$$u_R=((a+1)/2,b/2),\qquad u_L=(a/2,(b+1)/2).$$

Both double to $w$ on the torus, and their ordinary coordinate sums are $(a+b+1)/2\in(5/4,17/12)$. The right lift has first coordinate above $1/2$ and second below it. The left lift has first coordinate below $1/2$ and second above it. Its oblique inequality holds strictly because $2a+b=(a+b)+a>3/2+1/2=2$, giving $2(u_L)_1+(u_L)_2>3/2$. Consequently these points lie inside the two upper polygons. The interiors of their images are disjoint. If $w$ belongs to a hole, both lifts must have been removed, since either one paired with itself realizes the sum. Each affine lift map has area Jacobian $1/4$. Their images of $H\cap W$ thus require total deletion area $|H|/2$.

**PROVED ON PAPER.** For sharpness take $5/4\le c\le17/12$ and $P=T\cap\{s<c\}$. Its hole is, up to null sets,

$$W_c=\{(a,b)\in(0,1)^2:2c-1<a+b<11/6\}.$$

Outside $W$ the retained set $U$ already covers almost every sum. In $W\setminus W_c$ both displayed lifts have level below $c$, apart from the equality line. Within $W_c$, an endpoint pair with a coordinate wrap would have ordinary total endpoint level at least $a+b+1>2c$, so it cannot occur. An unwrapped sum with both coordinates below one cannot have two right-side endpoints or two left-side endpoints. A mixed pair therefore includes an upper left point of level greater than $7/6$ and another point of level greater than $2/3$. Its total exceeds $11/6$, again excluding it. Finally, at levels $s\ge5/4$ the right and left intervals each have horizontal length $3/2-s$, while the unit square at sum $v\ge3/2$ has section length $2-v$. Thus

$$|W_c|=\int_{2c-1}^{11/6}(2-v)\,dv=4\int_c^{17/12}(3/2-s)\,ds=2|T\setminus P|.$$

## Finite test of cuts outside the high-sum class

**COMPUTED.** We also cut each of the three original polygons separately by every primitive integer normal in $[-4,4]^2$ at depths $n/480$ below its support value, for $n=1,2,4,8,16,32,64$. Across these 1,008 cuts, the largest ratio of total sumset-hole area to removed area was $32/21$. Keeping $y\ge 1/30$ in polygon zero attained it, with hole area $4/225$ and removed area $7/600$. The test measures the whole complement of the sumset, so even granting every disconnected hole at once, these cuts fall short of the factor three. Joint cuts in multiple polygons remain outside this finite test. From the research directory run `python work/phase8_facet_holes.py`. [Exact sweep](../work/phase8_facet_holes.py)
