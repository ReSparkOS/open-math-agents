# Three overlap counts in a maximum progression-free integer set

**PROVED ON PAPER, with a COMPUTED finite local inequality.** Write $C_A(q)=|\{x\in A:x+q\in A\}|$ and $r=r_3(N)$. For any three-term-progression-free set $A\subseteq[0,N)$ of size $n$ and every positive integer $d$,

$$
   78\big(C_A(d)+C_A(5d)+C_A(25d)\big)\le104n+8r.
$$

In particular a maximum set satisfies $\min_{q\in\{d,5d,25d\}} C_A(q)\le56n/117$. The proof applies to actual integer sets and supplies a constraint on every scale of a maximizer. Its finite inequality has a standalone exact verifier. The previous bound $25n/52$ has an independent end-to-end Lean proof. [Finite verifier](../work/phase24_face_discharge.py) · [Verifier log](../work/phase24_face_discharge.log) · [Earlier Lean theorem](ThreeShiftPacking.lean)

## From full cubes to a graph with holes

Join occupied integers whose difference is one of $\pm d,\pm5d,\pm25d$. The two possible neighbors along any axis cannot both be occupied. A fully occupied translate of the binary cube $\{0,d\}+\{0,5d\}+\{0,25d\}$ is consequently an entire eight-site component. Distinct full cubes are disjoint. By simultaneous replacement of all such components by a 13-point digit set, their number $P$ satisfies $13P\le r$. [Digit replacement](RobustSaturatedOverlaps.lean)

Delete all full cube components, leaving a graph on $m=n-8P$ sites. No edges run between this graph and deleted sites. At a remaining site $x$ let $g(x)$ be its degree and $f(x)$ the number of fully occupied square faces of unit sides along two of the specified axes incident to $x$. Every face uses two incident edges. Give each site an integer weight according to its pair $(g,f)$.

| $(g,f)$ | $(0,0)$ | $(1,0)$ | $(2,0)$ | $(2,1)$ | $(3,0)$ | $(3,1)$ | $(3,2)$ | $(3,3)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $p$ | 0 | 0 | 0 | −9 | −6 | −12 | −15 | −17 |

The finite local inequality is
$$
 18(3-g(x))-g(x)p(x)+\sum_{y\sim x}p(y)\ge6.
$$
Summing cancels the two weight terms along each edge. Thus $\sum_x(3-g(x))\ge m/3$. As every deleted vertex had degree three, the left-hand side equals $3n-2\sum_{q}C_A(q)$. Substitution gives $3(3n-2\sum_q C_A(q))\ge n-8P\ge n-8r/13$, which proves the theorem.

## Exhausting the local configurations

Label the three direction steps by the standard basis of $\mathbb Z^3$. Map $v$ to the actual integer $x+d(v_1+5v_2+25v_3)$. Every nonzero vector of $\ell^1$ length at most three maps to a nonzero step. Indeed a nonzero third coefficient contributes at least 25, whereas the other coefficients can contribute at most 10. With third coefficient zero, a nonzero second coefficient contributes at least 5 and the first contributes at most 2. Thus a nonconstant lattice progression in the radius-three ball maps to a nonconstant ordinary integer progression. Collisions of other labels only impose additional equalities on a genuine occupied pattern. Signed permutations of the abstract axes preserve all finite tests, so we can put the occupied neighbors of the root on its first $g$ positive axes.

The checker considers every possible second neighbor of an occupied first neighbor, retaining all progression-free choices. This determines all first-neighbor degrees and the root's squares. To determine a first neighbor's face count, an additional site can matter only when it completes a face whose other three sites are already occupied. The checker tries every subset of those additional sites, removing any pattern containing a progression or an occupied unit cube through the root. Restricting an actual occupied ball to these sites preserves all degrees and face counts in the inequality. For root degrees zero through three respectively the verifier inspects 1, 13, 58 and 106 completions. They yield 42 distinct pairs of root type and neighboring-type multiset, and the smallest weighted left-hand side is 6. The calculation uses Python integer arithmetic and no solver or external package. [Implementation](../work/phase24_face_discharge.py)
