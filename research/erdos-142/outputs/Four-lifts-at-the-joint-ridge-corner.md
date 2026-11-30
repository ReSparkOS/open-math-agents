# A fourth lift at the upper corner of the joint ridge

**PROVED ON PAPER + COMPUTED.** At fixed parameters $L=29/50$, shoulder displacement $13/280$, notch $1/578$, and corner width $D=5/846$, an additional fourth lift occupies a quadrilateral of physical area greater than $2.71145\cdot10^{-8}$. The ridge, its crops, and all three earlier top sheets retain their positions. Adding the fourth lift raises the certified area at these same parameters from $0.2971399177500205$ to at least $0.2971399448645514$. The resulting coefficient is below $2.6463450519712398$. These are a construction and an exact computer-assisted geometric proof; the compiled algebra and the scope of the geometric verification are distinguished below.

## The added polygon

Let $A=(1+L)/2$, $C=33010000002023/4046000000000000$, $\eta=10^{-8}$ and $\delta=10^{-9}$. Write the doubled base as $w=(A+s,1-t)$ and $v=s-t$. All three existing tags $00,01,10$ occupy the open polygon
\[
       \eta<v<s<D,\qquad s+v<C .
\]
Their physical positions are $(w+(i,j))/2$. Define
\[
 \lambda=269/500,\qquad \gamma=(2\lambda+1)/4,\qquad
 T=\lambda D+(1-\lambda)C/4,\qquad
 b(s,v)=\max(0,\lambda s+(1-\lambda)v-T).
\]
Add the physical tag $11$ precisely where the following two strict inequalities also hold:
\[
       \lambda s+(1-\lambda)v>T+\delta,\qquad
       \gamma s+(1-\gamma)v>C/2+\delta .
\]
All existing top tags and the added tag use the same new height at a common base. The height on the retained lower ridge is unchanged.

## Why the height works on every row

**COMPUTED.** For the first three tags the existing modular constraints yield $v_e\ge2v_m$ whenever an old endpoint and a new endpoint $e$ have new middle $m$. They also exclude two old endpoints with any new middle; this exclusion is independent of the middle's tag. The checker reads the old affine and reciprocal sectors and tests the modular relations with an exact nonlinear real solver. For all four endpoint tags, an all-new row is ordinary in the base with identical endpoint tags. Its decoded squared Euclidean energy therefore pays the full physical chord. [Geometric certificate](../work/phase36_fourth_joint.py) · [Transcript](../work/phase36_fourth_joint.log)

**PROVED ON PAPER + COMPUTED.** The mixed return using an endpoint with tag $11$ instead forces $t_e>2t_m$. Indeed the required old location modulo one is
\[
 \left((1+A)/2+s_m-s_e/2,\quad 1-t_m+t_e/2\right).
\]
Its first coordinate is near $0.895$. If $t_e\le2t_m$, its second coordinate is near $1$ or wraps exactly to $0$. The former exceeds the old global sum bound $x+y\le3/2$, and the latter is outside the open physical square. The exact checker tests every carry, including equality. The new fourth sheet itself is disjoint from the old region by the same sum bound.

**PROVED ON PAPER.** Because $v_e<C/2$, an ordinary mixed middle has $v_m<C/4$, and therefore $b_m=0$ by $s_m<D$. For a tag-$11$ return, $s_m+v_m=2v_m+t_m<C$ gives
\[
 b_m\le\max\{0,C/2+(\lambda-1/2)t_m-T\}
 \le\max\{0,C/2+(\lambda-1/2)t_e/2-T\}.
\]
The two added strict inequalities imply $b_e\ge b_m+\delta$. This is why the same score works for both kinds of endpoint.

Choose $k$ with $(1+\delta)^k\ge3$ and set $B=6/\delta^k$. The normalized positive level
\[
       P(v,b)=\frac{v+B b^k}{1+B}
\]
is convex on the top base, since $v$ is affine, $b$ is the maximum of two affine functions and $u\mapsto u^k$ is increasing and convex for $u\ge0$. Its values lie between $\eta/(1+B)$ and $1$. Every mixed row now has $P_e\ge2P_m$. For the first three tags this follows from $b_m=0$ and $v_e\ge2v_m$. For the fourth tag $b_m\le1$ and $b_e\ge b_m+\delta$ imply $b_e\ge(1+\delta)b_m$ and $b_e\ge\delta$. Thus $b_e^k-2b_m^k\ge b_e^k/3\ge\delta^k/3$, and multiplication by $B$ pays even a loss of two in the unnormalized $v$ term.

Use the positive-square level transfer with $P$. With old heights in $[0,M]$, write $J=2M+2$, $j=\eta/(1+B)$ and use top height
\[
                J+\frac{J+4}{j^2}P^2+\lVert w\rVert^2/2.
\]
Mixed new middles gain enough from $P_e^2-2P_m^2\ge2j^2$. On all-new rows convexity and nonnegativity of $P$ give the usual Jensen bound for $P^2$, and the last term supplies the physical squared chord. A new endpoint and an old middle are settled by the height offset $J$. All heights are bounded and measurable at these fixed positive parameters.

**COMPUTED.** Rational clipping and the exact shoelace formula give the additional physical area
\[
 \frac{316006419239905866666793835710035077}{11654504346730752000000000000000000000000000}.
\]
The affine coordinates $(s,v)\mapsto w$ have determinant one and the physical tag has Jacobian $1/4$. The independent calculation adds this fraction to the earlier three-sheet lower floor and then rounds down to $1485699724322757/5000000000000000$. The strict coefficient upper bound uses rational logarithm enclosures. This improvement comes entirely from the fourth tag at the fixed joint parameters.

On the earlier retuned ridge a narrower width $D=53/12500$ also admits a positive fourth sheet, of area $940928019/160000000000000000$. Its total lower floor is $0.297138236686954$, smaller than the $0.2971382445$ attained by a separately retuned three-sheet width on that earlier ridge. The two parameter comparisons are different. [Earlier four-sheet replay](../work/phase36_fourth_certificate.py) · [Earlier width screen](../work/phase36_fourth_scout.py)

**LEAN-CHECKED.** The normalization, positivity, mixed-row amplification and convex midpoint inequality for the scalar score are verified for general parameters. A second module checks the four rational hinge inequalities used by the joint patch, including its gain by $\delta$ after every wrapped fourth-tag return. These modules do not certify every geometric interaction or the mass of the four-sheet construction in Lean; those two components use the exact scripts above. [General score](FourthHingeScore.lean) · [Joint hinge geometry](FourthJointPatch.lean) · [General compiler transcript](../work/phase36_fourth_score_lean.log) · [Joint compiler transcript](../work/phase36_fourth_joint_patch_lean.log)

**COMPUTED.** A later three-sheet ridge uses $L=153/265$, displacement $35/702$, notch $1/365$ and $D=9/848$. At this different ridge the cap is $C=37801900001358019/2716038000000000000$, and $D>3C/4$. Consequently the positive part of the two additional polygon inequalities above is empty at those exact parameters. Indeed, since $1/2<\lambda<1$, the linear part of the hinge is maximized at the kink where both upper facets meet. Its value there before subtracting the threshold is $\lambda D+(1-\lambda)(C-D)$, at most $\lambda D+(1-\lambda)C/4$ in this regime. In particular, the positive fourth-sheet result at the previous parameter choice is smaller than the current three-sheet bound, which has area above $0.29714304$. Searching nearby four-sheet parameters found no larger area and carries no global optimality implication. [Current three-sheet theorem](JointCornerHeadline.lean)
