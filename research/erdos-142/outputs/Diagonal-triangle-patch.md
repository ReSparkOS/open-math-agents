# Arbitrary local changes below the diagonal

**PROVED ON PAPER + COMPUTED.** Fix $0<\varepsilon\le1/240$ and take $T_\varepsilon$ from Definition 4.1 of Elsholtz, Hunter, Proske and Sauermann. Fold both coordinates modulo $1/2$ into the base square $[0,1/2)^2$, using $\pi$ for this projection. Set

$$W=\{(a,b):a+b<1/8\}.$$

If a measurable admissible $S$ agrees with $T_\varepsilon$ outside $\pi^{-1}(W)$ up to a null set, then $\mu(S)\le\mu(T_\varepsilon)$. Its height can change everywhere and can be any real-valued function satisfying the qualitative midpoint conditions. In particular this applies to a prospective squared-distance construction. All four lifts of every base point in the triangle may be redesigned jointly; the change domain has area $1/32$. [Published construction](https://arxiv.org/html/2406.12290v1#S4)

**COMPUTED.** First exclude the two mixed lifts $(a+1/2,b)$ and $(a,b+1/2)$ throughout the triangle, up to a null set. Sample the whole torus at $((i+u)/48,(j+v)/48)$, $0\le i,j<48$, with common phase $(u,v)\in(0,1)^2$. Discard **all** old points lying over the change window. Keep the old exterior points of $T_{1/240}$, and test each individual mixed position over the window against this exterior alone. Every such addition contains a finite inadmissible core.

**PROVED ON PAPER.** For $\varepsilon=1/240$, exterior memberships are constant in the eight open chambers cut out by

$$u+v\in\{1/5,1,6/5\},\qquad 2u+v\in\{1/5,6/5,11/5\}.$$

Indeed the polygon axes meet the unit phase square on its boundary, and every other facet is a level set of $u+v$ or $2u+v$. Multiplying the displaced levels by 48 gives fractional part $1/5$. The change window also has only axis and integer-sum boundaries. Checking one rational representative per chamber therefore covers almost every phase. The baseline exterior increases as $\varepsilon$ decreases, so the same cores work for all $0<\varepsilon\le1/240$. An exterior null-set discrepancy meets no sample position for almost every phase by translation invariance.

**COMPUTED.** The certificate supplies 288 core masks. The independent referee dissects the phase square by a vertical line sweep, checks every core point against the published polygons or the single queried point, and verifies directly modulo 48 that every occupied doubling class contains a midpoint of a pair of distinct core endpoints. A maximum-height class contradicts its own midpoint row. The marker for coordinate $(i,j)$ in each hex mask is bit $48i+j$. [Certificate](../work/phase3_patch_triangle.json) · [Standalone referee](../work/phase3_patch_triangle_referee.py) · [Generator](../work/phase3_patch_triangle.py)

**PROVED ON PAPER.** All possible remaining changes are therefore at the low-low and high-high lifts. Both lie on the same diagonal circle $x+y=t\pmod1$, with $t=a+b<1/8$. For every $0<t<1/8$, the published set on that circle is precisely $x\in[1/2,1)$, apart from endpoint conventions, because $x+y=t+1$ there. The other branch $x+y=t$ has no points in the published set. Its slice measure is exactly $1/2$. Each diagonal restriction of $S$ inherits admissibility under the affine parametrization $x\mapsto(x,t-x)$. C1 bounds its measure by $1/2$ for almost every $t$. On the other diagonal slices $S$ and $T_\varepsilon$ agree up to null sets. The shear $(x,y)\mapsto(x,x+y)$ preserves Haar measure. Integrating proves the claimed area comparison. This argument permits positive areas to switch between low-low and high-high within the triangle.

**PROVED ON PAPER — further obstruction when the exterior order is fixed.** Now confine all membership changes to the four lifts of the smaller rectangle $R=(1/24,1/12)\times(0,1/24)$, write $s=a+b$, $r=1/24$, $t=1/48$, and $A=(a+1/2,b+1/2)$. If the height on the unchanged exterior retains the relative order of the published height $H=K(x+y)^2+6(x\bmod 1/2)^2$, $K=24/\varepsilon^2$, only $A$ can be present over $(a,b)\in R$. To see this, the fixed exterior points $B,C=A\pm(r,-r)$ are distinct endpoints with *every* lift $P$ of $(a,b)$ a modular midpoint. Thus $h(P)<\max(h(B),h(C))$. For each of the three other possible $P$, the following exterior points $Y,Z$ would put $Y$ at the midpoint of $P,Z$:

| $P$ | $Z$ | $Y$ |
|---|---|---|
| $(a,b)$ | $(1-a-2t,2a+b+2t)$ | $(1-t,s+t)$ |
| $(a+1/2,b)$ | $(3/8,4/5)$ | $((a+1/2+3/8)/2,(b+4/5)/2+1/2)$ |
| $(a,b+1/2)$ | $(7/8,3/10)$ | $((a+7/8)/2,(b+1/2+3/10)/2+1/2)$ |

**PROVED ON PAPER.** In the first row all of $B,C,Y,Z$ have sum $1+s$ and lie in the first published polygon. The folded first coordinate of $Y$ is $1/2-t$, larger than each of $a\pm r$ and $1/2-a-2t$. In the last two rows $Z$ lies in the third and second polygons, respectively. In each case $Y$ lies in the third. Its coordinate sum is $107/80+s/2>4/3$, versus $1+s<9/8$ for $B,C$ and $47/40$ for $Z$. The primary term therefore dominates any possible secondary difference for $K\ge24$. All four points are outside $\pi^{-1}(R)$, as seen on their folded first coordinates. In all three rows $H(Y)>\max(H(B),H(C),H(Z))$. Preserving those exterior comparisons contradicts the required $h(Y)<\max(h(P),h(Z))$. Consequently a successful formation of any previously empty lift there would require reversing at least one of the displayed exterior comparisons. The triangle area theorem above works with fully free exterior order.

**COMPUTED — reproduction.** The independent referee needs only Python's standard library and the JSON file. From the research folder run

~~~sh
python work/phase3_patch_triangle_referee.py work/phase3_patch_triangle.json
~~~

The expected output reports eight open phase chambers and 288 obstructed targets. The area conclusion then follows by the diagonal integration proved above.
