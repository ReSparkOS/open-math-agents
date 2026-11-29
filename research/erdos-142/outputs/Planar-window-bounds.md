# Local continuum optima for the published planar tile

**PROVED ON PAPER + COMPUTED.** Let $T_\varepsilon$ be the set of Definition 4.1 of Elsholtz, Hunter, Proske and Sauermann. Write $B=[0,1/2)^2$ for the quotient by the half-period translations. Choose a base square $W=[a/12,(a+1)/12)\times[b/12,(b+1)/12)$ with $0\le a,b<6$. An admissible measurable competitor may change membership on any measurable subsets of the four lifts of $W$. It agrees with $T_\varepsilon$ off those lifts, up to a null set, and may change its height everywhere. The area cannot exceed $7/24$ for any $\varepsilon>0$ when $(a,b)$ belongs to the following list.

~~~
(0,4)  (1,2)  (1,3)  (1,4)  (2,1)
(2,2)  (2,3)  (2,4)  (3,1)  (3,2)
(3,3)  (4,1)  (4,2)  (4,3)  (4,4)
~~~

**PROVED ON PAPER + COMPUTED.** For $(1,4),(2,2),(3,2),(3,3),(4,2)$ and $0<\varepsilon<1/12$ the maximum is exactly the published tile's original area. Its height supplies attainment. At $\varepsilon\ge1/12$ every one of the 36 windows gives total area at most $53/192<7/24$. This theorem concerns a single window at a time. Outside modifications and simultaneous exchanges can change the optimization.

**PROVED ON PAPER.** For each phase $(u,v)\in(0,1)^2$ take the translated section $((u,v)+\mathbb Z^2)/12\pmod1$. The 144 positions include exactly four that lie over $W$, one for each tag. With exterior membership fixed at its published values, enumerate the sixteen possible masks and let $M(u,v)$ be the greatest admissible section size. The qualitative height on the section has strict midpoint gain whenever the endpoints differ, and nonnegative gain for coincident endpoints. A proposed section is impossible if the groups of points with equal doubles cannot all be peeled by successively removing a group with no surviving distinct endpoints reflecting about it. Conversely, complete removal gives an admissible finite height by descending powers of three. Any continuum competitor therefore has area bounded by $12^{-2}\int_0^1\int_0^1 M(u,v)\,du\,dv$. Null boundaries and a null exceptional exterior affect a null set of phases.

**PROVED ON PAPER.** Put $\delta=12\varepsilon\in(0,1)$. The polygon inequalities in Definition 4.1 show that a section changes only at the edges of the phase square and on
$$u+v=1,\qquad u+v=k+\delta\ (k=0,1),\qquad 2u+v=k+\delta\ (k=0,1,2).$$
No three lines change their intersection order and no pair of moving parallel lines coincides inside this parameter interval. This finite assertion is checked exactly by the generating and verifying programs, respectively through triple-plane intersections and signs at pairwise intersections. In each chamber the polygon sample and the finite optimum are constant. Chamber vertices are affine in $\delta$, so their areas and each integrated upper bound are quadratic. Three rational evaluations determine all coefficients. The generated certificate lists the integrated upper bound and gain polynomial for every window. The independent verifier checks the polynomials at three different parameter values, with a vertical trapezoid sweep and explicit ordinary-coordinate reflections. The unmodified area for this range is
$$7/24-7\delta/144+\delta^2/192.$$
The published tiles are nested as $\varepsilon$ increases. For $\delta\ge1$ use the limiting value at one plus the total area $4/144$ of the four freely mutable squares. This gives $53/192$.

**COMPUTED.** At $\varepsilon=1/10000$, the largest upper bound among the fifteen excluded windows is $116649999/400000000$, below $7/24$ by $50003/1200000000$. The remaining 21 positions pass this one necessary test. The program establishes upper bounds for them, without constructing any improvement there.

**COMPUTED.** The limiting tile at $\varepsilon=0$ is used only for section experiments. Of the aligned single windows of side $1/q$ for $q=12,24,36,48$, the numbers whose integrated section bound permits zero extra area are respectively 15/36, 104/144, 262/324 and 493/576. The physical windows get smaller across these four experiments. These counts do not prove any limit theorem.

**Reproduce.** All scripts use Python's standard library. From the research directory.

~~~sh
python work/phase3_orbit_family.py work/phase3_orbit_family.json
python work/phase3_orbit_referee.py --family work/phase3_orbit_family.json
python work/phase3_orbit_local.py 12 work/phase3_orbit_q12e.json --epsilon 1/10000
python work/phase3_orbit_referee.py work/phase3_orbit_q12e.json
~~~

[Published construction, Definition 4.1](https://arxiv.org/html/2406.12290v1#S4) · [Quadratic certificates](../work/phase3_orbit_family.json) · [Independent program](../work/phase3_orbit_referee.py)
