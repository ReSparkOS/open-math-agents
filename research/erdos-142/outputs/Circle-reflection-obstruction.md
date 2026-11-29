# Reflection obstruction for measurable circle sections

**PROVED ON PAPER.** Write \(\mathbb T=\mathbb R/\mathbb Z\), with normalized length \(\mu\). Let \(E\subset\mathbb T\) be measurable and of positive measure. Assume every nonempty finite \(P\subset E\) has a point \(p\) which is not the midpoint of any two **distinct** points in \(P\). This is necessary for an EHPS admissible height. A point maximizing the height on \(P\) would contradict any strict midpoint inequality there. No measurability or bound on the height is needed.

There is a point \(p\) in the essential closure of \(E\) such that

\[
\mu\big(E\cap(2p-E)\big)=0.
\]

Consequently, if \(E\subset F\) up to a null set for a measurable footprint \(F\), then

\[
\mu(F\setminus E)\ \ge\ \tfrac12\min_{t\in\mathbb T}\mu\big(F\cap(t-F)\big).
\tag{1}
\]

For \(\mu(E)=1/2\), the reflection \(x\mapsto 2p-x\) exchanges \(E\) and its complement up to null sets. When \(E+1/2=E^c\) almost everywhere, \(E\) itself has a reflection symmetry \(x\mapsto 2p-1/2-x\). The quantitative test (1) can exclude a footprint even when its length is at or below \(1/2\).

**PROVED ON PAPER.** Let \(K\) be the essential closure (every neighborhood has positive intersection measure with \(E\)). It is compact and \(\mu(E\setminus K)=0\). The function \(f(t)=\int 1_E(x)1_E(t-x)\,dx\) is continuous because \(|f(t+s)-f(t)|\le\|1_E(\cdot+s)-1_E\|_1\to0\). If \(f(2p)>0\) for every \(p\in K\), compactness gives a uniform lower bound \(c>0\) on those values. Choose \(0<\eta<\min(c/16,\mu(E)/8)\) and approximate \(E\) by a finite union of arcs \(U\) with \(\mu(E\triangle U)<\eta\).

On the grid \(G=\alpha+\{j/q:0\le j<q\}\), choose a phase \(\alpha\) with \(\#(G\cap(E\triangle U))\le2\eta q\) such that \(G\cap(E\setminus K)=\varnothing\). Such phases exist for each \(q\) by averaging the error count and avoiding finitely many translates of a null set. The discrepancy between the sampled count and \(q\) times the length of an arc is bounded by 2. Thus \(\#(G\cap U)=q\mu(U)+O_U(1)\), so \(P=G\cap E\) is nonempty for large \(q\). The same discrepancy estimate holds uniformly for \(U\cap(t-U)\), which is a union of a bounded number of arcs independently of \(t\). For \(p\in P\subset K\), the measure of \(U\cap(2p-U)\) is at least \(c-2\eta\). Reflection in \(p\) permutes \(G\), so replacing \(U\) by \(E\) removes at most \(4\eta q\) sampled endpoints from this intersection. At least \(q(c-6\eta)-O_U(1)>2\) endpoints remain for sufficiently large \(q\). Only two points on the circle can satisfy \(x=2p-x\), so every \(p\in P\) has a pair of distinct endpoints in \(P\). This is a contradiction.

**PROVED ON PAPER.** At \(t=2p\) obtained above, \(F\cap(t-F)\) is contained, up to a null set, in \((F\setminus E)\cup(t-(F\setminus E))\). This gives (1). When \(\mu(E)=1/2\), \(E\) and \(t-E\) both have length \(1/2\) and are disjoint almost everywhere, giving the reflection assertions. For a planar admissible set, a section parametrized by an affine circle homomorphism with trivial kernel inherits the midpoint condition. The results therefore apply separately on measurable horizontal, vertical, diagonal and other primitive integer-direction sections.

## The coupled exchange at the \(1/6\) boundary

**PROVED ON PAPER.** Fold each coordinate modulo \(1/2\) to \((a,b)\in[0,1/2)^2\). Tags \(00,10,11\) denote lifts by \((0,0),(1/2,0),(1/2,1/2)\), respectively. Fix widths \(0<A,\delta\le1/6\). In the published \(T_\varepsilon\) of EHPS, precisely tag \(11\) occurs over the open triangle \(a+b<1/6\), up to the usual polygon boundary conventions. Consider removing \(11\) and adding both \(00,10\) over

\[
H=\{a<A,\ 0<\tau=1/6-a-b<\delta\}.
\]

Allow arbitrary heights globally, with exterior membership held fixed up to null sets. The full patch and each of its two halves \(H\cap\{a<\tau\}\), \(H\cap\{a>\tau\}\) are inadmissible for every positive \(A,\delta\). The arguments use only sections of the first published polygon, so they apply for every sufficiently small positive \(\varepsilon\) in the published construction. [Published polygon definition](https://arxiv.org/html/2406.12290v1#S4)

**PROVED ON PAPER, full patch.** On the horizontal \(y=1/6-d\), \(0<d<\min(A,\delta,1/6)\), the old section is \(x\in(1/2+d,1)\). Only the first polygon occurs there. Both insertions occur for \(0<a<d\), adding \(2d\) in length and removing nothing on this horizontal. The new length \(1/2+d\) contradicts the circle bound. The same argument excludes any such operation on a nonempty positive-area downset in \((a,\tau)\) contained in the triangle, since a coordinate downset of positive area contains a positive anchored rectangle. Any additional exchanged points can only add on these low horizontals.

**PROVED ON PAPER, half patches.** For the left half \(a<\tau\), take a small positive \(a<A\) and fix the vertical \(x=1/2+a\). Write \(T=\min(\delta,1/6-a)>2a\), possible for a positive interval of \(a\). The original section starts at \(y_0=1/6-a\) and has length \(1/2\). The exchange removes \(y_0+1/2-\tau\) and adds \(y_0-\tau\) for \(a<\tau<T\). In coordinates relative to \(y_0\), the resulting occupied section consists of three arcs

\[
F_{a,T}=(0,1/2-T)\ \cup\ (1/2-a,1/2)\ \cup\ (1-T,1-a).
\tag{2}
\]

For the right half \(a>\tau\), use the diagonal \(x+y=1/6-\tau\pmod1\) with \(\tau>0\) small, \(\tau<\delta\), and \(T=\min(A,1/6-\tau)>2\tau\). The old section is \(x\in(1/2,1)\). For \(\tau<a<T\), remove \(x=1/2+a\) and add \(x=a\). The \(10\) insertions lie on different diagonals. In coordinates \(1-x\pmod 1\), this is (2) with \(a\) in that formula replaced by \(\tau\).

**PROVED ON PAPER.** The three arc lengths in (2) are \(1/2-T,a,T-a\). For \(0<2a<T\le1/6\) they are pairwise distinct. This set has length \(1/2\) and selects exactly one member of almost every antipodal pair. A reflection preserving it up to null sets must permute its three maximal open arcs and hence must fix all three arc midpoints. A circle reflection has only two fixed points. The extremal reflection criterion excludes this section and both half patches. Each choice above ranges over a positive-measure set of slice parameters, so null modifications to the planar exchange cannot evade the conclusion.

**PROVED ON PAPER + COMPUTED.** In fact the exact minimum reflected overlap of (2), for all \(0\le 2a\le T\le1/6\), is

\[
\min_t\mu(F_{a,T}\cap(t-F_{a,T}))=\min(2a,T-2a).
\tag{3}
\]

By (1), an admissible subset must remove at least \(\min(a,T/2-a)\) from this footprint on that section. For example, \(a=1/96,T=1/12\) forces a loss of at least \(1/96\). This is a quantitative deletion requirement when only removals on the section are available.

**PROVED ON PAPER + COMPUTED, certificate for (3).** At fixed parameters the overlap is continuous and affine between consecutive sums of two arc endpoints modulo 1. Its minimum is attained at such a sum. The six arc endpoints in (2) give 18 distinct affine knot functions before reduction modulo 1. Dissect the parameter triangle along every line where two knots coincide modulo 1, including zero, and along \(T=4a\). On each chamber and at each labeled knot the overlap is affine in \((a,T)\). Indeed it is a sum of interval intersection lengths, each a positive part of a difference of a minimum and maximum; every change of their ordering occurs at one of the enumerated endpoint-sum coincidences or an arc's degenerate boundary. Continuity extends the affine formulas to each chamber closure. The certificate checks every knot is at least the proposed right-hand side at every chamber vertex, and that one labeled knot attains it at all vertices of each chamber. It uses exact fractions and finds two triangles with four distinct vertices, requiring 72 knot/vertex evaluations. [Standalone exact certificate](../work/phase3_patch_splice_overlap.py)

## Finite grids and reproduction

**COMPUTED.** With \(\varepsilon=1/10000\), take common translation phase \((1/7,2/11)\) in mesh units, testing **all** widths \(A=w/q,\delta=d/q\) with \(1\le w,d\le q/6\). Run the three shapes independently. Each entry shows the number of obstructed parameter pairs and the greatest attained density gain on that finite grid. Gain counts physical points and is divided by \(q^2\).

| \(q\) | Full | \(a<\tau\) | \(a>\tau\) |
|---:|---:|---:|---:|
| 24 | 12/16, \(1/144\) | 12/16, \(1/576\) | 12/16, 0 |
| 36 | 30/36, \(1/216\) | 30/36, \(1/1296\) | 30/36, 0 |
| 48 | 56/64, \(1/288\) | 56/64, \(1/2304\) | 56/64, 0 |

**COMPUTED.** For the full shape, exactly the cases with depth one mesh layer were feasible for every width. A second phase \((1/100,49/50)\) gave the same full-shape result at all three sizes and also at \(q=12\). For the \(a>\tau\) half, all feasible width/depth pairs on the listed phase select an empty patch. Across 13 settings, the referee checks 394 forbidden cores and 74 explicit integer-height witnesses. The witness generator assigns a height equal to a power of 3 according to the layer in which a class was removed; this supplies a finite feasibility certificate. No asymptotic cap exponent follows from those heights. The continuum obstructions apply without any cap. [Finite certificate](../work/phase3_patch_coupled.json) · [Independent referee](../work/phase3_patch_coupled_referee.py) · [Generator](../work/phase3_patch_coupled.py)

Run both standalone verification programs from the research folder. They use the Python standard library. To regenerate the finite certificate, run the generator with the same JSON path; it imports the companion [orbit implementation](../work/phase3_orbit_local.py).

~~~sh
python work/phase3_patch_splice_overlap.py
python work/phase3_patch_coupled_referee.py work/phase3_patch_coupled.json
~~~

**IDEA.** Test a proposed replacement against the quantitative overlaps of its saturated and nearly saturated affine sections. These exclusions leave other coupled shapes, global redesigns and the unrestricted planar optimum open.
