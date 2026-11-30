# When reduction modulo a prime controls unit second differences

For \(f:\{0,\ldots,m-1\}\to\mathbb Z\), let \(K_f\) count \((j,d)\) with \(d>0\), \(j-d,j+d\) in the index interval, and \(f(j-d)+f(j+d)-2f(j)=1\).

**PROVED ON PAPER.** Suppose at least \(1-\eta\) of the graph points reduce modulo an odd prime \(p\) to an absolutely irreducible nonlinear plane curve of degree \(D<p\), \(D\ge2\). Then
\[
             K_f\le \eta m^2+(D^2+1)m\lceil m/p\rceil.       \tag{1}
\]
The middle of a counted row may be off the curve. In particular, at \(p\asymp m\) and \(\eta=0\), fixed degree gives \(O_D(m)\) unit differences even for arbitrarily large integer heights. The argument also applies to reducible curves. Its precise exceptional configuration consists of parallel lines whose intercepts themselves have unit second difference, with repetitions allowed. On that configuration the full unrestricted problem can be encoded.

## Reflecting one endpoint through the shifted middle

**PROVED ON PAPER.** In \(\mathbb F_p^2\) put \(e=(0,1)\) and write \(M=(j,f(j))\) modulo \(p\). The two endpoints \(P,R\) of a unit row satisfy \(R=2M+e-P\). If both are on the curve \(C\), then \(P\in C\cap(2M+e-C)\). Distinct absolutely irreducible curves of degree \(D\) meet in at most \(D^2\) points over the algebraic closure, by Bézout's theorem. Hence there are at most \(D^2\) possible left index residues for this middle, unless the reflection maps \(C\) onto itself. [Milne, Theorem 1.18](https://www.jmilne.org/math/Books/ectext6.pdf)

There is at most one such \(M\), even over the algebraic closure. Two distinct reflections taking the same nonlinear component to a fixed component would compose to a nonzero translation preserving that component. In linear coordinates taking the translation to \((s,t)\mapsto(s+1,t)\), an irreducible defining polynomial obeys \(F(s+1,t)=cF(s,t)\) for some nonzero constant \(c\). The leading homogeneous parts give \(c=1\). If \(F\) has positive degree \(u<p\) in \(s\), then the coefficient of \(s^{u-1}\) in the difference is \(u\) times its nonzero leading coefficient, a contradiction. Hence \(F\) depends only on \(t\), and absolute irreducibility makes it linear. This proves uniqueness. At most \(\lceil m/p\rceil\) physical middles have the exceptional horizontal residue. At a generic middle, each allowable left index residue occurs at most \(\lceil m/p\rceil\) times. Finally an exceptional integer site belongs to at most \(m\) rows as an endpoint. These counts prove (1).

## The exact obstruction among components

**PROVED ON PAPER.** Let \(C\) now be the zero set of a nonzero plane polynomial over \(\mathbb F_p\), with reduced total degree \(1\le D<p\). Call a triple of its \(\mathbb F_p\)-defined nonvertical line components compatible if they can be written
\[
   y=a x+b_-,\qquad y=a x+b_0,\qquad y=a x+b_+,
           \qquad b_-+b_+-2b_0=1.
\]
Components need not be distinct. In the absence of a compatible triple, if a common \(1-\eta\) fraction of graph sites is on \(C\), then
\[
        K_f\le 3\eta m^2+B_D m\lceil m/p\rceil,\qquad
                 B_D=D^3+5D^2+3D.                          \tag{2}
\]
This counts any \(f\), including those satisfying the global exclusion of zero second differences.

To prove the estimate, decompose the curve into absolutely irreducible components over \(\overline{\mathbb F}_p\). A component not defined over \(\mathbb F_p\) has all its rational points on its intersection with a distinct Frobenius conjugate. Bézout bounds these exceptional points over all such components by \(\sum_C(\deg C)^2\le D^2\). Put their horizontal coordinates in a set \(V\) together with the horizontal coordinates of rational vertical line components. Thus \(|V|\le D^2+D\). An endpoint with horizontal coordinate in \(V\) allows at most \(2|V|\) possibilities for the left endpoint residue at a given middle.

For each ordered pair of rational nonlinear components, there is at most one shifted middle reflection taking one to the other, by the translation argument above. Mark its horizontal coordinate if rational. There are at most \(D^2\) marked residues from such pairs. A pair of parallel nonvertical lines of common slope \(a\) with intercepts \(b_i,b_j\) coincide under reflection only when the middle belongs to
\[
                 y=a x+(b_i+b_j-1)/2.
\]
This line is not a component by the incompatibility hypothesis, and hence meets \(C\) in at most \(D\) points. Over at most \(D^2\) ordered line pairs this contributes at most \(D^3\) further exceptional middle residues. Include \(V\) among the exceptional middle indices as well.

At all other middle residues, provided that the middle is on \(C\), every relevant pair of nonvertical rational components is distinct under reflection. Their finite intersection sizes sum to at most \(D^2\). Consequently a generic middle has at most \(D^2+2|V|\) possible left index residues for rows on \(C\). There are at most \(D^2+D^3+|V|\) exceptional middle residues. Adding these bounds gives \(B_D\). A row with any of its three sites outside the common good set costs at most \(3\eta m^2\) in total. If all components are nonvertical and absolutely irreducible over the base field, \(V\) is empty and \(D^3+2D^2\) suffices.

**PROVED ON PAPER.** At distinct odd primes \(p\mid Q\) with square-free product \(Q\le m\), suppose a common \(1-\eta\) fraction of sites obeys such an incompatible curve condition at each prime. Then
\[
       \frac{K_f}{m^2}\le 3\eta+
        \left(\frac{Q\lceil m/Q\rceil}{m}\right)^2
              \prod_{p\mid Q}\min(1,B_{D_p}/p).            \tag{3}
\]
For each fixed good middle site, take the product of the local bounds on admissible left indices, using the trivial \(p\) at exceptional middle residues. The permissible sets can depend on the full middle site. The **bounds on their sizes** depend only on its horizontal residue and have average at most \(\min(p,B_{D_p})\) over that residue. The Chinese remainder theorem gives at most \(\lceil m/Q\rceil\) ordinary left indices for each compatible residue tuple. Summing over middles costs at most another \(\lceil m/Q\rceil\) times the sum over complete residue tuples. This proves (3), without independence assumptions on \(f\). If individual failure fractions are given, their sum bounds \(\eta\).

For a single absolutely irreducible nonlinear component at a prime, \(B_{D_p}\) can be replaced in (3) by \(D_p^2+1\), and that prime needs only the two endpoint sites to be good. A polynomial graph \(f(i)=P(i)\pmod p\) on the good sites gives a further useful special case requiring all three sites good. At fixed \(j\), the polynomial \(P(j-d)+P(j+d)-2P(j)-1\) is nonzero because it is \(-1\) at \(d=0\). It has at most \(\deg P\) roots, and if \(\deg P\le1\) there are none. In (3) one can use this root bound directly. For example, a bounded-degree congruence at a prime \(p\asymp m\) tolerating at most \(m\exp[-c\sqrt{\log m}]\) outliers gives the square-root saving.

## Approximate real slopes on noncontiguous sites

**PROVED ON PAPER.** Suppose that all but \(\eta m\) sites can each be assigned to one of \(b\) real affine strips \(|f(i)-a i-c|\le w\), with no condition on the order in which the assignments occur. For \(\Delta>0\), let \(M_\Delta\) be the maximum number of assigned sites whose slopes lie in one interval of length \(2\Delta\). Then
\[
         K_f\le 3\eta m^2+3mb^2(1+4w/\Delta)+mM_\Delta/2.       \tag{4}
\]
In fact the last term is necessary only for those rows for which all three slopes differ by less than \(\Delta\). Their assigned intercepts necessarily satisfy
\[
               |c_-+c_+-2c_0-1|\le4w+2m\Delta .
\]
If no such near-compatible triples of fitted lines exist, the last term may be omitted.

For a row containing two slopes whose difference is at least \(\Delta\), fix the third site as anchor and the two moving strip labels. With the middle anchored, the fitted residual is affine in \(d\), with slope \(a_+-a_-\); the unknown endpoint errors total at most \(2w\) in absolute value. Thus all successful \(d\) lie in an interval of length at most \(4w/\Delta\). With an endpoint anchored the absolute slope is twice the difference of the two moving slopes and the error is at most \(3w\), giving length at most \(3w/\Delta\). There are at most \(3mb^2\) choices of anchor and moving labels. For the remaining rows the slopes of the two endpoints differ by less than \(\Delta\), so for each endpoint at most \(M_\Delta\) sites can be paired with it. Every unordered endpoint pair determines at most one middle. The intercept condition follows by subtracting the middle slope times the exact index identity. This proves (4). Unlike (2), it has no degree or primality parameter.

## Why a compatible triple escapes

**PROVED ON PAPER.** Conversely fix one or more distinct primes at which a compatible triple of rational lines is available. At every \(n\) there exists a length-\(12n\) sequence with all zero second differences excluded and at least \(3T(n)/64\) unit differences whose **entire** graph at each chosen prime lies on its three prescribed lines. Here \(T(n)\) is the unrestricted three-cap addition extremum. In particular two horizontal lines \(y=0,1\) suffice for all chosen primes simultaneously, regardless of how large their product is.

Choose balanced integer caps \(X_i,Y_j,Z_k\) and their cyclic indexing as in the [scalar reduction](Unit-second-differences-on-an-integer-graph.md). At least \(3T(n)/64\) genuine rows have the same winding \(r\in\{0,n\}\) and satisfy \(i+j=k+r\). Let \(q\) be the product of the primes. Choose a further prime \(l\ge11\) coprime to \(q\). Lift the prescribed slopes simultaneously to an integer \(a\). Choose integers \(c_-,c_0\) reducing to the specified two intercepts at every chosen prime, and to \(0,1\), respectively, modulo \(l\). Put \(c_+=2c_0-c_-+1\). This has each required third intercept and reduces to 3 modulo \(l\).

Choose a positive multiple \(B\) of \(ql\). Before the final shear, put the heights \(2BX_i+c_-,\,BZ_k+c_0,\,2BY_j+c_+\) at the respective indices \(2i,\,5n+k,\,10n+2j-2r\). The three occupied ranges are disjoint. The tags \(0,1,3\pmod l\) force any zero midpoint between these heights to stay in one role, where the values form a cap. Fill every vacant position with a fresh integer congruent to \(c_-\pmod q\), avoiding all values that would introduce a repeated height or a progression. There are finitely many excluded choices at each step. Now set \(f(s)\) equal to that height plus \(a s\). Shearing preserves all index second differences. The designated rows have second difference \(c_-+c_+-2c_0=1\); every output index is on its prescribed line and all filler indices are on the first line. Thus a compatible triple is genuinely sufficient to retain the difficulty of the unrestricted problem. Estimates (1)–(3) require an actual modular description of the given data; the existence of an incompatible low-degree description for arbitrary near-extremizers is open.

**COMPUTED.** The standard-library referee compares plane-curve intersections with the stated locus of exceptional middles for finite examples, checks the bound on multiple simultaneous polynomial congruences, and replays the two-line encoding against every spacing of a completed integer sequence. Across 64 noncontiguous real-strip assignments it also checks 450 separated-slope and 1,182 clustered-slope unit rows, including the allowable interval of steps for each fixed anchor and strip pair. [Exact checker](../work/phase45_slope.py) · [Transcript](../work/phase45_slope.log)
