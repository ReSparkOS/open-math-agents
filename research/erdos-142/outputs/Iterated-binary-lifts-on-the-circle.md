# Infinitely many strict decreases of normalized circle progression mass

**PROVED ON PAPER.** Write \(\mu(A)\) for circle length, \(\Lambda(A)\) for the Haar probability of \(y-t,y,y+t\in A\), and \(R(A)=\Lambda(A)/\mu(A)^3\). Start with cells \(0,9,13,14,22\) of the 24-cell circle grid. At each step, split each connected interval in half. Lift its left half by \(v\mapsto v/2\) and its right half by \(v\mapsto(v+1)/2\). Each step keeps exactly one lift of every previously occupied point. For every \(j\ge0\) the resulting union \(A_j\) satisfies
\[
  \mu(A_j)=\frac5{24\cdot2^j},\qquad
  R(A_j)=\frac{84}{125}+\frac{12}{125\cdot2^j}.
\]
Thus the normalized mass decreases strictly at every step to \(84/125\). The construction has \(\Lambda(A_j)\) of order \(\mu(A_j)^3\); the improvement is a constant factor.

## The exact recurrence

**PROVED ON PAPER.** Number the half-open pixels \([i/q,(i+1)/q)\) starting at zero. In the initial grid the connected intervals have pixel lengths \(1,1,2,1\). At every lift an interval of length \(w\) starting at \(r\) gives two intervals of the same pixel length \(w\) on the grid of side \(4q\), starting at \(2r\) and \(2r+w+2q\). Distinct components have separated closures and are contained in ordinary coordinate intervals; their lifted children also have positive gaps. All statements about endpoint pairs and midpoints can ignore boundaries of measure zero.

Given independent uniform endpoints in marked cells \(i,k\), label their local coordinates \(u,v\in[0,1)\). The two circle midpoint branches are fair. The four equally weighted possible middle cells are \(\lfloor(i+k+eq+d)/2\rfloor\bmod q\), where \(e,d\in\{0,1\}\) and \(d=\lfloor u+v\rfloor\). Thus each occupied ordered branch contributes one unit to \(4q^2\Lambda\). At the 24-cell seed these weights give 16 units. Of these, 14 come from triples wholly within one interval, and two from the ordered triples of cells \((9,0,14)\) and \((14,0,9)\). This base case takes just 25 endpoint pairs. [Two independent finite counts](../work/phase20_component_recursion.py)

Suppose the only triple using distinct components, up to reversal, uses a single-cell endpoint \(x\), the single-cell middle \(0\), and the final pixel \(z=q-1-x\) of a two-cell component. Write the endpoints as \((x+u)/q,(z+v)/q\). Their modular midpoint in the zero cell exists precisely on \(u+v\ge1\); there it is \((u+v-1)/(2q)\). The other midpoint is a half-period away. The cell containing \(z\) is entirely in the right half of its component, so it always takes tag 1. To see this middle after lifting, the endpoint at \(x\) must take tag 0: the sum of the two tags must be odd for the projected midpoint to equal the half-period branch near zero. This further requires \(u<1/2\), and hence \(v>1/2\). The projected middle remains in the left half of the zero cell. In the finer endpoint cells the new local coordinates are \(u'=2u\) and \(v'=2v-1\); the condition is again \(u'+v'\ge1\). The child cross-component triple therefore occupies exactly one branch for each ordering and has indices \((2x,0,2z+1+2q)\). Its last index is \(4q-1-2x\), again the last pixel of a two-cell component.

Every upstairs progression projects by doubling to a downstairs progression. If the projected triple is internal to a single component, its projected middle is the ordinary average of the endpoints: all components have length less than \(1/2\). The endpoints must therefore take the same tag. Their average is in their common half of the parent, and its selected lift lies in the same child interval. This rules out further cross-component triples.

At level \(j\) the grid has side \(q_j=24\cdot4^j\), the number of selected cells is \(k_j=5\cdot2^j\), and the distinguished endpoints are \(9\cdot2^j\) and \(q_j-1-9\cdot2^j\). An interval of length \(w/q_j\) contributes \((w/q_j)^2/2\) internally, as exactly one of the two equally likely endpoint midpoints is in the interval. There are \(2^j\) copies of the original four component lengths. Adding the two cross units gives \(4q_j^2\Lambda(A_j)=14\cdot2^j+2\). Division by \((k_j/q_j)^3\) yields the formula. The internal contribution alone fixes the limit \(84/125\).

**COMPUTED.** Independent endpoint and midpoint–step enumeration agree through grid side 393,216, including the complete list of cross-component branches at each level. [Explicit generator and checks](../work/phase20_component_recursion.py) · [Transcript](../work/phase20_component_recursion.log)

## How the seed and rule were tested

**COMPUTED.** With five occupied cells, two successive binary lifts attain the unrestricted minima among all circle pixel unions of the same cardinality on grids 6, 12 and 24. Their masks in increasing-index bit order are \(\mathtt{0x1f},\mathtt{0x607},\mathtt{0x406201}\), with ratios \(123/125,108/125,96/125\). Keeping exactly five cells on the next grid, of size 48, forces \(R\ge24/25\) by the individual cells' internal masses. Subdivision permits the strict decreases above. A second exhaustive comparison uses three subcells per initial cell: the best lift to side 144 among all \(2^{15}\) assignments gives \(272/375\); subdividing those cells in two and lifting gives \(268/375\). These optimization claims concern the given inputs. [Unrestricted minima](../work/phase20_binary_lifts.log) · [Exhaustive checker](../work/phase20_binary_lifts.py) · [Refined lift checker](../work/phase20_refined_lifts.py) · [Refined transcript](../work/phase20_refined_lifts.log)

**PROVED ON PAPER.** With \(m\) even, an occupancy mask \(A\) of \(k\) cells, and independent fair bits chosen once per occupied cell, let \(\ell\) count the occupied cells with unoccupied antipodal cell. Then
\[
 \mathbb E R(\mathrm{lift}(A))=R(A)+\frac{m\ell}{2k^3}.
\]
For endpoints from distinct cells the fair tag parity gives the old normalized expectation. For endpoints in the same cell the tags agree, so the projected middle always takes the ordinary branch and remains in that cell. Compared to the fair choice this adds one half per unit of same-cell endpoint area when its antipodal cell is missing. Each such pixel has endpoint square of area \(1/m^2\), and normalizing by \((k/m)^3\) gives the formula. The unrestricted checker tests the identity exactly on every base mask used in its search.
