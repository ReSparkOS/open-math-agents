# A fixed integer cap with exactly balanced carry words at every translation

**PROVED ON PAPER.** Let $A\subset[0,N)$ be an integer cap of size $n$ with $W$ unordered occupied lower-rounded midpoint pairs. Let $B=2^{k+1}$, $k\ge0$. There is one finite integer cap $E$ with exactly $2B^2W$ such pairs. At widths $2,4,\dots,B$, for **every** common translation of the nested partition, each of the $B$ possible exact/inexact words of length $k+1$ occurs exactly $2BW$ times. Each individual ordered input unit row also has exactly $B$ descendants of each word, for every translation.

An exact quotient row in this construction is a proper three-term progression. In particular, choosing a set of $r$ levels after seeing $E$ and its hierarchy still leaves exactly $2^{-r}$ of all rows exact on every chosen level. The statement about adaptive choices fixes one set of levels globally; individual rows may have their own choices of successful levels.

For a parameter $S=\exp(O(\sqrt{\log(2B)}))$, the construction has $O(nBS)$ points, has at least $nB$ points, and lies in an interval of length $NB\exp(O(\sqrt{\log(2B)}))$. Its density and normalized rounded-row count each cost at most $\exp(O(\sqrt{\log(2B)}))$ relative to the input. For any $k=o(\log N)$ both losses are $\exp(o(\sqrt{\log N}))$ and the logarithmic diameter is $(1+o(1))\log N$. This preserves any input Behrend-scale leading coefficients for density and normalized row count. With $k$ a fixed positive multiple of $\log N$, it preserves their square-root-log powers with a possible change in constants. Rich Behrend-scale inputs are supplied by the earlier translated-cap construction. [Independent caps and rich rounded rows](Independent-caps-and-rounded-midpoint-scales.md)

### A cap with one representative in every residue

Take a cyclic cap $C\subset\mathbb Z/B$ of density at least $\exp(-O(\sqrt{\log(2B)}))$, by placing a Behrend cap in $[0,\lfloor B/2\rfloor)$. Independent translates of $C$, in number $\lceil(\log B+1)B/|C|\rceil$, cover every residue with positive probability by a union bound. Assign every residue $a$ to one containing translate. Each color class is a cyclic cap. Give each color a distinct integer label from a cap in $[0,S)$, for example the numbers with ternary digits 0 and 1 using sufficiently many digits. Its required range is polynomial in the number of colors and hence satisfies the displayed bound for $S$. [Behrend-type cap size](https://arxiv.org/abs/2406.12290)

For $0\le a<B$ put $f(a)=a+3B\ell(a)$, where $\ell(a)$ is its color label. This list is an integer cap, is a transversal modulo $B$, and fits in $[0,3BS)$. Indeed an ordinary midpoint equality forces the low residual $a+c-2b$ to be divisible by $3B$ although its magnitude is less than $2B$. It vanishes, the label residual vanishes, the cap of labels forces equal colors, and within this cyclic cap the three residues coincide.

### Correct every modular carry once

Put $D=2N+4$ and $J=16B(S+1)$. For every integer $j$ in $[-6S,6S]$ form one block with the three charts
\[
\begin{split}
 &33(Jx+f(a)),\\
 &33(J(y+D)+f(b))+4,\\
 &33(J(z-1+2D)+f(c)-jB)+9,
\end{split}
\]
where $x,y,z$ independently run through $A$ and $a,b,c$ through $[0,B)$. Each chart contains $nB$ distinct sites. Their positions follow the order of the displayed charts.

The tags $0,4,9\bmod33$ admit a zero-defect triple only with all tags equal. Inside a chart, the $f$-residual has magnitude below $J$, so both the $A$ and the $f$ rows must be ordinary progressions. Both are constant. A unit-defect row must use tags 0 and 9 at the endpoints and 4 at the middle. Its remaining equation is
\[
 J(x+z-2y-1)+f(a)+f(c)-2f(b)-jB=0 .
\]
The part outside the $J$ multiple has magnitude below $12BS<J$. Thus the input is precisely an ordered original unit row. Conversely for each such row and every $(a,b)\bmod B$, the residue $c=2b-a\bmod B$ is uniquely determined. Exactly one block contributes, with $j=(f(a)+f(c)-2f(b))/B$. Its magnitude is below $6S$.

Put all blocks into the same ordinary cap by translating block $j$ by $H c_j$, with $H=1024J(N+1)$, and take the distinct $c_j$ from a ternary 0/1 cap of size $12S+1$ and polynomial diameter in $S$. Before translating, every block lies in $[0,H/2-1)$. A zero or unit residual therefore forces the high indices to form a genuine progression, so all three sites come from the same block. The union has exactly $3nB(12S+1)$ sites and the claimed diameter. Every original ordered row has precisely $B^2$ distinct descendant pairs, and these are all the actual rounded rows. The low charts are widely separated, giving endpoint gaps above $B$.

### The exact word frequencies

For one original row, write $d$ for the distance of a descendant's left endpoint from its middle, and $u$ for its middle coordinate after translating by any fixed $t$. The construction gives the residue identities
\[
         d=33(b-a)+4\bmod B,\qquad u=33b+4+t\bmod B ,
\]
since $H,J$ are multiples of $B$ and the middle chart receives no correction by $jB$. These give every pair $(d,u)\bmod B$ exactly once. This statement is deterministic and holds for each $t$.

It suffices to count the carry words of rows $u-d,u,u+d+1$ when both residues are uniform and independent. At unit width the defect is one. After the first floor division by two the endpoint parities are opposite, so the middle parity makes the new defect zero with probability $1/2$. Given both residues modulo $2^j$, their next two bits are independent and fair. A current nonzero defect implies opposite endpoint parities at the next division, so the random next middle bit makes the next defect zero with probability $1/2$. This remains true conditional on the next gap bit. If the current defect is zero, the next quotient is exact precisely when the current gap is even. Its parity is determined by the fresh next gap bit, regardless of the next middle bit. Thus each next indicator is conditionally fair given all lower bits. All $k+1$ indicators are jointly independent, proving the word counts. [Nested-bin return calculation](Carry-words-of-rounded-rows-in-nested-intervals.md)

The mathematical obstruction is narrow. In these actual caps no translated hierarchy can select an exceptional empirical distribution of the carry words alone. The occupied sites, cap fibres and relationships between different rows may still distinguish them and support an upper bound.

**COMPUTED.** A standard-library referee reconstructs the sets, checks their modular coloring, exact correction blocks and the counts for every offset. At $B=2,4$ it exhausts every endpoint pair of the entire integer set. At $B=8$ it verifies every pair within every block and checks the separating inequality and progression-free block indices. The latter cap has 11,712 sites and 1,280 actual rounded rows. Exactly 160 rows realize each of its eight words, separately for each of the eight offsets. [Exact verifier](../work/phase41_window_balanced.py) · [Transcript](../work/phase41_window_balanced.log)

