# Sparse first increments from equal integer fibres

**PROVED ON PAPER.** There is an infinite family of integer progression-free sets \(A\subseteq[0,qL)\) whose \(q\) residue classes all have precisely the same density \(\delta>0\). Write \(t=\lfloor\delta^2\sqrt L/4000\rfloor\). Both \(t\) and \(q\delta^4\) tend to infinity. For **every** fine progression \(P\subseteq[0,L)\) of length between \(t\) and \(2t\) and step at most \(\lceil\sqrt L\rceil\), the coarse residues \(i\) for which \(A\) meets \(i+qP\) contain no nonconstant three-term progression even modulo \(q\). This holds in particular for the subset of rows with any positive density gain.

**PROVED ON PAPER.** One such common fine progression has length \(p\), where \(p\) is a growing prime and \(t\in\{p-1,p\}\). On its supporting set \(R\) of coarse rows, every row has density \(\beta\ge16\delta\), with \(|R|\ge q\delta^4/48000000\). Under the natural parametrization of the common progression, these row sets form exactly the uniform affine orbit of a progression-free \(B\subset\mathbb F_p\), with equal multiplicities. One may choose \(\beta=|B|/p\gg p^{-1/32}\). Thus \(\beta^9\sqrt p\to\infty\). This realizes the affine-orbit obstruction inside an actual first increment from equal fibres. [Simultaneous increment theorem](Simultaneous-increments-in-integer-fibres.md) · [Relative second-step obstruction](Obstruction-to-repeating-a-synchronized-increment.md)

## Coarse residue colors

**PROVED ON PAPER.** For a sufficiently large odd prime \(p\), take \(q=p^{64}\). Expand \(i\in[0,q)\) into 64 base-\(p\) digits. Color it by the lower or upper half of each digit and the sum of their squares. The halves are \([0,(p-1)/2]\) and \([(p+1)/2,p-1]\). There are at most \(m_0=2^{64}(64(p-1)^2+1)\) colors.

Every color is progression-free modulo \(q\). For three members with \(i+k=2j\bmod q\), the lowest digit difference lies in \([-(p-1),p-1]\) and is divisible by \(p\), so it is zero. Divide by \(p\) and repeat through all digits. The middle digit vector is now the ordinary midpoint of two vectors of the same squared norm as itself. Strict convexity forces all three to agree.

From a largest color choose exactly

\[
       r=p(p-1)\left(\left\lfloor\frac{q}{m_0p(p-1)}\right\rfloor-p\right)
\]

members as the class \(R\), splitting off all remainders together as one color. Require the number retained in each bucket \(i\bmod p\) to be a multiple of \(p(p-1)\). Rounding each bucket's size down to a multiple of \(p(p-1)\) loses fewer than \(p^2(p-1)\) sites in total, so the indicated \(r\) can be obtained by removing any further whole multiples. Thus \(r\gg p^{62}\), the total count is at most \(m_0+1\), and every class remains progression-free. Label the resulting classes by distinct integers from the first \(s=\lceil\log_2(m_0+1)\rceil\) ternary digits taking only the values 0 and 1. These codes contain no nonconstant ordinary three-term progression, by the same lowest-digit argument. Use label zero for \(R\), let \(c_i\) denote each residue's label, and set \(H=3^s\). Then \(c_i<H\) and \(H\ll p^4\).

## An affine orbit on the first fine packet

**PROVED ON PAPER.** For any integers \(d,m\ge 2\), among vectors with \(d\) digits in \([0,m)\) one squared-norm class has at least \(\lceil m^d/(d(m-1)^2+1)\rceil\) members. In base \(2m\) it is an ordinary progression-free set in \([0,(2m)^d)\), as digit sums cannot carry and equality in midpoint convexity forces all digits equal.

Use \(d=32,m=p\) to construct \(Y\subset[0,W_0)\), \(W_0=(2p)^{32}\), retaining exactly that guaranteed number of members in the class. **Translate by minus its minimum**, so \(0\in Y\). In particular \(p^{30}/32\le |Y|\le p^{32}\). For the inner set use \(d=64\) and \(m=\lfloor (p/2)^{1/64}/2\rfloor\). Retain exactly the guaranteed number as \(B\). It lies in \([0,p/2)\), so it is also progression-free modulo \(p\). For large \(p\),

\[
       |B|\ \ge\ m^{62}/64\ \gg\ p^{31/32}.
\]

Put \(W=2p W_0\). Assign each \(i\in R\) an invertible affine map \(g_i\) of \(\mathbb F_p\), with every map used equally often within each nonempty coarse residue bucket modulo \(p\). Thus every map occurs \(r/[p(p-1)]\) times overall. Precomposing the row tests by arbitrary affine changes of the fine coordinate that depend only on \(i\bmod p\) preserves the full-orbit counts in each bucket. This includes shears by a fixed multiple of the coarse index. In all other rows use the identity. Use representatives \(x\in[0,p)\) of \(g_iB\) in the fine row

\[
 F_i=\{\,8Wc_i+2(2py+x):y\in Y,\ x\in g_iB\,\}.
\]

Each \(F_i\) has exactly \(K=|Y||B|\) points, all even and all in \([8Wc_i,8Wc_i+2W)\). Define \(A=\{i+qu:i\in[0,q),\,u\in F_i\}\).

**PROVED ON PAPER.** In an integer three-term progression in \(A\), the coarse difference \(i+k-2j\) is a multiple of \(q\) with magnitude less than \(2q\). The three fine coordinates are even, excluding \(\pm q\). Thus both coarse and fine differences are zero. Since each fine coordinate lies within \(2W\) of its band's start, the gap of \(8W\) between starts forces \(c_i+c_k=2c_j\). Progression-freeness of the code forces the three colors equal. The coarse color is progression-free, so the three residues agree. Within that row, reduction modulo \(p\) after removing the common even offset forces the three \(x\)'s equal because \(g_i B\) is a cap. The three outer digits \(y\) then agree because \(Y\) is progression-free. This proves that \(A\) is free of nonconstant integer progressions.

## Matching the actual increment scale

**PROVED ON PAPER.** Start with \(L_0=8WH\), which contains all rows. Pad the end of every row with empty sites, taking the common length

\[
        L=\left\lceil\left(\frac{K^2}{4000p}\right)^{2/3}\right\rceil .
\]

This only adds space for all sufficiently large \(p\). Indeed \(L_0\ll p^{37}\), \(p^{30}/32\le K\le p^{33}\), and
\[
       p^{118/3}\ll L\ll p^{130/3}.
\]
The unrounded length gives \(K^2/(4000L^{3/2})=p\). Rounding up decreases the value by at most \(2p/L\), using \((1-1/L)^{3/2}\ge1-2/L\). Consequently \(t\in\{p-1,p\}\). The initial row density is \(\delta=K/L\asymp p^{2/3}K^{-1/3}\), so
\[
        p^{-31/3}\ll\delta\ll p^{-28/3},
        \qquad q\delta^4\gg p^{68/3}.
\]
The upper bound on \(\delta\) and \(r\gg p^{62}\) give \(r\ge q\delta^4/48000000\) for all sufficiently large primes.

Every allowed fine chunk has diameter at most
\[
       2t\lceil\sqrt L\rceil
          \le \frac{\delta^2L}{1000}
          =\frac{K^2}{1000L}\le\frac{W}{8000H}.
\]
Distinct nonempty bands are separated by at least \(6W\). Hence any such chunk meets at most one color, proving the universal assertion about all first-step supports. For the particular progression \(P=\{0,2,\ldots,2(p-1)\}\), the rows it meets are exactly \(R\), and their restrictions are exactly the indicated \(g_i B\). Here \(0\in Y\) ensures the packet is present and the spacing \(2p\) of outer digits excludes all other packets. Its density \(\beta=|B|/p\) satisfies \(\delta\le\beta/16\), since \(L\ge8WH=16pW_0H\) and \(|Y|\le W_0\). Its length is in \([t,2t]\). It can serve as the very first chunk of the even residue class in the step-two partition: both the unpartitioned remainder of that class and the entire odd class have length at least \(t\). Each can be partitioned into lengths \(t\) to \(2t\).

**PROVED ON PAPER.** This step is available to the Fourier extraction as well. Choose an auxiliary prime \(s>2L\) and frequency \(\chi=(s-1)/2\). At every even fine index \(u\), its Fourier phase is \(\exp(\pm\pi i u/s)\), up to the Fourier sign convention. Across a single occupied band of width \(2W\) these phases lie in an arc of length at most \(2\pi W/s\le\pi/8\). Their sum has modulus at least \(K\cos(\pi/8)>K/2\). The full-interval geometric sum at \(\chi\) has modulus at most 2, so balancing costs at most \(2\delta\). This exceeds the common-frequency threshold \(L\delta^2/120\) in every row for large \(L\). The Dirichlet choice of step two is valid since \(\|2\chi/s\|=1/s\le1/\lceil\sqrt L\rceil\). This gives one admissible frequency, step and chunk selection. The all-chunks assertion also applies to any other eligible selection.

## Exact checks and scope

**COMPUTED.** For the two primes \(2^{521}-1\) and \(2^{9689}-1\), integer verification gives \(t=p-1\) exactly. For the second, \(\lfloor\log_2(q\delta^4)\rfloor=245988\), \(\lfloor\log_2 r\rfloor=600647\), and \(\beta^9\sqrt p\ge2^{100}\). The check uses the exact prescribed sphere cardinalities and verifies the two primes by the Lucas–Lehmer test. It checks the sizes and inequalities symbolically in integers without enumerating the astronomical sets. A separate toy of 972 actual integers in 243 equal rows checks every endpoint pair for progressions, the 20 selected rows, and every point and pair incidence in their affine orbit. The toy tests the construction below the asymptotic length threshold. [Exact referee](../work/phase14_sparse_first_output.py)

    python work/phase14_sparse_first_output.py

**PROVED ON PAPER.** The obstruction is specific to a common fine chunk and a further coarse progression inside its improved residues. It leaves other density-increment algorithms and the asymptotic upper bound for Erdős #142 open.
