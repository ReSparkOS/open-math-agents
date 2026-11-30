# Rich addition tables with uniform counts on long skew progressions

**PROVED ON PAPER.** There are three equally large integer caps with many genuine rows \(x+y=z\) for which even independently recentering all three roles and adaptively choosing a common positive stride gives essentially the original row density in every sufficiently long window. The elementary variance argument below reaches lengths \(p^{3/4+\nu}\). A Fourier estimate reaches \(p^{2/3+\nu}\). The assertions concern these longer progressions on inputs of ambient scale \(p\). Shorter progressions and tests using other shapes remain available.

## The statement

Let \(p\) be prime and let \(X,Y,Z\subset\mathbb F_p\) be three \(n\)-element caps. Write \(\alpha=n/p\) and \(\delta=E/p^2\), where \(E\) counts the full modular table \(R=\{(x,y)\in X\times Y:x+y\in Z\}\). Fix \(0<\varepsilon,\kappa<1/10\). There are integer caps \(X',Y'\subset[0,p)\), \(Z'\subset[0,2p)\), each of size \(n\), with the following simultaneous estimates. The constants implicit in \(O(\varepsilon)\) are absolute. For an integer window use a finite arithmetic progression with positive stride; its length is its number of sites.

Choose input windows \(I,J\subset[0,p)\) and output window \(K\subset[0,2p)\) with the same stride, arbitrary starts and lengths between \(L\) and \(2L\). Put

\[
 W=\{(x,y)\in I\times J:x+y\in K\},\qquad V=|W|.
\]

The addition in this definition is ordinary integer addition. If \(V\ge\kappa L^2\), then the number of actual table rows in the windows is

\[
     (1+O(\varepsilon))\,\delta V/2.                       \tag{1}
\]

The same estimate holds with the output unrestricted and \(V=|I||J|\). In the whole table the count is \((1+O(\varepsilon))E/2\). The occupancies of \(I,J,K\) are respectively \((1+O(\varepsilon))\alpha |I|,(1+O(\varepsilon))\alpha |J|,(1+O(\varepsilon))\alpha |K|/2\). These occupancy conclusions hold for the individual progressions independently of the potential volume \(V\). Consequently the fraction among occupied input pairs satisfying the output-window test is

\[
    (1+O(\varepsilon))\frac{E}{2n^2}\frac{V}{|I||J|}.
\]

The length range is uniform over \(L\ge L_0=p/S\). The elementary proof works if \(C_{\varepsilon,\kappa} S^4\le \delta p\), for sufficiently large absolute choices of the displayed dependency. The strengthened proof works if \(S^3 p^{o(1)}=o_{\varepsilon,\kappa}(\delta p)\), where the subpower factor can be bounded by \(C_\gamma p^\gamma\) for every fixed \(\gamma>0\). Both take \(L_0\) sufficiently large depending on \(\varepsilon,\kappa\). In particular, if \(\delta=p^{-o(1)}\), either proof works at its stated power plus any fixed \(\nu>0\). One can also make the relative errors tend to zero sufficiently slowly. The lower bound on \(V\) excludes windows that meet only along a very thin triangle, where a uniform relative error would be a different assertion.

## Exact conversion to integer caps

Apply the same nonzero multiplier \(\lambda\in\mathbb F_p\) to the three roles and add offsets \(u,v,u+v\), respectively. Write the input images as their representatives from \(0\) to \(p-1\). For each representative \(z\) of the output image choose independently between \(z\) and \(z+p\), with equal probabilities. An ordinary progression in any role projects to a modular progression. A constant projection can involve only one chosen site per residue. Hence every role is an integer cap.

For any input pair, an ordinary success is possible exactly when its residues are a modular success. Given a modular success, exactly one of the two possible output lifts agrees with its ordinary sum. This remains true in a specified window after first restricting the input pairs to the deterministic set \(W\), calculated using their ordinary sum. In particular \(K\) can meet both sides of \(p\); no unrecorded wrap term is discarded.

If \(e\) modular rows lie in \(W\), arrange them by their modular output. Output \(z\) controls at most \(2L\) such rows, since it gives at most one partner for each \(x\in I\). If \(a_z,b_z\) counts its two possible windings, the surviving number is the sum of independent variables taking values \(a_z,b_z\), and has mean \(e/2\). The sum of their squared ranges is at most \(2Le\). Hoeffding's inequality gives a failure probability at most \(2\exp[-c\varepsilon^2 e/L]\) for a relative error \(\varepsilon\). Analogously a single output lift contributes zero or one to \(K\). Its conditional expectation is half the count of the reduced image in \(K\), counted with multiplicity if \(K\) includes both representatives of one residue. When its conditional mean is \(\asymp\alpha L\), the relative tail is \(2\exp[-c\varepsilon^2\alpha L]\), by the bounded independent-variable Chernoff inequality. For the whole table use the same row argument with \(L=p\). There are polynomially many windows, even before discretizing them. In both stated regimes one can take the same output lifts for every test: at \(S=O(1)\) or in the general \(3/4\) statement with very small \(\delta p\), the finite bracketing dictionary below also suffices, since \(\delta L_0\gg_{\varepsilon,\kappa}S^3\). Sum the exponential tails at the dyadic lengths, which grow geometrically.

## An elementary variance estimate and the \(3/4\) scale

Choose \(\lambda,u,v\) independently uniformly, with \(\lambda\ne0\). Normalize Fourier coefficients on \(\mathbb F_p^2\) by \(p^{-2}\). For any fixed indicator window \(W\) of density \(\beta=|W|/p^2\), translation orthogonality followed by averaging the multiplier gives

\[
 \operatorname{Var}\left(p^{-2}|(\lambda R+(u,v))\cap W|\right)
  =\frac1{p-1}\sum_{D}
  \left(\sum_{\xi\in D\setminus0}|\widehat R(\xi)|^2\right)
  \left(\sum_{\xi\in D\setminus0}|\widehat W(\xi)|^2\right),           \tag{2}
\]

where \(D\) runs over the one-dimensional frequency subspaces. The mean is \(\delta\beta\). In any direction, the ordinary set \(W\), represented in the input square, has at most \(2L\) sites on each modular affine line. This follows by fixing its first or its second coordinate. One-dimensional Parseval applied to the line counts \(w_t\) gives

\[
 \sum_{\xi\in D}|\widehat W(\xi)|^2=p^{-3}\sum_t w_t^2\le 2L\beta/p .
\]

Thus the relative-error probability is \(O_{\varepsilon,\kappa}(1/(\delta L))\) when \(V\ge\kappa L^2\). For a single role the action of a random multiplier and translation is two-transitive. The usual sampling-without-replacement variance gives the same bound with \(\alpha\) in place of \(\delta\) for a one-dimensional window. On \(K\) use its multiplicity function, bounded by two with total \(|K|\); the variance of its count is at most \(2\alpha |K|\,p/(p-1)\).

Here is the size of a bracketing dictionary, including the third role. Split \(L\) into dyadic scales \(T\le L<2T\) beginning at \(L_0\), so all lengths are between \(T\) and \(4T\). The common stride is at most \(2p/T\) when \(T\ge2\). On every residue chain of that stride use a grid of \(h=\max(1,\lfloor c\varepsilon\kappa T\rfloor)\) visits for possible interval endpoints, also including the exact chain endpoints in each ambient interval. Use discrete half-open intervals. Rounding both ends outwards or inwards changes a progression by at most \(2h\) sites; when \(h=1\) it changes none. For a fixed stride the first input has \(O_{\varepsilon,\kappa}(p/T)\) potential starts across all chains and \(O_{\varepsilon,\kappa}(1)\) local lengths, as does the second. Potentially contributing output windows have one prescribed residue modulo the stride. Their starts on that chain must lie within \(O(T)\) visits of the sum of the two input starts, so their list of grid windows has \(O_{\varepsilon,\kappa}(1)\) members. This argument takes place on the ordinary chains in \([0,2p)\), also at their ends. Rounded input starts only move by \(O(h)\) visits, so one fixed list covers all contributing rounded pairs.

The number of tested triple windows at this scale is \(O_{\varepsilon,\kappa}((p/T)^3)\). For a given role, a changed site affects at most \(O(T)\) potential pairs, by fixing any two roles. The lower and upper bracket therefore differ by \(O(hT)\le \varepsilon\kappa T^2/2\) potential pairs if \(c\) is small enough, or by zero for unit mesh. A window of the claimed volume thus has two comparable-volume brackets. Single-role windows and pairs with unrestricted output require no larger dictionary. Sum the failure probabilities in (2) over this dictionary and over the dyadic scales. The total is

\[
      O_{\varepsilon,\kappa}\left(\frac{S^4}{\delta p}\right).
\]

Bracketing actual counts uses inclusion, so relative estimates pass to the unrounded windows. Adding the output-lift estimates proves (1).

## A Fourier envelope reaching \(2/3\)

This argument takes the supremum over the three offsets and all comparable lengths at each stride before applying a probability bound. Fix a dyadic scale \(T\le L<2T\), and write \(s=p/T\). On \(\mathbb F_p\) set \(g(0)=s^{-1}\) and \(g(r)=\min(s^{-1},1/|r|_p)\) for \(r\ne0\), where \(|r|_p\) is the least absolute representative. Absolute constants below allow lengths through \(4T\).

After undoing the common stride and the input translations, a contributing window is the set of pairs

\[
  0\le i<L_1,\quad 0\le j<L_2,\quad A\le i+j<B
\]

with the last inequality an ordinary interval, possibly omitted. Its Fourier transform at \((r_1,r_2)\) has absolute value at most

\[
 G(r_1,r_2)=C g(r_2)\bigl(g(r_1)+g(r_1-r_2)\bigr).                 \tag{3}
\]

Indeed, at each \(i\) the range of \(j\) has endpoints that are constant or have slope minus one, with a bounded number of intervals of \(i\) on which the choices are fixed. For \(|r_2|_p>s\), geometric summation in \(j\) gives denominator \(\gg |r_2|_p/p\), followed by an interval sum in \(i\) at frequency \(r_1\) or \(r_1-r_2\). For \(|r_2|_p\le s\), the inner sum has size \(O(T)\) and total variation \(O(T)\): adjacent intervals change in at most two terms. Summation by parts in \(i\), or its trivial bound at zero, yields \(O(g(0)g(r_1))\). The factors \(p^{-2}\) from Fourier normalization are included. Rotating either AP into its modular residue chart does not change the physical integer condition defining \(A,B\).

For the envelope in (3),

\[
       \sum_{D}\left(\sum_{r\in D\setminus0}G(r)\right)^2
           \le p^{o(1)}(s^{-2}+p^{-1}).                          \tag{4}
\]

It suffices to prove this for \(g(x)g(y)\) because the shear in (3) permutes the frequency lines. The two axial lines contribute \(O(s^{-2}\log^2 p)\). For nonzero coordinates, the square counts ordered collinear vectors \((a,b),(c,d)\) with their weights. Split their least absolute coordinates into signs and dyadic sizes \(A',B',C',D'\). Collinearity says \(ad\equiv bc\pmod p\). The number of quadruples in these boxes is at most

\[
 p^{o(1)}\bigl(A'B'C'D'/p+\min(A'D',B'C')\bigr).
\]

To see this, count the integer products from the shorter range first, then congruent products from the other interval. Each nonzero signed integer up to \(p^2\) has \(p^{o(1)}\) factorizations. The elementary bound follows, for instance, from \(d(n)\le C_\gamma n^\gamma\): for large primes \(\ell\), \(a+1\le2^a\le \ell^{a\gamma}\), and the finitely many smaller primes each contribute a bounded multiplicative constant. Multiply the first term by the four weights, using \(xg(x)\le1\), to bound it by \(O(1/p)\). In the second term use \(\min(A'D',B'C')\le\sqrt{A'B'C'D'}\) and \(\sqrt x g(x)\le s^{-1/2}\). There are only \(O(\log^4 p)\) boxes. This proves (4).

For a fixed nonzero stride, the common random dilation makes the relative multiplier \(a\) uniform on \(\mathbb F_p^\times\). The normalized discrepancy for **every** triple of comparable windows of that stride is at most

\[
       H(a)=\sum_{r\ne0}G(r)|\widehat R(ar)|.
\]

Translations contribute only phases. By the triangle inequality in \(L^2(a)\), followed by Cauchy–Schwarz over the frequency lines,

\[
 \mathbb E H(a)^2
 \le \frac1{p-1}
 \left(\sum_D \sqrt{\sum_{r\in D\setminus0}|\widehat R(r)|^2}
                    \sum_{r\in D\setminus0}G(r)\right)^2
 \le \frac{\delta}{p-1} p^{o(1)}(s^{-2}+p^{-1}).
\]

Require discrepancy at most \(\varepsilon\kappa\delta/s^2\). There are \(O(s)\) possible strides at this scale, and \(S\le\sqrt p\) in the stated regime. Markov's inequality and summation over dyadic scales give failure probability \(O_{\varepsilon,\kappa}(S^3p^{o(1)}/(\delta p))\). For individual role occupancies the analogous one-dimensional envelope has sum \(O(\log p)\), giving mean-square maximal discrepancy \(O(\alpha\log^2p/p)\) per stride. Splitting \(K\) at \(p\) gives at most two shorter intervals in the reduced chart, to each of which this same absolute error estimate applies. After including the choices of output lifts, (1) follows. The proof also covers \(K\) unrestricted by the rectangular case of (3).

## Inputs with genuinely many successes

Start from a size-\(n\) cap \(A\subset[0,N)\). Some integer \(t\) occurs at least \(n^3/(4N-3)\) times as \(x+y-2z\), since the multiplicities sum to \(n^3\). Take \(X=Y=A, Z=2\cdot A+t\), and any prime between \(8N\) and \(16N\). All three sets are modular caps, and the full modular table has exactly the original ordinary successes because the possible discrepancies have absolute value below \(p\). For an input of Behrend density \(n/N=\exp[-O(\sqrt{\log N})]\), this gives \(\delta=p^{-o(1)}\), and the final proportion of genuine ordinary rows among the \(n^2\) input pairs is at least \((1-O(\varepsilon))n/(2(4N-3))\). The ambient length changes by only an absolute factor and the role cardinalities are unchanged. This is an obstruction to obtaining a fractional increase uniformly on the stated long windows. It leaves the ultimate integer upper bound open. [Three-role reduction](Counting-addition-rows-by-the-equations-they-force.md)
## Finite checks

**COMPUTED.** The independent checker enumerates affine placements and output lifts on small primes and compares their exact first and second moments with the formulas. It includes windows crossing the two choices of output representative. [Exact checker](../work/phase50_affine_window_check.py) · [Transcript](../work/phase50_affine_window_check.log)

