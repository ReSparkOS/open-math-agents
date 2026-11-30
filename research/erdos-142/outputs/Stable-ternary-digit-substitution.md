# Replacing nearly saturated ternary digits

**PROVED ON PAPER.** Let \(A\subset[0,N-1]\) be a nonempty integer set with no nonconstant three-term progression, \(n=|A|\), and fix integers \(s,d\ge1\). Write \(C(t)=|A\cap(A+t)|\), \(H=(3^s-1)/2\), and
\[
 E=\sum_{j=0}^{s-1}(n-2C(3^jd)),\qquad q=2^s,\qquad
 v=r_3(H+1).
\]
Then
\[
 r_3(N)\ \ge\ \frac vq\,\bigl(n-s2^{s-1}E\bigr).
\]
In particular any genuine maximizer satisfies
\[
 \sum_{j=0}^{s-1}\left(1-\frac{2C(3^jd)}n\right)
 \ \ge\ \frac{1-q/v}{s2^{s-1}} .
\]
For \(s=8\), \(v\ge262>256\), so the sum is at least **\(3/134144\)**, uniformly in \(N,d\). The more general inequality gives a gap for near-maximizers as well: replace \(q/v\) in the numerator by \((q/v)\,r_3(N)/|A|\). When all shifts are perfect, the factor \(q/v\) in the upper bound \(|A|/r_3(N)\le q/v\) is sharp, witnessed by a single cube with \(d=1,\ N=H+1\).

### Complete components and their hulls

Write \(Q=\{\sum_{j=0}^{s-1}e_j3^j:e_j\in\{0,1\}\}\). The averaged transport proof of the [near-perfect shifts lemma](Near-perfect-shifts-and-cube-stability.md) bounds the expected number of missing addresses in the signed cube at a uniform root by \(2^s sE/(2n)\). All addresses are distinct. A root that does not lie in a full cube misses at least one address, so at most \(s2^{s-1}E\) vertices lie outside full translates of \(dQ\). Each full translate is an isolated component of the colored matching graph: every one of its vertices already has its unique partner at each shift, and the edges connect the cube. Thus \(A\) is the disjoint union of \(k\) full cubes and a residual set \(R\) with \(m=|R|\le s2^{s-1}E\).

The necessary digit identities are exact:
\[
 Q-Q=[-H,H],\quad Q+Q=[0,2H],\quad 2Q-Q=[-H,2H],\quad
 Q+Q-2Q=[-2H,2H],
\]
where intervals denote integers. The first two use balanced and nonnegative ternary digits. For the third, the digits run from \(-1\) to \(2\) independently and give the entire interval by induction. The last follows already from \(Q+Q=[0,2H]\) and \(0,H\in Q\). Here \(2Q\) denotes dilation.

If \(t_1+d[0,H]\) and \(t_2+d[0,H]\) meet, their centers differ by an element of \(d(Q-Q)\), so their original full cubes meet. Distinct cube hulls are therefore disjoint. No residual point lies in a hull: the identity for \(2Q-Q\) would otherwise give a nonconstant old progression ending at that point.

### The replacement and a version retaining every residual point

Replace each full \(t+dQ\) by \(t+dV_t\), using any integer cap \(V_t\subset[0,H]\), possibly different across hulls. All new sites remain in the original interval. A progression within a single hull is excluded by the digit set there. In a progression meeting several hulls, the difference of the new digit contributions belongs to \([-2H,2H]\). Represent it using \(Q+Q-2Q\) to recover an old progression with the same three centers. This old progression is nonconstant since the hulls are disjoint. Taking every \(V_t\) of size \(v\) after discarding \(R\) proves the headline inequality.

There is also an exact independent optimization in each hull if every point of \(R\) must stay. Form \(F(R)\) from every pair \(r<r'\) in \(R\) by including \(2r-r'\), \(2r'-r\), and \((r+r')/2\) when integral. The maximum size obtainable inside the same hulls with \(R\) retained is
\[
  m+\sum_t\max\{|V|:V\subset[0,H],\ V\text{ is a cap},\ (t+dV)\cap F(R)=\varnothing\}.
\]
Indeed, two residual sites and one hull site conflict exactly at \(F(R)\). A row with one residual point and two hull points can always be decoded to an old row using \(Q+Q\) or \(2Q-Q\), according to the location of its middle. That decoded row is nonconstant because the residual is outside every hull. This proves necessity and sufficiency of the independent tests. In particular, arbitrary optimal digit replacements lose at most \(3\binom m2\) sites if all residual points must stay. Keeping a single residual point costs nothing. At a true maximizer, every full hull must individually block at least \(v-q\) sites of every optimal digit set through pairs from \(R\).

### A certified obstruction at eight shifts

**COMPUTED.** The seeds are the 136-site, length-1161 row and the 126-site, length-1034 row of [Wróblewski's submitted-solution database](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT), translated to start at zero. Keep the smaller set, reflect the larger set within \([0,1160]\), and place the latter at offset 2118. The two spans are disjoint. All potential cross-progressions are tested directly. The result contains 262 sites in \([0,3278]\), inside the required \([0,3280]\).

The [offline verifier](../work/phase24_ternary_digit_substitution.py) freezes the two lists as bit masks, checks every possible increasing pair of the 262 elements, and runs 22,100 small substitution and residual-preservation tests. This establishes a necessary condition on extremizers. It does not bound the size of sets that avoid these near-perfect shifts.
