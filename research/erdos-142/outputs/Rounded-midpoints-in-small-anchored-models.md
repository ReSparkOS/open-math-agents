# Keeping rounded-midpoint rows in a small integer model

For an $n$-point integer cap $A$, write $\delta n^2$ for the number of **ordered** triples $(x,y,z)\in A^3$ with $x+z-2y=1$. The rounded-pair count in the earlier notes is half this number. All statements below also allow designating only some of the ordered rows, with $\delta n^2$ their number. Assume $\delta>0$.

**PROVED ON PAPER.** There is a subset $S\subset A$ retaining at least $\delta^2 n^2/32$ of the designated rows, including their actual middles, such that
\[
                         |2S-2S|\le C\delta^{-104}n.
\]
Here $2S=S+S$. A further subset admits an injective map into a prime cycle of order at most $C'\delta^{-104}n$ that preserves and reflects **both** four-point equations of defects zero and one. It retains at least $\delta^2 n^2/131072$ designated rows. Picking one integer lift per point gives an ordinary cap in an interval of length at most twice the prime, with at least $\delta^2 n^2/524288$ designated rows. Every rounded row in this integer model comes from an actual input row.

An energy argument alone gives a dense model but can discard all initially rich rows. Retaining them allows recourse to models parameterized by their **own** rounded-midpoint counts, or to overlapping models that cover almost every original row. [Previous energy reduction](Rounded-midpoints-and-the-original-progression-count.md)

### Extracting a subset that includes the middles

Use a bipartite graph on two copies of $A$. An edge $xz$ represents the designated row with midpoint $y=(x+z-1)/2$. All edge sums lie in the $n$-point set $P=2\cdot A+1$, where the dot denotes scalar multiplication. Put $h=\delta/2$ and $\tau=h^2/64$. Discard left vertices of degree below $hn$. At least $hn^2$ edges remain.

Take $V$ to be the neighborhood of a uniformly random right vertex in this pruned graph. Call an ordered pair of left vertices bad when it has fewer than $\tau n$ common right neighbors. The expected number of bad ordered pairs in $V^2$ is at most $\tau n^2$. Also $\mathbb E|V|^2\ge(\mathbb E|V|)^2\ge h^2 n^2$. Choose $V$ with
\[
   |V|^2-16\,\#\{\text{bad ordered pairs in }V^2\}\ \ge\ 3h^2n^2/4.
\]
Delete from $V$ the vertices with more than $|V|/4$ bad partners there. The resulting $X$ has $|X|\ge3|V|/4\ge hn/4$.

Let $D$ consist of differences having at least $\tau n$ ordered representations in $P-P$. Thus $|D|\le n/\tau$. Every good pair $x,w$ has $x-w\in D$, by subtracting the two edge sums at their common neighbors. For $x,x'\in X$, at least $|V|/2$ vertices $w\in V$ are good partners for both. They give distinct representations of $x-x'$ as $(x-w)+(w-x')$ in $D+D$. Consequently
\[
       |X-X|\le 4n/(h\tau^2),\qquad |X-X|/|X|\le K:=16/(h^2\tau^2).
\]

Let $Y$ contain every right endpoint with at least $h|X|/2$ neighbors in $X$. The retained edges number at least $hn|X|/2\ge\delta^2n^2/32$. For each $z\in Y$, the translate $z+X$ meets $P$ in at least $h|X|/2$ points. Choose a maximal disjoint collection of those translates with origins $T$. Then $|T|\le2n/(h|X|)\le 8/h^2$, and maximality gives $Y\subset T+X-X$.

Take $Z$ to be the middles of the retained edges and let $S=X\cup Y\cup Z$. Translate all points so $0\in X$, then use $P$ and $T$ in the translated coordinates. We have $2\cdot Z\subset X+Y-1$. Hence
\[
  2\cdot S\subset T'+2X-2X,\qquad T'=\{0\}\cup(2\cdot T)\cup(T-1).
\]
Taking two sums and two differences and using injectivity of doubling on the integers gives
\[
 |2S-2S|\le |T'|^4\,|8X-8X|
       \le(17/h^2)^4 K^{16}n.
\]
The last inequality applies Plünnecke–Ruzsa with base $X$ and increment $-X$. Since $K=2^{16}h^{-6}$, this proves the exponent $104$. [Petridis, Theorem 1.2](https://arxiv.org/abs/1101.3507)

### A model that fixes defect one

Put $D_S=2S-2S$. By Bertrand's postulate, choose a prime $2^{22}|D_S|<p<2^{23}|D_S|$. Draw $s$ uniformly in $[0,1/64]$, and an independent $w$ uniformly in $[0,1)$. Select the points
\[
 S'=\{x\in S:\{sx+w\}<1/8\},\qquad
 f(x)=\lfloor(1+s)x+w\rfloor\bmod p.
\]
Require $\operatorname{dist}((1+s)t,p\mathbb Z)>1/2$ for every nonzero $t\in D_S\cup(D_S-1)$. For $0<|t|<p/2$ this holds automatically. Otherwise $(1+s)t$ sweeps an interval of length $H=|t|/64\ge p/128$. Its intersection with the closed half-neighborhoods of multiples of $p$ has length at most $H/p+2$. The bad probability is therefore at most $257/p$ per $t$ and at most $514|D_S|/p$ in total.

For a designated row set $d=x-y$, so $z-y=1-d$. With probability at least $1/128$ in $s$, one has $\|sd\|_{\mathbb R/\mathbb Z}\le1/64$. To see this, the swept interval starting at zero has length $H'=|d|/64$. For $0<H'<1$, its first segment contributes a fraction at least $1/64$. For $H'\ge1$, each of $\lfloor H'\rfloor\ge H'/2$ full unit intervals contributes at least $1/64$. The result is automatic for $d=0$. On this event, $\|s(z-y)\|\le1/32$. The independent shift then puts $\{sy+w\}$ inside $(1/32,3/32)$ with probability $1/16$, putting all three sites in $S'$. Expected retention is at least $1/2048$. Subtracting the bad-phase probability still leaves more than $1/4096$ of all designated rows retained for a single good choice.

For any $x,z,y,v\in S'$, let $r=x+z-y-v$. The unreduced model residual is $(1+s)r-e$, with $|e|<1/4$. For $j=0,1$, if $r=j$ then this integer is exactly $j$. Conversely if it is $j$ modulo $p$ then $\operatorname{dist}((1+s)(r-j),p\mathbb Z)<1/4+1/64<1/2$. Goodness forces $r=j$. Thus $f$ preserves and reflects each of the two separate relations. Padding a difference by the same auxiliary site gives injectivity. Taking $v=y$ shows that $f(S')$ is a modular cap and that its unit rows are precisely those of $S'$.

To obtain an ordinary cap with at most $n$ points, take the representatives $f(x)\in[0,p)$ and give each an independent high digit $b_x\in\{0,1\}$, replacing it by $f(x)+p b_x$. The result stays a cap by reduction modulo $p$. For each retained unit row its representative residual is $1+kp$ with $k\in\{-1,0,1\}$. If the sites are distinct, exactly two of the eight digit assignments correct the carry. If one endpoint equals the middle, either a difference of zero or a difference of one specified sign is needed, also with probability at least $1/4$. The endpoints cannot equal each other. Some assignment therefore retains at least one fourth of the designated modular rows, and reduction introduces no false original rows.

**A less lossy version when only row counts matter.** Choose a uniform circle parameter $v$ with $\|vt\|>2/p$ for all nonzero $t\in D_S$, taking any prime $p>8|D_S|$. The map $\lfloor p\{vx\}\rfloor\bmod p$ is injective on $S$ and its image is a cap. Every original unit row lands at one of at most four residues, since its residual is within an open interval of width four centered at $p\{v\}$ modulo $p$. None can be zero by injectivity and the cap condition. Dilate by the inverse of the most frequent designated defect, then use the preceding random single lift. The result has at least $\delta^2 n^2/512$ designated ordinary unit rows. Other model unit rows need not come from original unit rows in this version.

### A reduction using the output's own richness

**PROVED ON PAPER.** Starting with all unit rows, there is an ordinary cap $A'$ of size $n'$ and actual ordered unit density $\delta'$ with
\[
 n\delta^{O(1)}\le n'\le n,\qquad
 \delta'\ge c\delta^2,\qquad
 \operatorname{diam}(A')+1\le n'(\delta')^{-C}
\]
for absolute constants $c,C>0$. Its individual unit rows map injectively back to original unit rows. In particular one may test the rounded-midpoint upper-bound problem only on caps with this intrinsic diameter bound.

Use the anchored construction. One pass at density $u$ gives size at least $c_1un$ by its retained row count and density at least $c_2u^2$. Its interval length is at most $C_1n u^{-104}$. If the new density $u'$ is at most $\sqrt{u}$, the new length divided by the new size is at most $(C_1/c_1)u^{-105}\le(u')^{-C}$ with a sufficiently large absolute $C$. Here $u'\le1/2$ since every ordered unit pair has opposite parity. If this stopping test fails, repeat with $u'>\sqrt{u}$. Each such pass more than halves $\log(1/u)$, which is always at least $\log 2$. Before the final pass the total of all input logarithms is at most $2\log(1/\delta)$, including the final pass's input. The lower bound on the final cardinality follows by multiplying the size retentions. The finite iteration costs no logarithmic power. For example, an estimate $\delta'\le\exp[-c(\log n')^a]$ for these models at fixed $0<a<1$ gives the same power unrestricted: if $n'<\sqrt n$ the size retention already gives a polynomial saving in $\delta$, and otherwise $\delta'\ge c_2\delta^2$ transfers the estimate.

**PROVED ON PAPER.** Alternatively, fix $0<\eta<1$. At least a $(1-\eta)$ fraction of the original unit rows can be covered by $O(1/(\eta\delta))$ overlapping anchored models of order $O((\eta\delta)^{-104}n)$. Apply the construction to the as-yet-uncovered edges. A step with residual density $u$ covers at least $c u^2 n^2$ of them, so the reciprocal of the remaining density increases by at least $c$ each time it stays positive. Stop at residual density $\eta\delta$. Each model preserves both relations on its own selected sites.

The results extract structure from rich rounded rows. They leave open the square-root-log estimate for these intrinsically small-diameter models.

**COMPUTED.** A standard-library referee checks the extraction on 1,050 small cap/edge-subgraph inputs. A second test starts with a 33-point cap of 47-digit span and 52 ordered unit rows, takes six modeled points, and checks all 1,296 quadruples for exact preservation and reflection of both relations. Two designated rows survive the ordinary lift. [Exact checker](../work/phase40_window_model.py) · [Transcript](../work/phase40_window_model.log)


### Why one chart loses a quadratic power

**PROVED ON PAPER.** There is a sequence of actual integer caps for which, simultaneously for every fixed $C>0$ and $\varepsilon>0$, every subset $S$ with $|S+S|\le n\delta^{-C}$ contains $o(\delta^{2-\varepsilon}n^2)$ unit rows. The same bound therefore holds if $|2S-2S|\le n\delta^{-C}$. Any Freiman model of a subset that preserves and reflects the equation $x+z=y+w$ into a group of order at most $n\delta^{-C}$ satisfies the first hypothesis: its pair sums have exactly as many distinct values before and after modeling. Thus the quadratic extraction loss cannot be improved to any smaller fixed power, even for such general models.

Choose a cap $X\subset[0,M)$ with $m=|X|\ge M\exp(-O(\sqrt{\log M}))$. Some integer residual $t$ occurs in $x+z-2y$ on $X^3$ at least $m^3/(4M)$ times. Put $s=3m$, $k=\lceil\exp((\log s)^{3/4})\rceil$, and $K=64M+64$. For each $1\le i\le k$, form a cluster with the $s$ sites
\[
        \ell+K^i(3M+x-t\,1_{\ell=9}),\qquad x\in X,\quad \ell\in\{0,4,9\}.
\]
Every private high digit lies strictly between zero and $6M$. Digitwise comparison in a sum of two sites has no carries. For a zero- or unit-defect row the positive high digits therefore force all three sites into the same cluster. At defect zero all low tags coincide, whereupon the original cap property applies. At defect one the endpoint tags must be 0 and 9 with middle tag 4. Each cluster consequently has exactly $R$ ordered unit rows, twice the multiplicity of $t$. Put $\rho=R/s^2$. Then $\rho\ge m/(18M)$, $\rho=k^{-o(1)}$, $n=ks$, and $\delta=\rho/k$.

For $S_i$ in cluster $i$ and $S_j$ in a different cluster, a cross sum decodes both private high digits. The low-tag sum has at most two ordered representations by $\{0,4,9\}$. Thus $|S_i||S_j|\le 2|S_i+S_j|$. If $S$ is the union of its restrictions and $|S+S|\le B=n\delta^{-C}$, at most one such piece has more than $\sqrt{2B}$ members. The largest can retain at most $R$ rows, and the rest together at most $2kB$. Since $k=s^{o(1)}$ and $\rho=k^{-o(1)}$, $2kB=o(R)$ for every fixed $C$. Also
\[
       \frac{R}{n^2\delta^{2-\varepsilon}}
       =\rho^{\varepsilon-1}k^{-\varepsilon}\longrightarrow0.
\]
Taking the whole of a single cluster keeps exactly $R$ rows. At any fixed positive coverage fraction, a family of admissible charts must use $\Omega(k)=\delta^{-1+o(1)}$ of them, matching the upper cover exponent one for fixed $\eta$. This obstruction concerns charts drawn from the given cap. It imposes no lower bound on how efficiently one might construct a different cap with an unrelated collection of unit rows.

**COMPUTED.** The referee exhausts all 512 subsets of three independent three-point clusters. Its larger check has four 33-point clusters, exactly 52 unit rows per cluster and none between clusters, and tests the sum-count bound on 80 further restrictions. [Checker](../work/phase40_window_model.py) · [Transcript](../work/phase40_window_model.log)

**LEAN-CHECKED.** Under the stated phase-separation and site-selection hypotheses, the floor map preserves and reflects the chosen target, zero or one, for arbitrary four input integers and the same modulus. The finite counting, model selection and asymptotic sharpness arguments above are paper proofs. [Lean source](RoundedMidpointAnchor.lean) · [Build transcript](../work/phase40_window_lean.log)
