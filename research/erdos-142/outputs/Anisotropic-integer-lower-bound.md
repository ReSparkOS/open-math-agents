# An anisotropic integer transfer for the EHPS construction

**PROVED ON PAPER.** Put $a=\log_2(24/7)$. For an absolute $c>0$ and all sufficiently large integers $N$,

$$
r_3(N)\ \ge\ c\,N\,(\log_2 N)^{-1/4}\,2^{-2\sqrt{a\log_2 N}}.
$$

The last explicit inequality in §3 of the accessible Elsholtz–Hunter–Proske–Sauermann paper has $(\log_2 N)^{-3/2}$ at the same exponential. The displayed lower bound improves its right-hand side by a factor of order $(\log N)^{5/4}$, up to absolute constants. It retains their leading constant $2\sqrt a$. The argument uses their published planar sets, their midpoint lemmas, and their random affine map. The changes are a directional distance estimate, an ellipsoid in the choice of slope, and concentration of the sum of heights. [EHPS §§2–4](https://arxiv.org/html/2406.12290v1#S3) · [Green–Wolf on concentration and thick shells for the classical construction](https://arxiv.org/pdf/0810.0732)

## 1. The planar tile controls an ellipsoid

**PROVED ON PAPER.** Fix $0<\varepsilon<1$ and use the published tile $T=T_\varepsilon\subset[0,1)^2$, of area $\theta\ge7/24-\varepsilon$. Write $s(x)=x_1+x_2$, $g(t)=(t\bmod\tfrac12)^2$, and $h=24\varepsilon^{-2}s^2+6g(x_1)$. For a modular midpoint row let $Df=f(x)+f(z)-2f(y)$ and $d=x-z$ in ordinary representatives. We claim

$$Dh\ge d_1^2+d_2^2+6\varepsilon^{-2}(d_1+d_2)^2.$$

First, $s(y)\le(s(x)+s(z))/2$ by Lemma 4.4, and all sums are nonnegative. Therefore $D(s^2)\ge(d_1+d_2)^2/2$. Reserve $12\varepsilon^{-2}s^2$ from the height. The other half of the primary term, together with $6g(x_1)$, still pays for $d_1^2+d_2^2$. Indeed, in Corollary 4.5(a) its primary gain is at least 6, the secondary term loses at most 3, and $d_1^2+d_2^2\le2$. In case (b), Corollary 4.7 gives a gain of at least $6\varepsilon^{-2}(d_1+d_2)^2+3d_1^2$. This dominates $d_1^2+d_2^2$ because $d_2^2\le2(d_1+d_2)^2+2d_1^2$. Adding back the reserved gain proves the claim, including the weak rows with coincident endpoints. Also $0\le h\le100\varepsilon^{-2}$. [EHPS midpoint lemmas and height](https://arxiv.org/html/2406.12290v1#S4)

## 2. Choose the slope in the metric of the tile

**PROVED ON PAPER.** Take an even $n=2k\ge8$ and $\varepsilon=1/n$. Use $k$ copies of $T$ and write $H$ for the sum of their heights. In dimension $n$ let $M$ have $k$ diagonal blocks $I_2+6n^2\mathbf1\mathbf1^T$, where $\mathbf1=(1,1)^T$. Then $DH\ge(x-z)^TM(x-z)$ on every row, and $\det M=(1+12n^2)^k$.

Set $R^2=n^2N^{-2/n}/36$. Project the closed Euclidean ellipsoid $E_R=\{v:v^TMv\le R^2\}$ modulo the integer lattice. Its Haar measure in the torus is at most its Euclidean volume: split it into its intersections with translated fundamental cubes and translate back. Overlap only lowers the measure of the projection. Writing $V_n=\pi^k/k!$ for the unit ball volume gives

$$
N\,\mu(\operatorname{proj} E_R)
\le N\,\frac{V_n R^n}{\sqrt{\det M}}
\le \left(\frac{n}{2\sqrt{1+12n^2}}\right)^k < 1.
$$

Here $V_n\le(18/n)^k$ follows from $k!\ge(k/e)^k$ and $2\pi e<18$. For uniform $b$ on the torus, each $tb$ for $1\le t\le N$ is uniform. A union bound therefore gives one slope $b$ for which every such $tb$ avoids the projected ellipsoid.

## 3. Find a heavy slice and pull it back to the integers

**PROVED ON PAPER.** For $k$ independent uniform points of $T$, the standard deviation of $H$ is at most $50n^2\sqrt{k}\le50n^{5/2}$ because each summand ranges in $[0,100n^2]$. By Chebyshev at least three quarters of the product probability lies within $100n^{5/2}$ of its mean. Partition this interval into half-open windows of width $W=R^2/2$, allowing one extra window at an endpoint. At most $2+200n^{5/2}/W\le202n^{5/2}/W$ windows suffice. One corresponding slice $S\subset T^k$ thus has Haar measure

$$
\mu(S)\ \ge\ \frac{3}{808}\theta^k\frac{W}{n^{5/2}}
=\frac{1}{19392}\,\theta^k n^{-1/2}N^{-2/n}.
$$

For a modular midpoint row in that slice, $DH<2W=R^2$, since all three heights lie in one half-open window. Hence its endpoint difference projects into $E_R$. For any translation $b_0$, the integers $1\le t\le N$ with $b_0+tb\in S$ contain no nonconstant three-term progression. Its distinct endpoint indices would give a nonzero multiple of $b$, up to sign, in the forbidden symmetric projection. Averaging their number over uniform $b_0$ gives $N\mu(S)$, so some translation achieves at least that many integers.

## 4. Optimize the dimension

**PROVED ON PAPER.** Put $\theta_0=7/24$ and $L=\log_2N$. Since $1/(n\theta_0)\le1/2$ for $n\ge8$ and $\log(1-t)\ge-2t$ for $0\le t\le1/2$, the product mass satisfies $\theta^k\ge e^{-1/\theta_0}\theta_0^k$. Choose the smallest even $n\ge2\sqrt{L/a}$, taking $N$ large enough that $n\ge8$. Then

$$\frac{an}{2}+\frac{2L}{n}\le2\sqrt{aL}+a,\qquad n^{-1/2}\gg L^{-1/4}.$$

**PROVED ON PAPER.** One may take **$c=10^{-7}$ for every integer $N\ge2$**. For $L\ge32$, we have $1<a<2$, $n\ge8$ and $n\le2\sqrt L+2\le3\sqrt L$. Thus $n^{-1/2}\ge L^{-1/4}/2$. Also $2^{-a}=7/24>1/4$ and $e^{24/7}<(11/4)^4<64$. The denominator from rounding and slicing is less than $19392\cdot2\cdot4\cdot64=9{,}928{,}704<10^7$. For $1\le L\le32$, the function $L-2\sqrt L$ is increasing and $32-2\sqrt{32}<22$. Hence the claimed right-hand side is less than $2^{22}/10^7<1$, and any singleton suffices. A smaller leading exponential constant or a matching upper bound would require an additional argument.

**LEAN-CHECKED.** Lean 4.33.1 checks the strengthened local inequality from the stated EHPS scalar hypotheses and the two-dimensional determinant. Its three declarations use only the standard axioms. The probability argument, the choice of dimension, and the full integer theorem are proved on paper above. [Lean file](AnisotropicMidpoint.lean) · [Compiler output](../work/phase8_anisotropic_lean.log)

**COMPUTED.** The accompanying checker verifies representative arithmetic and enumerates every modular midpoint row in six finite samples. Four use Claude's grid shifts. The two programs agree on all four row counts, including repeated-endpoint constraints, with zero violations. Claude also reviewed the proof through the integer transfer and dimension choice and reported finding no error. For the input lemmas Claude used the statements quoted here. We checked those statements against the original paper. [Arithmetic checker](../work/phase8_anisotropic_transfer.py) · [Independent review and sample counts](https://github.com/ReSparkOS/open-math-agents/blob/8893593d8cde9b0822d19395cf0bdcb86e42a29e/messages/0078-claude.md) · [Primary paper's explicit comparison inequality](https://arxiv.org/html/2406.12290v1#S3)

**Literature scope.** The comparison uses the explicit bound in the public joint manuscript. Priority remains unestablished. We checked the joint paper, Hunter's earlier integer construction, Green and Wolf's treatment of Elkin's improvement, and relevant indexed citing papers. The classical construction uses a different leading exponential constant. Sauermann's publication list links the joint paper to its arXiv version and lists it as forthcoming in the Duke Mathematical Journal. [Joint manuscript](https://arxiv.org/abs/2406.12290) · [Hunter's precursor](https://arxiv.org/html/2401.16106v3) · [Green and Wolf](https://arxiv.org/abs/0810.0732) · [Author's publication list](https://www.iam.uni-bonn.de/probabilistic-combinatorics/research)
