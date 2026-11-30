# How large must a coordinate alphabet be for many true vector sums?

**PROVED ON PAPER.** Let \(X,Y,Z\) contain at most \(n\) vectors each in the same real coordinate space, of arbitrary finite dimension. Suppose that in every coordinate each role takes at most \(q\ge2\) different values. The values may depend on both role and coordinate. Write \(L=|\{(x,y):x\in X,\ y\in Y,\ x+y\in Z\}|\). With natural logarithms,

$$L\le n^{\,2-1/(24576\log(2q))}.\tag{1}$$

Translated spheres are included. No norm or radius condition is used in the upper bound. In particular, \(L\ge n^2\exp[-C\sqrt{\log n}]\) requires \(\log(2q)\ge\sqrt{\log n}/(24576C)\). This applies to arbitrary dependent choices from the grids. The loss in the exponent has the right order \(1/\log q\) as \(q\) grows in the fixed-alphabet asymptotic described below.

**PROVED ON PAPER.** For \(q=2\) the exact leading exponent is

$$\rho_2=\frac{\log3}{h(1/3)}=1.72598245\ldots,\qquad
h(t)=-t\log t-(1-t)\log(1-t).$$

One always has \(L\le n^{\rho_2}\), and families of spherical binary words achieve \(n^{\rho_2-o(1)}\). This sharp exponent and its disjoint-union cube inequality are due to Daniel Kane and Terence Tao. The argument below recovers it by entropy and applies the coordinatewise relabeling to real binary alphabets. Thus the small binary cube examples achieving the sphere extrema at \(n=2,3,4,5\) have a strict large-size limitation. [Kane and Tao, *A bound on partitioning clusters*](https://arxiv.org/abs/1702.00912) · [Small sphere examples and the growing-coordinate lower construction](Comparing-addition-counts-with-Behrend-spheres.md)

## Entropy of one real addition equation

**PROVED ON PAPER (consequence of a prior result).** For large \(q\) the order \(1/\log q\) of the deficit in (1) also follows, with a better asymptotic coefficient, from Shao and Sun's Theorem 1.2(i) on arbitrary \(q\)-point supports in the integers. Here are the details for the three-role application. Map the finitely generated subgroup of each real coordinate to the integers by a homomorphism separating its finitely many distinct alphabet values, using an integer linear form on a free abelian basis. This preserves every original row. In one coordinate Shao and Sun give \(\|\widehat f\|_4\le\|f\|_p\) for every such support, where \(1/p=3/4-(1-o(1))\log(3\sqrt3/4)/(4\log q)\). On the product of these supports the same bound follows by applying it successively in each coordinate and Minkowski's inequality, since \(4\ge p\). Parseval and Hölder with exponents \(4,4,2\) then bound the number of sums by \(|X|^{1/p}|Y|^{1/p}|Z|^{1/2}\). Thus one can use deficit \((1-o(1))\log(3\sqrt3/4)/(2\log q)\) as \(q\to\infty\). The elementary proof below supplies an explicit bound for every \(q\). [Xuancheng Shao and Yu-Chen Sun, *Higher additive energies on discrete cubes*, Theorem 1.2](https://arxiv.org/html/2610.07490v1)

**PROVED ON PAPER.** Negate the output value and let the scalar random variables \(U,V,W\) satisfy \(U+V+W=0\), with each support of size at most \(q\). Let \(H\) be their joint entropy, \(T=H(U)+H(V)+H(W)\), and \(D=I(U;V)+I(V;W)+I(W;U)\). Any two of the variables determine the third. Thus \(3H=2T-D\). We show \(D\ge T/(24576\log(2q))\).

Suppose one marginal, say \(U\), has maximum point probability at most \(15/16\). The modulus \(a(t)=|\mathbb E\exp(itU)|\) starts at one and takes the value \(31/32\) somewhere. Indeed the average of \(a(t)^2\) over \([0,R]\) tends to the sum of squared atom probabilities, at most \(15/16<(31/32)^2\), since nonzero differences of distinct real sites have vanishing average exponential. Write \(b,c\) for the other two moduli at that frequency. If every two-role joint law has total variation distance at most \(1/128\) from its product law, the equation gives

$$ |a-bc|,\ |b-ca|,\ |c-ab|\le1/64.$$

Here the difference of expectations of a complex function of modulus at most one is at most twice total variation. Then \(\max(b,c)\le (1/64)/(1-a)=1/2\), which contradicts \(a\le bc+1/64\). By Pinsker's inequality at least one mutual information exceeds \(2(1/128)^2=1/8192\). For completeness, merging the positive and negative parts of a difference of finite distributions gives a two-event experiment whose success probabilities differ by their total variation. Relative entropy cannot increase on merging, by the log-sum inequality. The binary divergence as a function of its first argument has second derivative at least 4 and vanishes with its derivative at equality. This proves the bound used here. Since \(T\le3\log q\), the desired estimate follows.

In the other case each role has an atom of probability greater than \(15/16\). These three modal sites occur together with positive probability and so form a valid row. Write \(\tau\) for the probability of a different row. If \(\tau=0\) the result is immediate. Every exceptional row differs from the modal one in at least two roles. For some pair of roles their nonmodal events have joint probability \(w\ge\tau/3\); their product probability is \(p\le\tau\min(\tau,1/16)\). Data processing for the single event and \(x\log(x/y)\ge x-y\) give

$$D\ge w\big(\log(w/p)-1\big)
\ge(\tau/3)\big(\max(\log(1/\tau),\log16)-\log3-1\big)
\ge(\tau/30)(1+\log(1/\tau)).$$

For the final inequality it suffices to check \(\log16-\log3-1\ge(1+\log16)/10\), then use monotonicity on either side of \(\log(1/\tau)=\log16\). Each marginal has nonmodal probability \(r\le\tau\). Its entropy is at most \(h(r)+r\log(q-1)\le\tau(1+\log(1/\tau)+\log q)\). Hence \(T/\log(2q)\le 6\tau(1+\log(1/\tau))\), which is sufficient.

For the vector problem take the uniform law on its \(L>0\) genuine rows. Apply the one-coordinate bound conditionally on all previous coordinates in all three roles. The chain rule sums the joint entropies to \(\log L\); conditioning each marginal on the joint past gives an entropy at most its entropy conditioned on its own past. The three marginal totals are at most \(3\log n\). This proves (1).

## Sharp binary exponent

**PROVED ON PAPER.** At one binary coordinate there can be at most three distinct rows; two distinct input values in each role have at least three different sums. Three rows, if present, become the three one-hot binary triples after relabeling the two values in each role. Indeed, distinct rows must differ in at least two roles. A complementary pair differing in all three admits no third row, so all three pairwise distances are exactly two. With only two rows at least two roles distinguish them, and \(H/T\le1/2\).

For the three-row case let their probabilities be \(p_1,p_2,p_3\). We have \(H=-\sum p_i\log p_i\) and \(T=\sum h(p_i)\). Put \(\lambda=2\log(3/2)/\log3\), which lies strictly between \(1/2\) and 1. The required inequality \((1+\lambda)H\le T\) is

$$\sum_i f(p_i)\ge0,\qquad f(x)=-(1-x)\log(1-x)+\lambda x\log x.$$

On the boundary the sum is \((1-\lambda)h(p)\ge0\). At an interior stationary point the three first derivatives agree. Since \(f''(x)=\lambda/x-1/(1-x)\) changes sign once from positive to negative, there are at most two distinct probabilities. An interior nonuniform minimum cannot have two equal probabilities above the change of sign, since varying these two in opposite directions gives negative second derivative. Thus it suffices to consider \((u,u,1-2u)\), \(0<u<1/3\), and the uniform point.

Along this curve the derivative of the sum is \(2[\log((r+1)/2)-\lambda\log r]\), where \(r=(1-2u)/u\). The expression in brackets is zero at 1, first decreases and then increases to infinity as \(r\) increases. Its derivative has the sign of \((1-\lambda)r-\lambda\). As \(u\) increases from zero to \(1/3\), the derivative along the curve therefore changes from positive to negative once. The minimum occurs at an endpoint, both giving zero. Applying the conditional chain rule as above yields \(\log L\le 3\log n/(1+\lambda)=\rho_2\log n\).

For the matching example take \(d\) divisible by three. Let \(X,Y\) be all binary vectors of weight \(d/3\) and \(Z\) those of weight \(2d/3\). They have equal size \(n_d=\binom d{d/3}\) and are cospherical. Each coordinate of a true sum has exactly one of the outcomes \((0,0,0),(1,0,1),(0,1,1)\); each occurs \(d/3\) times. Thus \(L=d!/((d/3)!)^3\). Stirling's formula gives \(\log L/\log n_d\to\rho_2\); consecutive \(n_d\) at multiples of three have bounded ratio, giving the same leading power for all large size budgets.

## The scale of the general estimate

**PROVED ON PAPER.** Fix \(q\ge3\) and put \(b=\lfloor(q+1)/2\rfloor\). Use the two full endpoint boxes \([0,b)^d\cap\mathbb Z^d\). All \(b^{2d}\) pairs sum into the box with alphabet \(0,\ldots,2b-2\). The three squared norms take at most \((1+4db^2)^3\) triples of values, so some triple of spherical layers captures at least \(b^{2d}/(1+4db^2)^3\) addition rows. Every role has at most \(n_d=(2b-1)^d\) sites. This yields a leading exponent at least \(2\log b/\log(2b-1)=2-O(1/\log q)\) for large \(q\), matching the order of the deficit in (1). For exactly \(n\) sites instead of at most \(n\), pad each role by copying one of its sites on distinct new unit-coordinate directions. Embed all original sites with zeros on the new coordinates. The additional center with all coordinates \(1/2\) in that block makes the zero and unit vectors equidistant, so every role stays spherical with only two values per added coordinate. Original sums are unchanged.

**COMPUTED.** The checker verifies the exact binary examples, a rational enclosure for \(\rho_2\), and the scalar fences in (1). [Exact checker](../work/phase43_coordinate_alphabet.py) · [Transcript](../work/phase43_coordinate_alphabet.log)
