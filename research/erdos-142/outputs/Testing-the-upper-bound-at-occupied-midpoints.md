# Which information can improve the upper bound for three-term progressions?

**LEAN-CHECKED.** The following two integer sets have identical lists of sums of unordered pairs of distinct endpoints, with multiplicities.

| Set | Increasing three-term progressions |
|---|---|
| \(E=\{0,4,5,7,13,15,16,20\}\) | None |
| \(O=\{1,3,4,8,12,16,17,19\}\) | \((4,8,12)\) and \((8,12,16)\) |

Each list counts all 28 unordered pairs. Equality of the lists therefore gives equality at every labeled midpoint, including half-integer midpoints. Lean 4.33.1 checked the three finite equalities using its standard library. Each axiom report is empty. [Lean certificate](RestrictedEndpointPairControls.lean)

**PROVED ON PAPER.** Form the even and odd subset sums of \(1,3,4,12\). The sums within each parity class are distinct and give the displayed sets. If \(E(z),O(z)\) are their generating polynomials, then \(E(z)+O(z)=\prod_a(1+z^a)\) and \(E(z)-O(z)=\prod_a(1-z^a)\). Multiplying gives \(E(z)^2-O(z)^2=E(z^2)-O(z^2)\). Removing the diagonal from the two self-convolutions gives the same polynomial. The **full** ordered self-convolution carries extra information: its coefficient at \(2y\) is odd exactly when \(y\) belongs to the set. Off-diagonal summands come in opposite orders. Equal restricted representation functions are a classical theme. Here the progressions in the two sets give a control for midpoint tests. [Nathanson on representation functions](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2008-124.pdf)

**COMPUTED.** The same two triples and the same equality hold modulo 37. The standalone script enumerates the pairs and directly checks midpoint membership. [Exact verifier](../work/phase18_upper_bound_midpoint_controls.py)

## Test 1. Preserve the density gain with fewer frequencies

**PROVED ON PAPER (in the cited preprints).** Bloom and Sisask prove the exponent \(1/9\) by finding structured shifts that preserve a smoothed correlation and using these to increase the density on a translate. Raghavan's Proposition 4.2 adds \(O(L^4)\) frequencies per increase, where \(L=\log(2/\alpha)\), with a lower bound for the new radius that depends on the density gain \(\sigma\). His integer iteration gives \(\log N=O(L^6\log L)\). [Bloom–Sisask, Lemma 8 and Proposition 10](https://arxiv.org/html/2309.02353v1) · [Raghavan, Proposition 4.2](https://arxiv.org/html/2603.27045v3#S4)

**IDEA.** Use the smoothed function \(H=\mu_X^{(k)}*(\mu_{A'}\circ\mu_{A'})*(\mu_{A_1}\circ\mu_{A_2})\) in the last step of Raghavan's proof, with its original normalization and \(D=\sigma'/\mu(B^1)\). Here \(\mu_Y\) has mean one and \(\circ\) denotes difference correlation. The proof starts this step with \(H(0)\ge (1-2^{-9})D\). For a candidate regular Bohr set \(V\) inside the ambient neighborhood, compute the signed loss
\[
H(0)-\frac{1}{|V|}\sum_{t\in V}H(t).
\]
Accept a candidate if its loss is at most \(2^{-9}D\) and its radius meets Proposition 4.2's guarantee. This retains the value needed for the density increment by the positive-convolution argument at the end of the proof. Uniform control over every translate suffices for this test. It may cost more frequencies. The proposed quantitative target is \(O(L^3\log\sigma)\) added frequencies with the same guaranteed gain and radius, or \(O(L^3)\) in the stronger version. [Raghavan, proof of Proposition 4.2](https://arxiv.org/pdf/2603.27045v3#page=19)

**PROVED ON PAPER (conditional).** The gains multiply to at most \(1/\alpha\). Hence the proposed gain-dependent rank costs would sum to \(O(L^4)\). The existing radius accounting gives log inverse radius \(O(L\log L)\), and the final smaller Bohr sets in the same proof have the same order of cost. This would give \(\log N=O(L^5\log L)\) and an integer upper bound of \(N\exp[-c(\log N/\log\log N)^{1/5}]\) for large \(N\). The rank estimate is the unproved step. This would still leave a gap to the lower-bound power \(1/2\).

**PROVED ON PAPER and COMPUTED (finite-field control).** To check a rank-search implementation, take \(A=\{0,1\}^n\subset\mathbb F_3^n\) and \(H(t)=|A\cap(A+t)|/|A|=2^{-\mathrm{wt}(t)}\), where the weight counts nonzero coordinates. For dimension \(j\), the largest average of \(H\) over a linear subspace is precisely \((2/3)^j\). Choose \(j\) coordinates giving an invertible projection of the subspace onto \(\mathbb F_3^j\). Other coordinates can only decrease \(H\), while the selected coordinates contribute mean \((2/3)^j\). A coordinate subspace attains equality. The script independently enumerated all subspaces through dimension four. In this example keeping even \(3/4\) of the peak forces codimension \(n\). This calibrates the test on a fixed pair function in a finite field. It provides no lower bound on the rank needed after optimizing Raghavan's auxiliary choices in the integers. [Exact verifier](../work/phase18_upper_bound_midpoint_controls.py)

## Test 2. Enlarge the sifted endpoint before searching over frequencies

**IDEA.** Work at a level of the local sifting lemma. With one endpoint \(E=A_2\) fixed, compute the fraction of differences \(x-E\) that belong to the high-correlation region \(S\). If the original rectangle succeeds with probability \(1-\varepsilon\), at least half of \(A_1\) have success at least \(1-2\varepsilon\). Let \(K\) contain every eligible \(x\) in the permitted first endpoint region meeting that threshold. Test whether some permissible choice gives \(|K|\ge |S|\exp[-CL\log\sigma]\) while keeping **both** energy bounds, with the original stopping and tolerance parameters or with constant slack justified throughout. This would save in the specific ratio \(|S|/|K|\) that enters almost-periodicity. The other logarithmic factor costs \(O(L^2)\), giving the gain-dependent rank target of Test 1 if all local hypotheses and constants survive. [Raghavan, Lemma 4.5 and Theorem 4.9](https://arxiv.org/html/2603.27045v3#S4)

**IDEA (failure criteria).** First test low gains \(9/8\le\sigma\le2\) on eligible stages. For a reproducible pilot use base-two logarithms and \(C=1\), and record the best size, success probability and both energies. Exhaustive failure at that threshold rejects that pilot constant. A family requiring unbounded \(C\) across every eligible level and endpoint choice would rule out this route. A tiny window, a relaxed energy condition, or success only at the maximal level with singleton endpoints is insufficient evidence for the proposed integer bound.
