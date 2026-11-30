# A logarithmic smoothing cost for an admissible choice of almost-periods

**PROVED ON PAPER.** In the finite-field setting of Bloom–Sisask Lemma 6, one specific step controls the sup norm of translates of a smoothed function using the annihilator of the half-large spectrum. For an arbitrary eligible smoothing set \(X\), this estimate can require a number of convolutions proportional to \(\log(1/\alpha)\), even with a progression-free input \(A\) of density \(\alpha\) and exact preservation of the input test. The same example has a subset of \(X\) retaining more than two thirds of its elements that works in one step. Thus the choice of almost-periods matters. The construction below concerns this proof step. [Bloom–Sisask, Lemma 6 and proof](https://arxiv.org/html/2309.02353v1#S1.SS1)

Use normalized convolution on a finite group. Write \(\mu_B=1_B/\mathbb P(B)\), \(f\circ f(x)=\mathbb E_y f(y)f(y+x)\), and \(T_Xf=\mu_X*f\). The half-large spectrum is \(\{\gamma:|\widehat{\mu_X}(\gamma)|\ge 1/2\}\), and \(V\) denotes its annihilator. Let \(q=3^m\), \(m\ge1\), and \(W=\mathbb F_q^2\) with \(n=q^2\). The full ambient group is an \(\mathbb F_3\)-vector space.

## A cap with all tag-zero differences

**PROVED ON PAPER.** In \(\mathbb F_3\times W\), let
\[
 D=\{(0,x,x^2):x\in\mathbb F_q\}\ \cup\
   \{(1,x^2,x):x\in\mathbb F_q\}.
\]
The two occupied tags contain no nonconstant progression of tags. Within either tag a midpoint equation for both the linear and quadratic coordinates gives \((x-z)^2=0\), hence \(D\) is progression-free. Define \(a(u)=|D\cap(D+(0,u))|\). Then \(a(0)=2q\) and at every nonzero \(u=(s,t)\) one has \(a(u)=1_{s\ne0}+1_{t\ne0}\). The equation \((x+s)^2-x^2=t\) has exactly one solution when \(s\ne0\); the transposed layer gives the other summand. In particular \(a\ge1\) and \(\sum_{u\in W}a(u)=2q^2\).

Now take \(G=\mathbb F_3\times(\mathbb F_3\times W)^2\) and \(A=\{0\}\times D\times D\). This is progression-free, of density \(\alpha=4/(27q^2)\). Write elements of the subgroup \(S\) with all three tags zero as \((u,w)\in W^2\). Set \(H=\{(0,w):w\in W\}\le S\), and use \(A_1=A_2=H\) in the lemma. On \(S\),
\[
  (\mu_A\circ\mu_A)(u,w)=\tfrac{27}{16}a(u)a(w)\ \ge\tfrac{27}{16}.
\]
Consequently both input hypotheses of Lemma 6 hold for every \(0<\epsilon<1/8\): \(\mu_H\circ\mu_H=\mu_H\) is supported on \(S\), and the correlation on \(S\) exceeds \(1+4\epsilon\). Since any translate by \(S\) fixes \(1_S\), **every shift in \(kX\) exactly preserves the smoothed input test for every \(X\subset S\)** and every \(k\). The function from the proof is \(F=(\mu_H\circ\mu_H)*(\mu_A\circ\mu_A)\). Averaging over the second \(W\) gives
\[
 F(u,w)=\tfrac{27}{8}a(u)\quad ((u,w)\in S).
\]
Everywhere on \(G\), \(F\) is invariant under \(H\).

## A bad kernel and a good subkernel

**PROVED ON PAPER.** Fix \(e\ne0\) in \(W\), put \(J=\{-e,e\}\), and take
\[
 X=H\ \cup\ \{(u,w):u\ne0,\ w\in J\},\qquad
 \rho=\frac{n-2}{3n-2}.
\]
The set is symmetric, contains zero, and has \(3n-2\) points. For a character nontrivial on the first \(W\), its normalized Fourier coefficient on \(X\) has magnitude \(\rho\) when the character is trivial on the second \(W\), and at most \(2/(3n-2)\) otherwise. Indeed summing over \(u\ne0\) gives \(-1\); summing over \(H\) gives \(n\) or zero. Thus \(V\) contains every pure first-\(W\) shift. The density of \(X\) is \((3n-2)/(27n^2)\), comparable to \(\alpha\). It exceeds a bound of the form \(\exp[-O_\epsilon(k^2\log(2/\mathbb P(H))^2)]\) required of an almost-period set at these parameters.

The first-coordinate projection of the uniform law on \(X\) is \(\rho\delta_0+(1-\rho)U_W\), where \(U_W\) is uniform on \(W\). The \(k\)-fold convolution has the same form with coefficient \(\rho^k\). At the points of \(S\) with first coordinate zero and \((1,0)\), the smoothed function values therefore differ by exactly
\[
 \tfrac{27}{8}(2q-1)\rho^k .
\]
The shift relating the points belongs to \(V\). Since \(\rho\ge1/4\), obtaining sup-norm error at most \(1/8\) at every \(V\)-shift requires \(k\ge\log_4(27(2q-1))\). In particular, \(k=\Omega(\log(1/\alpha))\). More generally, apply a random number \(K\ge0\) of convolutions, independently sampled with any distribution of finite mean. Jensen's inequality gives \(\mathbb E\rho^K\ge\rho^{\mathbb E K}\), so the same lower bound holds on the **mean** number of steps for nonnegative mixtures of powers.

For a better choice take \(X'=W\times J\subset X\) within \(S\). Its size is \(2n\), and its uniform law projects to exactly \(U_W\). As \(F\) is \(H\)-invariant, \(T_{X'}F\) is invariant under the whole of \(S\) after one convolution. The half-spectrum of \(X'\) has annihilator contained in \(S\), since all characters trivial on \(S\) have coefficient one. Thus the required sup error for this choice is **zero**. The construction also already has a large density increment on a coset of \(S\); it does not obstruct the conclusion of Lemma 6 or its other proofs. It rules out removing the logarithmic cost for an arbitrary admissible \(X\) by uniform error estimates alone. An adaptive selection or a weaker norm would need its own argument.

**COMPUTED.** The independent finite-field enumerator verifies the cap condition and every tag-zero difference multiplicity in \(\mathbb F_3,\mathbb F_9,\mathbb F_{27}\). It forms the induced step distribution by counting the fibres of \(X\), then performs rational convolution and checks the predicted value difference against the one-step replacement. [Verifier](../work/phase18_smoothing_depth.py) · [Transcript](../work/phase18_smoothing_depth.log)

