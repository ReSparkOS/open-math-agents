# From a Fourier square to an ordinary subprogression

**PROVED ON PAPER.** Let $A\subset I=\{0,\ldots,N-1\}$ be a nonempty progression-free set of density $0<\alpha<1$. If $\alpha^2N\ge4$, there is an ordinary progression **contained in $I$** of length at least $\sqrt{\alpha N}/84$ on which the density is at least $\alpha+\alpha^2/48$. The square weight below measures density relative to the occupied integer interval throughout. This version can be reapplied after each restriction.

### Finding the frequency on the interval

Write $S_B(\theta)=\sum_{x\in B}e^{2\pi i x\theta}$ and $F=S_A-\alpha S_I$. For each set $B$, integrating $S_B(\theta)^2\overline{S_B(2\theta)}$ over the unit circle gives its ordered count of midpoint triples. The interval has $\lceil N^2/2\rceil$ such triples, since the two endpoints must have the same parity. The count for $A$ is $|A|$. Put

$$D=\alpha^3\lceil N^2/2\rceil-|A|,\qquad
\eta=\frac{D}{N^2(\alpha+\alpha^{3/2}+\alpha^2)}.$$

When $D>0$, some $\theta$ satisfies $|F(\theta)|\ge\eta N$. Indeed the difference of the two count integrands is

$$S_A^2\,\overline{F(2\theta)}
 +\alpha\,F(\theta)(S_A+\alpha S_I)\,\overline{S_I(2\theta)}.$$

Its integral in absolute value is at most $\|F\|_\infty(|A|+\alpha\sqrt{N|A|}+\alpha^2N)$ by Cauchy–Schwarz and Parseval. If $\phi$ is the argument of $F(\theta)$, the square weight $W(x)=|1+\exp(2\pi i x\theta-i\phi)|^2$ has $\sum_x (1_A(x)-\alpha 1_I(x))W(x)=2|F(\theta)|$. Since $\sum_I W\le4N$, its weighted density on $I$ is at least $\alpha+\eta/2$. For $\alpha^2N\ge4$, the exact expression for $\eta$ gives $\eta\ge\alpha^2/12$.

### Removing the weight and iterating

Set $w=\eta/[64\alpha(1-\alpha)]$. The bound $\|F\|_\infty\le2\alpha(1-\alpha)N$ gives $w\le1/32$. When $wN\ge4$, choose $Q=\lfloor\sqrt{N/w}\rfloor$ and use Dirichlet approximation to find $1\le d\le Q$ with $\|d\theta\|\le1/Q$. Put $L=\lfloor wQ\rfloor$. Every residue chain modulo $d$ in $I$ has at least $L$ points because $wQ\le N/Q$. Divide each chain into blocks with lengths between $L$ and $2L-1$, absorbing any remainder in the last block.

Replace the character by its value at the first site of each block. The error in the Fourier sum is at most $(4\pi L/Q)\,2\alpha(1-\alpha)N\le\eta N/2$. Therefore the sum of the absolute balanced block masses is at least $\eta N/2$. The block masses sum to zero, so some block has density at least $\alpha+\eta/4$. Its length is at least $\sqrt{wN}/3$, since $L\ge\sqrt{wN}-w-1$. For $wN<4$, an occupied singleton already gives the same assertions. Substitution of $\eta\ge\alpha^2/12$ yields the stated constants.

Pull the selected progression back to an initial interval using its actual integer parametrization. Its pullback is progression-free, so both the selection and its justification can be repeated. In every successful step the reciprocal density drops by at least $1/49$, while the new length is at least $\sqrt{N/H}$ for $H=84^2/\alpha$ with the initial density $\alpha$. Consequently an AP-free starting set obeys

$$ N < \left(4H/\alpha^2\right)^{\,2^{\lceil49/\alpha\rceil}}.$$

Indeed, if the opposite inequality held, for the next $\lceil49/\alpha\rceil$ steps the length would remain at least $4/\alpha^2$ by the recurrence, contradicting the total available decrease in reciprocal density. This gives the classical $O(1/\log\log N)$ order. The new prime-group conditional formula does not supply a better order here. [Prime-group square](Fourier-square-density-increment.md) · [Roth's original paper](https://doi.org/10.1112/jlms/s1-28.1.104)

### Sharp length scale for single-character flattening

**PROVED ON PAPER.** For $\theta=(\sqrt5-1)/2$, any progression of length $L$ in $[0,N)$ whose character phases lie in one circular arc of width $0<w<1/2$ obeys $(L-1)^2\le3w(N-1)$. Thus the $\sqrt{wN}$ order of this geometric step is sharp as a lemma uniform in the frequency.

For $d\ge1$ let $m$ be nearest to $d\theta$. The nonzero integer $m^2+md-d^2$ factors using the two roots of $t^2+t-1$. The conjugate factor has absolute value at most $\sqrt5\,d+1/2$, giving $\|d\theta\|\ge1/(\sqrt5\,d+1/2)$. Lift the arc to a real interval of width $w$. All successive differences of lifted phases agree because they are congruent modulo one and lie in $[-w,w]$, whose length is less than one. Therefore $(L-1)\|d\theta\|\le w$. Combining this with $d(L-1)\le N-1$ proves the bound. This obstruction concerns the flattening step. A theorem restricting the spectrum of progression-free sets could exploit further information.

**COMPUTED.** On an 18-point AP-free example in $[0,81)$, an explicit square on the three residue classes gives weighted density $7/27$. The selected ordinary progression has density $8/27$. Two more restrictions raise it to $4/9$ and $2/3$. The checker also enumerates every possible difference for three golden-frequency cases, comparing quadratic irrational numbers by exact integer arithmetic. [Checker](../work/phase12_increment_interval.py) · [Output](../work/phase12_increment_interval.log)
