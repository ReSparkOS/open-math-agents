# A parity height for a conjectured four-progression-free alphabet

**LEAN-CHECKED.** [The formal statement of Conjecture 2.4](EKLFourDigitWords.lean) uses words indexed by the coordinates of the authors' finite group, the multiplicity of each specified digit, their exact divisibility assumption, and a common modular step. The conclusion says the step is zero. [The scalar proof and its extension to vectors](EKLFourDigitRows.lean) also cover composite moduli of the indicated form. A fresh build of both files on Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` reported only `propext`, `Classical.choice`, and `Quot.sound` for the nine audited theorems. With that Mathlib built, run `bash work/check_ekl_four_digit.sh /path/to/mathlib` from the research directory. [Rebuild script](../work/check_ekl_four_digit.sh)

**PROVED ON PAPER.** Let $m=4t+1$ with $t\ge3$ an integer, and use representatives $0,\ldots,m-1$. Put

$$
D=\{0,1,\ldots,2t\}\cup\{2t+2\},\qquad H(x)=x^2+6t\,\boldsymbol1_{x\text{ odd}}.
$$

Every nonconstant four-term arithmetic progression in $D\subset\mathbb Z/m$ has positive endpoint-minus-middle height sum. Consequently, for every positive integer $n$, each set of words in $D^n$ with a fixed total height is free of four-term arithmetic progressions with nonzero difference in $(\mathbb Z/m)^n$.

This proves Conjecture 2.4 of Elsholtz, Klahn and Lipnik. Their statement assumes $m=p\ge13$ is a prime congruent to 1 modulo 4 and $(p+3)/2\mid n$. Their set $S(D,n)$ consists of words in which each digit occurs exactly $n/|D|$ times, so it lies in one height level. [Original conjecture, *Designs, Codes and Cryptography* 91 (2023)](https://doi.org/10.1007/s10623-022-01145-w) · [Authors’ PDF, p. 3](https://arxiv.org/pdf/2211.02588#page=3)

## Proof

Reversal preserves the height sum, so choose the orientation with step $1\le d\le2t$. On an ordinary progression with this step, the quadratic contributes $4d^2$. For even $d$, all parities agree. For odd $d$, one digit of each parity occurs in the two outer positions and in the two inner positions. The parity contribution therefore vanishes on every ordinary progression.

If $d\le2t-2$, wrapping would require a downward step of size $m-d\ge2t+3$, exceeding the diameter of $D$. Two cases remain.

* For $d=2t$ one has $2d\equiv-1\pmod m$. Each of the first two digits must belong to $D\cap(D+1)=[1,2t]\cap\mathbb Z$. No two members have difference $2t\pmod m$.
* For $d=2t-1$ one has $2d\equiv-3\pmod m$. Each of the first two digits must belong to $E=D\cap(D+3)=([3,2t]\cap\mathbb Z)\cup\{2t+2\}$. The only $x\in E$ with $x+d\in E\pmod m$ is 3. Indeed, adding $d$ to the interval $[3,2t]$ starts at its isolated target $2t+2$ and never wraps, while adding $d$ to $2t+2$ gives 0 modulo $m$. The sole row is $(3,2t+2,0,2t-1)$. The quadratic contributes $6-12t$. Both outer digits are odd and both inner digits are even, contributing $12t$. The total is 6.

A nonconstant vector progression has at least one nonconstant coordinate. Summing the coordinate inequalities gives a positive height difference, whereas four words of equal total height give difference zero. This also excludes nonzero steps of order three if the modulus is composite.

## Size of one level

**PROVED ON PAPER.** For every $m=4t+1\ge13$ and $n\ge1$, the largest level gives

$$
r_4((\mathbb Z/m)^n)\ \ge\ \frac{((m+3)/2)^n}{4m^2\sqrt n}.
$$

Take independent uniform digits in $D$. Since $0\le H<m^2$, the variance of one digit height is at most $m^4/4$, by comparing the variance with the expected squared deviation from $m^2/2$. With probability at least $3/4$, the total is within $m^2\sqrt n$ of its expectation. That interval contains at most $2m^2\sqrt n+1$ integers. Some level therefore has probability at least $1/(4m^2\sqrt n)$. The exponential base tends to half the alphabet size as $m\to\infty$. This argument supplies no improvement to the leading coefficient for integer intervals.

## Boundary and reproducibility

**COMPUTED.** The accompanying standard-library checker classifies all oriented nonconstant rows on all 78 moduli $13,17,\ldots,321$. It checks 233,870 ordinary rows and 156 wrapped rows, verifies the stated exact gaps, and checks one complete vector height level. The formula does fail at $m=5$. The four words $(4,2,0,1),(0,1,2,4),(1,0,4,2),(2,4,1,0)$ have the same content and form a proper progression modulo 5. Run `python work/phase55_ekl_parity.py` from the workspace root. [Checker](../work/phase55_ekl_parity.py) · [Recorded output](../work/phase55_ekl_parity.log)

## Literature scope

The journal and arXiv versions both present the statement as Conjecture 2.4. We checked the November 2026 OpenAlex forward citations indexed jointly for the arXiv and journal records. The four mathematical sources found concern three-term-free sets (two papers), full-line avoidance and recurrence constants, respectively. Searches for the exact conjecture and digit description yielded the original paper and its mirrors. We found no previous proof in these searches. This is a dated bibliographic check, without a priority assertion. [OpenAlex citing works](https://api.openalex.org/works?filter=cites:W4311468491) · [Full-line avoidance](https://arxiv.org/abs/2310.03382) · [Recurrence constants](https://arxiv.org/abs/2604.05768)
