# Length of mixed-row chains in the three-term ridge construction

Fix any admissible ridge parameters, with trim $0<\varepsilon\le 10^{-8}$, and use any zero-tag patch contained in the score patch. A mixed step from base site $w$ to base site $z$ means that, for some old point $p$ and some allowed lifts, $(p,\operatorname{lift}(w),\operatorname{lift}(z))$ is a modular three-term progression. The step is labelled $Z$ when its endpoint uses the zero tag and $O$ when it uses an odd tag. The next step may use a different allowed lift of the same base site.

**PROVED ON PAPER.** Every finite chain of $m$ such steps satisfies

$$
m\le 5+\log_2(1/\varepsilon)+\log_2(20/\varepsilon)
 +\frac{4\ln(1+1/(72\varepsilon))}{\ln(73/72)}.
$$

The bound is uniform over the permitted parameters and subpatches. In particular the proposed obstruction from mixed chains of order $1/\varepsilon$ cannot occur. There is a rank with polynomial cap that multiplies by $5/2$ on every mixed step. Whether one can meet the midpoint inequalities on the same tile at that cost remains open.

## Transition estimates

**LEAN-CHECKED.** Write $a=1-w_1$, $b=1-w_2$ and $n=L-a-b$. Put $C=L-\varepsilon$, $A=2C/3$ and $U=2(L-H)$. Here $H$ is the strip's upper bound on $n$. The following statements hold throughout the parameter box.

1. An odd step more than doubles $n$. A zero step more than doubles $a$. Every strip site has $\varepsilon<n<H<1$ and $0<a<1/2$. At any zero endpoint, $a>\varepsilon/40$. See `mixed_odd`, `mixed_zero` and `score_horizontal_floor`.
2. A zero endpoint followed by an odd step has $A<a<U$, its active roof at $a/2$ equals $H$, and its outgoing step satisfies $4\varepsilon\le2b-b'$. No two consecutive odd steps can follow a zero. See `turn_window` and `no_double_odd_after_zero`.
3. For a zero endpoint with coordinate $x$, followed by one odd step and one zero step ending at $y$,

   $$y-x>(x-A)(U-x)+\varepsilon,\qquad y>1/4.$$

   This follows from the admission inequality at the first zero, the odd-step wall inequality, and the fact that the last step more than doubles the intermediate coordinate. See `turn_advance` and `turn_cross_quarter`. Since $a<1/2$ everywhere, a second consecutive zero step is then impossible.

4. $U-A\ge1/36$. If $x,y$ lie in $(A,U)$ and satisfy the advance inequality, then

   $$P(y)\ge\frac{73}{72}P(x),\qquad
   P(x)=\frac{x-A+72\varepsilon}{U-x+72\varepsilon}.$$

   Below the midpoint of $(A,U)$ the numerator increases by a factor of at least $73/72$. Above it the denominator decreases by a factor of at most $71/72$. For $t$ consecutive such transitions Lean proves

   $$(73/72)^t(72\varepsilon)^2\le(1+72\varepsilon)^2.$$

   See `RidgeChainLength.lean`, theorems `turn_factor` and `length_certificate`.

## From transitions to all finite chains

**PROVED ON PAPER.** Split the word of step labels into an initial run of $p$ odd steps, then a run of $q$ zero steps, then the remaining suffix. Either run may be empty. Estimate 1 gives $p\le\log_2(1/\varepsilon)$ and $q\le 1+\log_2(20/\varepsilon)$.

If the suffix is nonempty, it starts with an odd step immediately after a zero. Estimates 2 and 3 rule out both $ZOO$ and $ZOZZ$. Therefore the entire suffix alternates. Let $r$ be its number of odd steps. The suffix has at most $2r$ steps. Mark the zero endpoint immediately before each of those odd steps. The $r$ marked coordinates lie in $(A,U)$ and each consecutive pair satisfies estimate 3. Estimate 4 gives $r-1\le 2\ln(1+1/(72\varepsilon))/\ln(73/72)$. Addition gives the displayed bound, also valid when the suffix is empty.

For each strip site $w$ let $d(w)$ be the maximum length of a mixed chain ending at $w$, including the empty chain. The finite bound ensures this integer maximum exists. Extending a maximizing chain by one edge gives $d(z)\ge d(w)+1$ for every mixed step $w\to z$. Thus $J(w)=(5/2)^{d(w)}$ satisfies the mixed-step amplification with a cap polynomial in $1/\varepsilon$. The outstanding condition for a height is $2J(m)\le J(x)+J(z)$ on all-new midpoint rows. The path-length argument supplies no such inequality.

The geometric estimates and the scalar iteration were checked with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The conversion from tag words to the length estimate, and the construction of the mixed-step rank, are paper arguments. This result concerns the first ridge stage of the three-term construction.
