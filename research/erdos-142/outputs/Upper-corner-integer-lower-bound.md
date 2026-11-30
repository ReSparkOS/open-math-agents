# An upper corner on the retuned ridge

**LEAN-CHECKED.** For all sufficiently large positive integers $N$,
$$
r_3(N)\ge N\,2^{-2.646356057728096\sqrt{\log_2N}} .
$$
Here $r_3(N)$ counts the largest subset of $\{1,\ldots,N\}$ avoiding ordinary three-term progressions with distinct endpoints. The prior retuned ridge gave $2.646363543977$. Both statements have the same square-root exponent. [Integer theorem](UpperCornerHeadline.lean) · [Independent restatement for actual sets of integers](../work/phase35_upper_interval_scope.lean) · [Prior ridge](Retuned-ridge-and-reciprocal-sector-certificate.md)

**LEAN-CHECKED.** The construction uses a different subset of the torus. Start from the retuned planar witness. Keep the 17 affine strips, omit its zero-mass first reciprocal sector, and trim the next reciprocal sector by imposing $x>371/1278+1/360$. The other five reciprocal sectors stay in the construction. On the doubled torus let
$$
 A=\frac{505}{639},\qquad D=\frac1{360},\qquad \eta=10^{-8},\qquad v(w)=w_1+w_2-1-A.
$$
Add the physical lifts $(w+(i,j))/2$ with $(i,j)=(0,0),(0,1),(1,0)$ of the triangle $w_1<A+D$, $w_2<1$, $v(w)>\eta$ inside the unit square. Removing the thin strip opens space for those three triangles. Their total area is $3(D-\eta)^2/8$, and the combined certified area is at least **0.2971369455528672**. This exceeds the previous $0.297136$ ceiling for the specified single-shoulder optimization. [Area proof](UpperCornerMass.lean) · [Scope of the previous ceiling](Nonuniform-shoulders-on-the-flat-family.md)

**LEAN-CHECKED.** No two retained old endpoints have a new midpoint. A mixed row from a new endpoint to a new midpoint has $v_{\rm end}\ge2v_{\rm mid}$. For an all-new row, the endpoint sheet labels agree and the decoded points form an ordinary midpoint row. For old height bound $B$, put $C=2\max(0,B)+2$. The explicit new height is
$$
 C+\frac{C+4}{\eta^2}v(w)^2+\frac{\|w\|^2}{2}.
$$
On a mixed row the quadratic in $v$ pays for the height offset. On an all-new row the Euclidean term pays for the squared physical chord. This fixed bounded height gives the planar transfer with quadratic grid cap. [Rational cell exclusions](UpperCornerCells.lean) · [Coverage](UpperCornerHull.lean) · [Height extension](TopPatchTransfer.lean) · [Coefficient enclosure](UpperCornerCoefficient.lean)

**COMPUTED.** A separate verifier reads the old Lean cell declarations and checks the cropped cells directly, including the curved inequalities and the boundary conventions. Its direct nonlinear run reports 61 unsatisfiable counterexample queries. [Referee](../work/phase35_corner_referee.py) · [Exact nonlinear transcript](../work/phase35_corner_referee_nonlinear.log)

## Reproduction

Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. From the pinned Lake project, with the absolute path of the research directory in the shell variable research, run:

```sh
bash "$research/work/phase19_check_shifted_cut.sh" phase35_upper_clean.py
python "$research/work/phase35_corner_referee.py" --area-only
python "$research/work/phase35_corner_referee.py" --exact
```

The area-only check uses standard Python. The independent row queries additionally require the Python Z3 interface. The Lean driver reconstructs the transitive project source closure in an empty directory and checks the headline against explicit finite subsets of ordinary integers.
