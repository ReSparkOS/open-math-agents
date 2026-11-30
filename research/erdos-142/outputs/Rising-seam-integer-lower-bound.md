# Opening a horizontal seam gives a lower-bound coefficient of 2.6437811269672267

**LEAN-CHECKED.** For all sufficiently large integers \(N\) there is a finite \(S\subseteq\{1,\dots,N\}\) such that \(a+z=2b\) with \(a,b,z\in S\) forces \(a=b=z\), and
\[
       |S|\ \ge\ N\, 2^{-2.6437811269672267\sqrt{\log_2 N}} .
\]
The improved coefficient comes from three position-dependent lifts of a planar tile. The former independently checked coefficient was \(2.6463336594379143\). The theorem concerns the lower bound; the matching upper bound in Erdős #142 remains open. [Integer theorem](RisingSeamHeadline.lean) · [Exact logarithm enclosure](RisingSeamCoefficient.lean)

**LEAN-CHECKED.** Start with the [notched ridge](Notched-ridge-integer-lower-bound.md). In physical coordinates keep the old points satisfying \(y>t(x-c)\). In doubled coordinates take the base
\[
 X>1/2,\qquad 2X+Y<2b,\qquad 10^{-8}<Y<t(1+X-2c),
\]
where \(b=4321967500001358019/5432076000000000000\), \(c=293/457\), \(t=5/37\). Its physical lifts are \(((X+i)/2,(Y+j)/2)\). Include tags \(00\) and \(11\) over the whole base. Include \(01\) exactly where \(2X+Y>4b-2\). The continuously varying cutoff for this third tag gives more area near the top of the wedge. The area proof, which restricts to explicit measurable cells, gives total mass at least \(0.2978391559961351\). [Base and tags](RisingSeamFrame.lean) · [Mass](RisingSeamMass.lean)

**LEAN-CHECKED.** If both endpoints are old, their midpoint cannot be in the new wedge. With one old and one new endpoint, a new middle must satisfy \(2Y_{\rm middle}\le Y_{\rm endpoint}\). Two new endpoints with a new middle obey an ordinary midpoint equation in the base and have identical endpoint tags. These three facts permit a bounded height on the enlarged tile. The height on the wedge sits above the bound for the entire previously constructed tile, which also handles rows with an old middle. The transfer to the integer interval is applied to the augmented height. [Old endpoint separation](RisingSeamOldSum.lean) · [Mixed returns](RisingSeamReturn.lean) · [Transfer across successive patches](IteratedTopPatch.lean)

**LEAN-CHECKED.** The preceding construction with a fixed cutoff \(X>29/50\) for tag \(01\), slope \(1/25\), and parameters \(b=79/100,c=129/200\) gives coefficient \(2.6452534526274202\). Both interval statements can be rebuilt from an empty project-module directory with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Run `bash /path/to/work/phase19_check_shifted_cut.sh phase37_seams_clean.py` from the matching Lake project. [First theorem](TiltedSeamHeadline.lean) · [Rebuild driver](../work/phase37_seams_clean.py) · [Why the sloping cut helps](Sharp-price-for-a-variable-seam-opening.md)

