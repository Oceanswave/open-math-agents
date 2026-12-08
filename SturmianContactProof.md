# Finite repetitions in every Sturmian factor

Let \(0<\alpha<1\) be irrational and \(\beta\) real. Write 0 for an increase in \(\lfloor\beta+i\alpha\rfloor\) from \(i\) to \(i+1\), and 1 otherwise. Given \(C\ge0\), among the first \(400(C+3)\) digits there are equal blocks of length \(t\) starting at two positions \(0\le a<b\) with \(t\ge b+C\). The bound is uniform in both the slope and intercept. Changing the intercept covers a factor starting at any position. Complementing every digit preserves the asserted equality. Related results of Bugeaud and Kim concern the exponent of repetition of infinite Sturmian words. The following finite argument is self-contained. [Lean theorem](SturmianAllSlopes.lean) · [Bugeaud and Kim](https://arxiv.org/abs/1510.00279)

## The visits that interrupt a repetition

Take consecutive convergents with denominators \(q_k,q_{k+1}\), numerator \(p_k\), and signed error \(e_k=q_k\alpha-p_k\). A comparison shifted by \(q_k\) costs no digit changes on a block \([a,a+L)\) if
\[
 \lfloor\beta+i\alpha+e_k\rfloor=\lfloor\beta+i\alpha\rfloor
 \qquad(a\le i\le a+L).
\]
Call a failure of this equality a visit. At a visit, after subtracting an integer the rotation coordinate lies in \([-e_k,0)\) if \(e_k>0\), or \([0,-e_k)\) if \(e_k<0\). Unimodularity implies that for \(0<Q<q_{k+1}\), \(|Q\alpha-P|\ge|e_k|\) for every integer \(P\). In fact the lattice coefficients of \((P,Q)\) in the two-convergent basis have opposite signs or the second coefficient is zero, and the first coefficient has absolute value at least one. The two signed errors have opposite signs, so their contributions add in absolute value. [Lattice proof](RotationBestApproximation.lean) · [Digit and visit identities](MechanicalDigitStrips.lean)

Two different visits of type \(k\) are therefore at least \(q_{k+1}\) indices apart. Visits of types \(k+1,k+2\) are at least \(q_{k+1}\) apart as well. Their strips are on opposite sides of zero, and the absolute difference after subtracting integers is strictly between zero and \(|e_{k+1}|+|e_{k+2}|\le|e_k|\). Equal indices would give a nonzero integer of absolute value less than one. [Separation proof](SturmianFiniteRepetition.lean)

## A finite contradiction

Put \(e=C+3\), and suppose there is no requested repetition by \(400e\). For any \(q=q_k\le70e\), there is a visit \(t_k\le q+C\). Otherwise the starts 0 and \(q\) agree for \(q+C\) digits. Starting at \(a=t_k+1\), a second visit must occur by \(a+(a+q+C)\), or the starts \(a,a+q\) agree for \(a+q+C\) digits. All the relevant positions fit since \(4q+3C+2\le400e\). The two visits are spaced by at least \(q_{k+1}\). In particular
\[
       q_{k+1}-q_k-e\le t_k\le q_k+e,\qquad q_{k+1}\le2q_k+2e.
\]

Take the first \(k\) with \(q_k>2e\), starting with \(q_0=1\). The upper bound just proved yields \(q_k\le6e,\ q_{k+1}\le14e,\ q_{k+2}\le30e,\ q_{k+3}\le62e\). Write \(i,j,\ell\) for contacts with the three strips \(k+1,k+2,k+3\) in the indicated time windows. If \(j+q_{k+1}\le i\), then \(j\le e\). But \(j\ge q_{k+3}-q_{k+2}-e\ge q_{k+1}-e>e\). Thus \(j\ge i+q_{k+1}\), and likewise \(\ell\ge j+q_{k+2}\). The lower bound on \(i\) and upper bound on \(\ell\) now give \(q_{k+3}\ge2q_{k+2}-2e\). Its next partial quotient cannot be at least two, since that would give \(q_{k+3}\ge2q_{k+2}+q_{k+1}>2q_{k+2}+2e\). If it is one, \(q_{k+3}=q_{k+2}+q_{k+1}\), forcing \(q_{k+2}-q_{k+1}\le2e\), whereas this difference is at least \(q_k>2e\). [Finite schedule](SturmianRepeatSchedule.lean) · [Euclidean construction](RotationConvergents.lean)

## Application to the question-mark function

The cutoff argument for a putative fixed local extremum gives arbitrarily long mechanical factors of length \(L\), in the binary digits or their complement, starting at \(T_L=o(L)\). Given \(C\), take such an \(L\) with \(400(T_L+C+3)\le L\). Applying the finite theorem inside this factor with requested excess \(T_L+C\) gives two equal blocks in the original digits with \(t\ge b+C\), where \(b\) is now the absolute position of the second block. This contradicts bad approximability at a fixed local extremum. This finishes the written argument by a direct repetition proof, independent of the published factor-complexity estimate. The infinite geometric cutoff argument is in the earlier note. Its implication for fixed contacts is the remaining premise of the new native reduction. [Cutoff proof](NoFixedContact.md) · [Lean deduction](SturmianContactCriterion.lean) · [Project reduction and checker verdicts](project-sturmian-contact)

There is a stronger consequence for an irrational nonnegative number \(x\) admitting such factors. Given \(D\), choose a patch of length \(400(C+3)\) at offset \(T\) where \(C\ge402T+1200+2D\). The inequalities on the local starts imply \(200t\ge201(T+b)+D\). Equal blocks in the binary expansion yield an approximant with \(q=2^{T+b}-2^{T+a}\) and \(q^2|x-p/q|<2^{T+b-t}\). For any prescribed denominator bound there is therefore a larger denominator with
\[
        q\,\big(q^2|x-p/q|\big)^{200}<2^{-D}.
\]
Irrationality excludes bounded denominators because the distances from each fixed \(qx\) to the integers have a positive minimum. In particular the irrationality exponent is at least \(2+1/200\). [Quantitative proof](SturmianApproximationExponent.lean) · [Unbounded denominators](SturmianLargeDenominators.lean)

The preceding native complexity reduction used a natural-valued floor to encode binary digits. Its Diophantine premise now explicitly requires \(x\ge0\). Negative inputs have constant zero digits under this convention. The application takes \(5/12<x<3/7\). Both the corrected reduction and its terminal bad-approximation proof passed another project check. [Corrected files and verdicts](project-contact-complexity)

