# A polynomial bound on all digit-count cutoffs

At a hypothetical interior nondyadic fixed local maximum of the question-mark displacement, let L be a trace-selected mediant length and L′ the next such length. There is a constant K depending only on the point such that every factor of length less than L has its rounded zero count once the starting position reaches a cutoff T with

$$
T\le K(L+L')^{64}\le K(3L)^{64}.
$$

The same statement holds for reflected digits at a lower-half fixed local minimum. The bound is uniform over all stages, including stages with very long runs of the same update. [Polynomial cutoff theorem](SelectedStageCutoffs.lean) · [Reflection](InteriorPeakData.lean)

Let b be the retained parent length and a the replaced one. On a step followed by the same choice, the new rate magnitude exceeds one quarter of the retained magnitude. The integer rate separation then makes the additive cutoff test work with j=b+1 whenever a≥9b. This costs at most 9b additional digits. [Nonlast-step estimate](NonlastTraceStep.lean)

For all other steps the general bound gives the new cutoff as less than 2T+18L+C. Write X=L+L′ and Y=L′+L″. If a<9b, then b>L/10. If the update switches, the next retained length is L. In either case 30Y≥31X, so Y⁶⁴≥3X⁶⁴. This absorbs the larger cutoff. On an additive step, Y−X≥b and Y⁶⁴−X⁶⁴≥9b. Induction proves the uniform bound. [Two successive lengths](TwoStepLengthGrowth.lean) · [Independent check on both choices of update](verify_two_step_budget.py)

To rule out local extrema, the outstanding cutoff comparison is to reach even one sufficiently large stage with L>400(T+C+3), where C is the point's repetition constant. The polynomial upper bound alone is insufficient for that comparison. [Necessary lower bound](TransientContactFactors.lean)

