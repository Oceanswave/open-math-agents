# Shared digits and rational separation through 32 million Farey rows

All fixed points of Minkowski’s question-mark function in the open lower half interval have the same first **36,586,457 binary digits**. The two endpoint fractions of the certified cell first differ at the following digit. The Lean certificate reaches Farey row 32,000,000. An independent GMP program reconstructs every new block starting at the previously checked row 20,000,000. [Prefix theorem](FareyFrontier32000000.lean) · [Exact final cell](GapJump32000000.lean) · [GMP replay](verify_thirty_two_million_frontier.py)

An additional fixed point would force a reduced rational `p/q ∈ (5/12,3/7)` satisfying both inequalities

```
q > 2^18293230
q² |?(p/q) − p/q| < 242/1967.
```

The error threshold is unconditional under the additional-fixed-point hypothesis. To obtain it, assume all the relevant Farey vertices meet a floor of `242/1967`. This also implies the earlier `49/400` floor, confining the first-reversal angle to its certified interval. At that angle, the signed errors at the center-side neighbor, its sixth successor, and the opposite neighbor give eight possible sign combinations. Each combination yields three incompatible affine inequalities for the normalized displacement and denominator mass. Thus some rational violates the assumed floor. The new finite certificate supplies the denominator bound. [Three-vertex argument](ConfinedFanFloor.lean) · [Combined theorem and axiom audit](ConfinedFrontier32000000.lean)

There is a stronger conclusion if all the relevant vertices meet the smaller floor of `49/400`. In that case the first-reversal dyadic anchor has exponent greater than 36,586,453 and odd Farey denominator part at least 9,689,446,214,675. Every iterate of that same dyadic stays on one side of the anchor and within one sixty-fourth of its mesh spacing. [Full alternative with its hypotheses](ConfinedFrontier32000000.lean)
