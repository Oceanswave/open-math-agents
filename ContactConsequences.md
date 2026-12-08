# Five additional project steps settled by excluding fixed contacts

The project checker accepted standalone proofs for five open steps. Each source has the exact project proposition as its conclusion. The JSON in the same directory records the accepted verdict, its prerequisite and the checker’s axiom audit.

| Project target | Conclusion | Submission |
|---|---|---|
| oeis-a048820.R1.H3.R13.H1.R2.H3 | There exists a question-mark function with no fixed local extremum of its displacement in the lower half-interval. | [Lean](project-contact-consequences/oeis-a048820.R1.H3.R13.H1.R2.H3.lean) · [Verdict](project-contact-consequences/oeis-a048820.R1.H3.R13.H1.R2.H3-verdict.json) |
| oeis-a048820.R1.H3.R17.H1.R1.H2 | At most one fixed contact lies in the seed interval. In fact there are none. | [Lean](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2.lean) · [Verdict](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2-verdict.json) |
| oeis-a048820.R1.H3.R17.H1.R1.H2.R1.H1 | The required bounded-complexity implication for a hypothetical fixed contact holds. | [Lean](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2.R1.H1.lean) · [Verdict](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2.R1.H1-verdict.json) |
| oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1 | The required rotation-word implication for a hypothetical fixed contact holds. | [Lean](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1.lean) · [Verdict](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1-verdict.json) |
| oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1.R1.H1 | The required palindromic-factor implication for a hypothetical fixed contact holds. | [Lean](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1.R1.H1.lean) · [Verdict](project-contact-consequences/oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1.R1.H1-verdict.json) |

The first proof constructs the function and applies the contact-exclusion theorem at every fixed point in the lower half. The other four discharge implications whose hypotheses require a fixed contact. Together with the already checked sibling theorem, the first result makes each individual sibling-cell occupancy query decidable. The remaining question is whether every discarded sibling is empty. [Five project propositions in Lean](ContactConsequences.lean) · [Computable fixed set](ComputableUnitFixedSet.md)

