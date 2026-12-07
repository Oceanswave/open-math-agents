import SingleForkReduction
import SingleForkTest
namespace MinkowskiSeparation.Bisection
theorem single_test_witness : OMA.R_oeis_a048820_R1_H3_R13_H1_R1.H2:=by
  change ∀ n:ℕ,4096 ≤ n → (¬∃ t:ℕ,extinct t (other (registers n))=true) →
    0 < margin (registers n) ∧ min (registers n).1 (registers n).2.1 ≤ (2:ℤ)^lifeTest (registers n)*margin (registers n)
  intro n _ none
  apply persistent_test
  intro t
  cases eq:extinct t (other (registers n)) with
  | false=>rfl
  | true=>exact (none ⟨t,eq⟩).elim
end MinkowskiSeparation.Bisection
#print axioms MinkowskiSeparation.Bisection.single_test_witness
