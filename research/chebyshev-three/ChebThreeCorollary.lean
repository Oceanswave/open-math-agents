import ChebThreeH1
import ChebThreeCertificate

namespace ChebThree

/-- A composite multiple of three satisfying the Chebyshev sum congruence
has more than 5421 distinct prime divisors. -/
theorem composite_multiple_of_three {n : ℕ} (hn : 1 < n) (composite : ¬ n.Prime)
    (three : 3 ∣ n)
    (hs : Int.ModEq (n : ℤ)
      (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n : ℤ) - 1)).eval (k : ℤ)) (-1)) :
    5421 < n.primeFactors.card := by
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq hs
  have odd := OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn composite sq hs
  have cond := fun (p : ℕ) (hp : p ∈ n.primeFactors) =>
    OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn odd hs hp
  have least := OMA.R_mse_2615963_R3.five_le_card_primeFactors hn composite sq odd cond
  exact large_support hn sq odd three least cond table ChebThreeTable8.total

#print axioms composite_multiple_of_three
end ChebThree
