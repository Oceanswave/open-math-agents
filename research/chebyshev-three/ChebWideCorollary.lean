import ChebThreeH1
import ChebWideCertificate

namespace ChebWideCorollary
/-- A composite candidate that is 11 modulo 12 needs one modulo 144 prime factors
through 151,323 factors, without a bound on the individual primes. -/
theorem count_eleven {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (r : n%12=11)
    (h : Int.ModEq (n:ℤ)
      (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n:ℤ)-1)).eval (k:ℤ)) (-1))
    (bound : n.primeFactors.card ≤ 151323) : n.primeFactors.card%144=1 := by
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq h
  have odd := OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn hc sq h
  have cond := fun (p : ℕ) (hp : p ∈ n.primeFactors) =>
    OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn odd h hp
  have exactSum := ChebThree.wide_eleven_exact hn sq odd r cond bound
  have per := fun p hp => (cond p hp).imp And.left And.left
  have t := ChebCountLift.signed_count sq 3 (by simp only [Int.ModEq]; omega)
    (by simp only [Int.ModEq]; omega) (fun p hp => ChebCountLift.signed_three hn (by omega) hp per) exactSum
  have f := ChebCountLift.signed_count sq 4 (by simp only [Int.ModEq]; omega)
    (by simp only [Int.ModEq]; omega) (fun p hp => ChebCountLift.signed_four hn odd (by omega) hp per) exactSum
  simp only [Int.ModEq] at t f
  omega

#print axioms count_eleven
end ChebWideCorollary
