import ChebThreeH1
import ChebBillionCertificate

namespace ChebBillionCorollary

/-- A necessary restriction on every composite candidate in the 11 modulo 12 branch. -/
theorem envelope {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (r : n%12=11)
    (h : Int.ModEq (n:ℤ)
      (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n:ℤ)-1)).eval (k:ℤ)) (-1)) :
    ∃ t : ℤ, Int.ModEq 144 (1-(n.primeFactors.card:ℤ)) t ∧
      68719476736*|t| < 3*(n.primeFactors.card:ℤ)+65315056508 := by
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq h
  have odd := OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn hc sq h
  exact ChebCountLift.count_envelope hn sq odd r
    (fun p hp => OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn odd h hp)

/-- Below the first nonzero quotient the support size has just one possible residue. -/
theorem one_modulo_144 {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (r : n%12=11)
    (h : Int.ModEq (n:ℤ)
      (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n:ℤ)-1)).eval (k:ℤ)) (-1))
    (small : n.primeFactors.card ≤ 1134806742) : n.primeFactors.card%144=1 := by
  obtain ⟨t,ht,bound⟩ := envelope hn hc r h
  change (1-(n.primeFactors.card:ℤ))%144=t%144 at ht
  rcases le_total 0 t with v|v
  · rw [abs_of_nonneg v] at bound; omega
  · rw [abs_of_nonpos v] at bound; omega

/-- Residue 73 is the farthest from 1 on the circle modulo 144. -/
theorem residue_73 {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (r : n%12=11)
    (h : Int.ModEq (n:ℤ)
      (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n:ℤ)-1)).eval (k:ℤ)) (-1))
    (c : n.primeFactors.card%144=73) : 1627495756162 ≤ n.primeFactors.card := by
  obtain ⟨t,ht,bound⟩ := envelope hn hc r h
  change (1-(n.primeFactors.card:ℤ))%144=t%144 at ht
  rcases le_total 0 t with v|v
  · rw [abs_of_nonneg v] at bound; omega
  · rw [abs_of_nonpos v] at bound; omega

#print axioms envelope
#print axioms one_modulo_144
#print axioms residue_73
end ChebBillionCorollary
