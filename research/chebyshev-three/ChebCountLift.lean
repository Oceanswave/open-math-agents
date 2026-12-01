import ChebThreeCorollary

namespace ChebCountLift
open Finset

/-- For two numbers that are one modulo d, multiplication linearizes modulo d². -/
theorem linear_pair {d a b : ℤ} (ha : Int.ModEq d 1 a) (hb : Int.ModEq d 1 b) :
    Int.ModEq (d*d) (a+b-1) (a*b) := by
  obtain ⟨u,hu⟩ := ha.dvd
  obtain ⟨v,hv⟩ := hb.dvd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u*v, ?_⟩
  calc
    a*b-(a+b-1) = (a-1)*(b-1) := by ring
    _ = _ := by rw [hu,hv]; ring

theorem product_linear {ι : Type*} (I : Finset ι) (a : ι → ℤ) (d : ℤ)
    (h : ∀ i ∈ I, Int.ModEq d 1 (a i)) :
    Int.ModEq (d*d) (1 + ∑ i ∈ I, (a i-1)) (∏ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hI (j) (hj : j ∈ I) := h j (mem_insert_of_mem hj)
    have hp : Int.ModEq d 1 (∏ j ∈ I, a j) := by
      simpa using Int.ModEq.prod hI
    have hl := linear_pair (h i (mem_insert_self ..)) hp
    rw [sum_insert hi,prod_insert hi]
    have ht := ((ih hI).add_left (a i-1))
    convert ht.trans (by convert hl using 1; ring) using 1; ring

/-- The sum of the complementary factors linearizes even if its value is unknown. -/
theorem sum_linear {ι : Type*} (I : Finset ι) (a y : ι → ℤ) (d T : ℤ)
    (ha : ∀ i ∈ I, Int.ModEq d 1 (a i))
    (hy : ∀ i ∈ I, Int.ModEq d 1 (y i))
    (hm : ∀ i ∈ I, a i * y i = T) (hp : ∏ i ∈ I, a i = T) :
    Int.ModEq (d*d) (∑ i ∈ I, y i) (1+((I.card:ℤ)-1)*T) := by
  have term (i) (h : i ∈ I) : Int.ModEq (d*d) ((a i-1)+y i) T := by
    have v := linear_pair (ha i h) (hy i h)
    rw [hm i h] at v
    convert v using 1; ring
  have total := Int.ModEq.sum term
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at total
  have P := product_linear I a d ha
  rw [hp] at P
  have v := (total.sub P).add_right 1
  convert v using 1 <;> ring

end ChebCountLift

namespace ChebCountLift
open Finset

def sign (n p : ℕ) : ℤ := if p-1 ∣ n-1 then 1 else -1

theorem signed_linear {n : ℕ} (sq : Squarefree n) (d : ℤ)
    (hn : Int.ModEq d 1 (-(n:ℤ))) (hne : ¬Int.ModEq d 1 (n:ℤ))
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d 1 (-sign n p * p))
    : Int.ModEq (d*d) (∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ))
        (1+((n.primeFactors.card:ℤ)-1)*(-(n:ℤ))) := by
  let a (p : ℕ) := -sign n p * (p:ℤ)
  let y (p : ℕ) := sign n p * ((n/p:ℕ):ℤ)
  have hm (p : ℕ) (hp : p ∈ n.primeFactors) : a p*y p = -(n:ℤ) := by
    have prod : (p:ℤ)*((n/p:ℕ):ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    dsimp only [a,y,sign]
    split <;> simp_all
  have ab : |∏ p ∈ n.primeFactors, a p| = (n:ℤ) := by
    rw [Finset.abs_prod]
    calc
      _ = ∏ p ∈ n.primeFactors, (p:ℤ) := by
        apply prod_congr rfl; intro p _
        dsimp only [a,sign]
        split <;> simp
      _ = _ := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq]
  have hp : ∏ p ∈ n.primeFactors, a p = -(n:ℤ) := by
    rcases eq_or_eq_neg_of_abs_eq ab with eq | eq
    · exfalso; apply hne
      have hprod : Int.ModEq d 1 (∏ p ∈ n.primeFactors, a p) := by
        simpa [a] using Int.ModEq.prod cong
      rwa [eq] at hprod
    · exact eq
  apply sum_linear n.primeFactors a y d (-(n:ℤ)) cong _ hm hp
  intro p hmem
  have h := (cong p hmem).mul_right (y p)
  change Int.ModEq d (1*y p) (a p*y p) at h
  rw [one_mul,hm p hmem] at h
  exact hn.trans h.symm

theorem signed_quotient {n : ℕ} (sq : Squarefree n) (d t : ℤ)
    (hn : Int.ModEq d 1 (-(n:ℤ))) (hne : ¬Int.ModEq d 1 (n:ℤ))
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d 1 (-sign n p * p))
    (sum : ∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ) = 1+(n:ℤ)*t) :
    Int.ModEq (d*d) (1-(n.primeFactors.card:ℤ)) t := by
  have v := signed_linear sq d hn hne cong
  rw [sum] at v
  let z : ℤ := t-(1-(n.primeFactors.card:ℤ))
  have nz : d*d ∣ (n:ℤ)*z := by
    convert v.symm.dvd using 1 <;> dsimp [z] <;> ring
  have nd : d ∣ ((n:ℤ)+1) := by
    convert hn.symm.dvd using 1 <;> ring
  have one : d*d ∣ (((n:ℤ)+1)*((n:ℤ)+1))*z := dvd_mul_of_dvd_left (mul_dvd_mul nd nd) _
  have two : d*d ∣ ((n:ℤ)+2)*((n:ℤ)*z) := dvd_mul_of_dvd_right nz _
  apply Int.modEq_iff_dvd.mpr
  change d*d ∣ z
  have eq : (((n:ℤ)+1)*((n:ℤ)+1))*z - ((n:ℤ)+2)*((n:ℤ)*z) = z := by ring
  have h := dvd_sub one two
  rwa [eq] at h

theorem signed_count {n : ℕ} (sq : Squarefree n) (d : ℤ)
    (hn : Int.ModEq d 1 (-(n:ℤ))) (hne : ¬Int.ModEq d 1 (n:ℤ))
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d 1 (-sign n p * p))
    (sum : ∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ) = 1) :
    Int.ModEq (d*d) 1 (n.primeFactors.card:ℤ) := by
  have v := signed_quotient sq d 0 hn hne cong (by simpa using sum)
  convert v.add_right (n.primeFactors.card:ℤ) using 1 <;> ring

private abbrev Periods (n : ℕ) := ∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∨ p+1 ∣ n-1

theorem signed_three {n p : ℕ} (hn : 1<n) (r : n%3=2) (hp : p ∈ n.primeFactors)
    (hs : Periods n) : Int.ModEq 3 1 (-sign n p * p) := by
  have div := Nat.dvd_of_mem_primeFactors hp
  have no : ¬3 ∣ p := fun h => (by omega : ¬3 ∣ n) (h.trans div)
  have small := (Nat.prime_of_mem_primeFactors hp).two_le
  have k : ¬3 ∣ n-1 := by omega
  by_cases h : p-1 ∣ n-1
  · have bad : ¬3 ∣ p-1 := fun v => k (v.trans h)
    simp only [sign,if_pos h,neg_one_mul,Int.ModEq]; omega
  · have bad : ¬3 ∣ p+1 := fun v => k (v.trans ((hs p hp).resolve_left h))
    simp only [sign,if_neg h,neg_neg,one_mul,Int.ModEq]; omega

theorem signed_four {n p : ℕ} (hn : 1<n) (odd : Odd n) (r : n%4=3)
    (hp : p ∈ n.primeFactors) (hs : Periods n) : Int.ModEq 4 1 (-sign n p * p) := by
  have op := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have small := (Nat.prime_of_mem_primeFactors hp).two_le
  have k : ¬4 ∣ n-1 := by omega
  by_cases h : p-1 ∣ n-1
  · have bad : ¬4 ∣ p-1 := fun v => k (v.trans h)
    simp only [sign,if_pos h,neg_one_mul,Int.ModEq]; omega
  · have bad : ¬4 ∣ p+1 := fun v => k (v.trans ((hs p hp).resolve_left h))
    simp only [sign,if_neg h,neg_neg,one_mul,Int.ModEq]; omega

end ChebCountLift

namespace ChebCountLift

abbrev ChebyshevCandidate (n : ℕ) : Prop :=
  Int.ModEq (n : ℤ)
    (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n:ℤ)-1)).eval (k:ℤ)) (-1)

/-- With arbitrarily many primes, the signed cofactor quotient retains the lifted residues. -/
theorem polynomial_quotient {n : ℕ} (hn : 1<n) (hc : ¬ n.Prime) (h : ChebyshevCandidate n) :
    ∃ t : ℤ, (∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ)) = 1+(n:ℤ)*t ∧
      (n%3=2 → Int.ModEq 9 (1-(n.primeFactors.card:ℤ)) t) ∧
      (n%4=3 → Int.ModEq 16 (1-(n.primeFactors.card:ℤ)) t) ∧
      (n%12=11 → Int.ModEq 144 (1-(n.primeFactors.card:ℤ)) t) := by
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq h
  have odd := OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn hc sq h
  have cond := fun (p : ℕ) (hp : p ∈ n.primeFactors) =>
    OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn odd h hp
  have periods : Periods n := fun p hp => (cond p hp).imp And.left And.left
  have div : (n:ℤ) ∣ (∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ)) - 1 :=
    ChebThree.integral sq cond
  obtain ⟨t,ht⟩ := div
  have sum : (∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ)) = 1+(n:ℤ)*t := by omega
  have three (r : n%3=2) : Int.ModEq 9 (1-(n.primeFactors.card:ℤ)) t :=
    signed_quotient sq 3 t (by simp only [Int.ModEq]; omega) (by simp only [Int.ModEq]; omega)
      (fun p hp => signed_three hn r hp periods) sum
  have four (r : n%4=3) : Int.ModEq 16 (1-(n.primeFactors.card:ℤ)) t :=
    signed_quotient sq 4 t (by simp only [Int.ModEq]; omega) (by simp only [Int.ModEq]; omega)
      (fun p hp => signed_four hn odd r hp periods) sum
  refine ⟨t,sum,three,four,fun r => ?_⟩
  have ht := (three (by omega)).dvd
  have hf := (four (by omega)).dvd
  apply Int.modEq_iff_dvd.mpr
  omega

/-- Necessary conditions on the factor count, directly from the polynomial congruence. -/
theorem polynomial_counts {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (h : ChebyshevCandidate n)
    (small : n.primeFactors.card ≤ 650) :
    (n%3 ≠ 1 → n.primeFactors.card%9=1) ∧
    (n%4 = 3 → n.primeFactors.card%16=1) ∧
    (n%12 = 11 → n.primeFactors.card%144=1) := by
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq h
  have odd := OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn hc sq h
  have cond := fun (p : ℕ) (hp : p ∈ n.primeFactors) =>
    OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn odd h hp
  have periods : Periods n := fun p hp => (cond p hp).imp And.left And.left
  have five := OMA.R_mse_2615963_R3.five_le_card_primeFactors hn hc sq odd cond
  have sum := (ChebyshevSupport.exact_and_odd hn sq odd five small cond).1
  have three (r : n%3≠1) : n.primeFactors.card%9=1 := by
    have nd : ¬ 3 ∣ n := fun dv => (by omega : ¬5421 < n.primeFactors.card)
      (ChebThree.composite_multiple_of_three hn hc dv h)
    have r' : n%3=2 := by omega
    have t := signed_count sq 3 (by simp only [Int.ModEq]; omega)
      (by simp only [Int.ModEq]; omega) (fun p hp => signed_three hn r' hp periods) sum
    simp only [Int.ModEq] at t; omega
  have four (r : n%4=3) : n.primeFactors.card%16=1 := by
    have t := signed_count sq 4 (by simp only [Int.ModEq]; omega)
      (by simp only [Int.ModEq]; omega) (fun p hp => signed_four hn odd r hp periods) sum
    simp only [Int.ModEq] at t; omega
  refine ⟨three,four,fun r => ?_⟩
  have t := three (by omega)
  have f := four (by omega)
  omega

theorem five_prime_residues {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (h : ChebyshevCandidate n)
    (five : n.primeFactors.card=5) : n%12=1 := by
  have h' := polynomial_counts hn hc h (by omega)
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq h
  have odd := Nat.odd_iff.mp (OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn hc sq h)
  have t : n%3=1 := by by_contra h0; have := h'.1 h0; omega
  have f : n%4≠3 := by intro h0; have := h'.2.1 h0; omega
  omega

/-- In the five-factor case the two periods at 5 cannot be distinguished. -/
theorem five_prime_excludes_five {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) (h : ChebyshevCandidate n)
    (five : n.primeFactors.card=5) : ¬5 ∣ n := by
  have r := five_prime_residues hn hc h five
  intro hd
  have mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hd,by omega⟩
  have sq := OMA.R_mse_2615963_R3.squarefree_of_sum_modEq h
  have odd := OMA.R_mse_2615963_R3.odd_of_sum_modEq OMA.solution hn hc sq h
  rcases OMA.R_mse_2615963_R3.signed_giuga_at_prime OMA.solution hn odd h mem with a|a
  · apply a.2.1
    change 6 ∣ n-1; omega
  · apply a.2.1
    change 4 ∣ n-1; omega

#print axioms five_prime_excludes_five
#print axioms polynomial_quotient
#print axioms polynomial_counts
#print axioms five_prime_residues
end ChebCountLift
