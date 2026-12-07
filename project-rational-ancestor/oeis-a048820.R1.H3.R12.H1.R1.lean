import OMAReductions.R_oeis_a048820_R1_H3_R12

/-! A surviving diagonal cell cannot descend from the depth e² binary interval
of a nondyadic rational p/q with q < 2^e. The e successive blocks of e digits
of p/q each contain both bits, doubling the smaller Farey denominator at
each stage. This removes an explicitly specified family of whole subtrees
from the remaining universal escape test. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R12_H1_R1
def H1 : Prop := ∀ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧
  (∀ n i,V (n+1) (2*i)=V n i) ∧
  (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) → ∀ K:ℕ,∃ n:ℕ,∀ i:ℕ,i < 2^n → (27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n ∧
  (V n i).1*2^n ≤ (i+1)*(V n i).2 ∧ i*(V n (i+1)).2 ≤ (V n (i+1)).1*2^n) → ¬(∃ e p q:ℕ,4 ≤ e ∧ 0 < q ∧ p < q ∧ q < 2^e ∧
  (∀ j:ℕ,¬q∣2^j*p) ∧ e*e ≤ n ∧ i/2^(n-e*e)=2^(e*e)*p/q) →
  ∃ k:ℕ,k ≤ n ∧ let j:=i/2^(n-k)
    K*2^k < (max (V k j).2 (V k (j+1)).2)^2

def H2 : Prop := ∀ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧
  (∀ n i,V (n+1) (2*i)=V n i) ∧
  (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) → ∀ n i:ℕ,i < 2^n → (27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n ∧
  (V n i).1*2^n ≤ (i+1)*(V n i).2 ∧ i*(V n (i+1)).2 ≤ (V n (i+1)).1*2^n) → ¬(∃ e p q:ℕ,4 ≤ e ∧ 0 < q ∧ p < q ∧ q < 2^e ∧
  (∀ j:ℕ,¬q∣2^j*p) ∧ e*e ≤ n ∧ i/2^(n-e*e)=2^(e*e)*p/q)

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R12.H1:=by
  intro escape prune V laws K
  obtain ⟨n,test⟩:=escape V laws K
  exact ⟨n,fun i hi meets=>test i hi meets (prune V laws n i hi meets)⟩
end OMA.R_oeis_a048820_R1_H3_R12_H1_R1

