import NativeContactCensus
/-! A sign reversal can be witnessed by adjacent vertices, whose Farey denominators b,d satisfy b*d+b+d ≤ 2^n. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ n i:ℕ,(V n i).2*(V n (i+1)).2+(V n i).2+(V n (i+1)).2 ≤ 2^n → ¬(i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1)
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  (∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n j).1 < 3*(V n j).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ j*(V n j).2 < 2^n*(V n j).1) → ∃ n i:ℕ,i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ n i:ℕ,(i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1) → (V n i).2*(V n (i+1)).2+(V n i).2+(V n (i+1)).2 ≤ 2^n
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1.H1:=by
  intro small adjacent bound rev
  obtain ⟨n,i,w⟩:=adjacent rev
  exact small n i (bound n i w) w
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1

#print axioms OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1.main
