import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1
/-! Separate an unusually close odd birth vertex from edges having sufficient denominator slack. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ m j:ℕ,let n:=m+1;let i:=2*j+1;j<2^m → 5*2^n<12*i → 7*i<3*2^n → (2:ℤ)^n≤(2*(n:ℤ)+4)*(V n i).2*|(i:ℤ)*(V n i).2-(2:ℤ)^n*(V n i).1|
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ n i:ℕ,(let b:=(V n i).2;let d:=(V n (i+1)).2;2^n*(b^2+d^2)+(2*n+4)*(b*d)^2≤(2*n+4)*b*d*2^n) → ¬(i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1)
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  (∀ m j:ℕ,let n:=m+1;let i:=2*j+1;j<2^m → 5*2^n<12*i → 7*i<3*2^n → (2:ℤ)^n≤(2*(n:ℤ)+4)*(V n i).2*|(i:ℤ)*(V n i).2-(2:ℤ)^n*(V n i).1|) → ∀ n i:ℕ,(i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1) → (let b:=(V n i).2;let d:=(V n (i+1)).2;2^n*(b^2+d^2)+(2*n+4)*(b*d)^2≤(2*n+4)*b*d*2^n)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1.H1 := by
  intro births clear bounds n i _ w
  exact clear n i (bounds births n i w) w
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
