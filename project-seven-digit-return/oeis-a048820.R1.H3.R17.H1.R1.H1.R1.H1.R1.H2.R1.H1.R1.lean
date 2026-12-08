import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1
/-! Seven extra binary places give a fixed look-ahead test at odd dyadic birth vertices. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ k t:ℕ,let n:=5+(k+1);let j:=2*t+1;let q:=(V n j).2;let M:ℤ:=2^n;let E:ℤ:=(j:ℤ)*q-M*(V n j).1;13*2^(k+1)≤j → j≤14*2^(k+1) → ¬(-M<((V n (2*t)).2+7*(q:ℤ))*E ∧ ((V n (2*t+2)).2+7*(q:ℤ))*E<M)
def H2 : Prop := (let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ k t:ℕ,let n:=5+(k+1);let j:=2*t+1;let q:=(V n j).2;let M:ℤ:=2^n;let E:ℤ:=(j:ℤ)*q-M*(V n j).1;13*2^(k+1)≤j → j≤14*2^(k+1) → ¬(-M<((V n (2*t)).2+7*(q:ℤ))*E ∧ ((V n (2*t+2)).2+7*(q:ℤ))*E<M)) → (let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ k t:ℕ,let n:=5+(k+1);let j:=2*t+1;let q:=(V n j).2;let M:ℤ:=2^n;let E:ℤ:=(j:ℤ)*q-M*(V n j).1;13*2^(k+1)≤j → j≤14*2^(k+1) → M≤8*(q:ℤ)*|E|)
def H3 : Prop := (let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ k t:ℕ,let n:=5+(k+1);let j:=2*t+1;let q:=(V n j).2;let M:ℤ:=2^n;let E:ℤ:=(j:ℤ)*q-M*(V n j).1;13*2^(k+1)≤j → j≤14*2^(k+1) → M≤8*(q:ℤ)*|E|) → (let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ k j:ℕ,let n:=5+k;let q:=(V n j).2;13*2^k≤j → j≤14*2^k → (2:ℤ)^n≤8*(q:ℤ)*|(j:ℤ)*q-(2:ℤ)^n*(V n j).1|)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro no convert_ lift_
  exact lift_ (convert_ no)
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
