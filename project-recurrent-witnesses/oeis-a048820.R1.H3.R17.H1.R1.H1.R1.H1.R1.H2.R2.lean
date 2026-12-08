import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
/-! A reversed seed edge forces infinitely many vertices of normalized displacement below one over the square root of 29. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R2
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let F:=fun (Q n j:ℕ)=>let v:=V n j;j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ 29*((v.2:ℤ)*|(j:ℤ)*v.2-(2:ℤ)^n*v.1|)^2<((2:ℤ)^n)^2
  ∃ Q:ℕ,∀ n j:ℕ,¬F Q n j
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let E:=fun (n i:ℕ)=>i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
  ∀ n i:ℕ,E n i → ∀ T:ℕ,∃ m u v:ℕ,T < m ∧ E m u ∧ E (m+5) v ∧ (v=u*32 ∨ v=u*32+31)
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let E:=fun (n i:ℕ)=>i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
  let F:=fun (Q n j:ℕ)=>let v:=V n j;j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ 29*((v.2:ℤ)*|(j:ℤ)*v.2-(2:ℤ)^n*v.1|)^2<((2:ℤ)^n)^2
  ∀ Q m u v:ℕ,Q+2^Q ≤ m → E m u → E (m+5) v → (v=u*32 ∨ v=u*32+31) → ∃ n j:ℕ,F Q n j
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨Q,separation⟩ rows obstruction n i _ rev
  obtain ⟨m,u,v,late,a,b,block⟩:=rows n i rev (Q+2^Q)
  obtain ⟨k,j,w⟩:=obstruction Q m u v late.le a b block
  exact separation k j w
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R2
