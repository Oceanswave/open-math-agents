import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
/-! A reversed seed edge forces infinitely many vertices of normalized displacement below the positive root of 1160z²+352z=105. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R3
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let F:=fun (Q n j:ℕ)=>let v:=V n j;j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ (let z:ℤ:=v.2*|(j:ℤ)*v.2-(2:ℤ)^n*v.1|;let M:ℤ:=2^n;1160*z^2+352*z*M<105*M^2)
  ∃ Q:ℕ,∀ n j:ℕ,¬F Q n j
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let E:=fun (n i:ℕ)=>i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
  let W:=fun (n i:ℕ)=>let X:=max (V n i).2 (V n (i+1)).2;let Y:=min (V n i).2 (V n (i+1)).2;22*X*Y+21*Y^2≤5*X^2
  ∀ n i:ℕ,E n i → ∀ T:ℕ,∃ m u:ℕ,T < m ∧ E m u ∧ W m u
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let E:=fun (n i:ℕ)=>i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
  let W:=fun (n i:ℕ)=>let X:=max (V n i).2 (V n (i+1)).2;let Y:=min (V n i).2 (V n (i+1)).2;22*X*Y+21*Y^2≤5*X^2
  let F:=fun (Q n j:ℕ)=>let v:=V n j;j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ (let z:ℤ:=v.2*|(j:ℤ)*v.2-(2:ℤ)^n*v.1|;let M:ℤ:=2^n;1160*z^2+352*z*M<105*M^2)
  ∀ Q m u:ℕ,Q+2^Q ≤ m → E m u → W m u → ∃ j∈({u,u+1}:Finset ℕ),F Q m j
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨Q,separation⟩ rows obstruction n i _ rev
  obtain ⟨m,u,late,a,b⟩:=rows n i rev (Q+2^Q)
  obtain ⟨j,_,w⟩:=obstruction Q m u late.le a b
  exact separation m j w
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R3
