import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
/-! An odd dyadic birth can only threaten the strip exclusion when its two integer Farey coordinates are within a factor of eight sevenths. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ k t:ℕ,13*2^(k+1)≤2*t+1 → 2*t+1≤14*2^(k+1) → let n:=5+k;let a:=(V n t).1;let b:=(V n t).2;let c:=(V n (t+1)).1;let d:=(V n (t+1)).2;let M:ℤ:=2^(n+1);let J:ℤ:=2*(t:ℤ)+1;let U:=M*c-J*d;let W:=J*b-M*a;¬(7*U<8*W ∧ 7*W<8*U)
def H2 : Prop := ∀ k M a b c d J:ℤ,0<b+d → b*c=a*d+1 → let q:=b+d;let E:=J*q-M*(a+c);let U:=M*c-J*d;let W:=J*b-M*a;(-M<(b+k*q)*E ∧ (d+k*q)*E<M) ↔ (k*U<(k+1)*W ∧ k*W<(k+1)*U)
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ n t:ℕ,t<2^n → (V n t).2*(V n (t+1)).1=(V n t).1*(V n (t+1)).2+1 ∧ V (n+1) (2*t)=V n t ∧ V (n+1) (2*t+1)=((V n t).1+(V n (t+1)).1,(V n t).2+(V n (t+1)).2) ∧ V (n+1) (2*t+2)=V n (t+1)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro clear_ algebra rows
  let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let excludes (n t:ℕ) : Prop := let a:=(V n t).1;let b:=(V n t).2;let c:=(V n (t+1)).1;let d:=(V n (t+1)).2;let M:ℤ:=2^(n+1);let J:ℤ:=2*(t:ℤ)+1;let U:=M*c-J*d;let W:=J*b-M*a;¬(7*U<8*W ∧ 7*W<8*U)
  change ∀ k t:ℕ,13*2^(k+1)≤2*t+1 → 2*t+1≤14*2^(k+1) → excludes (5+k) t at clear_
  change ∀ n t:ℕ,t<2^n → (V n t).2*(V n (t+1)).1=(V n t).1*(V n (t+1)).2+1 ∧ V (n+1) (2*t)=V n t ∧ V (n+1) (2*t+1)=((V n t).1+(V n (t+1)).1,(V n t).2+(V n (t+1)).2) ∧ V (n+1) (2*t+2)=V n (t+1) at rows
  intro k t
  dsimp only
  intro lo hi bad
  let n:=5+k
  have cap:t<2^n:=by
    change 2*t+1≤14*2^(k+1) at hi
    rw [pow_succ] at hi
    dsimp [n];rw [pow_add];norm_num;omega
  obtain ⟨det,left,mid,right⟩:=rows n t cap
  let a:=(V n t).1
  let b:=(V n t).2
  let c:=(V n (t+1)).1
  let d:=(V n (t+1)).2
  have unit:(b:ℤ)*c=a*d+1:=by exact_mod_cast det
  have bp:0<b:=by
    by_contra! h;have z:b=0:=by omega
    change b*c=a*d+1 at det
    rw [z,zero_mul] at det;omega
  have positive:0<(b:ℤ)+d:=by positivity
  let M:ℤ:=2^(n+1)
  let J:ℤ:=2*(t:ℤ)+1
  apply clear_ k t lo hi
  apply (algebra 7 M a b c d J positive unit).mp
  change -M<((V (n+1) (2*t)).2+7*((V (n+1) (2*t+1)).2:ℤ))*(((2*t+1:ℕ):ℤ)*(V (n+1) (2*t+1)).2-M*(V (n+1) (2*t+1)).1) ∧
    ((V (n+1) (2*t+2)).2+7*((V (n+1) (2*t+1)).2:ℤ))*(((2*t+1:ℕ):ℤ)*(V (n+1) (2*t+1)).2-M*(V (n+1) (2*t+1)).1)<M at bad
  rw [left,mid,right] at bad
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using bad
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
