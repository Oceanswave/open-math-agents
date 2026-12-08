import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
/-! All late balanced Farey coordinates occur strictly inside one of two reflected seed intervals. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ n t:ℕ,8≤n → (5*2^n<12*t ∧ 7*(t+1)<3*2^n) → let a:=(V n t).1;let b:=(V n t).2;let c:=(V n (t+1)).1;let d:=(V n (t+1)).2;let M:ℤ:=2^(n+1);let J:ℤ:=2*(t:ℤ)+1;let U:=M*c-J*d;let W:=J*b-M*a;¬(7*U<8*W ∧ 7*W<8*U)
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ n t:ℕ,8≤n → t<2^n → let a:=(V n t).1;let b:=(V n t).2;let c:=(V n (t+1)).1;let d:=(V n (t+1)).2;let M:ℤ:=2^(n+1);let J:ℤ:=2*(t:ℤ)+1;let U:=M*c-J*d;let W:=J*b-M*a;(7*U<8*W ∧ 7*W<8*U) → (5*2^n<12*t ∧ 7*(t+1)<3*2^n) ∨ (4*2^n<7*t ∧ 12*(t+1)<7*2^n)
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ n':Fin 8, ∀ t':Fin (2^n'.val),let n:=n'.val;let t:=t'.val;5≤n → let a:=(V n t).1;let b:=(V n t).2;let c:=(V n (t+1)).1;let d:=(V n (t+1)).2;let M:ℤ:=2^(n+1);let J:ℤ:=2*(t:ℤ)+1;let U:=M*c-J*d;let W:=J*b-M*a;¬(7*U<8*W ∧ 7*W<8*U)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro exclude locate early k t lo hi
  dsimp only
  intro bad
  let n:=5+k
  have pow:2^n=32*2^k:=by dsimp[n];rw [pow_add];norm_num
  rw [pow_succ] at lo hi
  have fit:t<2^n:=by omega
  by_cases late:8≤n
  · rcases locate n t late fit bad with good|high
    · exact exclude n t late good bad
    · omega
  · exact early ⟨n,by omega⟩ ⟨t,fit⟩ (by dsimp[n];omega) bad
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
