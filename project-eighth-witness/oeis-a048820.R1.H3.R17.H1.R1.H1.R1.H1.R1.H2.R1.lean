import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
/-! An earliest sign reversal forces a rational vertex with normalized displacement below one eighth. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  ∀ k j:ℕ,let n:=5+k;let q:=(V n j).2;13*2^k≤j → j≤14*2^k → (2:ℤ)^n≤8*(q:ℤ)*|(j:ℤ)*q-(2:ℤ)^n*(V n j).1|
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  (∀ k j:ℕ,let n:=5+k;let q:=(V n j).2;13*2^k≤j → j≤14*2^k → (2:ℤ)^n≤8*(q:ℤ)*|(j:ℤ)*q-(2:ℤ)^n*(V n j).1|) → (∃ n i:ℕ,i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1) → ∃ θ z H:ℝ,∃ u:ℕ,let r:=θ+u;0<θ ∧ θ<1 ∧ 1/8≤z ∧ 0<H ∧ z+H/2≤1/(r+1)-1/(8*(r+1)^2) ∧ (∀ j≤u,1/(r-j)+1/(8*(r-j)^2)≤z+2^j*H) ∧ 1/8≤|(1-θ)+(1-θ)^2*(z-2^u*H)|
def H3 : Prop := ¬(∃ θ z H:ℝ,∃ u:ℕ,let r:=θ+u;0<θ ∧ θ<1 ∧ 1/8≤z ∧ 0<H ∧ z+H/2≤1/(r+1)-1/(8*(r+1)^2) ∧ (∀ j≤u,1/(r-j)+1/(8*(r-j)^2)≤z+2^j*H) ∧ 1/8≤|(1-θ)+(1-θ)^2*(z-2^u*H)|)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1.H2 := by
  intro lower normalize exclude n i _ hit
  exact exclude (normalize lower ⟨n,i,hit⟩)
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1
