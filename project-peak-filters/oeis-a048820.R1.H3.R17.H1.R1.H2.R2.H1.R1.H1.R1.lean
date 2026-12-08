import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1
/-! Encode fixed contacts by rational mesh inequalities. Every sufficiently late adjacent swap passes a finite integer quadratic test at every future depth. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1_H1_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let I:=fun (y:ℝ) (n:ℕ)=>⌊(2:ℝ)^n*y⌋₊
  let bit:=fun (y:ℝ) (n:ℕ)=>decide (I y (n+1)≠2*I y n)
  let pt:=fun n j:ℕ=>((V n j).1:ℝ)/(V n j).2
  let fixed:=fun y:ℝ=>∀ n:ℕ,pt n (I y n)≤y ∧ y≤pt n (I y n+1)
  let peak:=fun y:ℝ=>∃ ε:ℝ,0<ε ∧ ∀ n j:ℕ,j≤2^n → |pt n j-y|<ε → (j:ℝ)/(2:ℝ)^n≤pt n j
  let bad:=fun y:ℝ=>∃ c:ℝ,0<c ∧ ∀ q:ℤ,∀ t:ℕ,0<t → c≤(t:ℝ)^2*|y-q/t|
  let frame:=fun (s:ℕ→Bool) (n:ℕ)=>Nat.rec (motive:=fun _=>ℕ×ℕ×ℕ×ℕ) (1,0,0,1) (fun k z=>if s (n+k) then (z.1+z.2.2.1,z.2.1+z.2.2.2,z.2.2.1,z.2.2.2) else (z.1,z.2.1,z.1+z.2.2.1,z.2.1+z.2.2.2))
  let Q:=fun b d M u v:ℤ=>((2*b+d)*u+(b+d)*v)*((b+d)*u+(b+2*d)*v)-4*M*(u^2+3*u*v+v^2)
  let cert:=fun (b d M:ℤ) (w:ℕ×ℕ×ℕ×ℕ) (s:ℤ)=>let F:=Q b d M
    let A:=s*F w.1 w.2.1;let C:=s*F w.2.2.1 w.2.2.2;let B:=s*F (w.1+w.2.2.1) (w.2.1+w.2.2.2)-A-C
    decide (0≤A ∧ 0≤C ∧ ((0≤B ∧ 0<A+B+C) ∨ B^2<4*A*C))
  let clear_:=fun y:ℝ=>∃ T:ℕ,∀ n≥T,∀ k:ℕ,let i:=I y n;let b:=(V n i).2;let d:=(V n (i+1)).2;let M:ℕ:=2^n;let w:=frame (bit y) (n+2) k
    (bit y n=false → bit y (n+1)=true → cert b d M w 1=false) ∧
    (bit y n=true → bit y (n+1)=false → cert b d M w (-1)=false)
  ∀ y∈Ioo (0:ℝ) 1,bad y → fixed y → peak y → clear_ y → ∀ C:ℕ,∃ T:ℕ,∃ α:ℝ,∃ P:ℕ→ℤ,Irrational α ∧ 0<α ∧ α<1 ∧ P 0=0 ∧
    (∀ t h:ℕ,t+h≤400*(T+C+3) →
    (∀ i<h,P (t+(i+1))-P (t+i)=P (t+(h-i))-P (t+(h-i-1))) →
    ((∀ r:ℕ,0<r → r<h → (⌈h*α⌉:ℤ)-(h:ℝ)*α < (⌈r*α⌉:ℤ)-(r:ℝ)*α) ∨
      (∀ r:ℕ,0<r → r<h → (h:ℝ)*α-(⌊h*α⌋:ℤ) < (r:ℝ)*α-(⌊r*α⌋:ℤ))) →
    |((P (t+h)-P t:ℤ):ℝ)-(h:ℝ)*α|<1) ∧ ∀ i<400*(T+C+3),P (i+1)-P i=
      if bit y (T+i) then 0 else 1
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let I:=fun (y:ℝ) (n:ℕ)=>⌊(2:ℝ)^n*y⌋₊
  let bit:=fun (y:ℝ) (n:ℕ)=>decide (I y (n+1)≠2*I y n)
  let pt:=fun n j:ℕ=>((V n j).1:ℝ)/(V n j).2
  let fixed:=fun y:ℝ=>∀ n:ℕ,pt n (I y n)≤y ∧ y≤pt n (I y n+1)
  let peak:=fun y:ℝ=>∃ ε:ℝ,0<ε ∧ ∀ n j:ℕ,j≤2^n → |pt n j-y|<ε → (j:ℝ)/(2:ℝ)^n≤pt n j
  let bad:=fun y:ℝ=>∃ c:ℝ,0<c ∧ ∀ q:ℤ,∀ t:ℕ,0<t → c≤(t:ℝ)^2*|y-q/t|
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7), f x=x → (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) → ∃ y∈Ioo (0:ℝ) 1,∃ flip:Bool,bad y ∧ fixed y ∧ peak y ∧ ∀ i:ℕ,bit y i=(if flip then !(bit x i) else bit x i)
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let I:=fun (y:ℝ) (n:ℕ)=>⌊(2:ℝ)^n*y⌋₊
  let bit:=fun (y:ℝ) (n:ℕ)=>decide (I y (n+1)≠2*I y n)
  let pt:=fun n j:ℕ=>((V n j).1:ℝ)/(V n j).2
  let fixed:=fun y:ℝ=>∀ n:ℕ,pt n (I y n)≤y ∧ y≤pt n (I y n+1)
  let peak:=fun y:ℝ=>∃ ε:ℝ,0<ε ∧ ∀ n j:ℕ,j≤2^n → |pt n j-y|<ε → (j:ℝ)/(2:ℝ)^n≤pt n j
  let bad:=fun y:ℝ=>∃ c:ℝ,0<c ∧ ∀ q:ℤ,∀ t:ℕ,0<t → c≤(t:ℝ)^2*|y-q/t|
  let frame:=fun (s:ℕ→Bool) (n:ℕ)=>Nat.rec (motive:=fun _=>ℕ×ℕ×ℕ×ℕ) (1,0,0,1) (fun k z=>if s (n+k) then (z.1+z.2.2.1,z.2.1+z.2.2.2,z.2.2.1,z.2.2.2) else (z.1,z.2.1,z.1+z.2.2.1,z.2.1+z.2.2.2))
  let Q:=fun b d M u v:ℤ=>((2*b+d)*u+(b+d)*v)*((b+d)*u+(b+2*d)*v)-4*M*(u^2+3*u*v+v^2)
  let cert:=fun (b d M:ℤ) (w:ℕ×ℕ×ℕ×ℕ) (s:ℤ)=>let F:=Q b d M
    let A:=s*F w.1 w.2.1;let C:=s*F w.2.2.1 w.2.2.2;let B:=s*F (w.1+w.2.2.1) (w.2.1+w.2.2.2)-A-C
    decide (0≤A ∧ 0≤C ∧ ((0≤B ∧ 0<A+B+C) ∨ B^2<4*A*C))
  let clear_:=fun y:ℝ=>∃ T:ℕ,∀ n≥T,∀ k:ℕ,let i:=I y n;let b:=(V n i).2;let d:=(V n (i+1)).2;let M:ℕ:=2^n;let w:=frame (bit y) (n+2) k
    (bit y n=false → bit y (n+1)=true → cert b d M w 1=false) ∧
    (bit y n=true → bit y (n+1)=false → cert b d M w (-1)=false)
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ y∈Ioo (0:ℝ) 1,bad y → fixed y → peak y → clear_ y
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1.H1 := by
  intro geom orient keep f hf x seed fx contact
  obtain ⟨y,yu,flip,bad,match_,peak,bits⟩:=orient f hf x seed fx contact
  dsimp only
  intro C
  obtain ⟨T,α,P,irr,lo,hi,z,test,inc⟩:=geom y yu bad match_ peak (keep f hf y yu bad match_ peak) C
  refine ⟨T,α,flip,P,irr,lo,hi,z,test,?_⟩
  intro i bound
  have val:=inc i bound
  rw [bits (T+i)] at val
  exact val
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1_H1_R1
