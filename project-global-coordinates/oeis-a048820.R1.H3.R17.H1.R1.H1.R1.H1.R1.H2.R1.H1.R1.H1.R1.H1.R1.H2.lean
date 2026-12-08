import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
/-! A live Farey register outside the seeds stays on a fixed rational cusp whose two birth coordinates are unbalanced. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)
theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
end MinkowskiSeparation
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def encode (s:Box):Registers:=((s.b:ℤ),(s.d:ℤ),(s.m:ℤ)*s.a-(s.j:ℤ)*s.b,((s.j:ℤ)+1)*s.d-(s.m:ℤ)*s.c)
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def possible (v:Registers):Prop:=v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1
instance (v:Registers):Decidable (possible v):=by unfold possible;infer_instance
theorem encode_left (s:Box):encode s.left=left (encode s):=by
  simp only [encode,Box.left,left,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem encode_right (s:Box):encode s.right=right (encode s):=by
  simp only [encode,Box.right,right,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth
def leftWeight (n i : ℕ) : ℤ:=(2:ℤ)^(n+1)*(vertex n (i+1)).1-(2*(i:ℤ)+1)*(vertex n (i+1)).2
def rightWeight (n i : ℕ) : ℤ:=(2*(i:ℤ)+1)*(vertex n i).2-(2:ℤ)^(n+1)*(vertex n i).1
end MinkowskiSeparation.Stern
namespace MinkowskiSeparation.Bisection.GlobalReturn
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def state (n i : ℕ) : Registers := encode (mesh n i)
def regular (v : Registers) : Prop := 0<v.1 ∧ 0<v.2.1 ∧
    v.2.1*v.2.2.1+v.1*v.2.2.2<v.1*v.2.1
def cuspL (v : Registers) : Prop := v.2.2.1=0 ∧ 2*v.1+v.2.1≤ -v.2.2.2
def cuspR (v : Registers) : Prop := v.2.2.2=0 ∧ v.1+2*v.2.1≤ -v.2.2.1
def seedCell (n i : ℕ) : Prop :=
    (5*2^n<12*i ∧ 7*(i+1)<3*2^n) ∨ (4*2^n<7*i ∧ 12*(i+1)<7*2^n)
instance (v : Registers) : Decidable (cuspL v):=by unfold cuspL;infer_instance
instance (v : Registers) : Decidable (cuspR v):=by unfold cuspR;infer_instance
instance (n i : ℕ) : Decidable (seedCell n i):=by unfold seedCell;infer_instance
theorem regular_mesh (n i : ℕ) (fit : i<2^n) : regular (state n i) := by
  let a:=(vertex n i).1
  let b:=(vertex n i).2
  let c:=(vertex n (i+1)).1
  let d:=(vertex n (i+1)).2
  have det:(b:ℤ)*c=a*d+1:=by exact_mod_cast oriented n i fit
  have pos:(0:ℤ)<(2^n:ℕ):=by positivity
  refine ⟨by change 0<((vertex n i).2:ℤ);exact_mod_cast positive n i,by change 0<((vertex n (i+1)).2:ℤ);exact_mod_cast positive n (i+1),?_⟩
  change (d:ℤ)*(((2^n:ℕ):ℤ)*a-i*b)+(b:ℤ)*(((i:ℤ)+1)*d-((2^n:ℕ):ℤ)*c)<b*d
  have eq:(d:ℤ)*(((2^n:ℕ):ℤ)*a-i*b)+(b:ℤ)*(((i:ℤ)+1)*d-((2^n:ℕ):ℤ)*c)=b*d-((2^n:ℕ):ℤ):=by
    linear_combination -((2^n:ℕ):ℤ)*det
  rw [eq];omega
theorem plausible_parent {v : Registers} (inv : regular v) (child : possible (left v) ∨ possible (right v)) : possible v := by
  rcases v with ⟨b,d,a,c⟩
  obtain ⟨bp,dp,det⟩:=inv
  change 0<b at bp
  change 0<d at dp
  change d*a+b*c<b*d at det
  change (2*a≤b ∧ -(2*a-2*c+d-b)≤b+d) ∨ (2*a-2*c+d-b≤b+d ∧ 2*c≤d) at child
  change a≤b ∧ c≤d
  constructor
  · by_contra! high
    have nc:c<0:=by
      by_contra! low
      nlinarith only [det,mul_nonneg (sub_nonneg.mpr high.le) dp.le,mul_nonneg bp.le low]
    omega
  · by_contra! high
    have na:a<0:=by
      by_contra! low
      nlinarith only [det,mul_nonneg (sub_nonneg.mpr high.le) bp.le,mul_nonneg dp.le low]
    omega
theorem stable_cusps {v : Registers} (inv : regular v) :
    (cuspL v → cuspL (left v) ∧ ¬possible (right v)) ∧
    (cuspR v → cuspR (right v) ∧ ¬possible (left v)) := by
  rcases v with ⟨b,d,a,c⟩
  rcases inv with ⟨bp,dp,_⟩
  change 0<b at bp;change 0<d at dp
  simp only [cuspL,cuspR,possible,left,right,midpoint]
  constructor <;> rintro ⟨eq,ineq⟩ <;> omega
theorem eight : ∀ i:Fin 256, possible (state 8 i) → seedCell 8 i ∨ cuspL (state 8 i) ∨ cuspR (state 8 i) := by
  decide +kernel
theorem every_live (n i : ℕ) (late : 8≤n) (fit : i<2^n) (poss : possible (state n i)) :
    seedCell n i ∨ cuspL (state n i) ∨ cuspR (state n i) := by
  induction n,late using Nat.le_induction generalizing i with
  | base=>exact eight ⟨i,fit⟩ poss
  | succ n _ ih=>
    let j:=i/2
    have small:j<2^n:=by dsimp[j];rw [pow_succ] at fit;omega
    have inv:=regular_mesh n j small
    have left_ : state (n+1) (2*j)=left (state n j):=by unfold state;rw [mesh_left,encode_left]
    have right_ : state (n+1) (2*j+1)=right (state n j):=by unfold state;rw [mesh_right,encode_right]
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · have id:i=2*j:=by dsimp[j];omega
      rw [id,left_] at poss ⊢
      rcases ih j small (plausible_parent inv (Or.inl poss)) with s|l|r
      · left;unfold seedCell at s ⊢;rw [pow_succ];omega
      · exact Or.inr (Or.inl (((stable_cusps inv).1 l).1))
      · exact False.elim (((stable_cusps inv).2 r).2 poss)
    · have id:i=2*j+1:=by dsimp[j];omega
      rw [id,right_] at poss ⊢
      rcases ih j small (plausible_parent inv (Or.inr poss)) with s|l|r
      · left;unfold seedCell at s ⊢;rw [pow_succ];omega
      · exact False.elim (((stable_cusps inv).1 l).2 poss)
      · exact Or.inr (Or.inr (((stable_cusps inv).2 r).1))
theorem weights_from_state (n i : ℕ) :
    Stern.leftWeight n i=(state n i).2.1-2*(state n i).2.2.2 ∧
    Stern.rightWeight n i=(state n i).1-2*(state n i).2.2.1 := by
  simp only [state,encode,mesh,Stern.leftWeight,Stern.rightWeight,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  constructor <;> ring
end MinkowskiSeparation.Bisection.GlobalReturn
namespace MinkowskiSeparation.Bisection.GlobalReturn
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem balanced_weights_local {n i : ℕ} (late : 8≤n) (fit : i<2^n)
    (balance : Stern.leftWeight n i<2*Stern.rightWeight n i ∧ Stern.rightWeight n i<2*Stern.leftWeight n i) :
    seedCell n i := by
  rw [(weights_from_state n i).1,(weights_from_state n i).2] at balance
  let v:=state n i
  change v.2.1-2*v.2.2.2<2*(v.1-2*v.2.2.1) ∧ v.1-2*v.2.2.1<2*(v.2.1-2*v.2.2.2) at balance
  obtain ⟨bp,dp,_⟩:=regular_mesh n i fit
  change 0<v.1 at bp;change 0<v.2.1 at dp
  have p:possible v:=by change v.2.2.1≤v.1 ∧ v.2.2.2≤v.2.1;omega
  rcases every_live n i late fit p with s|l|r
  · exact s
  · change v.2.2.1=0 ∧ 2*v.1+v.2.1≤ -v.2.2.2 at l;omega
  · change v.2.2.2=0 ∧ v.1+2*v.2.1≤ -v.2.2.1 at r;omega
end MinkowskiSeparation.Bisection.GlobalReturn
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Stern MinkowskiSeparation.Bisection.GlobalReturn
namespace GlobalRegisterRow
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem row_eq (n t:ℕ): V n t=vertex n t:=by
  induction n generalizing t with
  | zero=>rfl
  | succ n ih=>
    change (if t%2=0 then V n (t/2) else ((V n (t/2)).1+(V n (t/2+1)).1,(V n (t/2)).2+(V n (t/2+1)).2))=_
    rw [vertex,ih,ih]
    rfl
end GlobalRegisterRow
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n t late fit
  dsimp only
  intro h
  change let a:=(GlobalRegisterRow.V n t).1;let b:=(GlobalRegisterRow.V n t).2;let c:=(GlobalRegisterRow.V n (t+1)).1;let d:=(GlobalRegisterRow.V n (t+1)).2;let M:ℤ:=2^(n+1);let J:ℤ:=2*(t:ℤ)+1;let U:=M*c-J*d;let W:=J*b-M*a;(7*U<8*W ∧ 7*W<8*U) at h
  simp only [GlobalRegisterRow.row_eq] at h
  change 7*leftWeight n t<8*rightWeight n t ∧ 7*rightWeight n t<8*leftWeight n t at h
  exact balanced_weights_local late fit (by constructor <;> omega)
