import BalancedBirthCoordinates
import SignedBisectionRegisters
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

theorem half_step_local {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ}
    (late : 8≤n) (fit : i<2^n) (near_ : let y:=((2*i+1:ℕ):ℝ)/2^(n+1);|f y-y|<1/(2:ℝ)^((n+1)+1)) :
    seedCell n i := by
  have balanced:=(Stern.balanced_step hf fit 1).mp near_
  rw [(weights_from_state n i).1,(weights_from_state n i).2] at balanced
  let v:=state n i
  change 1*(v.2.1-2*v.2.2.2)<(1+1)*(v.1-2*v.2.2.1) ∧
    1*(v.1-2*v.2.2.1)<(1+1)*(v.2.1-2*v.2.2.2) at balanced
  have reg:=regular_mesh n i fit
  obtain ⟨bp,dp,_⟩:=reg
  change 0<v.1 at bp;change 0<v.2.1 at dp
  have p:possible v:=by change v.2.2.1≤v.1 ∧ v.2.2.2≤v.2.1;omega
  rcases every_live n i late fit p with s|l|r
  · exact s
  · change v.2.2.1=0 ∧ 2*v.1+v.2.1≤ -v.2.2.2 at l;omega
  · change v.2.2.2=0 ∧ v.1+2*v.2.1≤ -v.2.2.1 at r;omega

#print axioms every_live
#print axioms half_step_local
end MinkowskiSeparation.Bisection.GlobalReturn

