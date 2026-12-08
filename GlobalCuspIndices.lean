import GlobalReturnPruning
namespace MinkowskiSeparation.Bisection.GlobalReturn
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem eight_indexed : ∀ i:Fin 256, possible (state 8 i) → seedCell 8 i ∨ (cuspL (state 8 i) ∧ (i.val=0 ∨ 2*i.val=256)) ∨ (cuspR (state 8 i) ∧ (i.val+1=256 ∨ 2*(i.val+1)=256)) := by
  decide +kernel

theorem every_live_indexed (n i : ℕ) (late : 8≤n) (fit : i<2^n) (poss : possible (state n i)) :
    seedCell n i ∨ (cuspL (state n i) ∧ (i=0 ∨ 2*i=2^n)) ∨ (cuspR (state n i) ∧ (i+1=2^n ∨ 2*(i+1)=2^n)) := by
  induction n,late using Nat.le_induction generalizing i with
  | base=>exact eight_indexed ⟨i,fit⟩ poss
  | succ n _ ih=>
    let j:=i/2
    have small:j<2^n:=by dsimp[j];rw [pow_succ] at fit;omega
    have inv:=regular_mesh n j small
    have left_ : state (n+1) (2*j)=left (state n j):=by unfold state;rw [mesh_left,encode_left]
    have right_ : state (n+1) (2*j+1)=right (state n j):=by unfold state;rw [mesh_right,encode_right]
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · have id:i=2*j:=by dsimp[j];omega
      rw [id,left_] at poss ⊢
      rcases ih j small (plausible_parent inv (Or.inl poss)) with s|⟨l,il⟩|⟨r,ir⟩
      · left;unfold seedCell at s ⊢;rw [pow_succ];omega
      · exact Or.inr (Or.inl ⟨((stable_cusps inv).1 l).1,by rw [pow_succ];omega⟩)
      · exact False.elim (((stable_cusps inv).2 r).2 poss)
    · have id:i=2*j+1:=by dsimp[j];omega
      rw [id,right_] at poss ⊢
      rcases ih j small (plausible_parent inv (Or.inr poss)) with s|⟨l,il⟩|⟨r,ir⟩
      · left;unfold seedCell at s ⊢;rw [pow_succ];omega
      · exact False.elim (((stable_cusps inv).1 l).2 poss)
      · exact Or.inr (Or.inr ⟨((stable_cusps inv).2 r).1,by rw [pow_succ];omega⟩)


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

theorem nearby_weights_indexed {n i : ℕ} (late : 8≤n) (fit : i<2^n)
    (pos : 0<Stern.leftWeight n i ∧ 0<Stern.rightWeight n i) :
    seedCell n i ∨ i=0 ∨ 2*i=2^n ∨ i+1=2^n ∨ 2*(i+1)=2^n := by
  rw [(weights_from_state n i).1,(weights_from_state n i).2] at pos
  have p:possible (state n i):=by
    obtain ⟨bp,dp,_⟩:=regular_mesh n i fit
    unfold possible
    omega
  rcases every_live_indexed n i late fit p with s|⟨_,h⟩|⟨_,h⟩ <;> tauto

#print axioms every_live_indexed
#print axioms balanced_weights_local
end MinkowskiSeparation.Bisection.GlobalReturn

