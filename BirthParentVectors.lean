import FareyAncestorTrace
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

theorem parent_vectors {b h:ℕ} (w:inner b h) (s:Bool):
    vectorAt b h (5+b) (if s then h else h+1) s=⟨1-θ b h s,-1,-1⟩ ∧
    vectorAt b h (5+b) (if s then h+1 else h) s=⟨θ b h s,1,1⟩:=by
  let n:=5+b
  have le:level b=n+1:=by unfold level n;omega
  have fit:=inner_fit w
  rw [le,pow_succ] at fit
  have bound:h<2^n:=by omega
  let A:ℝ:=(vertex n h).1
  let B:ℝ:=(vertex n h).2
  let C:ℝ:=(vertex n (h+1)).1
  let D:ℝ:=(vertex n (h+1)).2
  have bp:0<B:=by dsimp[B];exact_mod_cast positive n h
  have dp:0<D:=by dsimp[D];exact_mod_cast positive n (h+1)
  have det:B*C=A*D+1:=by dsimp[A,B,C,D];exact_mod_cast oriented n h bound
  have q:(qden b h:ℝ)=B+D:=by simp [qden,le,anchor,den,odd_vertex,add,B,D]
  have p:((vertex (level b) (anchor h)).1:ℝ)=A+C:=by simp [le,anchor,odd_vertex,add,A,C]
  have right:(dden b h true:ℝ)=D:=by
    simp only [dden,neighbor,if_true,le,show 2*h+2=2*(h+1) by omega,den,even_vertex,D]
  have left:(dden b h false:ℝ)=B:=by simp [dden,neighbor,le,den,even_vertex,B]
  have DL: A*(B+D)-(A+C)*B= -1:=by nlinarith only [det]
  have DR:C*(B+D)-(A+C)*D=1:=by nlinarith only [det]
  have eB:B/(B+D)=1-D/(B+D):=by field_simp [(add_pos bp dp).ne'];ring
  have eD:D/(B+D)=1-B/(B+D):=by field_simp [(add_pos bp dp).ne'];ring
  have J0:(h:ℝ)/(2:ℝ)^n*2^level b-anchor h= -1:=by
    rw [le,pow_succ];unfold anchor;push_cast;field_simp <;> ring
  have J1:((h+1:ℕ):ℝ)/2^n*2^level b-anchor h=1:=by
    rw [le,pow_succ];unfold anchor;push_cast;field_simp <;> ring
  change vectorAt b h n _ s=_ ∧ vectorAt b h n _ s=_
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true,vectorAt,relativeDen,relativeDet,
    relativeIndex,θ,orient,neg_one_mul,one_mul,q,p,right,left,J0,J1,neg_neg,den] <;>
    change _ ∧ _
  · change (⟨D/(B+D),-(C*(B+D)-(A+C)*D),-1⟩:AncestorVector)=⟨1-B/(B+D),-1,-1⟩ ∧
      (⟨B/(B+D),-(A*(B+D)-(A+C)*B),1⟩:AncestorVector)=⟨B/(B+D),1,1⟩
    rw [DL,DR,neg_neg,eD];exact ⟨rfl,rfl⟩
  · change (⟨B/(B+D),A*(B+D)-(A+C)*B,-1⟩:AncestorVector)=⟨1-D/(B+D),-1,-1⟩ ∧
      (⟨D/(B+D),C*(B+D)-(A+C)*D,1⟩:AncestorVector)=⟨D/(B+D),1,1⟩
    rw [DL,DR,eB];exact ⟨rfl,rfl⟩

#print axioms parent_vectors
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

