import FourfoldWidths
open private MinkowskiSeparation.Bisection.compare_width from BalancedNeighborCells
namespace MinkowskiSeparation.Bisection.Fourfold
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820
noncomputable def edge (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ)^n
noncomputable def halfWidth (n:ℕ):ℝ:=1/(2:ℝ)^(n+1)
def signedAt (z:ℝ) (n:ℕ):Prop:=∀ i:ℕ,z∈cell n i → edge n i ≤ point n i ∧ point n (i+1) ≤ edge n (i+1)
def narrow (z:ℝ) (n:ℕ):Prop:=∀ i:ℕ,z∈cell n i → 4*2^n < den n i*den n (i+1)

theorem cell_edges {n i:ℕ} {z:ℝ}:z∈cell n i ↔ edge n i≤z ∧ z≤edge n (i+1):=by
  simp only [cell,edge,Set.mem_Icc,Nat.cast_add,Nat.cast_one]

private theorem children_edges (n i:ℕ):
    edge (n+1) (2*i+1)=edge n (i+1)-halfWidth n ∧
    edge (n+1) (2*i+2)=edge n (i+1) ∧
    edge (n+1) (2*i+3)=edge n (i+1)+halfWidth n:=by
  unfold edge halfWidth;push_cast;rw [pow_succ];constructor
  · ring
  · constructor <;> ring

theorem width_four {n i:ℕ} (hi:i<2^n) (h:4*2^n < den n i*den n (i+1)):
    2*(point n (i+1)-point n i)<halfWidth n:=by
  rw [width n i hi,halfWidth,pow_succ]
  have p:0<(2:ℝ)^n:=by positivity
  have w:0 < (den n i:ℝ)*(den n (i+1):ℝ):=by exact_mod_cast Nat.mul_pos (positive n i) (positive n (i+1))
  have b:(4:ℝ)*2^n < (den n i:ℝ)*den n (i+1):=by exact_mod_cast h
  change 2*(1/((den n i:ℝ)*den n (i+1)))<_
  rw [show 2*(1/((den n i:ℝ)*den n (i+1)))=2/((den n i:ℝ)*den n (i+1)) by ring,div_lt_div_iff₀ w (by positivity)]
  nlinarith only [b]

theorem advance_pair {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y) {n i:ℕ}
    (X:x∈cell n i) (Y:y∈cell n (i+1)) (comp:compatible n i) (chosen:z=x ∨ z=y)
    (sign:signedAt z n) (nextSign:signedAt z (n+1)) (thin:narrow z n):
    x∈cell (n+1) (2*i+1) ∧ y∈cell (n+1) (2*i+2):=by
  obtain ⟨sz,lo,_⟩:=fixed_bounds hf wx fx X
  obtain ⟨more,_,hi⟩:=fixed_bounds hf wy fy Y
  obtain ⟨lw,rw_⟩:=MinkowskiSeparation.Bisection.compare_width more comp.1
  obtain ⟨lm,rm⟩:=middle_width more comp
  obtain ⟨xm,center,ym⟩:=children_edges n i
  have xl: x ≤ edge n (i+1):=(cell_edges.mp X).2
  have yr:edge n (i+1) ≤ y:=(cell_edges.mp Y).1
  change y ≤ point n (i+2) at hi
  rcases chosen with same|same
  · subst z
    have w:=width_four sz (thin i X)
    have R:= (sign i X).2
    have rightCell:y∈cell (n+1) (2*i+2):=by
      apply cell_edges.mpr
      rw [center,show 2*i+2+1=2*i+3 by omega,ym]
      exact ⟨yr,by linarith only [hi,R,rw_,w]⟩
    have bound:= (fixed_bounds hf wy fy rightCell).2.2
    change y ≤ point (n+1) (2*i+3) at bound
    refine ⟨?_,rightCell⟩
    have union: x∈cell (n+1) (2*i) ∪ cell (n+1) (2*i+1):=children n i ▸ X
    rcases union with outer|inner
    · have end_:= (nextSign _ outer).2
      rw [xm] at end_
      exfalso;linarith only [end_,bound,yr,lm,w]
    · exact inner
  · subst z
    have w:=width_four more (thin (i+1) Y)
    have R:edge n (i+1) ≤ point n (i+1):=(sign (i+1) Y).1
    have leftCell:x∈cell (n+1) (2*i+1):=by
      apply cell_edges.mpr
      rw [xm,show 2*i+1+1=2*i+2 by omega,center]
      exact ⟨by linarith only [lo,R,lw,w],xl⟩
    have bound:= (fixed_bounds hf wx fx leftCell).2.1
    refine ⟨leftCell,?_⟩
    have union:y∈cell (n+1) (2*(i+1)) ∪ cell (n+1) (2*(i+1)+1):=children n (i+1) ▸ Y
    rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2+1=2*i+3 by omega] at union
    rcases union with inner|outer
    · exact inner
    · have start:=(nextSign _ outer).1
      rw [ym] at start
      exfalso;linarith only [start,bound,xl,rm,w]

#print axioms advance_pair
end MinkowskiSeparation.Bisection.Fourfold
