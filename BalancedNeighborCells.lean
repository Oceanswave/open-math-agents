import CertifiedSignedScan
namespace MinkowskiSeparation.Bisection
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820

def balanced (n i:ℕ) := den n i ≤ 2*den n (i+2) ∧ den n (i+2) ≤ 2*den n i

def narrowAt (z:ℝ) (n:ℕ) := ∀ i:ℕ,z∈cell n i → 6*2^n < den n i*den n (i+1)

theorem fixed_bounds {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hw:x∈cell 16 27549) (fx:f x=x) {n i:ℕ} (hit:x∈cell n i):
    i < 2^n ∧ point n i ≤ x ∧ x ≤ point n (i+1):=by
  have h:=unit hw
  obtain ⟨j,hj,l,r,lo,hi⟩:=locate hf ⟨h.1.le,by linarith [h.2]⟩ n
  rw [fx] at lo hi
  have id:j=i:=cell_ne _ _ _ (Orbit.no_left_dyadic hf h fx) (mem_cell.mpr ⟨lo,hi⟩) hit
  simpa only [id] using And.intro hj (And.intro l r)

private theorem cell_width_six {n i:ℕ} (hi:i < 2^n) (thin:6*2^n < den n i*den n (i+1)):
    point n (i+1)-point n i < 1/(6*(2:ℝ)^n):=by
  rw [width n i hi]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast thin

private theorem compare_width {n i:ℕ} (sz:i+1 < 2^n) (bal:balanced n i):
    point n (i+1)-point n i ≤ 2*(point n (i+2)-point n (i+1)) ∧
    point n (i+2)-point n (i+1) ≤ 2*(point n (i+1)-point n i):=by
  rw [width n i (by omega),width n (i+1) sz]
  let b:ℝ:=den n i
  let w:ℝ:=den n (i+1)
  let d:ℝ:=den n (i+2)
  have bp:0<b:=by dsimp only [b,w,d];exact_mod_cast positive n i
  have wp:0<w:=by dsimp only [b,w,d];exact_mod_cast positive n (i+1)
  have dp:0<d:=by dsimp only [b,w,d];exact_mod_cast positive n (i+2)
  have bl:b ≤ 2*d:=by dsimp only [b,w,d];exact_mod_cast bal.1
  have dl:d ≤ 2*b:=by dsimp only [b,w,d];exact_mod_cast bal.2
  change 1/(b*w) ≤ 2*(1/(w*d)) ∧ 1/(w*d) ≤ 2*(1/(b*w))
  constructor <;> field_simp <;> linarith only [bl,dl]

theorem inner_cells {x y:ℝ} {n i:ℕ} (X:x∈cell n i) (Y:y∈cell n (i+1))
    (small:(2:ℝ)^(n+1)*(y-x) < 1):
    x∈cell (n+1) (2*i+1) ∧ y∈cell (n+1) (2*i+2):=by
  obtain ⟨xl,xr⟩:=mem_cell.mp X
  obtain ⟨yl,yr⟩:=mem_cell.mp Y
  apply And.intro <;> apply mem_cell.mpr
  all_goals
    norm_num only [Located,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_succ] at *
    exact ⟨by nlinarith only [xr,yl,small],by nlinarith only [xr,yl,small]⟩

private theorem den_odd (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by
  unfold den;rw [odd_vertex];rfl

theorem balanced_next {n i:ℕ} (bal:balanced n i):balanced (n+1) (2*i+1):=by
  dsimp only [balanced] at *
  rw [show 2*i+1+2=2*(i+1)+1 by omega,den_odd n (i+1),den_odd n i]
  change den n i+den n (i+1) ≤ 2*(den n (i+1)+den n (i+2)) ∧ _
  change _ ∧ den n (i+1)+den n (i+2) ≤ 2*(den n i+den n (i+1))
  omega

theorem balanced_fresh (n i:ℕ):balanced (n+2) (2*(2*i)+1):=by
  let B:=den n i
  let D:=den n (i+1)
  have l:den (n+1) (2*i)=B:=by unfold den B;rw [even_vertex];rfl
  have r:den (n+1) (2*i+2)=D:=by unfold den D;rw [show 2*i+2=2*(i+1) by omega,even_vertex];rfl
  have m:den (n+1) (2*i+1)=B+D:=den_odd n i
  unfold balanced
  rw [show 2*(2*i)+1+2=2*(2*i+1)+1 by omega,den_odd (n+1) (2*i+1),den_odd (n+1) (2*i),l,m]
  change B+(B+D) ≤ 2*((B+D)+den (n+1) (2*i+2)) ∧ _
  change _ ∧ (B+D)+den (n+1) (2*i+2) ≤ 2*(B+(B+D))
  rw [r]
  omega

theorem balanced_step {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y)
    {n i:ℕ} (X:x∈cell n i) (Y:y∈cell n (i+1)) (bal:balanced n i)
    (which:z=x ∨ z=y) (thin:narrowAt z n):
    x∈cell (n+1) (2*i+1) ∧ y∈cell (n+1) (2*i+2):=by
  obtain ⟨sz,l,_⟩:=fixed_bounds hf wx fx X
  obtain ⟨more,_,r⟩:=fixed_bounds hf wy fy Y
  obtain ⟨lb,rb⟩:=compare_width more bal
  change y ≤ point n (i+2) at r
  have narrow : y-x < 3/(6*(2:ℝ)^n):=by
    rw [show 3/(6*(2:ℝ)^n)=3*(1/(6*2^n)) by ring]
    rcases which with rfl|rfl
    · have h:=cell_width_six sz (thin _ X)
      linarith only [l,r,rb,h]
    · have h:=cell_width_six more (thin _ Y)
      change point n (i+2)-point n (i+1) < _ at h
      linarith only [l,r,lb,h]
  apply inner_cells X Y
  have h:=(lt_div_iff₀ (by positivity : (0:ℝ) < 6*(2:ℝ)^n)).mp narrow
  rw [pow_succ];nlinarith only [h]
#print axioms balanced_step
end MinkowskiSeparation.Bisection

