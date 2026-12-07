import CanonicalGoldenGap
import AreaAlternativeObstruction
namespace MinkowskiSeparation.Bisection
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820

theorem adjacent_finite {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y)
    {m i:ℕ} (X:x∈cell m i) (Y:y∈cell m (i+1)) (bal:balanced m i)
    (which:z=x ∨ z=y) {D:ℕ} (height:m ≤ D) (thin:∀ n:ℕ,m ≤ n → n < D → narrowAt z n):
    (2:ℝ)^D*(y-x) ≤ 2:=by
  have pairs (t:ℕ) (lim:m+t ≤ D):∃ j:ℕ,x∈cell (m+t) j ∧ y∈cell (m+t) (j+1) ∧ balanced (m+t) j:=by
    induction t with
    | zero=>exact ⟨i,X,Y,bal⟩
    | succ t ih=>
      obtain ⟨j,a,b,ok⟩:=ih (by omega)
      obtain ⟨u,v⟩:=balanced_step hf wx wy fx fy a b ok which (thin _ (by omega) (by omega))
      exact ⟨2*j+1,u,v,balanced_next ok⟩
  obtain ⟨j,l,r,_⟩:=pairs (D-m) (by omega)
  rw [show m+(D-m)=D by omega] at l r
  have a:=(mem_cell.mp l).1
  have b:=(mem_cell.mp r).2
  push_cast at b
  linarith only [a,b]

theorem split_finite {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y)
    {m i:ℕ} (X:x∈cell (m+1) (2*i)) (Y:y∈cell (m+1) (2*i+1)) (xy:x < y)
    (which:z=x ∨ z=y) {D:ℕ} (height:m+2 ≤ D)
    (thin:∀ n:ℕ,m ≤ n → n < D → narrowAt z n):(2:ℝ)^D*(y-x) ≤ 2:=by
  have cx:x∈cell m i:=children m i ▸ Or.inl X
  have cy:y∈cell m i:=children m i ▸ Or.inr Y
  obtain ⟨sz,l,_⟩:=fixed_bounds hf wx fx cx
  obtain ⟨_,_,r⟩:=fixed_bounds hf wy fy cy
  have cz:z∈cell m i:=which.elim (fun e=>e ▸ cx) (fun e=>e ▸ cy)
  have width_:=width m i sz
  have bound:=thin m le_rfl (by omega) i cz
  have gap:point m (i+1)-point m i < 1/(6*(2:ℝ)^m):=by
    rw [width_];apply one_div_lt_one_div_of_lt (by positivity);exact_mod_cast bound
  have small:(2:ℝ)^(m+1+1)*(y-x) < 1:=by
    have h:=(lt_div_iff₀ (by positivity : (0:ℝ)<6*2^m)).mp (show y-x < 1/(6*(2:ℝ)^m) by linarith only [l,r,gap])
    rw [pow_succ,pow_succ];nlinarith only [h]
  obtain ⟨a,b⟩:=inner_cells X Y small
  exact adjacent_finite hf wx wy fx fy a b (balanced_fresh m i) which height (fun n hn lt=>thin n (by omega) lt)


#print axioms split_finite
end MinkowskiSeparation.Bisection
