import BalancedNeighborCells
import CanonicalAreaMilestones
namespace MinkowskiSeparation.Bisection
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820

theorem adjacent_impossible {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y)
    {m i:ℕ} (X:x∈cell m i) (Y:y∈cell m (i+1)) (bal:balanced m i) (xy:x < y)
    (which:z=x ∨ z=y) (thin:∀ n≥m,narrowAt z n):False:=by
  have pairs (t:ℕ):∃ j:ℕ,x∈cell (m+t) j ∧ y∈cell (m+t) (j+1) ∧ balanced (m+t) j:=by
    induction t with
    | zero=>exact ⟨i,X,Y,bal⟩
    | succ t ih=>
      obtain ⟨j,a,b,ok⟩:=ih
      obtain ⟨u,v⟩:=balanced_step hf wx wy fx fy a b ok which (thin _ (by omega))
      exact ⟨2*j+1,u,v,balanced_next ok⟩
  have pos:0 < y-x:=sub_pos.mpr xy
  obtain ⟨t,big⟩:=pow_unbounded_of_one_lt (2/(y-x)) (by norm_num : (1:ℝ)<2)
  obtain ⟨j,a,b,_⟩:=pairs t
  have l:=(mem_cell.mp a).1
  have r:=(mem_cell.mp b).2
  push_cast at r
  have u:2/(y-x) < (2:ℝ)^(m+t):=big.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have v:=(div_lt_iff₀ pos).mp u
  nlinarith only [l,r,v]

theorem split_impossible {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y)
    {m i:ℕ} (X:x∈cell (m+1) (2*i)) (Y:y∈cell (m+1) (2*i+1)) (xy:x < y)
    (which:z=x ∨ z=y) (thin:∀ n≥m,narrowAt z n):False:=by
  have cx:x∈cell m i:=children m i ▸ Or.inl X
  have cy:y∈cell m i:=children m i ▸ Or.inr Y
  obtain ⟨sz,l,_⟩:=fixed_bounds hf wx fx cx
  obtain ⟨_,_,r⟩:=fixed_bounds hf wy fy cy
  have cz:z∈cell m i:=which.elim (fun e=>e ▸ cx) (fun e=>e ▸ cy)
  have width_:=width m i sz
  have bound:=thin m le_rfl i cz
  have gap:point m (i+1)-point m i < 1/(6*(2:ℝ)^m):=by
    rw [width_];apply one_div_lt_one_div_of_lt (by positivity);exact_mod_cast bound
  have small:(2:ℝ)^(m+1+1)*(y-x) < 1:=by
    have h:=(lt_div_iff₀ (by positivity : (0:ℝ)<6*2^m)).mp (show y-x < 1/(6*(2:ℝ)^m) by linarith only [l,r,gap])
    rw [pow_succ,pow_succ];nlinarith only [h]
  obtain ⟨a,b⟩:=inner_cells X Y small
  exact adjacent_impossible hf wx wy fx fy a b (balanced_fresh m i) xy which (fun n hn=>thin n (by omega))

private theorem absolute_narrow {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x) (hx:∀ n,x∈bracket n)
    (n:ℕ) (cond:6*(2:ℤ)^(16+n) < denProduct n):narrowAt x (16+n):=by
  intro i hit
  have eq:i=(path n).j:=cell_ne _ _ _ (Orbit.no_left_dyadic hf (unit (seed 0 (hx 0))) fx) hit (hx n)
  have form:((mesh (16+n) (path n).j).b:ℤ)*(mesh (16+n) (path n).j).d=denProduct n:=by
    rw [←(shape n).1,denProduct,←encode_path];rfl
  rw [←form] at cond
  rw [eq]
  exact_mod_cast cond

theorem five_of_canonical_area
    (bound:∀ n:ℕ,3000000 ≤ 16+n → 6*(2:ℤ)^(16+n) < denProduct n):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff.mpr
  intro n
  by_cases early:16+n < 3000000
  · exact ⟨1,(certified_scan n early).2⟩
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  have wx:=seed 0 (hx 0)
  have thin:∀ m≥16+n,narrowAt x m:=by
    intro m hm
    have e:16+(m-16)=m:=by omega
    rw [←e]
    exact absolute_narrow hf fx hx _ (bound _ (by omega))
  apply (sibling_test hf n).mpr
  intro y off fy
  have wy:=discarded_seed n off
  have keep:=hx (n+1)
  have ne:x≠y:=by intro eq;exact disjoint_at_fixed hf fx n keep (eq ▸ off)
  let s:=path n
  have order {a b:ℝ} {m i:ℕ} (l:a∈cell m i) (r:b∈cell m (i+1)) (different:a≠b):a < b:=by
    apply lt_of_le_of_ne _ different
    exact l.2.trans (by simpa only [Nat.cast_add,Nat.cast_one] using r.1)
  change x∈cell (16+n+1) (if takeLeft s then s.left else s.right).j at keep
  change y∈cell (16+n+1) (if takeLeft s then 2*s.j+1 else 2*s.j) at off
  by_cases dir:takeLeft s
  · simp only [if_pos dir,Box.left] at keep off
    exact split_impossible hf wx wy fx fy keep off (order keep off ne) (Or.inl rfl) thin
  · simp only [if_neg dir,Box.right] at keep off
    exact split_impossible hf wy wx fy fx off keep (order off keep ne.symm) (Or.inr rfl) thin

#print axioms five_of_canonical_area
end MinkowskiSeparation.Bisection

