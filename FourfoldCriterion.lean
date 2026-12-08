import FourfoldNeighbors
import ForcedSignedScan
namespace MinkowskiSeparation.Bisection.Fourfold
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820

theorem canonical_sign {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x) (hx:∀ n,x∈bracket n)
    (n:ℕ):signedAt x (16+n):=by
  intro i hit
  have same:i=(path n).j:=cell_ne _ _ _ (Orbit.no_left_dyadic hf (unit (seed 0 (hx 0))) fx) hit (hx n)
  obtain ⟨sh,sz⟩:=shape n
  have sig:=signs n
  rw [sh] at sig
  rw [same]
  let j:=(path n).j
  obtain ⟨l,r⟩:=sig
  change j*(vertex (16+n) j).2 ≤ 2^(16+n)*(vertex (16+n) j).1 at l
  change 2^(16+n)*(vertex (16+n) (j+1)).1 ≤ (j+1)*(vertex (16+n) (j+1)).2 at r
  have P:0<(2:ℝ)^(16+n):=by positivity
  have A:0<((vertex (16+n) j).2:ℝ):=by exact_mod_cast positive (16+n) j
  have B:0<((vertex (16+n) (j+1)).2:ℝ):=by exact_mod_cast positive (16+n) (j+1)
  constructor
  · apply (div_le_div_iff₀ P A).mpr
    rw [mul_comm ((vertex (16+n) j).1:ℝ)];exact_mod_cast l
  · apply (div_le_div_iff₀ B P).mpr
    rw [mul_comm ((vertex (16+n) (j+1)).1:ℝ)];exact_mod_cast r

theorem canonical_narrow {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x) (hx:∀ n,x∈bracket n)
    (n:ℕ) (bound:4*(2:ℤ)^(16+n)<denProduct n):narrow x (16+n):=by
  intro i hit
  have same:i=(path n).j:=cell_ne _ _ _ (Orbit.no_left_dyadic hf (unit (seed 0 (hx 0))) fx) hit (hx n)
  have form:((mesh (16+n) (path n).j).b:ℤ)*(mesh (16+n) (path n).j).d=denProduct n:=by
    rw [←(shape n).1,denProduct,←encode_path];rfl
  rw [←form] at bound
  rw [same];exact_mod_cast bound

theorem impossible {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y) {m i:ℕ}
    (X:x∈cell (m+1) (2*i)) (Y:y∈cell (m+1) (2*i+1)) (xy:x<y) (chosen:z=x ∨ z=y)
    (sign:∀ n≥m,signedAt z n) (thin:∀ n≥m,narrow z n):False:=by
  have cx:x∈cell m i:=children m i ▸ Or.inl X
  have cy:y∈cell m i:=children m i ▸ Or.inr Y
  have cz:z∈cell m i:=chosen.elim (fun e=>e ▸ cx) (fun e=>e ▸ cy)
  obtain ⟨sz,l,_⟩:=fixed_bounds hf wx fx cx
  obtain ⟨_,_,r⟩:=fixed_bounds hf wy fy cy
  have gap:=width_four sz (thin m le_rfl i cz)
  have small:(2:ℝ)^(m+1+1)*(y-x)<1:=by
    unfold halfWidth at gap
    have p:0<(2:ℝ)^(m+1):=by positivity
    rw [lt_div_iff₀ p] at gap
    rw [pow_succ]
    nlinarith only [gap,mul_le_mul_of_nonneg_right l p.le,mul_le_mul_of_nonneg_right r p.le]
  obtain ⟨a,b⟩:=inner_cells X Y small
  have pairs (t:ℕ):∃ j:ℕ,x∈cell (m+2+t) j ∧ y∈cell (m+2+t) (j+1) ∧ compatible (m+2+t) j:=by
    induction t with
    | zero=>exact ⟨2*(2*i)+1,a,b,compatible_fresh m i⟩
    | succ t ih=>
      obtain ⟨j,l,r,c⟩:=ih
      obtain ⟨v,w⟩:=advance_pair hf wx wy fx fy l r c chosen (sign _ (by omega)) (sign _ (by omega)) (thin _ (by omega))
      exact ⟨2*j+1,v,w,compatible_next c⟩
  have pos:0<y-x:=sub_pos.mpr xy
  obtain ⟨t,big⟩:=pow_unbounded_of_one_lt (2/(y-x)) (by norm_num : (1:ℝ)<2)
  obtain ⟨j,a,b,_⟩:=pairs t
  have A:=(mem_cell.mp a).1
  have B:=(mem_cell.mp b).2
  push_cast at B
  have u:2/(y-x)<(2:ℝ)^(m+2+t):=big.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have v:=(div_lt_iff₀ pos).mp u
  nlinarith only [A,B,v]

theorem five_of_four (bound:∀ n:ℕ,3429736 ≤ 16+n → 4*(2:ℤ)^(16+n)<denProduct n):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff.mpr
  intro n
  by_cases early:16+n<3429736
  · exact ⟨1,(forced_scan n early).2⟩
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  have wx:=seed 0 (hx 0)
  have thin:∀ m≥16+n,narrow x m:=by
    intro m hm
    have e:16+(m-16)=m:=by omega
    rw [←e];exact canonical_narrow hf fx hx _ (bound _ (by omega))
  have sign:∀ m≥16+n,signedAt x m:=by
    intro m hm
    rw [←(show 16+(m-16)=m by omega)];exact canonical_sign hf fx hx _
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
    exact impossible hf wx wy fx fy keep off (order keep off ne) (Or.inl rfl) sign thin
  · simp only [if_neg dir,Box.right] at keep off
    exact impossible hf wy wx fy fx off keep (order off keep ne.symm) (Or.inr rfl) sign thin

#print axioms five_of_four
end MinkowskiSeparation.Bisection.Fourfold
