import QuadraticFareyForms
import NontrivialFixedIrrational
namespace MinkowskiSeparation.Quadratic
open Set
theorem conjugate_root {q:Form} {x:ℝ} (irr:Irrational x) (lead:q.l≠0) (fx:valR q x 1=0) :
    ∃ y:ℝ,y≠x ∧ ∀ s:ℝ,valR q s 1=(q.l:ℝ)*(s-x)*(s-y):=by
  let y:= -(q.e:ℝ)/q.l-x
  have a : (q.l:ℝ)≠0:=by exact_mod_cast lead
  have sum : (q.l:ℝ)*(x+y)= -q.e:=by dsimp [y];field_simp;ring
  have diff : y≠x:=by
    intro e
    rw [e] at sum
    apply irr.ne_rational (-q.e) (2*q.l)
    push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num) a)).mpr
    linarith only [sum]
  refine ⟨y,diff,?_⟩
  intro s
  unfold valR at fx ⊢
  linear_combination fx+(s-x)*sum

private theorem straddle {a x y L R:ℝ} (ne:a≠0) (xy:x≠y) (lx:L<x) (xr:x<R) (short:R-L< |x-y|) :
    (a*(L-x)*(L-y))*(a*(R-x)*(R-y))<0:=by
  have same : 0<(L-y)*(R-y):=by
    rcases lt_or_gt_of_ne xy with h|h
    · rw [abs_of_neg (sub_neg.mpr h)] at short
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [abs_of_pos (sub_pos.mpr h)] at short
      exact mul_pos (by linarith) (by linarith)
  have neg:=mul_neg_of_neg_of_pos (sub_neg.mpr lx) (sub_pos.mpr xr)
  have h:=mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero ne) same) neg
  nlinarith only [h]

private theorem value_at {q:Form} {a b:ℕ} (bp:0<b) :
    (valZ q a b:ℝ)=(b:ℝ)^2*valR q ((a:ℝ)/b) 1:=by
  have p : (b:ℝ)≠0:=by exact_mod_cast bp.ne'
  unfold valZ valR
  push_cast
  field_simp

theorem sign_at_cell {q:Form} {s:Box} {x y:ℝ} (lead:q.l≠0) (bp:0<s.b) (dp:0<s.d) (ne:y≠x)
    (poly:∀ t:ℝ,valR q t 1=(q.l:ℝ)*(t-x)*(t-y))
    (lx:(s.a:ℝ)/s.b<x) (xr:x<(s.c:ℝ)/s.d) (short:(s.c:ℝ)/s.d-(s.a:ℝ)/s.b< |x-y|) :
    (pull q s).l*(pull q s).r<0:=by
  have an : (q.l:ℝ)≠0:=by exact_mod_cast lead
  have sig:=straddle an ne.symm lx xr short
  rw [←poly,←poly] at sig
  have b : 0<(s.b:ℝ):=by exact_mod_cast bp
  have d : 0<(s.d:ℝ):=by exact_mod_cast dp
  have neg:=mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos b) (sq_pos_of_pos d)) sig
  change valZ q s.a s.b*valZ q s.c s.d<0
  have z : (valZ q s.a s.b:ℝ)*(valZ q s.c s.d:ℝ)<0:=by
    rw [value_at bp,value_at dp]
    nlinarith only [neg]
  exact_mod_cast z

theorem tail_root {q:Form} {s:Box} {x t:ℝ} (fx:valR q x 1=0) (ht:t∈Ioo (0:ℝ) 1)
    (bal:(1-t)*((s.a:ℝ)-x*s.b)+t*((s.c:ℝ)-x*s.d)=0) :
    valR (pull q s) 1 (t/(1-t))=0:=by
  rw [pull_eval]
  let w:=t/(1-t)
  have mul : w*(1-t)=t:=(div_mul_cancel₀ _ (by linarith [ht.2]))
  have num : (s.a:ℝ)*1+s.c*w=x*(s.b*1+s.d*w):=by
    apply (mul_left_cancel₀ (by linarith [ht.2] : 1-t≠0))
    linear_combination bal+((s.c:ℝ)-x*s.d)*mul
  change valR q (_+_*w) (_+_*w)=0
  rw [num]
  unfold valR at fx ⊢
  linear_combination ((s.b:ℝ)*1+s.d*w)^2*fx
#print axioms sign_at_cell
#print axioms tail_root
end MinkowskiSeparation.Quadratic
