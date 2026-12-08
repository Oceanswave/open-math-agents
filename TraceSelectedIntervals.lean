import InitialFareyCounts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set

structure TraceBracket where
  a:ℤ
  m:ℕ
  b:ℤ
  n:ℕ

namespace TraceBracket
def length (v:TraceBracket):ℕ:=v.m+v.n
def numerator (v:TraceBracket):ℤ:=v.a+v.b
def contracting (v:TraceBracket):Bool:=decide ((christoffelTrace v.numerator v.length).toNat^2 < 2^v.length)
def next (v:TraceBracket):TraceBracket:=
  if v.contracting then ⟨v.a,v.m,v.numerator,v.length⟩ else ⟨v.numerator,v.length,v.b,v.n⟩
def inside (v:TraceBracket) (α:ℝ):Prop:=(v.b:ℝ)<v.n*α ∧ (v.m:ℝ)*α<v.a

theorem next_refines {v:TraceBracket} (h:Refinement v.a v.m v.b v.n):
    Refinement v.next.a v.next.m v.next.b v.next.n:=by
  unfold next;split
  · exact Refinement.upper h
  · exact Refinement.lower h

theorem next_length {v:TraceBracket} (h:Refinement v.a v.m v.b v.n):v.length < v.next.length:=by
  have mp:=h.invariants.mp
  have np:=h.invariants.np
  unfold next;split <;>dsimp [length] <;>omega

theorem inside_parent {v:TraceBracket} {α:ℝ} (h:v.next.inside α):v.inside α ∧
    ((christoffelTrace v.numerator v.length).toNat^2 < 2^v.length ↔ (v.numerator:ℝ)<(v.length:ℝ)*α):=by
  by_cases yes:(christoffelTrace v.numerator v.length).toNat^2 < 2^v.length
  · rw [next,if_pos (show v.contracting=true from decide_eq_true yes)] at h
    change ((v.a+v.b:ℤ):ℝ) < ((v.m+v.n:ℕ):ℝ)*α ∧ (v.m:ℝ)*α < v.a at h
    simp only [yes, true_iff]
    dsimp [inside,numerator,length];push_cast
    obtain ⟨l,r⟩:=h
    push_cast at l
    exact ⟨⟨by nlinarith only [l,r],r⟩,l⟩
  · rw [next,if_neg (show ¬v.contracting=true by change ¬decide _=true;simpa only [decide_eq_true_eq] using yes)] at h
    change (v.b:ℝ) < v.n*α ∧ ((v.m+v.n:ℕ):ℝ)*α < ((v.a+v.b:ℤ):ℝ) at h
    simp only [yes,false_iff]
    dsimp [inside,numerator,length];push_cast
    obtain ⟨l,r⟩:=h
    push_cast at r
    refine ⟨⟨l,by nlinarith only [l,r]⟩,not_lt_of_ge r.le⟩

def stage : ℕ→TraceBracket
  | 0=>⟨1,5,1,6⟩
  | i+1=>(stage i).next

theorem stage_refines (i:ℕ):Refinement (stage i).a (stage i).m (stage i).b (stage i).n:=by
  induction i with
  | zero=>exact Refinement.initial
  | succ i ih=>exact next_refines ih

theorem stage_height (i:ℕ):11+i≤(stage i).length:=by
  induction i with
  | zero=>decide
  | succ i ih=>exact Nat.succ_le_of_lt (ih.trans_lt (next_length (stage_refines i)))

theorem inside_exists {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):∃α:ℝ,Irrational α ∧ v.inside α:=by
  have h:=ref.invariants
  have mp:(0:ℝ)<v.m:=by exact_mod_cast (show 0<v.m by have:=h.mp;omega)
  have np:(0:ℝ)<v.n:=by exact_mod_cast (show 0<v.n by have:=h.np;omega)
  have det:(v.a:ℝ)*v.n-(v.b:ℝ)*v.m=1:=by exact_mod_cast h.det
  have sep:(v.b:ℝ)/v.n<(v.a:ℝ)/v.m:=(div_lt_div_iff₀ np mp).mpr (by linarith only [det])
  obtain ⟨α,irr,lo,hi⟩:=exists_irrational_btwn sep
  exact ⟨α,irr,by simpa only [mul_comm α] using (div_lt_iff₀ np).mp lo,
    by simpa only [mul_comm α] using (lt_div_iff₀ mp).mp hi⟩

def bracket {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n) {α:ℝ} (inside_:v.inside α):FareyBracket α:=by
  have h:=ref.invariants
  have mp:1≤(v.m:ℝ):=by exact_mod_cast (show 1≤v.m by have:=h.mp;omega)
  have np:1≤(v.n:ℝ):=by exact_mod_cast (show 1≤v.n by have:=h.np;omega)
  have det:(v.a:ℝ)*v.n-(v.b:ℝ)*v.m=1:=by exact_mod_cast h.det
  have l:0<(v.a:ℝ)-v.m*α:=sub_pos.mpr inside_.2
  have r:0<(v.n:ℝ)*α-v.b:=sub_pos.mpr inside_.1
  have bound:(v.n:ℝ)*((v.a:ℝ)-v.m*α)+(v.m:ℝ)*((v.n:ℝ)*α-v.b)=1:=by linear_combination det
  have u:=mul_le_mul_of_nonneg_right np l.le
  have d:=mul_le_mul_of_nonneg_right mp r.le
  refine ⟨v.a,v.b,v.m,v.n,by have:=h.mp;omega,by have:=h.np;omega,h.det,l,?_,r,?_⟩
  · linarith only [bound,u,mul_pos (show 0<(v.m:ℝ) by linarith) r]
  · linarith only [bound,d,mul_pos (show 0<(v.n:ℝ) by linarith) l]

end TraceBracket
#print axioms TraceBracket.stage_height
#print axioms TraceBracket.inside_exists
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

