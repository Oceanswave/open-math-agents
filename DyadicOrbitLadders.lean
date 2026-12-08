import CanonicalEscapeCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords.Ladders
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

def fastBox : ℕ→ℕ→Box
  | 0,_=>root
  | n+1,j=>let b:=fastBox n (j/2);if j%2=0 then b.left else b.right

theorem fast_box_mesh {n j:ℕ} (hi:j<2^n):fastBox n j=mesh n j:=by
  induction n generalizing j with
  | zero=>
    have h:j=0:=by simpa using hi
    subst j;rfl
  | succ n ih=>
    have lim:j/2<2^n:=by rw [pow_succ] at hi;omega
    rw [fastBox,ih lim]
    split <;> rename_i h
    · simpa only [show 2*(j/2)=j by omega] using (mesh_left n (j/2)).symm
    · simpa only [show 2*(j/2)+1=j by omega] using (mesh_right n (j/2)).symm

noncomputable def grid (p x:ℕ):ℝ:=(x:ℝ)/2^p

def crosses (right:Bool) (p x y:ℕ):Bool:=let b:=fastBox p y
  decide (y<2^p ∧ if right then b.a*2^p≤x*b.b else x*b.b≤b.a*2^p)

def accepted (right:Bool) (p:ℕ):ℕ→List ℕ→Bool
  | x,[]=>if right then decide (3*2^p<7*x) else decide (12*x<5*2^p)
  | x,y::ys=>crosses right p x y && accepted right p y ys

theorem edge_bound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {right:Bool} {p x y:ℕ}
    (ok:crosses right p x y=true) {z:ℝ} (hz:z∈Icc (0:ℝ) 1)
    (start:if right then grid p x≤z else z≤grid p x):
    if right then grid p y≤f z else f z≤grid p y:=by
  obtain ⟨hy,w⟩:=of_decide_eq_true ok
  have mv:=mesh_value hf hy.le
  have dp:0 < ((vertex p y).2:ℝ):=by exact_mod_cast positive p y
  have pw:0 < (2:ℝ)^p:=by positivity
  change (if right then (fastBox p y).a*2^p≤x*(fastBox p y).b else x*(fastBox p y).b≤(fastBox p y).a*2^p) at w
  rw [fast_box_mesh hy] at w
  cases right
  · simp only [Bool.false_eq_true,if_false] at w start ⊢
    have cmp:grid p x≤point p y:=(div_le_div_iff₀ pw dp).mpr (by exact_mod_cast w)
    exact (Orbit.increasing hf hz mv.1 (start.trans cmp)).trans_eq mv.2
  · simp only [if_true] at w start ⊢
    have cmp:point p y≤grid p x:=(div_le_div_iff₀ dp pw).mpr (by exact_mod_cast w)
    exact mv.2.symm.trans_le (Orbit.increasing hf mv.1 hz (cmp.trans start))

theorem ladder_sound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {right:Bool} {p x:ℕ} {steps:List ℕ}
    (ok:accepted right p x steps=true) {z:ℝ} (hz:z∈Icc (0:ℝ) 1)
    (start:if right then grid p x≤z else z≤grid p x):
    if right then 3/7<(f^[steps.length]) z else (f^[steps.length]) z<5/12:=by
  induction steps generalizing x z with
  | nil=>
    have pw:0 < (2:ℝ)^p:=by positivity
    cases right
    · change decide (12*x<5*2^p)=true at ok
      have h:12*x<5*2^p:=of_decide_eq_true ok
      have cmp:grid p x<5/12:=(div_lt_div_iff₀ pw (by norm_num)).mpr (by
        rw [mul_comm (x:ℝ)];exact_mod_cast h)
      exact start.trans_lt cmp
    · change decide (3*2^p<7*x)=true at ok
      have h:3*2^p<7*x:=of_decide_eq_true ok
      have cmp:3/7<grid p x:=(div_lt_div_iff₀ (by norm_num) pw).mpr (by
        rw [mul_comm (x:ℝ)];exact_mod_cast h)
      exact cmp.trans_le start
  | cons y rest ih=>
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
    have fz:f z∈Icc (0:ℝ) 1:=unit_iterate hf hz 1
    have next:=ih b fz (edge_bound hf a hz start)
    simpa only [List.length_cons,Function.iterate_succ_apply] using next

#print axioms fast_box_mesh
#print axioms ladder_sound
end MinkowskiSeparation.MixedGrowth.Chords.Ladders

