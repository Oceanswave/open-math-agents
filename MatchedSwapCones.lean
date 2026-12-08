import SwapProjectiveDistortion
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section

def ray (a b c d z:ℝ≥0):ℝ≥0:=(b+d*z)/(a+c*z)

theorem range_ray {a b c d:ℝ≥0} (ap:0<a) (cp:0<c) (det:a*d=b*c+1) (z:ℝ≥0):
    b/a ≤ ray a b c d z ∧ ray a b c d z ≤ d/c:=by
  have den:0<a+c*z:=by positivity
  have order:b*c ≤ a*d:=by rw [det];simp
  unfold ray
  constructor
  · apply (div_le_div_iff₀ ap den).mpr
    calc b*(a+c*z)=a*b+(b*c)*z:=by ring
         _ ≤ a*b+(a*d)*z:=add_le_add_right (mul_le_mul_of_nonneg_right order zero_le) _
         _=(b+d*z)*a:=by ring
  · apply (div_le_div_iff₀ den cp).mpr
    calc (b+d*z)*c=b*c+d*(c*z):=by ring
         _ ≤ a*d+d*(c*z):=add_le_add_left order _
         _=d*(a+c*z):=by ring

theorem diameter_ray {a b c d:ℝ≥0} (ap:0<a) (bp:0<b) (cp:0<c) (det:a*d=b*c+1) (z v:ℝ≥0):
    cone (1+1/(b*c)) (1,ray a b c d v) (1,ray a b c d z):=by
  have rel:d/c=(1+1/(b*c))*(b/a):=by
    field_simp [ap.ne',bp.ne',cp.ne']
    simpa [mul_comm] using det
  have bound (x y:ℝ≥0):ray a b c d x ≤ (1+1/(b*c))*ray a b c d y:=by
    have H:=(range_ray ap cp det x).2
    rw [rel] at H
    exact H.trans (mul_le_mul_of_nonneg_left (range_ray ap cp det y).1 zero_le)
  have pos (x:ℝ≥0):0<ray a b c d x:=(div_pos bp ap).trans_le (range_ray ap cp det x).1
  exact slope_cone (pos v) (pos z) (by simp) (bound z v) (bound v z)

def Floor (n:ℕ) (w:Word):Prop:=n ≤ w.a ∧ n ≤ w.b ∧ n ≤ w.c ∧ n ≤ w.d

theorem floor_merge {h j:ℕ} {u v:Word} (x:Floor h u) (y:Floor j v):
    Floor (2*h*j) (u.merge v):=by
  obtain ⟨a,b,c,d⟩:=x
  obtain ⟨e,f,g,i⟩:=y
  have two:2*h*j=h*j+h*j:=by ring
  rw [two];unfold Floor Word.merge
  exact ⟨Nat.add_le_add (Nat.mul_le_mul a e) (Nat.mul_le_mul c f),
    Nat.add_le_add (Nat.mul_le_mul b e) (Nat.mul_le_mul d f),
    Nat.add_le_add (Nat.mul_le_mul a g) (Nat.mul_le_mul c i),
    Nat.add_le_add (Nat.mul_le_mul b g) (Nat.mul_le_mul d i)⟩

theorem mixed_six : ∀ a b c d e f:Bool,
    true∈[a,b,c,d,e,f] → false∈[a,b,c,d,e,f] → Floor 1 (matrixWord [a,b,c,d,e,f]):=by
  unfold Floor
  decide +kernel

theorem block_floor {w:List Bool} {ws:List (List Bool)} (first:Floor 1 (matrixWord w))
    (blocks:∀ v∈ws,Floor 1 (matrixWord v)):
    Floor (2^ws.length) (matrixWord (w++ws.flatten)):=by
  induction ws generalizing w with
  | nil=>simpa using first
  | cons v vs ih=>
    have hv:=blocks v (by simp)
    have rest:=ih hv (fun x h=>blocks x (by simp [h]))
    rw [List.flatten_cons,List.length_cons,append_matrix]
    simpa [pow_succ,Nat.mul_comm] using floor_merge first rest

#print axioms diameter_ray
#print axioms mixed_six
#print axioms block_floor
end
end MinkowskiSeparation.Swaps.Distortion

