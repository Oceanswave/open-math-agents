import ContactTraceMargin
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section

theorem scaled_cone {e u:V} {h:ℝ≥0} (co:cone h e u) {s t:ℝ≥0} (sp:0<s) (tp:0<t):
    cone h (scaled s e) (scaled t u):=by
  obtain ⟨k,kp,lo,hi⟩:=co
  let c:=t*k/s
  have eq:c*s=t*k:=div_mul_cancel₀ _ sp.ne'
  have sl (x:ℝ≥0):c*(s*x)=t*(k*x):=by rw [←mul_assoc,eq,mul_assoc]
  have su (x:ℝ≥0):(h*c)*(s*x)=t*((h*k)*x):=by calc
    (h*c)*(s*x)=h*(c*s)*x:=by ring
    _=t*((h*k)*x):=by rw [eq];ring
  refine ⟨c,div_pos (mul_pos tp kp) sp,?_,?_⟩
  · constructor
    · change c*(s*e.1) ≤ t*u.1;rw [sl];exact mul_le_mul_of_nonneg_left lo.1 zero_le
    · change c*(s*e.2) ≤ t*u.2;rw [sl];exact mul_le_mul_of_nonneg_left lo.2 zero_le
  · constructor
    · change t*u.1 ≤ (h*c)*(s*e.1);rw [su];exact mul_le_mul_of_nonneg_left hi.1 zero_le
    · change t*u.2 ≤ (h*c)*(s*e.2);rw [su];exact mul_le_mul_of_nonneg_left hi.2 zero_le

theorem normalize_image (w:Word) (z:V) (a:0<w.a) (x:0<z.1):
    ∃ t:ℝ≥0,0<t ∧ applyWord w z=scaled t (1,wordRay w (z.2/z.1)):=by
  let s:ℝ≥0:=w.a+w.c*(z.2/z.1)
  have ap:0<(w.a:ℝ≥0):=by exact_mod_cast a
  have sp:0<s:=add_pos_of_pos_of_nonneg ap zero_le
  have factor (b d:ℝ≥0):z.1*(b+d*(z.2/z.1))=b*z.1+d*z.2:=by field_simp [x.ne']
  refine ⟨z.1*s,mul_pos x sp,?_⟩
  apply Prod.ext
  · change _=z.1*s*1;rw [mul_one];exact (factor _ _).symm
  · change (w.b:ℝ≥0)*z.1+w.d*z.2=(z.1*s)*((w.b+w.d*(z.2/z.1))/s)
    rw [mul_assoc,mul_div_cancel₀ _ sp.ne']
    exact (factor _ _).symm

def coneWidth (w:Word):ℝ≥0:=1+1/((w.b:ℝ≥0)*w.c)

theorem common_prefix_exact {w:Word} (low:Floor 1 w) (det:determinant w=1)
    {u e:V} (up:0<u.1) (ep:0<e.1):
    cone (coneWidth w) (applyWord w e) (applyWord w u):=by
  obtain ⟨a,b,c,_⟩:=low
  have di:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
  have eq:(w.a:ℕ)*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=w.b*w.c+1 by omega)
  obtain ⟨t,tp,T⟩:=normalize_image w u a up
  obtain ⟨s,sp,S⟩:=normalize_image w e a ep
  rw [S,T]
  exact scaled_cone (diameter_ray (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast c) (by exact_mod_cast eq) _ _) sp tp

theorem common_prefix {w:Word} {k:ℕ} (low:Floor (2^k) w) (det:determinant w=1)
    {u e:V} (up:0<u.1) (ep:0<e.1):
    cone (distortion k) (applyWord w e) (applyWord w u):=by
  have ap:0<w.a:=(Nat.two_pow_pos k).trans_le low.1
  obtain ⟨t,tp,T⟩:=normalize_image w u ap up
  obtain ⟨s,sp,S⟩:=normalize_image w e ap ep
  rw [S,T]
  exact scaled_cone (word_cone low det _ _) sp tp

theorem common_mirror {w:List Bool} {k:ℕ} (low:Floor (2^k) (matrixWord w))
    {u e:V} (up:0<u.1) (ep:0<e.1):
    cone (distortion k) (rowWord e.swap (matrixWord w.reverse)) (rowWord u.swap (matrixWord w.reverse)):=by
  rw [reversed_row,reversed_row]
  exact flip_cone (common_prefix low (determinant_one _) up ep)

#print axioms common_prefix
#print axioms common_mirror
end
end MinkowskiSeparation.Swaps.Distortion

