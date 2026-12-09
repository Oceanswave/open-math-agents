import TrappedFirstReversalOrbit
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

noncomputable def sourceCoord (b h:ℕ) (s:Bool) (x:ℝ):ℝ:=
  (qden b h:ℝ)^2*orient s*(x-point (level b) (anchor h))
noncomputable def imageCoord (b h:ℕ) (s:Bool) (x:ℝ):ℝ:=orient s*((2:ℝ)^level b*x-anchor h)
theorem chart_identity (b h:ℕ) (s:Bool) (x:ℝ):
    sourceCoord b h s x=z b h s+mass b h*imageCoord b h s x:=by
  cases s <;> simp only [sourceCoord,imageCoord,z,mass,signedDisp,disp,orient,if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring

def onChart (b h:ℕ) (s:Bool) (f:ℝ→ℝ) (v:AncestorVector):Prop:=
  ∃x∈Icc (0:ℝ) 1,0<v.u ∧ v.u*sourceCoord b h s x=v.h ∧ imageCoord b h s (f x)=v.j

private theorem actual_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (b h r i:ℕ) (s:Bool) (fit:i≤2^r):
    onChart b h s f (vectorAt b h r i s):=by
  obtain ⟨dom,val⟩:=mesh_value hf fit
  have dp:0<((vertex r i).2:ℝ):=by exact_mod_cast positive r i
  have qp:0<((vertex (level b) (anchor h)).2:ℝ):=by exact_mod_cast positive _ _
  refine ⟨_,dom,div_pos dp qp,?_,?_⟩
  · change relativeDen b h r i*sourceCoord b h s (point r i)=relativeDet b h r i s
    unfold relativeDen relativeDet sourceCoord qden den point
    field_simp [dp.ne',qp.ne'] <;> ring
  · change imageCoord b h s (f (point r i))=relativeIndex b h r i s
    rw [val];unfold imageCoord relativeIndex;ring

private theorem path_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (b h:ℕ) (s:Bool) (w:List Bool) (r i:ℕ) (fit:i<2^r):
    onChart b h s f (atPath (vectorAt b h r i s) (vectorAt b h r (i+1) s) w):=by
  induction w generalizing r i with
  | nil=>
    simp only [atPath,←vector_younger]
    exact actual_chart hf _ _ _ _ s (by rw [pow_succ];omega)
  | cons bit w ih=>
    have e:=vector_even b h r i s
    have d:=vector_even b h r (i+1) s
    have m:=vector_younger b h r i s
    cases bit <;> simp only [atPath]
    · rw [←m,←e];exact ih (r+1) (2*i) (by rw [pow_succ];omega)
    · rw [←m,←d];simpa only [show 2*i+1+1=2*(i+1) by omega] using ih (r+1) (2*i+1) (by rw [pow_succ];omega)

theorem probe_on_graph {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} (s:Bool) (win:inner b h) (w:List Bool):
    onChart b h s f ((symPath ⟨1,-1,-1⟩ ⟨0,1,1⟩ w).eval (θ b h s)):=by
  rw [eval_path]
  obtain ⟨L,R⟩:=parent_vectors win s
  have fit:=inner_fit win
  change 2*h+1<2^((5+b)+1) at fit
  rw [pow_succ] at fit
  have lim:h<2^(5+b):=by omega
  have conv (θ:ℝ):((⟨1,-1,-1⟩:SymbolicAncestor).eval θ)=⟨1-θ,-1,-1⟩ ∧ ((⟨0,1,1⟩:SymbolicAncestor).eval θ)=⟨θ,1,1⟩:=by simp [SymbolicAncestor.eval,sub_eq_add_neg]
  rw [(conv _).1,(conv _).2]
  cases s
  · change vectorAt b h (5+b) (h+1) false=_ at L
    change vectorAt b h (5+b) h false=_ at R
    rw [←L,←R]
    rw [←mirror_path w (vectorAt b h (5+b) (h+1) false) (vectorAt b h (5+b) h false)]
    exact path_chart hf b h false _ _ _ lim
  · change vectorAt b h (5+b) h true=_ at L
    change vectorAt b h (5+b) (h+1) true=_ at R
    rw [←L,←R]
    exact path_chart hf b h true _ _ _ lim

theorem chart_increases {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (b h:ℕ) (s:Bool) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (le:sourceCoord b h s x ≤ sourceCoord b h s y):
    imageCoord b h s (f x) ≤ imageCoord b h s (f y):=by
  have Q:0<(qden b h:ℝ)^2:=sq_pos_of_pos (by exact_mod_cast positive (level b) (anchor h))
  have M:0<(2:ℝ)^level b:=by positivity
  cases s
  · simp only [sourceCoord,orient,Bool.false_eq_true,if_false,mul_neg,mul_one,neg_mul] at le
    have ord:y≤x:=by
      have H:(qden b h:ℝ)^2*(y-point (level b) (anchor h)) ≤ (qden b h:ℝ)^2*(x-point (level b) (anchor h)):=by linarith only [le]
      linarith only [(mul_le_mul_iff_right₀ Q).mp H]
    have G:=mul_le_mul_of_nonneg_left (Orbit.increasing hf Y X ord) M.le
    simp only [imageCoord,orient,Bool.false_eq_true,if_false,neg_one_mul];linarith only [G]
  · simp only [sourceCoord,orient,if_true,mul_one] at le
    have ord:x≤y:=by have eq:=(mul_le_mul_iff_right₀ Q).mp le;linarith only [eq]
    have G:=mul_le_mul_of_nonneg_left (Orbit.increasing hf X Y ord) M.le
    simp only [imageCoord,orient,if_true,one_mul];linarith only [G]
#print axioms chart_identity
#print axioms probe_on_graph
#print axioms chart_increases
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
