import ReturnPastRows
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Matrix Set
open scoped NNReal
noncomputable section

theorem merge_matrix (A B:Word):wordMatrix (A.merge B)=wordMatrix A*wordMatrix B:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [wordMatrix,Word.merge,Matrix.mul_apply,Fin.sum_univ_two]

theorem trace_matrix (w:Word):(wordMatrix w).trace=(Christoffel.trace w:ℝ):=by
  simp [wordMatrix,Matrix.trace,Fin.sum_univ_two,Christoffel.trace]

theorem eigen_trace {w:Word} (dt:determinant w=1) (e:LoopEigen w):
    (wordMatrix w).trace=e.rate+1/e.rate:=by
  change (w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1 at dt
  have de:(w.a:ℝ)*w.d-(w.b:ℝ)*w.c=1:=by exact_mod_cast dt
  have char_:e.rate^2+1=((w.a:ℝ)+w.d)*e.rate:=by linear_combination ((w.d:ℝ)-e.rate)*e.one-(w.c:ℝ)*e.two-de
  have ne:e.rate≠0:=by have:=e.large;linarith
  rw [trace_matrix]
  change (((w.a:ℤ)+w.d:ℤ):ℝ)=_
  push_cast
  field_simp [ne]
  nlinarith only [char_]

theorem same_eigen_rate {w:Word} (e:LoopEigen w) (l:LoopEigen (transposeLoop w)):
    e.rate=l.rate:=by
  have c:(w.a:ℝ)+w.b*l.ray=l.rate:=l.one
  have d:(w.c:ℝ)+w.d*l.ray=l.rate*l.ray:=l.two
  have pos:0<1+l.ray*e.ray:=by have:=mul_pos l.pos e.pos;linarith
  apply mul_right_cancel₀ pos.ne' (b:=1+l.ray*e.ray)
  linear_combination -e.one-l.ray*e.two+c+e.ray*d

theorem right_eigen_vec {w:Word} (e:LoopEigen w):
    wordMatrix w *ᵥ futureCol e.ray=e.rate • futureCol e.ray:=by
  ext i;fin_cases i
  · simpa [wordMatrix,futureCol,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using e.one
  · simpa [wordMatrix,futureCol,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using e.two

theorem left_eigen_vec {w:Word} (e:LoopEigen w) (l:LoopEigen (transposeLoop w)):
    futureCol l.ray ᵥ* wordMatrix w=e.rate • futureCol l.ray:=by
  rw [same_eigen_rate e l]
  ext i;fin_cases i
  · simpa [wordMatrix,futureCol,Matrix.vecMul,dotProduct,Fin.sum_univ_two,transposeLoop,mul_comm] using l.one
  · simpa [wordMatrix,futureCol,Matrix.vecMul,dotProduct,Fin.sum_univ_two,transposeLoop,mul_comm] using l.two

private theorem ordered_blend {a z b:ℝ} (az:a≤z) (zb:z≤b):
    ∃p q:ℝ,0≤p ∧ 0≤q ∧ futureCol z=MinkowskiSeparation.ReturnGap.blend (futureCol a) (futureCol b) p q:=by
  by_cases eq:a=b
  · have za:z=a:=by linarith
    exact ⟨1,0,zero_le_one,le_rfl,by simp [za,MinkowskiSeparation.ReturnGap.blend]⟩
  have den:0<b-a:=sub_pos.mpr (lt_of_le_of_ne (az.trans zb) eq)
  refine ⟨(b-z)/(b-a),(z-a)/(b-a),div_nonneg (sub_nonneg.mpr zb) den.le,div_nonneg (sub_nonneg.mpr az) den.le,?_⟩
  ext i;fin_cases i <;> simp [futureCol,MinkowskiSeparation.ReturnGap.blend] <;>field_simp [den.ne'] <;>ring

theorem interval_blend {z a b:ℝ} (inside:z∈Icc (min a b) (max a b)):
    ∃p q:ℝ,0≤p ∧ 0≤q ∧ futureCol z=MinkowskiSeparation.ReturnGap.blend (futureCol a) (futureCol b) p q:=by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h] at inside
    exact ordered_blend inside.1 inside.2
  · rw [min_eq_right h,max_eq_left h] at inside
    obtain ⟨u,v,up,vp,eq⟩:=ordered_blend inside.1 inside.2
    exact ⟨v,u,vp,up,eq.trans (by unfold MinkowskiSeparation.ReturnGap.blend;rw [add_comm])⟩

#print axioms merge_matrix
#print axioms eigen_trace
#print axioms left_eigen_vec
#print axioms interval_blend
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

