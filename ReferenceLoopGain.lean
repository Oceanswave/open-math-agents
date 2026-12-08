import ReturnTraceMutation
import LoopBilinearBridge
import FiniteTiledPast
import MatchedPastReturnGain
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Matrix Set
open scoped NNReal
noncomputable section

structure JointTrace (U D:Word) (t L:ℕ):Prop where
  mixed:trace (U.merge D)=t
  fricke:FrickeFive (trace U) (trace D) t
  growing:max (trace U) (trace D)≤t
  long:6≤L
  parity:t%2=1-L%2

theorem JointTrace.swap {U D:Word} {t L:ℕ} (h:JointTrace U D t L):JointTrace D U t L:=by
  refine ⟨(trace_conjugate _ _).trans h.mixed,?_,by simpa only [max_comm (trace D) (trace U)] using h.growing,h.long,h.parity⟩
  have hf:=h.fricke
  unfold FrickeFive at hf ⊢
  linear_combination hf

private theorem columns_pos {a b:ℝ} (p:0≤a) (q:0≤b):0<futureCol a ⬝ᵥ futureCol b:=by
  simp [futureCol,dotProduct,Fin.sum_univ_two]
  linarith only [mul_nonneg p q]

theorem reference_loop_sign {U D:Word} {t L:ℕ} (h:JointTrace U D t L)
    (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen U) (d:LoopEigen D) (v:LoopEigen (transposeLoop U)) (w:LoopEigen (transposeLoop D))
    {σ z:ℝ} (past:σ∈Icc (min v.ray w.ray) (max v.ray w.ray)) (future:z∈Icc (min u.ray d.ray) (max u.ray d.ray)):
    let g:=eval (wordMatrix (U.merge D)) (futureCol σ) (futureCol z)/(futureCol σ ⬝ᵥ futureCol z)
    (t^2<2^L ∧ g^2+1<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L+1<g^2):=by
  intro g
  obtain ⟨a,b,ap,bp,pe⟩:=interval_blend past
  obtain ⟨c,e,cp,ep,fe⟩:=interval_blend future
  have sp:0≤σ:=(le_min v.pos.le w.pos.le).trans past.1
  have zp:0≤z:=(le_min u.pos.le d.pos.le).trans future.1
  have pos:=columns_pos sp zp
  rw [pe,fe] at pos
  have uu:=eigen_trace ud u
  have dd':=eigen_trace dd d
  have both:(wordMatrix U*wordMatrix D).trace=(t:ℝ):=by rw [←merge_matrix,trace_matrix,h.mixed];simp
  have gf:=h.fricke
  unfold FrickeFive at gf
  have fr:(wordMatrix U).trace^2+(wordMatrix D).trace^2+(wordMatrix U*wordMatrix D).trace^2-
      (wordMatrix U).trace*(wordMatrix D).trace*(wordMatrix U*wordMatrix D).trace=5:=by
    rw [both,trace_matrix,trace_matrix];exact_mod_cast gf
  obtain ⟨up,dp⟩:=max_le_iff.mp h.growing
  have ub:(wordMatrix U).trace≤(t:ℝ):=by rw [trace_matrix];exact_mod_cast up
  have db:(wordMatrix D).trace≤(t:ℝ):=by rw [trace_matrix];exact_mod_cast dp
  rw [uu] at ub
  rw [dd'] at db
  have ul:0<u.rate:=by have:=u.large;linarith
  have dl:0<d.rate:=by have:=d.large;linarith
  have large:max u.rate d.rate≤(t:ℝ):=max_le (by linarith [one_div_pos.mpr ul]) (by linarith [one_div_pos.mpr dl])
  have interval:=rate_in_cone (left_eigen_vec u v) (right_eigen_vec u) (left_eigen_vec d w) (right_eigen_vec d)
    uu dd' u.large d.large fr (both ▸ large) (columns_pos v.pos.le u.pos.le).le (columns_pos v.pos.le d.pos.le).le
    (columns_pos w.pos.le u.pos.le).le (columns_pos w.pos.le d.pos.le).le ap bp cp ep pos
  rw [←pe,←fe,both,←merge_matrix] at interval
  rw [uu,dd',both] at fr
  exact buffered_direction u.large d.large large h.long h.parity fr interval

theorem real_return_gain {e:V} (head:0<e.1) (w:Word) {z:ℝ} (zp:0≤z):
    ((returnGain e (1,z.toNNReal) w:ℝ≥0):ℝ)=
    eval (wordMatrix w) (futureCol (rowSlope e)) (futureCol z)/(futureCol (rowSlope e) ⬝ᵥ futureCol z):=by
  have hp:0<(e.1:ℝ):=by exact_mod_cast head
  have h2:0≤(e.2:ℝ):=NNReal.coe_nonneg _
  have nd:0<(e.1:ℝ)+(e.2:ℝ)*z:=by linarith only [hp,mul_nonneg h2 zp]
  have rd:0<1+(e.2:ℝ)/(e.1:ℝ)*z:=by have:=mul_nonneg (div_nonneg h2 hp.le) zp;linarith
  simp [returnGain,MinkowskiSeparation.Swaps.Distortion.pair,applyWord,eval,wordMatrix,futureCol,dotProduct,Matrix.mulVec,Fin.sum_univ_two,rowSlope,Real.coe_toNNReal _ zp]
  field_simp [nd.ne',rd.ne',hp.ne']

#print axioms reference_loop_sign
#print axioms real_return_gain
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

