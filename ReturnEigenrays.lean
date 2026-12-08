import FrickeReturnIdentity
namespace MinkowskiSeparation.ReturnGap
open Matrix
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec:=Fin 2→ℝ
noncomputable def eval (M:Mat) (r s:Vec):ℝ:=r ⬝ᵥ (M *ᵥ s)

theorem polar (M N:Mat) (r s:Vec):
    eval (M*N) r s+eval (N*M) r s=
      M.trace*eval N r s+N.trace*eval M r s+((M*N).trace-M.trace*N.trace)*(r ⬝ᵥ s):=by
  simp only [eval,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem left_eval {M N:Mat} {r:Vec} {A:ℝ} (ev:r ᵥ* M=A • r) (s:Vec):
    eval (M*N) r s=A*eval N r s:=by
  unfold eval
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec r M,ev,smul_dotProduct,smul_eq_mul]

theorem right_eval {M N:Mat} {s:Vec} {B:ℝ} (ev:N *ᵥ s=B • s) (r:Vec):
    eval (M*N) r s=B*eval M r s:=by
  unfold eval
  rw [←Matrix.mulVec_mulVec,ev,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem left_value {M:Mat} {r:Vec} {A:ℝ} (ev:r ᵥ* M=A • r) (s:Vec):
    eval M r s=A*(r ⬝ᵥ s):=by rw [eval,Matrix.dotProduct_mulVec,ev,smul_dotProduct,smul_eq_mul]

theorem right_value {N:Mat} {s:Vec} {B:ℝ} (ev:N *ᵥ s=B • s) (r:Vec):
    eval N r s=B*(r ⬝ᵥ s):=by rw [eval,ev,dotProduct_smul,smul_eq_mul]

theorem mixed_corners {M N:Mat} {A B:ℝ} {r s t u:Vec}
    (lr:r ᵥ* M=A • r) (rt:M *ᵥ t=A • t) (ls:s ᵥ* N=B • s) (ru:N *ᵥ u=B • u)
    (trM:M.trace=A+1/A) (trN:N.trace=B+1/B) (a:3 ≤ A) (b:3 ≤ B):
    let K:=A*B
    let h:=(M*N).trace-K-1/K
    eval (M*N) r u=K*(r ⬝ᵥ u) ∧ eval (M*N) s t=(K+h)*(s ⬝ᵥ t) ∧
      eval (M*N) r t=(K+A/(A-1/A)*h)*(r ⬝ᵥ t) ∧
      eval (M*N) s u=(K+B/(B-1/B)*h)*(s ⬝ᵥ u):=by
  have ap:0 < A:=by linarith
  have bp:0 < B:=by linarith
  have pa:0 < A-1/A:=by have h:1/A ≤ 1:=(div_le_one ap).mpr (by linarith);linarith
  have pb:0 < B-1/B:=by have h:1/B ≤ 1:=(div_le_one bp).mpr (by linarith);linarith
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [left_eval lr,right_value ru];ring
  · have id:=polar M N s t
    rw [left_eval ls,right_value rt,left_value ls,trM,trN] at id
    field_simp [ap.ne',bp.ne'] at id ⊢
    linarith only [id]
  · have id:=polar M N r t
    rw [left_eval lr,right_eval rt,right_value rt,trM,trN] at id
    rw [left_eval lr]
    have y:(A-1/A)*eval N r t=((M*N).trace-(B+1/B)/A)*(r ⬝ᵥ t):=by
      field_simp [ap.ne',bp.ne'] at id ⊢
      linarith only [id]
    have algebra:A*((M*N).trace-(B+1/B)/A)=(A*B+A/(A-1/A)*((M*N).trace-A*B-1/(A*B)))*(A-1/A):=by
      rw [add_mul,mul_right_comm (A/(A-1/A)),div_mul_cancel₀ _ pa.ne']
      field_simp [ap.ne',bp.ne'];ring
    apply (mul_left_cancel₀ pa.ne')
    linear_combination A*y+(r ⬝ᵥ t)*algebra
  · have id:=polar M N s u
    rw [right_eval ru,left_eval ls,right_value ru,trM,trN] at id
    rw [right_eval ru]
    have y:(B-1/B)*eval M s u=((M*N).trace-(A+1/A)/B)*(s ⬝ᵥ u):=by
      field_simp [ap.ne',bp.ne'] at id ⊢
      linarith only [id]
    have algebra:B*((M*N).trace-(A+1/A)/B)=(A*B+B/(B-1/B)*((M*N).trace-A*B-1/(A*B)))*(B-1/B):=by
      rw [add_mul,mul_right_comm (B/(B-1/B)),div_mul_cancel₀ _ pb.ne']
      field_simp [ap.ne',bp.ne'];ring
    apply (mul_left_cancel₀ pb.ne')
    linear_combination B*y+(s ⬝ᵥ u)*algebra

#print axioms polar
#print axioms mixed_corners
end MinkowskiSeparation.ReturnGap
