import ReturnEigenrays
namespace MinkowskiSeparation.ReturnGap
open Matrix Set

noncomputable def blend (x y:Vec) (a b:ℝ):Vec:=a • x+b • y

theorem eval_blend (M:Mat) (r s t u:Vec) (a b c d:ℝ):
    eval M (blend r s a b) (blend t u c d)=a*c*eval M r t+a*d*eval M r u+b*c*eval M s t+b*d*eval M s u:=by
  simp only [eval,blend,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem product_blend (r s t u:Vec) (a b c d:ℝ):
    (blend r s a b ⬝ᵥ blend t u c d)=a*c*(r ⬝ᵥ t)+a*d*(r ⬝ᵥ u)+b*c*(s ⬝ᵥ t)+b*d*(s ⬝ᵥ u):=by
  simp only [blend,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring

theorem rate_in_cone {M N:Mat} {A B:ℝ} {r s t u:Vec}
    (lr:r ᵥ* M=A • r) (rt:M *ᵥ t=A • t) (ls:s ᵥ* N=B • s) (ru:N *ᵥ u=B • u)
    (trM:M.trace=A+1/A) (trN:N.trace=B+1/B) (a:3 ≤ A) (b:3 ≤ B)
    (fricke:M.trace^2+N.trace^2+(M*N).trace^2-M.trace*N.trace*(M*N).trace=5)
    (large:max A B ≤ (M*N).trace) (rt0:0 ≤ r ⬝ᵥ t) (ru0:0 ≤ r ⬝ᵥ u) (st0:0 ≤ s ⬝ᵥ t) (su0:0 ≤ s ⬝ᵥ u)
    {a0 a1 b0 b1:ℝ} (x0:0 ≤ a0) (x1:0 ≤ a1) (y0:0 ≤ b0) (y1:0 ≤ b1)
    (positive:0 < blend r s a0 a1 ⬝ᵥ blend t u b0 b1):
    let K:=A*B;let h:=(M*N).trace-K-1/K
    eval (M*N) (blend r s a0 a1) (blend t u b0 b1)/(blend r s a0 a1 ⬝ᵥ blend t u b0 b1)
      ∈ Icc K (K+max (A/(A-1/A)) (B/(B-1/B))*h):=by
  rw [trM,trN] at fricke
  obtain ⟨hp,_⟩:=fricke_twist a b large fricke
  let h:=(M*N).trace-A*B-1/(A*B)
  let K:=A*B
  let F:=max (A/(A-1/A)) (B/(B-1/B))
  have term (X:ℝ) (big:3 ≤ X):1 ≤ X/(X-1/X):=by
    have pos:0 < X:=by linarith
    have small:1/X ≤ 1:=(div_le_one pos).mpr (by linarith)
    apply (le_div_iff₀ (by linarith : 0 < X-1/X)).mpr
    linarith only [one_div_pos.mpr pos]
  have f1:1 ≤ F:=(term A a).trans (le_max_left ..)
  obtain ⟨g0,g1,gA,gB⟩:=mixed_corners lr rt ls ru trM trN a b
  have W (E v:ℝ) (ep:0 ≤ E) (lo:0 ≤ v) (hi:v ≤ F):K*E ≤ (K+v*h)*E ∧ (K+v*h)*E ≤ (K+F*h)*E:=by
    have p:0 ≤ h:=hp.le
    constructor <;> apply mul_le_mul_of_nonneg_right _ ep
    · linarith only [mul_nonneg lo p]
    · linarith only [mul_le_mul_of_nonneg_right hi p]
  have g (coef v w:ℝ) (cp:0 ≤ coef) (both:K*w ≤ v ∧ v ≤ (K+F*h)*w):
      K*(coef*w) ≤ coef*v ∧ coef*v ≤ (K+F*h)*(coef*w):=by
    constructor <;> first
      | linarith only [mul_le_mul_of_nonneg_left both.1 cp]
      | linarith only [mul_le_mul_of_nonneg_left both.2 cp]
  have aa:=g (a0*b0) _ _ (mul_nonneg x0 y0) (W _ _ rt0 (by linarith [term A a]) (le_max_left ..))
  have ab:=g (a0*b1) _ _ (mul_nonneg x0 y1) (W _ 0 ru0 le_rfl (by linarith))
  have ba:=g (a1*b0) _ _ (mul_nonneg x1 y0) (W _ 1 st0 (by norm_num) f1)
  have bb:=g (a1*b1) _ _ (mul_nonneg x1 y1) (W _ _ su0 (by linarith [term B b]) (le_max_right ..))
  change K ≤ _/_ ∧ _/_ ≤ K+F*h
  constructor
  · apply (le_div_iff₀ positive).mpr
    rw [eval_blend,product_blend,g0,g1,gA,gB]
    dsimp [K,F,h] at *
    linarith only [aa.1,ab.1,ba.1,bb.1]
  · apply (div_le_iff₀ positive).mpr
    rw [eval_blend,product_blend,g0,g1,gA,gB]
    dsimp [K,F,h] at *
    linarith only [aa.2,ab.2,ba.2,bb.2]

#print axioms rate_in_cone
end MinkowskiSeparation.ReturnGap
