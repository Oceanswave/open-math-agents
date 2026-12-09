import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
namespace PowerfulEuclid.Theta
open Real HurwitzZeta Filter Finset Topology

private theorem gaussian_strict {a b t:ℝ} (ap:0<a) (ab:a<b) (tp:0<t) (slope:1≤2*π*a^2*t) :
    b*exp (-π*b^2*t)<a*exp (-π*a^2*t) := by
  let z:=π*(b^2-a^2)*t
  have inc:1<a*π*(b+a)*t:=by
    have h:=mul_pos (mul_pos (mul_pos ap pi_pos) (sub_pos.mpr ab)) tp
    nlinarith only [h,slope]
  have gap:=mul_lt_mul_of_pos_right inc (sub_pos.mpr ab)
  have lin:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) ap.le
  have h:b<a*exp z:=by dsimp only [z] at lin ⊢;nlinarith only [gap,lin]
  have eq:-π*a^2*t=z+(-π*b^2*t):=by dsimp [z];ring
  rw [eq,Real.exp_add,←mul_assoc]
  exact mul_lt_mul_of_pos_right h (Real.exp_pos _)

private theorem quarter_odd_large {t:ℝ} (big:4≤t) :
    0<oddKernel ((1/4:ℝ):UnitAddCircle) t := by
  have H:=(hasSum_int_oddKernel (1/4) (show 0<t by linarith)).nat_add_neg_add_one
  have part (n:ℕ):0<((n:ℝ)+1/4)*exp (-π*((n:ℝ)+1/4)^2*t)+
      ((-((n:ℝ)+1))+1/4)*exp (-π*((-((n:ℝ)+1))+1/4)^2*t) := by
    let a:ℝ:=(n:ℝ)+1/4
    let b:ℝ:=(n:ℝ)+3/4
    have ap:0<a:=by dsimp [a];positivity
    have ab:a<b:=by dsimp [a,b];linarith
    have sq:1/16≤a^2:=by dsimp [a];nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    have sl:1≤2*π*a^2*t:=by
      have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity : 0≤2*π)) (show 0≤t by linarith)
      nlinarith only [e,Real.pi_gt_three,mul_le_mul_of_nonneg_left big Real.pi_pos.le]
    have g:=gaussian_strict ap ab (show 0<t by linarith) sl
    rw [show -((n:ℝ)+1)+1/4= -b by dsimp [b];ring,neg_sq]
    change 0<a*exp (-π*a^2*t)+(-b)*exp (-π*b^2*t)
    linarith only [g]
  rw [←H.tsum_eq]
  refine H.summable.tsum_pos (fun n=>?_) 0 ?_
  ·
    simpa using (part n).le
  · simpa using part 0

private theorem quarter_sin_large {t:ℝ} (big:1/4≤t) :
    0<sinKernel ((1/4:ℝ):UnitAddCircle) t := by
  let term:=fun n:ℕ=>2*(n:ℝ)*Real.sin (2*π*(1/4)*(n:ℝ))*exp (-π*(n:ℝ)^2*t)
  let sums:=fun k:ℕ=>∑n∈range (4*k),term n
  have H:HasSum term (sinKernel ((1/4:ℝ):UnitAddCircle) t):=hasSum_nat_sinKernel _ (by linarith)
  have sinTerm (n k:ℕ) : Real.sin (2*π*(1/4)*((4*n+k:ℕ):ℝ))=Real.sin ((k:ℝ)*(π/2)):=by
    push_cast
    rw [show 2*π*(1/4)*(4*(n:ℝ)+k)=(k:ℝ)*(π/2)+(n:ℝ)*(2*π) by ring,Real.sin_add_nat_mul_two_pi]
  have grow (n:ℕ):sums n<sums (n+1):=by
    dsimp only [sums]
    rw [Nat.mul_succ,sum_range_add]
    apply lt_add_of_pos_right
    let a:ℝ:=4*n+1
    let b:ℝ:=4*n+3
    have A:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have B:a<b:=by dsimp only [a,b];linarith
    have sl:1≤2*π*a^2*t:=by
      have sq:1≤a^2:=by nlinarith only [A,sq_nonneg (a-1)]
      have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity : 0≤2*π)) (show 0≤t by linarith)
      nlinarith only [h,Real.pi_gt_three,mul_le_mul_of_nonneg_left big Real.pi_pos.le]
    have G:=gaussian_strict (show 0<a by linarith) B (show 0<t by linarith) sl
    have three:Real.sin ((3:ℝ)*(π/2))= -1:=by rw [show 3*(π/2)=π/2+π by ring,Real.sin_add_pi,Real.sin_pi_div_two]
    simp only [sum_range_succ,sum_range_zero,zero_add,term,sinTerm]
    norm_num [three,show (2:ℝ)*(π/2)=π by ring] 
    dsimp only [a,b] at G
    simp only [neg_mul] at G
    linarith only [G]
  have inc:=strictMono_nat_of_lt_succ grow
  have pos:0<sums 1:=by simpa [sums] using grow 0
  apply pos.trans_le
  have inf:Tendsto (fun k:ℕ=>4*k) atTop atTop:=tendsto_atTop_mono (f:=id) (fun k=>by dsimp;omega) tendsto_id
  exact ge_of_tendsto (H.tendsto_sum_nat.comp inf) (eventually_atTop.2 ⟨1,fun k h=>inc.monotone h⟩)

theorem quarter_theta_pos {t:ℝ} (pos:0<t) :
    0<oddKernel ((1/4:ℝ):UnitAddCircle) t := by
  by_cases big:4≤t
  · exact quarter_odd_large big
  · rw [oddKernel_functional_equation]
    exact mul_pos (by positivity) (quarter_sin_large ((le_div_iff₀ pos).mpr (by linarith)))
#print axioms quarter_theta_pos
end PowerfulEuclid.Theta
