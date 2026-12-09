import ProjectiveNormBalance
namespace PowerfulEuclid.TwistSymbols
open Finset
section
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
private noncomputable def W (x:K):ℂ:=(quadraticChar K x:ℤ)

private theorem chart_row (odd:ringChar K≠2) (two:(2:K)≠0) (ψ:AddChar K ℂ) (i j x:K):
    (∑y:K,W (x^2+y^2)*ψ (i*x+j*y))=
      (∑t:K,W (t^2+1)*ψ ((i+j*t)*x)) + if x=0 then ∑y:K,ψ (j*y) else 0:=by
  classical
  by_cases zero:x=0
  · subst x
    have B:(∑t:K,W (t^2+1))= -1:=by unfold W;exact_mod_cast norm_direction_balance K odd two
    have V (y:K):W (y^2)*ψ (j*y)=ψ (j*y)-(if y=0 then 1 else 0):=by
      by_cases z:y=0
      · simp [z,W]
      · simp [z,W,quadraticChar_sq_one' z]
    simp only [zero_pow (by decide:2≠0),zero_add,mul_zero,AddChar.map_zero_eq_one,mul_one,if_true]
    simp_rw [V]
    rw [sum_sub_distrib,B]
    simp
    ring
  · simp only [if_neg zero,add_zero]
    let e:=Equiv.mulLeft₀ x zero
    rw [←Equiv.sum_comp e (fun y:K=>W (x^2+y^2)*ψ (i*x+j*y))]
    apply sum_congr rfl
    intro t _
    change W (x^2+(x*t)^2)*ψ (i*x+j*(x*t))=_
    rw [show x^2+(x*t)^2=x^2*(t^2+1) by ring,show i*x+j*(x*t)=(i+j*t)*x by ring]
    simp [W,map_mul,quadraticChar_sq_one' zero]

theorem finite_field_norm_fourier (odd:ringChar K≠2) (two:(2:K)≠0) (ψ:AddChar K ℂ)
    (freq:∀a:K,(∑x:K,ψ (a*x))=if a=0 then (Fintype.card K:ℂ) else 0) (i j:K):
    ∑z:K×K,(quadraticChar K (z.1^2+z.2^2):ℂ)*ψ (i*z.1+j*z.2)=
      (Fintype.card K:ℂ)*(quadraticChar K (i^2+j^2):ℂ):=by
  classical
  change (∑z:K×K,W (z.1^2+z.2^2)*ψ (i*z.1+j*z.2))=(Fintype.card K:ℂ)*W (i^2+j^2)
  rw [Fintype.sum_prod_type]
  simp_rw [chart_row odd two ψ i j]
  rw [sum_add_distrib,sum_comm]
  simp_rw [←mul_sum,freq]
  simp only [sum_ite_eq',mem_univ,if_true]
  by_cases z:j=0
  · subst j
    by_cases zero:i=0
    · subst i
      have B:(∑t:K,W (t^2+1))= -1:=by unfold W;exact_mod_cast norm_direction_balance K odd two
      simp only [zero_mul,add_zero,if_true,zero_pow (by decide:2≠0),zero_add,←sum_mul,B]
      simp [W]
    · simp [zero,W,quadraticChar_sq_one' zero]
  · let t:K:= -i/j
    have iff (v:K):i+j*v=0 ↔ v=t:=by dsimp only [t];rw [eq_div_iff z];constructor <;> intro h <;> linear_combination h
    simp_rw [iff, mul_ite, mul_zero]
    simp only [sum_ite_eq',mem_univ,if_true,if_neg z,add_zero]
    have P:j^2*(t^2+1)=i^2+j^2:=by dsimp [t];field_simp <;> ring
    rw [←P]
    simp [W,map_mul,quadraticChar_sq_one' z,mul_comm]
end
#print axioms finite_field_norm_fourier
end PowerfulEuclid.TwistSymbols
