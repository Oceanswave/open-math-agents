import QuarticBernoulliMoments
namespace PowerfulEuclid.EqualityCase
open Polynomial Finset
open scoped Polynomial

private theorem eval_falling (n:ℕ):((X:ℚ[X])^n).derivative.derivative.eval 1=(n:ℚ)*((n:ℚ)-1):=by
  rw [derivative_X_pow,derivative_C_mul,derivative_X_pow]
  cases n <;> simp <;> ring

theorem period_sums (s:List ℕ) (nd:s.Nodup) (hs:∀p∈s,splitPrime p):
    let M:=sieveMod s;let X:=fun z:Fin M × Fin M=>(hitSum s z.1.val z.2.val:ℚ)
    (∑z,X z)=(M:ℚ)^2*primeMean s ∧
    (∑z,X z*(X z-1))=(M:ℚ)^2*(primeVariance s+(primeMean s)^2-primeMean s):=by
  obtain ⟨_,D,DD⟩:=product_moments s
  have P:=normalized_generating s nd hs
  have A:=congrArg (fun q:ℚ[X]=>q.derivative.eval 1) P
  have B:=congrArg (fun q:ℚ[X]=>q.derivative.derivative.eval 1) P
  simp only [derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,D,derivative_X_pow,eval_pow,eval_X,one_pow,mul_one] at A
  simp only [derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,DD,eval_falling] at B
  exact ⟨A,B⟩

theorem period_moments (s:List ℕ) (nd:s.Nodup) (hs:∀p∈s,splitPrime p):
    let M:=sieveMod s;let X:=fun z:Fin M × Fin M=>(hitSum s z.1.val z.2.val:ℚ)
    (∑z,X z)/(M:ℚ)^2=primeMean s ∧
    (∑z,(X z-primeMean s)^2)/(M:ℚ)^2=primeVariance s:=by
  intro M X
  have mp:(M:ℚ)≠0:=by exact_mod_cast (sieveMod_pos hs).ne'
  have mass:(M:ℚ)^2≠0:=pow_ne_zero 2 mp
  obtain ⟨A,B⟩:=period_sums s nd hs
  change (∑z,X z)=_ at A
  change (∑z,X z*(X z-1))=_ at B
  have size:(Finset.univ:Finset (Fin M × Fin M)).card=M^2:=by simp [pow_two]
  refine ⟨(div_eq_iff mass).mpr (by rw [A];ring), (div_eq_iff mass).mpr ?_⟩
  have expand (z:Fin M × Fin M):(X z-primeMean s)^2=X z*(X z-1)+(1-2*primeMean s)*X z+(primeMean s)^2:=by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,size,nsmul_eq_mul,Nat.cast_pow,A,B]
  dsimp only [M]
  ring
#print axioms period_sums
#print axioms period_moments
end PowerfulEuclid.EqualityCase

