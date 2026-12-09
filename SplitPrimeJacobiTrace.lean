import QuarticTraceCharacters
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex

theorem sum_over_squares {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (ch:ringChar F≠2) (g:F→ℂ):
    ∑x:F,g (x^2)=∑y:F,(1+legendreC F y)*g y:=by
  classical
  have fib:=Finset.sum_fiberwise_of_maps_to' (s:=(univ:Finset F)) (t:=univ) (g:=fun x:F=>x^2) (fun i _=>mem_univ _) g
  rw [←fib]
  apply sum_congr rfl
  intro y _
  rw [sum_const,nsmul_eq_mul]
  congr 1
  have count:=quadraticChar_card_sqrts ch y
  have H:((univ.filter (fun x:F=>x^2=y)).card:ℤ)=quadraticChar F y+1:=by simpa [Set.toFinset_ofPred] using count
  rw [legendreC_value,add_comm]
  exact_mod_cast H

theorem arithmetic_character (p:ℕ) [Fact p.Prime] (odd:p≠2):
    (arithmeticTrace p:ℂ)= -∑x:ZMod p,legendreC _ (x^3-4*x):=by
  have hp:p.Prime:=Fact.out
  have eq:=trace_character p odd
  unfold affineTraceCount at eq
  push_cast at eq
  have H:arithmeticTrace p= -∑x:ZMod p,quadraticChar _ (x^3-4*x):=by
    unfold arithmeticTrace
    simp only [dif_pos hp]
    linarith only [eq]
  rw [H,Int.cast_neg,Int.cast_sum]
  rfl

theorem split_jacobi_trace (p:ℕ) [Fact p.Prime] (odd:p≠2) (χ:MulChar (ZMod p) ℂ)
    (sq:χ^2=legendreC (ZMod p)):
    (arithmeticTrace p:ℂ)= -legendreC (ZMod p) (-8)*
      (jacobiSum χ (legendreC (ZMod p))+jacobiSum (χ*legendreC (ZMod p)) (legendreC (ZMod p))):=by
  let eta:=legendreC (ZMod p)
  have two:(2:ZMod p)≠0:=by
    intro h
    have hp:p.Prime:=Fact.out
    have size:2<p:=lt_of_le_of_ne hp.two_le (Ne.symm odd)
    have eq:=congrArg ZMod.val h
    simpa [ZMod.val_ofNat,Nat.mod_eq_of_lt size] using eq
  have ch:ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have law (x:ZMod p):eta x=χ (x^2):=by
    rw [map_pow,←MulChar.pow_apply' χ (by decide : 2≠0),sq]
  have S:∑x:ZMod p,eta (x^3-4*x)=∑x:ZMod p,eta ((2*x)^3-4*(2*x)):=by
    exact ((Equiv.mulLeft₀ (2:ZMod p) two).sum_comp univ (fun x=>eta (x^3-4*x)) (by simp)).symm
  let g:=fun v:ZMod p=>χ v*eta (1-v)
  have row (x:ZMod p):eta ((2*x)^3-4*(2*x))=eta (-8)*g (x^2):=by
    rw [show (2*x)^3-4*(2*x)=(-8)*x*(1-x^2) by ring,map_mul,map_mul,law x]
    dsimp only [g];ring
  rw [arithmetic_character p odd]
  change -(∑x:ZMod p,eta (x^3-4*x))= -eta (-8)*_
  rw [S];simp only [row,←mul_sum,neg_mul]
  congr 2
  rw [sum_over_squares ch g,jacobiSum,jacobiSum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change (1+eta x)*(χ x*eta (1-x))=χ x*eta (1-x)+(χ x*eta x)*eta (1-x)
  ring
#print axioms sum_over_squares
#print axioms split_jacobi_trace
end PowerfulEuclid.CoefficientGrowth
