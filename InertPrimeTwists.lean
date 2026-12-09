import OddPrimeCurveCoefficients
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
namespace PowerfulEuclid.CoefficientGrowth
open Finset WeierstrassCurve

theorem trace_character (p:ℕ) [Fact p.Prime] (odd:p≠2):
    (affineTraceCount p:ℤ)=(p:ℤ)+1+∑x:ZMod p,quadraticChar (ZMod p) (x^3-4*x):=by
  classical
  have ch:ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have row (x:ZMod p):
      (∑y:ZMod p,if y^2=x^3-4*x then (1:ℤ) else 0)=quadraticChar (ZMod p) (x^3-4*x)+1:=by
    rw [sum_boole]
    convert quadraticChar_card_sqrts ch (x^3-4*x) using 1
    simp [Set.toFinset_ofPred]
  unfold affineTraceCount
  rw [Nat.cast_add,Finset.natCast_card_filter,Fintype.sum_prod_type]
  simp only [row,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card,Nat.cast_one]
  ring

theorem inert_character_sum (p:ℕ) [Fact p.Prime] (inert:p%4=3):
    ∑x:ZMod p,quadraticChar (ZMod p) (x^3-4*x)=0:=by
  let w:=fun x:ZMod p=>quadraticChar (ZMod p) (x^3-4*x)
  have non:¬IsSquare (-1:ZMod p):=by rw [FiniteField.isSquare_neg_one_iff,ZMod.card];exact not_not_intro inert
  have law (x:ZMod p):w (-x)= -w x:=by
    dsimp only [w]
    rw [show (-x)^3-4*(-x)=(-1)*(x^3-4*x) by ring,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr non,neg_one_mul]
  have H:(∑x:ZMod p,w (-x))=∑x:ZMod p,w x:=(Equiv.neg _).sum_comp univ w (by simp)
  simp only [law,sum_neg_distrib] at H
  change ∑x:ZMod p,w x=0
  omega

theorem inert_prime_coefficients (p:ℕ) (hp:p.Prime) (inert:p%4=3) (m:ℕ):
    (baseCurve ℚ).LFunction (p^(2*m))=(-(p:ℤ))^m ∧ (baseCurve ℚ).LFunction (p^(2*m+1))=0:=by
  letI : Fact p.Prime:=⟨hp⟩
  have odd:p≠2:=by omega
  have count:=trace_character p odd
  rw [inert_character_sum p inert,add_zero] at count
  have values (n:ℕ):(baseCurve ℚ).LFunction (p^n)=recurrence 0 p n:=by
    have e:=odd_prime_powers p hp odd n
    simpa only [count,sub_self] using e
  rw [values,values]
  induction m with
  | zero=>simp [recurrence]
  | succ m ih=>
    rw [show 2*(m+1)=2*m+2 by omega,show 2*m+2+1=(2*m+1)+2 by omega]
    simp only [recurrence,zero_mul,zero_sub,ih.1,ih.2,mul_zero,neg_zero,pow_succ]
    exact ⟨by ring,trivial⟩
#print axioms trace_character
#print axioms inert_character_sum
#print axioms inert_prime_coefficients
end PowerfulEuclid.CoefficientGrowth
