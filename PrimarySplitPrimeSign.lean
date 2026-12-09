import SplitTraceQuartets
open private PowerfulEuclid.CoefficientGrowth.g from SplitTraceQuartets
namespace PowerfulEuclid.CoefficientGrowth
open Finset

theorem split_trace_mod_eight {p m:ℕ} [Fact p.Prime] (form:p=4*m+1):
    arithmeticTrace p ≡ 2 [ZMOD 8]:=by
  classical
  have odd:p≠2:=by omega
  have hp:p.Prime:=Fact.out
  have two:(2:ZMod p)≠0:=by
    intro h
    have div:=(ZMod.natCast_eq_zero_iff 2 p).mp h
    have:=Nat.le_of_dvd (by decide : 0<2) div
    have:=hp.two_le;omega
  let eta:=quadraticChar (ZMod p)
  have count:=trace_character p odd
  have trace:arithmeticTrace p= -∑x:ZMod p,eta (x^3-4*x):=by
    unfold arithmeticTrace
    simp only [dif_pos hp]
    unfold affineTraceCount at count
    push_cast at count
    change _= -∑x:ZMod p,quadraticChar _ (x^3-4*x)
    linarith only [count]
  have S:∑x:ZMod p,eta (x^3-4*x)=∑x:ZMod p,eta ((2*x)^3-4*(2*x)):=by
    exact ((Equiv.mulLeft₀ (2:ZMod p) two).sum_comp univ (fun x=>eta (x^3-4*x)) (by simp)).symm
  have row (x:ZMod p):eta ((2*x)^3-4*(2*x))=eta (-8)*PowerfulEuclid.CoefficientGrowth.g x:=by
    rw [show (2*x)^3-4*(2*x)=(-8)*(x*(1-x^2)) by ring,map_mul];rfl
  rw [S] at trace
  simp only [row,←mul_sum] at trace
  have one:eta (-1)=1:=(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card];omega))
  have twoValue:eta (2:ZMod p)=legendreSym p 2:=by simp [legendreSym,eta]
  have scalar:eta (-8)=ZMod.χ₈ p:=by
    rw [show (-8:ZMod p)=(-1)*2^2*2 by ring,map_mul,map_mul,one,one_mul]
    have q:eta (2^2)=1:=quadraticChar_sq_one' two
    rw [q,one_mul,twoValue,legendreSym.at_two odd]
  have base:=split_character_sum_mod_eight form
  have ded:=base.mul_left (-(ZMod.χ₈ p))
  have T:arithmeticTrace p= -ZMod.χ₈ p*(∑x:ZMod p,PowerfulEuclid.CoefficientGrowth.g x):=by rw [trace,scalar,neg_mul]
  rw [T]
  apply ded.trans
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> change _%8=_ <;> omega

#print axioms split_trace_mod_eight
end PowerfulEuclid.CoefficientGrowth
