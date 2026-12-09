import CurvePrimeHasseBound
namespace PowerfulEuclid.CoefficientGrowth
open Finset

private theorem unit_factor {p m:ℕ} [Fact p.Prime] (form:p=4*m+1) (mp:0 < m):
    (-4:ZMod p)^m=1:=by
  obtain ⟨i,I⟩:= (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have J:i^2=(-1:ZMod p):=by rw [pow_two];exact I.symm
  have fourth:(1+i)^4=(-4:ZMod p):=by linear_combination (i^2+4*i+5)*J
  have four:(4:ZMod p)≠0:=by
    intro zero
    have div:=(ZMod.natCast_eq_zero_iff 4 p).mp zero
    have lim:=Nat.le_of_dvd (by decide : 0<4) div;omega
  have ne:1+i≠0:=by
    intro zero
    rw [zero] at fourth
    exact four (by simpa using fourth.symm)
  rw [←fourth,←pow_mul,show 4*m=p-1 by omega,ZMod.pow_card_sub_one_eq_one ne]

private theorem monomial_trace {p m k:ℕ} [Fact p.Prime] (form:p=4*m+1) (mp:0 < m) (hk:k≤2*m):
    (∑x:ZMod p,x^(2*m+2*k))=if k=m then -1 else 0:=by
  by_cases mid:k=m
  · rw [if_pos mid,mid,show 2*m+2*m=p-1 by omega]
    have row (x:ZMod p):x^(p-1)=if x=0 then 0 else 1:=by
      split <;> rename_i e
      · rw [e,zero_pow (by omega)]
      · exact ZMod.pow_card_sub_one_eq_one e
    simp only [row]
    have er:∑x:ZMod p,(if x=0 then 0 else (1:ZMod p))=(p:ZMod p)-1:=by
      simp [Finset.sum_ite,ZMod.card,Finset.filter_ne',Nat.cast_sub (show 1≤p by omega)]
    simpa using er
  rw [if_neg mid]
  by_cases lt:k < m
  · apply FiniteField.sum_pow_lt_card_sub_one
    rw [ZMod.card];omega
  let d:=2*m+2*k-(p-1)
  have dp:0<d:=by dsimp [d];omega
  have de:p-1+d=2*m+2*k:=by dsimp [d];omega
  have row (x:ZMod p):x^(2*m+2*k)=x^d:=by
    by_cases zero:x=0
    · simp [zero,zero_pow dp.ne',zero_pow (show 2*m+2*k≠0 by omega)]
    rw [←de,pow_add,ZMod.pow_card_sub_one_eq_one zero,one_mul]
  simp only [row]
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card];dsimp [d];omega

theorem split_trace_binomial {p m:ℕ} [Fact p.Prime] (form:p=4*m+1):
    (arithmeticTrace p:ZMod p)=((2*m).choose m:ZMod p):=by
  have hp:p.Prime:=Fact.out
  have mp:0 < m:=by have:=hp.two_le;omega
  have odd:p≠2:=by omega
  have ch:ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have A:=trace_character p odd
  unfold affineTraceCount at A
  push_cast at A
  have T:arithmeticTrace p= -∑x:ZMod p,quadraticChar _ (x^3-4*x):=by
    unfold arithmeticTrace;simp only [dif_pos hp];linarith only [A]
  have half:Fintype.card (ZMod p)/2=2*m:=by rw [ZMod.card];omega
  let B:=fun k:ℕ=>(-4:ZMod p)^(2*m-k)*(2*m).choose k
  have expand (x:ZMod p):(x^3-4*x)^(2*m)=∑k∈range (2*m+1),x^(2*m+2*k)*B k:=by
    rw [show x^3-4*x=x*(x^2+(-4)) by ring,mul_pow,add_pow,mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [B,pow_add,pow_mul];ring
  rw [T,Int.cast_neg,Int.cast_sum]
  simp only [quadraticChar_eq_pow_of_char_ne_two' ch,half,expand]
  rw [sum_comm]
  simp_rw [←sum_mul]
  rw [sum_eq_single m]
  · rw [monomial_trace form mp (by omega : m≤2*m),if_pos rfl]
    simp [B,show 2*m-m=m by omega,unit_factor form mp]
  · intro k mem ne
    rw [monomial_trace form mp (by have:=mem_range.mp mem;omega),if_neg ne,zero_mul]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))
#print axioms split_trace_binomial
end PowerfulEuclid.CoefficientGrowth
