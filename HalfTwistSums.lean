import ReflectedTwistWalk
namespace PowerfulEuclid.TwistSymbols
open Finset
private theorem segment_range (b s n:ℕ):segment b s n=∑a∈range n,summand b (s+a):=by
  induction n with
  | zero=>simp [segment]
  | succ n ih=>
    rw [segment_split b s n 1,ih,Finset.sum_range_succ]
    simp [segment]

theorem half_twist {b:ℕ} (one:b%4=1) (more:1<b):twist b=2*segment b 1 (b/2):=by
  let t:=b/2
  have size:b=1+t+t:=by dsimp [t];omega
  have first:segment b 0 1=0:=by simp [segment,summand,jac,show b≠1 by omega]
  have pair:segment b (1+t) t=segment b 1 t:=by
    rw [segment_range,segment_range,←Finset.sum_range_reflect (fun i=>summand b (1+i)) t]
    apply Finset.sum_congr rfl
    intro i hi
    have small:=Finset.mem_range.mp hi
    have ap:0<1+(t-1-i):=by omega
    have lt:2*(1+(t-1-i))<b:=by omega
    have e:1+t+i=b-(1+(t-1-i)):=by omega
    rw [e,summand_reflect_small one ap lt]
  rw [twist_segment]
  change segment b 0 b=2*segment b 1 t
  conv_lhs=>arg 3;rw [size]
  rw [segment_split b 0 (1+t) t,segment_split b 0 1 t,zero_add,zero_add,first,zero_add,pair,two_mul]
#print axioms half_twist
end PowerfulEuclid.TwistSymbols
