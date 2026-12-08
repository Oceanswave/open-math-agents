import SwitchAreaFloor
namespace MinkowskiSeparation.MixedGrowth

def maxDen (s:ℕ→Bool) (n:ℕ):ℕ:=max (pair s n).1 (pair s n).2

theorem constant_pair (s:ℕ→Bool) (a t:ℕ) (v:Bool) (word:∀ j<t,s (a+j)=v):
    pair s (a+t)=let p:=pair s a
      if v then (p.1+t*p.2,p.2) else (p.1,p.2+t*p.1):=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq:=word t (by omega)
    have prev:=ih (fun j hj=>word j (by omega))
    rw [←Nat.add_assoc,pair.eq_2,eq,prev]
    cases v <;> simp [Nat.succ_mul] <;> omega

theorem maxDen_run (s:ℕ→Bool) (a t:ℕ) (v:Bool) (word:∀ j<t,s (a+j)=v):
    maxDen s (a+t)≤(t+1)*maxDen s a:=by
  let p:=pair s a
  let D:=maxDen s a
  have l:p.1≤D:=le_max_left ..;have r:p.2≤D:=le_max_right ..
  have lt_:=Nat.mul_le_mul_left t l;have rt:=Nat.mul_le_mul_left t r
  change max (pair s (a+t)).1 (pair s (a+t)).2 ≤ (t+1)*D
  rw [constant_pair s a t v word,Nat.succ_mul]
  cases v <;> simp only [Bool.false_eq_true,if_true,if_false] <;> apply max_le <;> dsimp only [p] at * <;> omega

theorem area_after_run (s:ℕ→Bool) (a t:ℕ) (v:Bool) (word:∀ j<t,s (a+j)=v):
    rayArea s (a+t+1)≤4*(t+1)^2*(maxDen s a)^2:=by
  have next:=maxDen_run s (a+t) 1 (s (a+t)) (fun j h=>by
    have z:j=0:=by omega
    rw [z,Nat.add_zero])
  have cap:=maxDen_run s a t v word
  have B:maxDen s (a+t+1)≤2*((t+1)*maxDen s a):=next.trans (Nat.mul_le_mul_left 2 cap)
  have prod:rayArea s (a+t+1)≤(maxDen s (a+t+1))^2:=by
    rw [sq];exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)
  exact prod.trans ((Nat.pow_le_pow_left B 2).trans_eq (by ring))

theorem run_polynomial_cap {K t:ℕ} (slow:2^t≤8*K*(t+1)^2):t < 16+8*K:=by
  by_cases early:t<16
  · omega
  have cubic (j:ℕ): (16+j+1)^3≤2^(16+j):=by
    induction j with
    | zero=>decide
    | succ j ih=>
      rw [←Nat.add_assoc,pow_succ]
      calc (16+j+1+1)^3≤2*(16+j+1)^3:=by nlinarith only [Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3)]
           _ ≤ 2*2^(16+j):=Nat.mul_le_mul_left _ ih
           _ = _:=by ring
  have id:16+(t-16)=t:=by omega
  have h:=cubic (t-16);rw [id] at h
  have fin: (t+1)*(t+1)^2≤(8*K)*(t+1)^2:=by nlinarith only [h.trans slow]
  have den:0<(t+1)^2:=by positivity
  have T:=Nat.le_of_mul_le_mul_right fin den
  omega

#print axioms area_after_run
#print axioms run_polynomial_cap
end MinkowskiSeparation.MixedGrowth

