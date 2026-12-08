import TangentSwitchArea
import TangentRunInequality
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem run_pair_test {x:ℝ} (xp:0≤x) (xu:x < 1) (n r s:ℕ)
    (zero:bit x n=false) (one:bit x (n+1)=true)
    (ones:∀ j < r,bit x (n+2+j)=true) (zeros:∀ j < s,bit x (n+2+r+j)=false)
    (endOne:bit x (n+2+r+s)=true)
    (start:negativeWindow x (n+2)) (finish:negativeWindow x (n+2+r+s+1)):
    2*2^(r+s) < 3*(r+2)*(1+(s+1)*(r+2)):=by
  let a:=n+2
  let b:=(pair (bit x) a).1
  let d:=(pair (bit x) a).2
  let c:=b+r*d
  have cap0:=zero_one_upper xp xu start zero one
  change 2*d^2 < 3*2^a at cap0
  have bd:b≤2*d:=by
    dsimp only [a,b,d];rw [pair.eq_2,one,pair.eq_2,zero];simp;omega
  have step1:=constant_pair (bit x) a r true ones
  change pair (bit x) (a+r)=(c,d) at step1
  have step2:=constant_pair (bit x) (a+r) s false zeros
  rw [step1] at step2
  change pair (bit x) (a+r+s)=(c,d+s*c) at step2
  have low:=odd_left_floor xp xu finish endOne
  change 2^(a+r+s+1) < 2*(pair (bit x) (a+r+s)).1*(pair (bit x) (a+r+s+1)).1 at low
  rw [pair.eq_2,if_pos endOne,step2] at low
  change 2^(a+r+s+1) < 2*c*(c+(d+s*c)) at low
  have cb:c≤(r+2)*d:=by dsimp [c];nlinarith only [bd]
  have upper:c+(d+s*c)≤(1+(s+1)*(r+2))*d:=by
    nlinarith only [cb,Nat.mul_le_mul_left s cb]
  have trans_:=low.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left 2 cb) upper)
  have bound:=Nat.mul_lt_mul_of_pos_left cap0 (show 0 < (r+2)*(1+(s+1)*(r+2)) by positivity)
  rw [show a+r+s+1=a+(r+s)+1 by omega,pow_succ,pow_add] at trans_
  have all_:2*2^(r+s)*2^a < (3*(r+2)*(1+(s+1)*(r+2)))*2^a:=by nlinarith only [trans_,bound]
  exact Nat.lt_of_mul_lt_mul_right all_

theorem local_max_run_pairs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ N:ℕ,∀ n≥N,∀ r s:ℕ,bit x n=false → bit x (n+1)=true →
      (∀ j < r,bit x (n+2+j)=true) → (∀ j < s,bit x (n+2+r+j)=false) →
      bit x (n+2+r+s)=true → r≤7 ∧ s≤5:=by
  obtain ⟨N,w⟩:=max_window hf half fx peak
  refine ⟨N,?_⟩
  intro n late r s a b c d e
  exact run_pair_limits (run_pair_test half.1.le (by linarith [half.2]) n r s a b c d e (w _ (by omega)) (w _ (by omega)))

#print axioms run_pair_test
#print axioms local_max_run_pairs
end MinkowskiSeparation.MixedGrowth

