import CanonicalDyadicSeparation
open private MinkowskiSeparation.Bisection.within from SignedHeightBound
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820

def dyadicCost (N:ℕ):ℕ:=(17+2*N+Nat.log 2 (N+1))*(Nat.fib (N+2))^2

private theorem cost_positive (N:ℕ):0 < dyadicCost N:=by
  have p:=Nat.fib_pos.mpr (show 0 < N+2 by omega)
  unfold dyadicCost;positivity

private theorem cost_mono:Monotone dyadicCost:=by
  intro a b h
  unfold dyadicCost
  exact Nat.mul_le_mul (by have := Nat.log_mono_right (b:=2) (Nat.add_le_add_right h 1);omega)
    (Nat.pow_le_pow_left (Nat.fib_mono (by omega)) 2)

private theorem odd_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) (n k:ℕ) (odd:k%2=1):
    1/(dyadicCost (17+n):ℝ) ≤ |x-(k:ℝ)/2^(17+n)|:=by
  let N:=17+n
  let i:=(path n).j
  let A:=17+2*N+Nat.log 2 (N+1)
  have ap:0 < A:=by dsimp [A];omega
  obtain ⟨qp,_,fib⟩:=midpoint_height n
  have cap:A*(medDen n)^2 ≤ dyadicCost N:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left fib 2)
  by_cases mid:k=2*i+1
  · rw [mid]
    change _ ≤ |x-dyadicMiddle n|
    apply le_trans _ (midpoint_rational_gap hf fx hx n)
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast cap
  · have hh:=mem_cell.mp (hx n)
    have l:(i:ℝ) ≤ (2:ℝ)^(16+n)*x:=hh.1
    have r:(2:ℝ)^(16+n)*x ≤ i+1:=hh.2
    have pow_id:(2:ℝ)^N=2*(2:ℝ)^(16+n):=by
      rw [show N=(16+n)+1 by dsimp [N];omega,pow_succ,mul_comm]
    have pp:0 < (2:ℝ)^N:=by positivity
    have dist:1/(2:ℝ)^N ≤ |x-(k:ℝ)/2^N|:=by
      by_cases small:k < 2*i+1
      · have a:(k:ℝ)+1 ≤ 2*(i:ℝ):=by exact_mod_cast (show k+1 ≤ 2*i by omega)
        apply le_trans _ (le_abs_self _)
        apply (div_le_iff₀ pp).mpr
        rw [sub_mul,div_mul_cancel₀ _ pp.ne',pow_id]
        nlinarith only [a,l]
      · have a:2*(i:ℝ)+3 ≤ k:=by exact_mod_cast (show 2*i+3 ≤ k by omega)
        apply le_trans _ (neg_le_abs _)
        apply (div_le_iff₀ pp).mpr
        rw [neg_sub,sub_mul,div_mul_cancel₀ _ pp.ne',pow_id]
        nlinarith only [a,r]
    apply le_trans _ dist
    apply one_div_le_one_div_of_le pp
    have scale:2^N ≤ (medDen n)^2:=by
      have p:=product_large n
      rw [show N=(16+n)+1 by dsimp [N];omega,pow_succ]
      unfold medDen
      nlinarith only [p,sq_nonneg (Int.ofNat (path n).b),sq_nonneg (Int.ofNat (path n).d)]
    exact_mod_cast (scale.trans ((Nat.le_mul_of_pos_left _ ap).trans cap))

private theorem seed_dyadic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) (k:ℕ):1/(dyadicCost 16:ℝ) ≤ |x-(k:ℝ)/2^16|:=by
  obtain ⟨l,r⟩:=MinkowskiSeparation.Bisection.within hf fx 0 (hx 0)
  change (520:ℝ) ≤ x*1237 at l
  change x*697 ≤ (293:ℝ) at r
  have c:3*2^16 ≤ dyadicCost 16:=by decide +kernel
  have h:1/(3*(2:ℝ)^16) ≤ |x-(k:ℝ)/2^16|:=by
    by_cases lo:k ≤ 27549
    · have z:(k:ℝ) ≤ 27549:=by exact_mod_cast lo
      apply le_trans _ (le_abs_self _)
      norm_num;linarith only [l,z]
    · have z:(27550:ℝ) ≤ k:=by exact_mod_cast (by omega : 27550 ≤ k)
      apply le_trans _ (neg_le_abs _)
      norm_num;linarith only [r,z]
  apply le_trans _ h
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast c

theorem all_dyadic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) {N:ℕ} (large:16 ≤ N) (k:ℕ):
    1/(dyadicCost N:ℝ) ≤ |x-(k:ℝ)/2^N|:=by
  induction N,large using Nat.le_induction generalizing k with
  | base=>exact seed_dyadic_gap hf fx hx k
  | succ N h ih=>
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · have eq:(k:ℝ)/2^(N+1)=((k/2:ℕ):ℝ)/2^N:=by
        have val:(k:ℝ)=2*((k/2:ℕ):ℝ):=by exact_mod_cast (show k=2*(k/2) by omega)
        rw [val,pow_succ];ring
      rw [eq]
      apply le_trans _ (ih (k/2))
      exact one_div_le_one_div_of_le (by exact_mod_cast cost_positive N) (by exact_mod_cast cost_mono (show N ≤ N+1 by omega))
    · have eq:N+1=17+(N-16):=by omega
      rw [eq];exact odd_gap hf fx hx _ _ odd

#print axioms all_dyadic_gap
end MinkowskiSeparation.Bisection

