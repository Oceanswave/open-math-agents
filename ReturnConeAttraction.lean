import Mathlib
namespace MinkowskiSeparation.ReturnGap
open Set Filter
open scoped Topology

noncomputable def distanceOutside (l h x:ℝ):ℝ:=max 0 (max (l-x) (x-h))
theorem distance_nonneg (l h x:ℝ):0 ≤ distanceOutside l h x:=le_max_left ..
theorem distance_zero {l h x:ℝ}:distanceOutside l h x=0 ↔ x∈Icc l h:=by
  simp only [distanceOutside,max_eq_left_iff,max_le_iff,sub_nonpos,Set.mem_Icc]

theorem contracts_to_interval {l h p x t:ℝ} (pIn:p∈Icc l h) (tp:0 ≤ t) (small:t ≤ 1/2):
    distanceOutside l h ((1-t)*p+t*x) ≤ distanceOutside l h x/2:=by
  let D:=distanceOutside l h x
  have pos:0 ≤ D:=distance_nonneg .. 
  have a:l-x ≤ D:=(le_max_left ..).trans (le_max_right ..)
  have b:x-h ≤ D:=(le_max_right ..).trans (le_max_right ..)
  have tu:0 ≤ 1-t:=by linarith
  have upper:=mul_le_mul_of_nonneg_right small pos
  change max 0 (max _ _) ≤ D/2
  refine max_le (by linarith) (max_le ?_ ?_)
  · nlinarith only [mul_nonneg tu (sub_nonneg.mpr pIn.1),mul_le_mul_of_nonneg_left a tp,upper]
  · nlinarith only [mul_nonneg tu (sub_nonneg.mpr pIn.2),mul_le_mul_of_nonneg_left b tp,upper]

theorem backwards_in_cone {l h:ℝ} {x:ℕ→ℝ} {B:ℝ} (bounded:∀ n,distanceOutside l h (x n) ≤ B)
    (step:∀ n,distanceOutside l h (x n) ≤ distanceOutside l h (x (n+1))/2):
    ∀ n,x n∈Icc l h:=by
  intro n
  have iter (k:ℕ):2^k*distanceOutside l h (x n) ≤ distanceOutside l h (x (n+k)):=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ,←Nat.add_assoc]
      have v:=step (n+k)
      linarith only [ih,v]
  apply distance_zero.mp
  apply le_antisymm _ (distance_nonneg ..)
  by_contra! nonzero
  obtain ⟨k,hu⟩:=pow_unbounded_of_one_lt (B/distanceOutside l h (x n)) (by norm_num : (1:ℝ) < 2)
  have high: B < (2:ℝ)^k*distanceOutside l h (x n):=(div_lt_iff₀ nonzero).mp hu
  exact (not_lt_of_ge ((iter k).trans (bounded (n+k)))) high

theorem forwards_eventually_near {l h:ℝ} {x:ℕ→ℝ}
    (step:∀ n,distanceOutside l h (x (n+1)) ≤ distanceOutside l h (x n)/2)
    {ε:ℝ} (ep:0 < ε):∃ N:ℕ,∀ n≥N,distanceOutside l h (x n) < ε:=by
  have iter (n:ℕ):2^n*distanceOutside l h (x n) ≤ distanceOutside l h (x 0):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have q:=mul_le_mul_of_nonneg_left (step n) (show 0 ≤ (2:ℝ)^n by positivity)
      rw [pow_succ];linarith only [q,ih]
  obtain ⟨N,hn⟩:=pow_unbounded_of_one_lt (distanceOutside l h (x 0)/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨N,?_⟩
  intro n late
  have hh:=hn.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) late)
  have above:distanceOutside l h (x 0) < (2:ℝ)^n*ε:=(div_lt_iff₀ ep).mp hh
  exact (mul_lt_mul_iff_right₀ (show 0 < (2:ℝ)^n by positivity)).mp ((iter n).trans_lt above)

theorem positive_mobius_step {a b c d p z A:ℝ} (det:a*d-b*c=1) (pos:0 ≤ z)
    (ap:1 ≤ a) (cp:0 ≤ c) (large:3 ≤ A) (ev1:a+c*p=A) (ev2:b+d*p=A*p):
    ∃ s∈Icc (0:ℝ) (1/2), (b+d*z)/(a+c*z)=(1-s)*p+s*z:=by
  have D:1 ≤ a+c*z:=by linarith only [ap,mul_nonneg cp pos]
  have den:0 < a+c*z:=by linarith
  have Ap:0 < A:=by linarith
  let s:=1/((a+c*z)*A)
  have p3:3 ≤ (a+c*z)*A:=by nlinarith only [mul_nonneg (sub_nonneg.mpr D) Ap.le,large]
  refine ⟨s,⟨by dsimp [s];positivity,(div_le_iff₀ (mul_pos den Ap)).mpr (by linarith)⟩,?_⟩
  have key:A*(d-c*p)=1:=by
    calc A*(d-c*p)=(a+c*p)*d-c*(A*p):=by rw [←ev1];ring
         _=1:=by rw [←ev2];linear_combination det
  dsimp [s]
  field_simp [den.ne',Ap.ne']
  linear_combination (z-p)*key+A*ev2-A*p*ev1

#print axioms backwards_in_cone
#print axioms forwards_eventually_near
#print axioms positive_mobius_step
end MinkowskiSeparation.ReturnGap
