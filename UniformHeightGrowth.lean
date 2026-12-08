import UniformFixedMixing
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem quadruple_height {bits:ℕ→Bool} (mix:∀ a, Mixed bits a (3*a+4)) (u:ℕ) (pos:0<u):
    u*height bits (16*u) ≤ height bits (64*u):=by
  have sum:=sum_growth bits (16*u) (2*u)
  rw [show 16*u+2*u=18*u by omega,Nat.mul_assoc] at sum
  have H: max (pair bits (18*u)).1 (pair bits (18*u)).2 ≤ height bits (64*u):=
    (mixed_height (mix (18*u))).trans (height_mono bits (by omega))
  have L:=(le_max_left (pair bits (18*u)).1 (pair bits (18*u)).2).trans H
  have R:=(le_max_right (pair bits (18*u)).1 (pair bits (18*u)).2).trans H
  omega

theorem quadratic_log_height {bits:ℕ→Bool} (mix:∀ a,Mixed bits a (3*a+4)) (k:ℕ):
    2^(k*(k-1))≤height bits (16*4^k):=by
  induction k with
  | zero=>simpa only [Nat.zero_mul,pow_zero,Nat.mul_one,show height bits 0=1 by rfl] using
      (height_mono bits (show 0≤16 by decide))
  | succ k ih=>
    have rec_:=quadruple_height mix (4^k) (by positivity)
    have ex:(k+1)*(k+1-1)=2*k+k*(k-1):=by cases k <;> simp <;> ring
    have ex4:(2:ℕ)^(2*k)=4^k:=by rw [pow_mul];rfl
    rw [ex,pow_add,ex4,show 16*4^(k+1)=64*4^k by rw [pow_succ];ring]
    exact (Nat.mul_le_mul_left _ ih).trans rec_

theorem quadratic_log_separation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (k p q:ℕ)
    (qp:0<q) (cap:q<2^(k*(k-1))):
    1≤((16*4^k:ℕ)+1:ℝ)*q^2*|x-(p:ℝ)/q|:=by
  let n:=16*4^k
  have H:=cap.trans_le (quadratic_log_height (fixed_mixed_block hf half fx finite) k)
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have nd:Nondyadic (f x):=by rw [fx];exact fun m j=>Orbit.no_left_dyadic hf half fx m j
  obtain ⟨sz,pos⟩:=located_address hf unit (by rw [fx];exact half.1.le) nd n
  rw [fx] at sz pos
  unfold height at H
  rw [pair_address half.1.le (by linarith [half.2])] at H
  exact height_separates sz qp H pos

#print axioms quadratic_log_height
#print axioms quadratic_log_separation
end MinkowskiSeparation.MixedGrowth

