import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2
import Mathlib
/-! Compare the Fibonacci separation at two fixed points with an explicit logarithmic cost. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R5
open OMA.S_oeis_a048820 Set Real
def H1 : Prop := let K:ℝ:=2/log 2-1/log goldenRatio;let C:=fun q:ℕ=>K*log q+2*(log (K*log q+7)/log 2)+13;∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ l∈Ioo (5/12:ℝ) (3/7),∀ u∈Ioo (5/12:ℝ) (3/7),
    f l=l → f u=u → l<u → ∃p q:ℕ,0<p ∧ p<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      (C q*(q:ℝ)^2*|l-(p:ℝ)/q|<1 ∨ C q*(q:ℝ)^2*|u-(p:ℝ)/q|<1)
def H2 : Prop := let depth:=fun q:ℕ=>Nat.find (show ∃d:ℕ,q≤Nat.fib (d+2) from ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩)
  let age:=fun q:ℕ=>let m:=2*(Nat.log 2 q+1)-depth q;m+2*(Nat.log 2 (m+4)+1)+4
  let K:ℝ:=2/log 2-1/log goldenRatio;let C:=fun q:ℕ=>K*log q+2*(log (K*log q+7)/log 2)+13;∀q:ℕ,0<q → (age q:ℝ)+4≤C q
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2.H1:=by
  intro collision compare f hf l wl u wu fl fu sl su
  have rule (x y:ℝ) (wx:x∈Ioo (5/12:ℝ) (3/7)) (wy:y∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (fy:f y=y) (xy:x<y) := collision f hf x wx y wy fx fy xy
  by_contra neq
  rcases lt_or_gt_of_ne neq with A|B
  · obtain ⟨p,q,pp,pq,cop,win,hit⟩:=rule l u wl wu fl fu A
    rcases hit with h|h
    · exact (not_lt_of_ge ((sl p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
    · exact (not_lt_of_ge ((su p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
  · obtain ⟨p,q,pp,pq,cop,win,hit⟩:=rule u l wu wl fu fl B
    rcases hit with h|h
    · exact (not_lt_of_ge ((su p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
    · exact (not_lt_of_ge ((sl p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R5
