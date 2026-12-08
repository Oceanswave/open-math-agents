import ExplicitRationalCover
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set

theorem bracket_height_bound {Q A:ℕ} (le:Q≤A) (base:4096≤A):
    8*(max Q 4096+1)^2+max Q 4096+12≤32*A^2:=by
  have small:max Q 4096≤A:=max_le le base
  have pow_:(max Q 4096+1)^2≤(A+1)^2:=Nat.pow_le_pow_left (Nat.add_le_add_right small 1) _
  have square:A≤A^2:=by
    calc A = A*1:=by simp
         _ ≤ A*A:=Nat.mul_le_mul_left _ (by omega)
         _ = A^2:=by ring
  nlinarith only [square,pow_,small,base]

theorem binary_height (n:ℕ):32*(2^n)^2=2^(5+n*2):=by
  rw [show (32:ℕ)=2^5 by decide,←pow_mul,←pow_add]

theorem certificate_range {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ} (le:Q≤2^2858114):
    ∃ S:Finset (ℕ×ℕ),Icc (5/12:ℝ) (3/7) ⊆ ⋃ v∈S,effectiveInterval f Q v := by
  apply (finite_cover_iff f Q).mp
  apply explicit_seed_cover hf
  have base:4096≤2^2858114:=by
    change 2^12≤2^2858114
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have top:32*(2^2858114)^2=2^5716233:=binary_height 2858114
  exact (bracket_height_bound le base).trans top.le

#print axioms bracket_height_bound
#print axioms certificate_range
end MinkowskiSeparation.MixedGrowth.Chords

