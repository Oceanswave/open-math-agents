import RecurringWide
import SlopeReduction
open private MinkowskiLocalSlopes.Mesh.choose_level from RecurringWide
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820

def ThinNeighbors : Prop := ∃ base : ℕ, ∀ n>base,∀ u∈CapturedTuple.live n,∀ j<2^n,
    j≤u.2.2.2.2+4 → u.2.2.2.2≤j+4 → 2^n < (vertex n j).2*(vertex n (j+1)).2

theorem thin_implies_steep (thin : ThinNeighbors) : OMA.R_oeis_a048820_R1_H3_R6.H1 := by
  intro f hf z hz eq
  obtain ⟨base,bound⟩:=thin
  refine ⟨3/2^base,by positivity,?_⟩
  intro t ht ne small
  by_contra! slow
  have all : Icc (24/55:ℝ) (7/16) ⊆ Icc (0:ℝ) 1 := fun x h=>⟨by linarith [h.1],by linarith [h.2]⟩
  obtain ⟨n,late,lo,hi⟩:=MinkowskiLocalSlopes.Mesh.choose_level ne base small
  have witness : ∃ j<2^n,(vertex n j).2*(vertex n (j+1)).2≤2^n ∧ |(j:ℝ)-2^n*f z|≤3 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp ne)) with before|after
    · have abs : |t-z|=z-t := by rw [abs_of_neg (sub_neg.mpr before)];ring
      rw [abs] at lo hi
      have cheap : 3*(f z-f t)≤z-t := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr before)).mp
        linarith only [slow]
      obtain ⟨j,jb,room,_,close⟩:=nearby_wide hf (all ht) (all hz) before cheap n lo hi
      exact ⟨j,jb,room,close⟩
    · rw [abs_of_pos (sub_pos.mpr after)] at lo hi
      have cheap : 3*(f t-f z)≤t-z := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr after)).mp
        linarith only [slow]
      obtain ⟨j,jb,room,close,_⟩:=nearby_wide hf (all hz) (all ht) after cheap n lo hi
      exact ⟨j,jb,room,close⟩
  obtain ⟨j,jb,room,close⟩:=witness
  obtain ⟨u,hu,lb,ub⟩:=CapturedTuple.cover hf (all hz) eq n
  obtain ⟨l,r⟩:=abs_le.mp close
  have jl : (j:ℝ)≤u.2.2.2.2+4 := by linarith
  have jr : (u.2.2.2.2:ℝ)≤j+4 := by linarith
  exact (not_lt_of_ge room) (bound n late u hu j jb (by exact_mod_cast jl) (by exact_mod_cast jr))
end MinkowskiLocalSlopes.Mesh
