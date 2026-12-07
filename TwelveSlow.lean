import TwelveBitCount
import GenericSlowImages
open private MinkowskiLocalSlopes.Mesh.choose_level from RecurringWide
open private MinkowskiLocalSlopes.Mesh.Blocks.local_area from RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Set Finset Filter OMA.S_oeis_a048820
def box (m j : ℕ) : Set ℝ:=Ico ((j:ℝ)/2^(12*m)) ((j+1:ℝ)/2^(12*m))
def covers (m : ℕ) : Set ℝ:=⋃ j∈badPrefixes m, box m j
def thin : Set ℝ:=limsup covers atTop

theorem slow_in_thin {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {z : ℝ}
    (hz : z∈Icc (24/55:ℝ) (7/16)) (slow : Slow f z) : f z∈thin := by
  have all : Icc (24/55:ℝ) (7/16) ⊆ Icc (0:ℝ) 1 := by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have wide (base : ℕ) : ∃ n>base,∃ j<2^n, (vertex n j).2*(vertex n (j+1)).2≤2^n ∧ |(j:ℝ)-2^n*f z|≤3 := by
    obtain ⟨t,ht,ne,small,slope⟩:=slow (3/(2:ℝ)^base) (by positivity)
    obtain ⟨n,late,lo,hi⟩:=MinkowskiLocalSlopes.Mesh.choose_level ne base small
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp ne)) with before|after
    · have abs : |t-z|=z-t := by rw [abs_of_neg (sub_neg.mpr before)];ring
      rw [abs] at lo hi
      have cheap : 3*(f z-f t)≤z-t := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr before)).mp
        linarith only [slope]
      obtain ⟨j,jb,room,_,close⟩:=nearby_wide hf (all ht) (all hz) before cheap n lo hi
      exact ⟨n,late,j,jb,room,close⟩
    · have abs := abs_of_pos (sub_pos.mpr after)
      rw [abs] at lo hi
      have cheap : 3*(f t-f z)≤t-z := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr after)).mp
        linarith only [slope]
      obtain ⟨j,jb,room,close,_⟩:=nearby_wide hf (all hz) (all ht) after cheap n lo hi
      exact ⟨n,late,j,jb,room,close⟩
  have monotone:=MinkowskiLocalSlopes.Mesh.Orbit.increasing hf
  have yp : 0≤f z := by
    rw [←hf.2.1]
    exact monotone (by norm_num) (all hz) (all hz).1
  have ylt : f z<1 := by
    have value:=hf.2.2.2.1 (1/2) (by norm_num)
    norm_num at value
    have half : f (1/2)=1/2:=by linarith
    have le : f z≤f (1/2):=monotone (all hz) (by norm_num) (by linarith [hz.2])
    linarith
  apply Filter.mem_limsup_iff_frequently_mem.mpr
  rw [Filter.frequently_atTop]
  intro base
  obtain ⟨n,late,j,jb,cheap,near⟩:=wide (12*(base+1))
  let m:=n/12
  have depth : 12*m+n%12=n:=Nat.div_add_mod _ _
  have pref : indexAt (f z) n/2^(n%12)=indexAt (f z) (12*m) := by
    simpa only [depth] using index_truncate (f z) (12*m) (n%12)
  have small:=bad_of_area (MinkowskiLocalSlopes.Mesh.Blocks.local_area yp ylt jb near cheap)
  change 256^m≤poly m*mass m (indexAt (f z) n/2^(n%12)) at small
  rw [pref] at small
  have pos : 0≤(2:ℝ)^(12*m)*f z:=mul_nonneg (by positivity) yp
  have less : indexAt (f z) (12*m)<2^(12*m) := by
    apply (Nat.floor_lt pos).mpr
    push_cast
    simpa using mul_lt_mul_of_pos_left ylt (show (0:ℝ)<2^(12*m) by positivity)
  rw [pow_mul,show (2:ℕ)^12=4096 by decide] at less
  have mem : indexAt (f z) (12*m)∈badPrefixes m:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr less,small⟩
  refine ⟨m,by dsimp [m];omega,Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨mem,?_⟩⟩⟩
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (f z)] using Nat.floor_le pos),
    (lt_div_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (f z)] using Nat.lt_floor_add_one ((2:ℝ)^(12*m)*f z))⟩
#print axioms slow_in_thin
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
