import ExceptionalDimension
import SlowExceptional
import DyadicOrbit
open private MinkowskiLocalSlopes.Mesh.Blocks.count_prefix from RareWordCrossings
open private MinkowskiLocalSlopes.Mesh.choose_level from RecurringWide
open private MinkowskiLocalSlopes.Mesh.Blocks.local_area from RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset Filter OMA.S_oeis_a048820
theorem slow_image {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {z : ℝ}
    (hz : z∈Icc (24/55:ℝ) (7/16)) (slow : Slow f z) : f z∈exceptional := by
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
  have rare : ∃ i : Fin 64,∀ base : ℕ, ∃ n>base,wordFrequency (f z) n i<n/396 := by
    have bad (base : ℕ) : ∃ n>base,∃ i : Fin 64,wordFrequency (f z) n i<n/396 := by
      obtain ⟨n,late,j,jb,cheap,near⟩:=wide (max base 101376)
      have big : 101376≤n := by omega
      have small:=MinkowskiLocalSlopes.Mesh.Blocks.local_area yp ylt jb near cheap
      refine ⟨n,by omega,?_⟩
      by_contra! every
      apply (not_lt_of_ge small)
      apply frequent_expands big
      intro i hi
      exact every ⟨i,hi⟩
    by_contra! ends
    choose cutoff no using ends
    let B:=Finset.univ.sup cutoff
    obtain ⟨n,late,i,low⟩:=bad B
    have ub : cutoff i≤B:=Finset.le_sup (Finset.mem_univ i)
    exact (not_lt_of_ge (no i n (lt_of_le_of_lt ub late))) low
  obtain ⟨i,rare⟩:=rare
  have repeats : ∀ base : ℕ, ∃ B>base,indexAt (f z) (396*B)∈rarePrefixes i B := by
    intro base
    obtain ⟨n,late,small⟩:=rare (396*(base+1))
    let B:=n/396
    let r:=n/6-66*B
    have depth : n/6=66*B+r := by dsimp [r,B];omega
    have bits : n=396*B+6*r+n%6 := by dsimp [r,B];omega
    let j:=indexAt (f z) n/2^(n%6)
    change (digits (n/6) j).count i.val<B at small
    have cut:=MinkowskiLocalSlopes.Mesh.Blocks.count_prefix i (66*B) r j
    rw [←depth] at cut
    have word : 64^r=2^(6*r) := by rw [pow_mul];rfl
    have pref : j/64^r=indexAt (f z) (396*B) := by
      dsimp [j]
      rw [word,show indexAt (f z) n=indexAt (f z) ((396*B+6*r)+n%6) by rw [←bits],
        index_truncate,index_truncate]
    rw [pref] at cut
    refine ⟨B,by dsimp [B];omega,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,cut.trans small.le⟩⟩
    have pos : 0≤f z := yp
    have ltOne : f z<1 := ylt
    have bound : indexAt (f z) (396*B)<2^(396*B) := by
      apply (Nat.floor_lt (mul_nonneg (by positivity) pos)).mpr
      push_cast
      simpa only [mul_one] using mul_lt_mul_of_pos_left ltOne (show (0:ℝ)<2^(396*B) by positivity)
    convert bound using 1
    rw [show 396*B=6*(66*B) by omega,pow_mul (2:ℕ) 6 (66*B)]
    rfl
  apply Set.mem_iUnion.mpr
  refine ⟨i,?_⟩
  apply Filter.mem_limsup_iff_frequently_mem.mpr
  rw [Filter.frequently_atTop]
  intro b
  obtain ⟨B,late,mem⟩:=repeats b
  refine ⟨B,late.le,Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨mem,?_⟩⟩⟩
  have pos : 0≤f z := yp
  have floor:=Nat.floor_le (mul_nonneg (by positivity : 0≤(2:ℝ)^(396*B)) pos)
  have ceil:=Nat.lt_floor_add_one ((2:ℝ)^(396*B)*f z)
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (f z)] using floor),
    (lt_div_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (f z)] using ceil)⟩
theorem slow_image_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH (f '' {z ∈ Icc (24/55:ℝ) (7/16) | Slow f z}) ≤ ENNReal.ofReal exponent := by
  apply le_trans (dimH_mono _) exceptional_dimension
  rintro _ ⟨z,⟨hz,slow⟩,rfl⟩
  exact slow_image hf hz slow
end MinkowskiLocalSlopes.Mesh.Blocks
