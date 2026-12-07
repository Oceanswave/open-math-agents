import RareNull
open private MinkowskiLocalSlopes.Mesh.Blocks.count_prefix from RareWordCrossings
open private MinkowskiLocalSlopes.Mesh.choose_level from RecurringWide
open private MinkowskiLocalSlopes.Mesh.Blocks.local_area from RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset Filter OMA.S_oeis_a048820
def Slow (f : ℝ→ℝ) (z : ℝ) := ∀ δ>0,∃ t∈Icc (24/55:ℝ) (7/16),0 < |t-z| ∧ |t-z| < δ ∧
    (f t-f z)*(t-z)≤(1/3:ℝ)*(t-z)^2

theorem slow_is_exceptional {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {z : ℝ}
    (hz : z∈Icc (24/55:ℝ) (7/16)) (eq : f z=curve z) (slow : Slow f z) : curve z∈exceptional := by
  have all : Icc (24/55:ℝ) (7/16) ⊆ Icc (0:ℝ) 1 := by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have wide (base : ℕ) : ∃ n>base,∃ j<2^n, (vertex n j).2*(vertex n (j+1)).2≤2^n ∧ |(j:ℝ)-2^n*curve z|≤3 := by
    obtain ⟨t,ht,ne,small,slope⟩:=slow (3/(2:ℝ)^base) (by positivity)
    obtain ⟨n,late,lo,hi⟩:=MinkowskiLocalSlopes.Mesh.choose_level ne base small
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp ne)) with before|after
    · have abs : |t-z|=z-t := by rw [abs_of_neg (sub_neg.mpr before)];ring
      rw [abs] at lo hi
      have cheap : 3*(f z-f t)≤z-t := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr before)).mp
        linarith only [slope]
      obtain ⟨j,jb,room,_,close⟩:=nearby_wide hf (all ht) (all hz) before cheap n lo hi
      exact ⟨n,late,j,jb,room,eq ▸ close⟩
    · have abs := abs_of_pos (sub_pos.mpr after)
      rw [abs] at lo hi
      have cheap : 3*(f t-f z)≤t-z := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr after)).mp
        linarith only [slope]
      obtain ⟨j,jb,room,close,_⟩:=nearby_wide hf (all hz) (all ht) after cheap n lo hi
      exact ⟨n,late,j,jb,room,eq ▸ close⟩
  have yp : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
  have ylt : curve z<1 := by unfold curve;apply (div_lt_one (by linarith [hz.2])).mpr;linarith [hz.2]
  have rare : ∃ i : Fin 64,∀ base : ℕ, ∃ n>base,wordFrequency (curve z) n i<n/396 := by
    have bad (base : ℕ) : ∃ n>base,∃ i : Fin 64,wordFrequency (curve z) n i<n/396 := by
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
  have repeats : ∀ base : ℕ, ∃ B>base,indexAt (curve z) (396*B)∈rarePrefixes i B := by
    intro base
    obtain ⟨n,late,small⟩:=rare (396*(base+1))
    let B:=n/396
    let r:=n/6-66*B
    have depth : n/6=66*B+r := by dsimp [r,B];omega
    have bits : n=396*B+6*r+n%6 := by dsimp [r,B];omega
    let j:=indexAt (curve z) n/2^(n%6)
    change (digits (n/6) j).count i.val<B at small
    have cut:=MinkowskiLocalSlopes.Mesh.Blocks.count_prefix i (66*B) r j
    rw [←depth] at cut
    have word : 64^r=2^(6*r) := by rw [pow_mul];rfl
    have pref : j/64^r=indexAt (curve z) (396*B) := by
      dsimp [j]
      rw [word,show indexAt (curve z) n=indexAt (curve z) ((396*B+6*r)+n%6) by rw [←bits],
        index_truncate,index_truncate]
    rw [pref] at cut
    refine ⟨B,by dsimp [B];omega,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,cut.trans small.le⟩⟩
    have pos : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
    have ltOne : curve z<1 := by unfold curve;apply (div_lt_one (by linarith [hz.2])).mpr;linarith [hz.2]
    have bound : indexAt (curve z) (396*B)<2^(396*B) := by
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
  have pos : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
  have floor:=Nat.floor_le (mul_nonneg (by positivity : 0≤(2:ℝ)^(396*B)) pos)
  have ceil:=Nat.lt_floor_add_one ((2:ℝ)^(396*B)*curve z)
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (curve z)] using floor),
    (lt_div_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (curve z)] using ceil)⟩
theorem two_slow_exceptional {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (lt : x<y) (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16),f z=curve z ∧ curve z∈exceptional ∧ Slow f z := by
  obtain ⟨z,mem,eq,slow⟩:=slow_at_crossing hf hx hy lt cx cy
  have lx:=crossing_nine hf hx cx
  have hy':=crossing_nine hf hy cy
  have contained : Icc x y⊆Icc (24/55:ℝ) (7/16) := fun _ h=>⟨lx.1.trans h.1,h.2.trans hy'.2⟩
  have stay : Slow f z := by
    intro δ pos
    obtain ⟨t,ht,w⟩:=slow δ pos
    exact ⟨t,contained ht,w⟩
  exact ⟨z,contained mem,eq,slow_is_exceptional hf (contained mem) eq stay,stay⟩
end MinkowskiLocalSlopes.Mesh.Blocks
