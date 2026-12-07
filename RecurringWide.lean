import WideNeighbor
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820

private theorem choose_level {v : ℝ} (pos : 0 < v) (base : ℕ) (small : v < 3/2^base) :
    ∃ n>base,3≤(2:ℝ)^n*v ∧ (2:ℝ)^n*v<6 := by
  classical
  have found : ∃ n : ℕ,3≤(2:ℝ)^n*v := by
    obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (3/v) (show (1:ℝ)<2 by norm_num)
    exact ⟨n,((div_lt_iff₀ pos).mp h).le⟩
  let n:=Nat.find found
  have lo : 3≤(2:ℝ)^n*v := Nat.find_spec found
  have tooSmall:= (lt_div_iff₀ (show 0<(2:ℝ)^base by positivity)).mp small
  have late : base<n := by
    by_contra! early
    have z:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) early) pos.le
    linarith
  refine ⟨n,late,lo,?_⟩
  have prev : ¬3≤(2:ℝ)^(n-1)*v := Nat.find_min found (show n-1<n by omega)
  have same : (2:ℝ)^n=2^(n-1)*2 := by rw [←pow_succ,show n-1+1=n by omega]
  rw [same]
  linarith

theorem recurring_wide {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=curve z ∧ ∀ base : ℕ, ∃ n>base,∃ j<2^n,
      (vertex n j).2*(vertex n (j+1)).2≤2^n ∧ |(j:ℝ)-2^n*curve z|≤3 := by
  obtain ⟨z,mem,eq,slow⟩:=slow_at_crossing hf hx hy xy cx cy
  have all : Icc x y ⊆ Icc (0:ℝ) 1 := fun _ h=>⟨hx.1.le.trans h.1,h.2.trans hy.2.le⟩
  have lx:=crossing_nine hf hx cx
  have ry:=crossing_nine hf hy cy
  refine ⟨z,⟨lx.1.trans mem.1,mem.2.trans ry.2⟩,eq,?_⟩
  intro base
  obtain ⟨t,ht,ne,small,slope⟩:=slow (3/(2:ℝ)^base) (by positivity)
  obtain ⟨n,late,lo,hi⟩:=choose_level ne base small
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp ne)) with before|after
  · have abs : |t-z|=z-t := by rw [abs_of_neg (sub_neg.mpr before)];ring
    rw [abs] at lo hi
    have cheap : 3*(f z-f t)≤z-t := by
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr before)).mp
      linarith only [slope]
    obtain ⟨j,jb,room,_,close⟩:=nearby_wide hf (all ht) (all mem) before cheap n lo hi
    exact ⟨n,late,j,jb,room,eq ▸ close⟩
  · have abs := abs_of_pos (sub_pos.mpr after)
    rw [abs] at lo hi
    have cheap : 3*(f t-f z)≤t-z := by
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr after)).mp
      linarith only [slope]
    obtain ⟨j,jb,room,close,_⟩:=nearby_wide hf (all mem) (all ht) after cheap n lo hi
    exact ⟨n,late,j,jb,room,eq ▸ close⟩
end MinkowskiLocalSlopes.Mesh

