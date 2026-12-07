import DyadicMesh
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820

private theorem ordered {n i j : ℕ} (h : i ≤ j) (cap : j ≤ 2^n) : point n i ≤ point n j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    apply (ih (by omega)).trans
    have w:=width n m (by omega)
    have pos : (0:ℝ) ≤ 1/((vertex n m).2*(vertex n (m+1)).2:ℝ) := by positivity
    linarith

theorem nearby_wide {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (uv : u < v)
    (slow : 3*(f v-f u) ≤ v-u) (n : ℕ)
    (low : 3 ≤ (2:ℝ)^n*(v-u)) (high : (2:ℝ)^n*(v-u) < 6) :
    ∃ i < 2^n,(vertex n i).2*(vertex n (i+1)).2 ≤ 2^n ∧
      |(i:ℝ)-2^n*f u| ≤ 3 ∧ |(i:ℝ)-2^n*f v| ≤ 3 := by
  obtain ⟨j,jb,ju,uj,jh,hj⟩:=locate hf hu n
  obtain ⟨k,kb,kv,vk,kh,hk⟩:=locate hf hv n
  have jk : j ≤ k := by
    by_contra! bad
    have h:=ordered (n:=n) (i:=k+1) (j:=j) (by omega) jb.le
    linarith
  have fact:=(mul_le_mul_of_nonneg_left slow (show (0:ℝ) ≤ 2^n by positivity))
  have dist : (k:ℝ) < j+3 := by linarith only [fact,high,kh,hj]
  have kd' : k < j+3 := by exact_mod_cast dist
  have kd : k ≤ j+2 := by omega
  have exists_ : ∃ i, j ≤ i ∧ i ≤ k ∧ (vertex n i).2*(vertex n (i+1)).2 ≤ 2^n := by
    by_contra! none
    have narrow (i : ℕ) (ji : j ≤ i) (ik : i ≤ k) :
        (2:ℝ)^n*(point n (i+1)-point n i) < 1 := by
      rw [width n i (by omega),mul_one_div]
      have pos : 0 < ((vertex n i).2*(vertex n (i+1)).2:ℝ) := by
        exact_mod_cast Nat.mul_pos (positive n i) (positive n (i+1))
      apply (div_lt_iff₀ pos).mpr
      rw [one_mul]
      exact_mod_cast none i ji ik
    have endpts:=mul_le_mul_of_nonneg_left (sub_le_sub vk ju) (show (0:ℝ) ≤ 2^n by positivity)
    have w0:=narrow j le_rfl jk
    rcases (show k=j ∨ k=j+1 ∨ k=j+2 by omega) with h|h|h
    · subst k;linarith only [w0,endpts,low]
    · subst k;have w1:=narrow (j+1) (by omega) le_rfl
      linarith only [w0,w1,endpts,low]
    · subst k;have w1:=narrow (j+1) (by omega) (by omega)
      have w2:=narrow (j+2) (by omega) le_rfl
      linarith only [w0,w1,w2,endpts,low]
  obtain ⟨i,ji,ik,room⟩:=exists_
  have a : (j:ℝ) ≤ i := by exact_mod_cast ji
  have b : (i:ℝ) ≤ k := by exact_mod_cast ik
  refine ⟨i,by omega,room,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
end MinkowskiLocalSlopes.Mesh

