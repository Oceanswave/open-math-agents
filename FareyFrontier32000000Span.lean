import ContactOrReversal
import FareyFrontier32000000
open private TwoLowerContacts.middle from NativeTwoContacts
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection

theorem frontier_span_32000000 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i j:ℕ} (ij:i < j) (fit:j ≤ 2^n)
    (lo:5*(vertex n i).2 < 12*(vertex n i).1) (hi:7*(vertex n j).1 < 3*(vertex n j).2)
    (up:2^n*(vertex n i).1 < i*(vertex n i).2) (dn:j*(vertex n j).2 < 2^n*(vertex n j).1):
    (j-i)*2^36586457 < 2^n ∧ 36586457 < n:=by
  obtain ⟨l,r,L,R⟩:=(vertex_comparison hf n i j (by omega) fit).mp ⟨lo,hi,up,dn⟩
  let a:=point n i
  let b:=point n j
  have cmp:a ≤ b:=point_order ij.le fit
  have endL:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
  have endR:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
  rw [hf.2.1] at endL;rw [hf.2.2.1] at endR
  norm_num at endL endR
  obtain ⟨x,wx,fx⟩:=TwoLowerContacts.middle hf (by norm_num) ((cmp.trans_lt r).le.trans (by norm_num)) l (Or.inl ⟨by linarith only [endL],L⟩)
  obtain ⟨y,wy,fy⟩:=TwoLowerContacts.middle hf ((l.le.trans cmp).trans' (by norm_num)) (by norm_num) r (Or.inl ⟨R,by linarith only [endR]⟩)
  have X:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [wx.1],by linarith [wx.2,cmp,r]⟩
  have Y:y∈Ioo (0:ℝ) (1/2):=⟨by linarith [wy.1,l,cmp],by linarith [wy.2]⟩
  let K:ℕ:=36586457
  have eq:address x K=address y K:=(lower_forced_digits_32000000 hf X fx).trans (lower_forced_digits_32000000 hf Y fy).symm
  obtain ⟨xlo,_⟩:=cell_address X.1.le K
  obtain ⟨_,yhi⟩:=cell_address Y.1.le K
  rw [←eq] at yhi
  have small:(2:ℝ)^K*(y-x) < 1:=by linarith only [xlo,yhi]
  rw [(mesh_value hf (by omega : i ≤ 2^n)).2] at L
  rw [(mesh_value hf fit).2] at R
  have power:0 < (2:ℝ)^n:=by positivity
  have before:(2:ℝ)^n*x < i:=by
    have z:=wx.2.trans L
    linarith only [(lt_div_iff₀ power).mp z]
  have after:(j:ℝ) < (2:ℝ)^n*y:=by
    have z:=R.trans wy.1
    linarith only [(div_lt_iff₀ power).mp z]
  have large:(j:ℝ)-i < (2:ℝ)^n*(y-x):=by linarith only [before,after]
  have u:=mul_lt_mul_of_pos_right large (show 0 < (2:ℝ)^K by positivity)
  have v:=mul_lt_mul_of_pos_left small power
  have span:(j-i)*2^K < 2^n:=by
    have h:((j:ℝ)-i)*2^K < 2^n:=by linarith only [u,v]
    have cast_:((j-i:ℕ):ℝ)=j-i:=Nat.cast_sub ij.le
    rw [←cast_] at h;exact_mod_cast h
  refine ⟨span,?_⟩
  by_contra! low
  have p:2^n ≤ 2^K:=Nat.pow_le_pow_right (by decide) low
  have q:2^K ≤ (j-i)*2^K:=Nat.le_mul_of_pos_left _ (by omega)
  omega

#print axioms frontier_span_32000000
end MinkowskiSeparation.MixedGrowth.Chords
