import SteepCellMass
import RationalSecantCover
import FixedAndRational32000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection Jump OMA.S_oeis_a048820 Set

theorem steep_cell_probe {C x:ℝ} {n i m:ℕ} (fit:i+1<2^n)
    (left:point n i≤x) (right:x≤point n (i+1))
    (steep:C*2^n<(areaPair n i:ℝ)) (radius:m+1<areaPair n i):
    x∈slopeProbe C m (n,i) ∨ x∈slopeProbe C m (n,i+1):=by
  let l:=point n i
  let r:=point n (i+1)
  let a:=levelValue n i
  let b:=levelValue n (i+1)
  have ap:0<(areaPair n i:ℝ):=by exact_mod_cast Nat.mul_pos (positive n i) (positive n (i+1))
  have W:r-l=1/(areaPair n i:ℝ):=by
    rw [show (areaPair n i:ℝ)=((vertex n i).2:ℝ)*(vertex n (i+1)).2 by simp [areaPair,den]]
    exact width n i (by omega)
  have eq:b-a=1/(2:ℝ)^n:=by dsimp [b,a,levelValue];push_cast;ring
  have thin:r-l<1/((m:ℝ)+1):=by rw [W];apply one_div_lt_one_div_of_lt (by positivity);exact_mod_cast radius
  have slope:C*(r-l)<b-a:=by
    rw [W,eq,mul_one_div]
    apply (div_lt_div_iff₀ ap (by positivity)).mpr
    simpa only [one_mul] using steep
  have L:|l-x|=x-l:=by rw [abs_of_nonpos (sub_nonpos.mpr left),neg_sub]
  have R:|r-x|=r-x:=abs_of_nonneg (sub_nonneg.mpr right)
  have LL:|l-x|<1/((m:ℝ)+1):=by rw [L];linarith only [thin,right]
  have RR:|r-x|<1/((m:ℝ)+1):=by rw [R];linarith only [thin,left]
  by_cases A:C*|l-x| < |a-x|
  · exact Or.inl (by simpa only [slopeProbe,if_pos (show i<2^n by omega),mem_ofPred_eq] using And.intro LL A)
  · apply Or.inr
    simp only [slopeProbe,if_pos fit,mem_ofPred_eq]
    refine ⟨RR,?_⟩
    change C*|r-x| < |b-x|
    by_contra! B
    have K:=abs_le.mp (le_of_not_gt A)
    have J:=abs_le.mp B
    rw [L] at K
    rw [R] at J
    nlinarith only [K.1,J.2,slope]

theorem steep_cell_probe_exists {C x:ℝ} {n i m:ℕ} (fit:i+1<2^n)
    (left:point n i≤x) (right:x≤point n (i+1))
    (steep:C*2^n<(areaPair n i:ℝ)) (radius:m+1<areaPair n i):
    ∃v:ℕ×ℕ,x∈slopeProbe C m v:=by
  rcases steep_cell_probe (m:=m) fit left right steep radius with l|r
  · exact ⟨(n,i),l⟩
  · exact ⟨(n,i+1),r⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_seed_secant_cover {C:ℝ} (slope:C≤2^4586458) {m:ℕ} (scale:m+1≤2^36586458):
    ∃S:Finset (ℕ×ℕ),Icc (5/12:ℝ) (3/7)⊆⋃v∈S,slopeProbe C m v:=by
  let hf:=MinkowskiConstruction.exists_question
  apply isCompact_Icc.elim_finite_subcover _ (slopeProbe_open C m)
  intro x seed
  apply mem_iUnion.mpr
  have unit_:x∈Icc (0:ℝ) 1:=⟨by linarith [seed.1],by linarith [seed.2]⟩
  by_cases fx:(MinkowskiConstruction.minkowski x)=x
  · have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [seed.1],by linarith [seed.2]⟩
    have seed_:=lower_seed hf half fx
    obtain ⟨i,_,inside,live⟩:=fixed_live hf seed_ fx 32000000
    obtain ⟨fit,L,R⟩:=fixed_bounds hf seed_ fx inside
    have idx:=unique_live_32000000 i fit live
    let s:=cell32000000
    have box:s=mesh 32000000 i:=by rw [idx];exact (locked_depth locked32000000 (n:=32000000) rfl).1
    have area:areaPair 32000000 i=s.b*s.d:=by rw [box];rfl
    have big:(2:ℕ)^36586458<areaPair 32000000 i:=area ▸ locked_area_strict
    have wide:C*(2:ℝ)^32000000<(areaPair 32000000 i:ℝ):=by
      have cap:=mul_le_mul_of_nonneg_right slope (show 0≤(2:ℝ)^32000000 by positivity)
      rw [←pow_add] at cap
      exact cap.trans_lt (by exact_mod_cast big)
    have interior:i+1<2^32000000:=by
      have V:0<(2:ℝ)^32000000:=pow_pos (by norm_num) _
      have A:2*(i:ℝ)<(2:ℝ)^32000000:=by
        have J:=mul_lt_mul_of_pos_left half.2 V
        linarith only [(mem_cell.mp inside).1,J]
      have a:2*i<2^32000000:=by exact_mod_cast A
      have high:2≤(2:ℕ)^32000000:=(show 2≤2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
      omega
    exact steep_cell_probe_exists (C:=C) (x:=x) (n:=32000000) (i:=i) (m:=m) interior L R wide (scale.trans_lt big)
  · exact moved_probe hf unit_ fx C m
#print axioms steep_cell_probe
#print axioms full_seed_secant_cover
end MinkowskiSeparation.CenterGrowth
