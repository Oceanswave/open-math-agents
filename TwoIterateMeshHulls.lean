import SignedMeshHulls
import SingleRowChains
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords

theorem hull_real {h j k:ℕ} {l u:ℚ}:hullTest h j k l u=true ↔
    j≤k ∧ k≤2^h ∧ (((k:ℝ)/2^h<point h j ∧ (j:ℝ)/2^h≤(l:ℝ) ∧ (u:ℝ)≤point h k) ∨
     (point h k<(j:ℝ)/2^h ∧ point h j≤(l:ℝ) ∧ (u:ℝ)≤(k:ℝ)/2^h)):=by
  constructor
  · intro ok
    have A:=of_decide_eq_true ok
    simpa only [point,pointQ,←Rat.cast_lt (K:=ℝ),←Rat.cast_le (K:=ℝ),Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow] using A
  · intro A
    unfold hullTest
    apply decide_eq_true
    simpa only [point,pointQ,←Rat.cast_lt (K:=ℝ),←Rat.cast_le (K:=ℝ),Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow] using A

theorem hull_iff_two_steps {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℚ}
    (ord:l≤u) (L:(l:ℝ)∈Icc (0:ℝ) 1) (U:(u:ℝ)∈Icc (0:ℝ) 1):
    (∃h j k,hullTest h j k l u=true) ↔ f (f u)<(l:ℝ) ∨ (u:ℝ)<f (f l):=by
  have lu:(l:ℝ)≤(u:ℝ):=by exact_mod_cast ord
  have strict:=mono_strict hf
  constructor
  · rintro ⟨h,j,k,H⟩
    obtain ⟨jk,fit,cov⟩:=hull_real.mp H
    obtain ⟨A,a⟩:=mesh_value hf (jk.trans fit)
    obtain ⟨B,b⟩:=mesh_value hf fit
    rcases cov with ⟨gap,lo,hi⟩|⟨gap,lo,hi⟩
    · left
      have g:f u<point h j:=((strict.le_iff_le U B).mpr hi).trans_lt (b.symm ▸ gap)
      exact ((strict.lt_iff_lt (unit_iterate hf U 1) A).mpr g).trans_le (a.symm ▸ lo)
    · right
      have g:point h k<f l:=(a.symm ▸ gap).trans_le ((strict.le_iff_le A L).mpr lo)
      exact (b.symm ▸ hi).trans_lt ((strict.lt_iff_lt B (unit_iterate hf L 1)).mpr g)
  · rintro (down|up)
    · obtain ⟨h,js,len,ch⟩:=(one_row_iff hf U L true 2).mp down
      obtain ⟨i,k,rfl⟩:=List.length_eq_two.mp len
      obtain ⟨fi,hi,fk,gap,lo⟩:=ch
      change (u:ℝ)<point h i at hi
      change (i:ℝ)/2^h<point h k at gap
      change (k:ℝ)/2^h<(l:ℝ) at lo
      by_cases ki:k ≤ i
      · exact ⟨h,k,i,hull_real.mpr ⟨ki,fi,Or.inl ⟨gap,lo.le,hi.le⟩⟩⟩
      · have e:(i:ℝ)/2^h≤(k:ℝ)/2^h:=by gcongr;exact_mod_cast le_of_not_ge ki
        exact ⟨h,i,i,hull_real.mpr ⟨le_rfl,fi,Or.inl ⟨(e.trans lo.le).trans_lt (lu.trans_lt hi),e.trans lo.le,hi.le⟩⟩⟩
    · obtain ⟨h,js,len,ch⟩:=(one_row_iff hf L U false 2).mp up
      obtain ⟨i,k,rfl⟩:=List.length_eq_two.mp len
      obtain ⟨fi,lo,fk,gap,hi⟩:=ch
      change point h i<(l:ℝ) at lo
      change point h k<(i:ℝ)/2^h at gap
      change (u:ℝ)<(k:ℝ)/2^h at hi
      by_cases ik:i ≤ k
      · exact ⟨h,i,k,hull_real.mpr ⟨ik,fk,Or.inr ⟨gap,lo.le,hi.le⟩⟩⟩
      · have e:(k:ℝ)/2^h≤(i:ℝ)/2^h:=by gcongr;exact_mod_cast le_of_not_ge ik
        exact ⟨h,i,i,hull_real.mpr ⟨le_rfl,fi,Or.inr ⟨(lo.trans_le lu).trans_le (hi.le.trans e),lo.le,hi.le.trans e⟩⟩⟩
#print axioms hull_real
#print axioms hull_iff_two_steps
end MinkowskiSeparation.LevelTest
