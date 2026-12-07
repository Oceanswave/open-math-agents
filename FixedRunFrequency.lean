import EveryRunWord
import LongRunFrequency
import CenteredItinerary
namespace MinkowskiSeparation.RunGrowth
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth

def manyLong (x:ℝ) : Prop := ∃ N:ℕ,∀ n ≥ N,∃ bit:Bool,∃ rs:List ℕ,
  (∀ r∈rs,0<r) ∧ rs.sum=n ∧ index bit rs < 2^n ∧ Located n (index bit rs) x ∧ n < 100*long rs

theorem between_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b) :
    ∃ x∈Icc a b,f x=x ∧ manyLong x:=by
  obtain ⟨z,zab,fz,K,cap⟩:=bounded_witness hf ha hb ab fa fb
  obtain ⟨N,threshold⟩:=long_fraction K
  refine ⟨z,zab,fz,N,?_⟩
  intro n high
  have inside:z∈Icc (0:ℝ) 1:=⟨ha.1.le.trans zab.1,by linarith only [zab.2,hb.2]⟩
  obtain ⟨i,hi,_,_,left,right⟩:=locate hf inside n
  rw [fz] at left right
  have loc:Located n i z:=⟨left,right⟩
  obtain ⟨bit,rs,pos,len,code⟩:=represent n i hi
  have mx:=maximum rs bit pos
  rw [len,code] at mx
  have bound:=cap n i hi loc
  change (max (mesh n i).b (mesh n i).d)^2 ≤ _ at bound
  rw [mx] at bound
  refine ⟨bit,rs,pos,len,code ▸ hi,code ▸ loc,?_⟩
  exact len ▸ threshold rs pos (len ▸ high) (len ▸ bound)
#print axioms between_fixed
end MinkowskiSeparation.RunGrowth

