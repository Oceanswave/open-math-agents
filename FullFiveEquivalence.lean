import LowerFixedBisection
import SiblingSeed
import SiblingWitness
import QuestionExistence
namespace MinkowskiSeparation.Bisection
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth

private theorem six_of_two {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2))
    (fa:f a=a) (fb:f b=b) (ne:a≠b)
    (fin:{x∈Icc (0:ℝ) 1 | f x=x}.Finite) :
    6 ≤ {x∈Icc (0:ℝ) 1 | f x=x}.ncard:=by
  classical
  have ref:=hf.2.2.2.1
  have mid:f (1/2)=1/2:=by
    have h:=ref (1/2) (by norm_num)
    norm_num at h
    linarith
  have sym:f (1-a)=1-a:=by rw [ref a ⟨ha.1.le,by linarith [ha.2]⟩,fa]
  let points:Finset ℝ:={0,a,b,1/2,1-a,1}
  have count:points.card=6:=by
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,Finset.card_singleton]
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    all_goals repeat' constructor
    all_goals first | exact ne | exact ne.symm | linarith [ha.1,ha.2,hb.1,hb.2]
  have sub:(points:Set ℝ)⊆{x∈Icc (0:ℝ) 1 | f x=x}:=by
    intro x hx
    simp only [Finset.mem_coe,points,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨⟨by linarith [ha.1,ha.2,hb.1,hb.2],by linarith [ha.1,ha.2,hb.1,hb.2]⟩,by
      first | exact hf.2.1 | exact hf.2.2.1 | exact fa | exact fb | exact mid | exact sym⟩
  simpa only [Set.ncard_coe_finset,count] using Set.ncard_le_ncard sub fin

theorem five_iff : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ n:ℕ,∃ t:ℕ,extinct t (other (registers n))=true:=by
  constructor
  · intro five
    let hf:=MinkowskiConstruction.exists_question
    apply (lower_uniqueness_iff hf).mp
    intro a ha b hb fa fb
    by_contra ne
    obtain ⟨fin,count⟩:=five _ hf
    have h:=six_of_two hf ha hb fa fb ne fin
    omega
  · intro dead
    apply OMA.R_oeis_a048820_R1.main ?_ OMA.half_localization
      (OMA.R_oeis_a048820_R1_H3_R13.main (fun n _=>dead n) seed_extinctions competing_sibling)
    intro f hf
    obtain ⟨x,fx,path⟩:=canonical_exists hf
    obtain ⟨l,r⟩:=mem_cell.mp (seed 0 (path 0))
    norm_num at l r
    exact ⟨x,⟨by linarith,by linarith⟩,fx⟩
#print axioms five_iff
end MinkowskiSeparation.Bisection

