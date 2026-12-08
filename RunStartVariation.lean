import ActualResidueValue
import AllExceptionValueSum
namespace FourthKernel.RunStatistics
open FourthKernel.Tail FourthKernel.ResidueCensus FourthKernel.Moments Finset OMA.S_oeis_a121571
noncomputable section
open scoped Classical

def startValues:Finset ℕ:=allExceptionValues.filter fun n=>n-1∉allExceptionValues
def classStarts (r:ℕ):Finset ℕ:=(classValues r).filter fun n=>n-1∉allExceptionValues

theorem zero_represented:Rep 0:=⟨∅,by simp,by simp⟩

theorem run_start_spec (n:ℕ):n∈startValues ↔ ¬Rep n ∧ Rep (n-1):=by
  classical
  simp only [startValues,mem_filter,mem_all_exception,not_not]

theorem class_card {r:ℕ} (fit:r<240):(classValues r).card=totals[r]!:=by
  unfold classValues
  rw [card_image_of_injOn (fun a _ b _ eq=>by omega),cardinal_for_moment r fit]

theorem class_rise_le_starts {r:ℕ} (fit:r<240):
    totals[r]!-totals[(r+239)%240]! ≤ (classStarts r).card:=by
  let s:=(r+239)%240
  have sf:s<240:=Nat.mod_lt _ (by decide)
  have sub:classValues r ⊆classStarts r ∪ (classValues s).image (·+1):=by
    intro n mem
    obtain ⟨res,bad⟩:=(class_values_spec fit).mp mem
    have pos:0<n:=Nat.pos_of_ne_zero (fun h=>bad (h ▸ zero_represented))
    by_cases prior:n-1∈allExceptionValues
    · have rprev:(n-1)%240=s:=by dsimp[s];omega
      have m: n-1∈classValues s:=(class_values_spec sf).mpr ⟨rprev,(mem_all_exception _).mp prior⟩
      exact mem_union_right _ (mem_image.mpr ⟨n-1,m,by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,prior⟩)
  have h:=(card_le_card sub).trans (card_union_le ..)
  rw [card_image_of_injOn (fun a _ b _ e=>by omega),class_card fit,class_card sf] at h
  change totals[r]!-totals[s]! ≤ _
  omega

theorem starts_partition:startValues.card=∑r∈range 240,(classStarts r).card:=by
  have eq:startValues=(range 240).biUnion classStarts:=by
    ext n
    rw [mem_biUnion]
    constructor
    · intro h
      obtain ⟨bad,prev⟩:=mem_filter.mp h
      have fit:=Nat.mod_lt n (by decide : 0<240)
      exact ⟨n%240,mem_range.mpr fit,mem_filter.mpr ⟨(class_values_spec fit).mpr ⟨rfl,(mem_all_exception n).mp bad⟩,prev⟩⟩
    · rintro ⟨r,hr,h⟩
      obtain ⟨mem,prev⟩:=mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_all_exception n).mpr ((class_values_spec (mem_range.mp hr)).mp mem).2,prev⟩
  rw [eq,card_biUnion]
  intro r hr s hs neq
  apply disjoint_left.mpr
  intro n a b
  have R:=((class_values_spec (mem_range.mp hr)).mp (mem_filter.mp a).1).1
  have S:=((class_values_spec (mem_range.mp hs)).mp (mem_filter.mp b).1).1
  exact neq (R.symm.trans S)

theorem at_least_2504692268_runs:2504692268 ≤ startValues.card:=by
  rw [starts_partition]
  have total:(∑r∈range 240,(totals[r]!-totals[(r+239)%240]!))=2504692268:=by decide +kernel
  rw [←total]
  exact sum_le_sum fun r h=>class_rise_le_starts (mem_range.mp h)

#print axioms run_start_spec
#print axioms at_least_2504692268_runs
end
end FourthKernel.RunStatistics

