import TranslatedExceptionClasses
namespace FourthKernel.Tail
open Finset OMA.S_oeis_a121571
noncomputable def exceptionIndices (r:ℕ):Finset ℕ:=(exception_set_finite r).toFinset
noncomputable def indexMoment (r:ℕ):ℕ:=∑ k∈exceptionIndices r,k
noncomputable def valueMoment (r:ℕ):ℕ:=∑ k∈exceptionIndices r,(240*k+r)

theorem value_moment (r:ℕ):valueMoment r=240*indexMoment r+r*(exceptionIndices r).card:=by
  classical
  simp [valueMoment,indexMoment,Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_comm r]

theorem moment_translation {r s:ℕ} (step:∀ j:ℕ,¬Rep (240*j+s) ↔ j<2 ∨ 2≤ j ∧ ¬Rep (240*(j-2)+r)):
    indexMoment s=indexMoment r+2*(exceptionIndices r).card+1 ∧
    (exceptionIndices s).card=(exceptionIndices r).card+2:=by
  classical
  have values:= (transfer step).1
  have sets:exceptionIndices s=({0,1}:Finset ℕ)∪(exceptionIndices r).image (fun k=>k+2):=by
    ext k
    simpa [exceptionIndices,or_assoc] using (Set.ext_iff.mp values k)
  have disj:Disjoint ({0,1}:Finset ℕ) ((exceptionIndices r).image (fun k=>k+2)):=by
    rw [Finset.disjoint_left]
    intro n hit image
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp image
    simp at hit
  have inj:∀ a∈exceptionIndices r,∀ b∈exceptionIndices r,a+2=b+2 → a=b:=by omega
  constructor
  · unfold indexMoment
    rw [sets,Finset.sum_union disj,Finset.sum_image inj,Finset.sum_add_distrib]
    simp;omega
  · rw [sets,Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn (fun a ha b hb eq=>inj a ha b hb eq)]
    simp;omega

theorem value_moment_translation {r e:ℕ} (step:∀ j:ℕ,¬Rep (240*j+(r+e)) ↔ j<2 ∨ 2≤j ∧ ¬Rep (240*(j-2)+r)):
    valueMoment (r+e)=valueMoment r+(480+e)*(exceptionIndices r).card+240+2*(r+e):=by
  obtain ⟨v,n⟩:=moment_translation step
  rw [value_moment,value_moment,v,n];ring

theorem moments_three_to_five {r:ℕ} (lo:109≤r) (hi:r≤144):
    valueMoment (r+64)=valueMoment r+544*(exceptionIndices r).card+240+2*(r+64):=
  value_moment_translation (exceptions_544 lo hi)

theorem moments_five {r:ℕ} (lo:78≤r) (hi:r≤94):
    valueMoment (r+145)=valueMoment r+625*(exceptionIndices r).card+240+2*(r+145):=
  value_moment_translation (exceptions_625 lo hi)

#print axioms value_moment
#print axioms moment_translation
#print axioms value_moment_translation
#print axioms moments_three_to_five
#print axioms moments_five
end FourthKernel.Tail

