import AllExceptionValueSum
namespace FourthKernel.Tail
open Finset

theorem disjoint_list_sum (xs:List ℕ) (nd:xs.Nodup) (f:ℕ→ℕ):
    ∑r∈xs.toFinset,f r=(xs.map f).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    obtain ⟨abs,tail⟩:=List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using abs),ih tail]
    rfl

theorem total_from_classes (xs:List ℕ) (n:ℕ) (distinct:xs.Nodup)
    (complete:xs.toFinset=range 240) (sum:(xs.map valueMoment).sum=n):
    ∑x∈allExceptionValues,x=n:=by
  rw [partition_value_sum,←complete,disjoint_list_sum xs distinct,sum]

#print axioms total_from_classes
end FourthKernel.Tail

