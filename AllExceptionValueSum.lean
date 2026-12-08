import ExceptionFirstMoments
namespace FourthKernel.Tail
open Finset OMA.S_oeis_a121571
noncomputable section
open scoped Classical

def allExceptionValues:Finset ℕ:=(range 340250525753).filter (fun n=>¬Rep n)
def classValues (r:ℕ):Finset ℕ:=(exceptionIndices r).image (fun j=>240*j+r)

theorem mem_all_exception (n:ℕ):n∈allExceptionValues ↔ ¬Rep n:=by
  constructor
  · intro h;exact (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,h⟩
    by_contra! high
    exact h (NoePrior.upper _ (by omega))

theorem class_values_spec {r n:ℕ} (lt:r<240):n∈classValues r ↔ n%240=r ∧ ¬Rep n:=by
  constructor
  · intro h
    obtain ⟨j,mem,rfl⟩:=mem_image.mp h
    refine ⟨by omega,?_⟩
    simpa [exceptionIndices,exceptions] using mem
  · rintro ⟨rem,bad⟩
    have decomp:240*(n/240)+r=n:=by omega
    refine mem_image.mpr ⟨n/240,?_,decomp⟩
    simpa [exceptionIndices,exceptions,decomp] using bad

theorem partition_value_sum:(∑n∈allExceptionValues,n)=∑r∈range 240,valueMoment r:=by
  have partition:allExceptionValues=(range 240).biUnion classValues:=by
    ext n
    rw [mem_all_exception,mem_biUnion]
    constructor
    · intro bad
      exact ⟨n%240,mem_range.mpr (Nat.mod_lt _ (by decide)),(class_values_spec (Nat.mod_lt _ (by decide))).mpr ⟨rfl,bad⟩⟩
    · rintro ⟨r,fit,hit⟩
      exact ((class_values_spec (mem_range.mp fit)).mp hit).2
  rw [partition,sum_biUnion]
  · apply sum_congr rfl
    intro r _
    exact sum_image (fun i _ j _ eq=>by omega)
  · intro i l j r neq
    change Disjoint (classValues i) (classValues j)
    rw [disjoint_left]
    intro n a b
    have x:=((class_values_spec (mem_range.mp l)).mp a).1
    have y:=((class_values_spec (mem_range.mp r)).mp b).1
    exact neq (x.symm.trans y)

#print axioms partition_value_sum
end
end FourthKernel.Tail

